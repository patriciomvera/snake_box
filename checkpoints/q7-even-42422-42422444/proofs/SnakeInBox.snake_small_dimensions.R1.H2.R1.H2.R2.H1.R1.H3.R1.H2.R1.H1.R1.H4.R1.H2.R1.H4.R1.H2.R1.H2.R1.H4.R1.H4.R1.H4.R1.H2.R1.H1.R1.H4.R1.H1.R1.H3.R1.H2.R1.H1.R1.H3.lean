import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s22560 : Store4 := (node (node (node (node (node (node (lf 1204359) (lf 9150666011339979096094) (lf 1204359) (lf 1204359)) (node (lf 130303739076749) (lf 1157552657918656538) (lf 130303739076749) (lf 130303739076749)) (node (lf 14363033746) (lf 1044942872669356082) (lf 14363033746) (lf 14363033746)) (lf 3482023)) (node (node (lf 113809185431687) (lf 9150666020136072118318) (lf 113809185431687) (lf 113809185431687)) (node (lf 12416524441) (lf 141300801126474) (lf 12416524441) (lf 12416524441)) (lf 6376054815) (lf 3195211)) (node (node (lf 828750302635278472) (lf 9150666036628746534988) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1450145) (lf 7231862344203410636812) (lf 1450145) (lf 1450145)) (lf 132506789404873) (lf 7526983229984559317008)) (node (node (lf 1315079681447624741) (lf 1157554856002420748) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 100344827939109294114947084) (lf 891820483057057812) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16711852213) (lf 7600896313666168111132))) (node (node (node (lf 10134610055) (lf 9150422822457658785832) (lf 10134610055) (lf 10134610055)) (node (lf 3288719377) (lf 1125990077601628196) (lf 3288719377) (lf 3288719377)) (lf 14430036119) (lf 3375385)) (node (node (lf 26939175837705) (lf 9150485880549023481910) (lf 26939175837705) (lf 26939175837705)) (node (lf 4094074909) (lf 630578717978099720) (lf 4094074909) (lf 4094074909)) (lf 761945) (lf 3490145)) (node (node (lf 120409073901723) (lf 9372026971011221946454) (lf 120409073901723) (lf 120409073901723)) (node (lf 179226167328839) (lf 1071934784021889038) (lf 179226167328839) (lf 179226167328839)) (lf 68726792233005) (lf 6862891440528599253016)) (node (node (lf 127004935774343) (lf 1157533965415399438) (lf 127004935774343) (lf 127004935774343)) (node (lf 8707854109071898132620) (lf 7453223278585886048278) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 69826975031351) (lf 9298140883638609985564))) (node (node (node (lf 92919001391241) (lf 9298140890235679752232) (lf 92919001391241) (lf 92919001391241)) (node (lf 32439284441139) (lf 108862456250418) (lf 32439284441139) (lf 32439284441139)) (lf 14564270233) (lf 3227943)) (node (node (lf 29139004497941) (lf 9372026953419035902006) (lf 29139004497941) (lf 29139004497941)) (node (lf 8523341883) (lf 675614714251886600) (lf 8523341883) (lf 8523341883)) (lf 1777873) (lf 3408249)) (node (node (lf 990895282853224602) (lf 725156514947497992) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 57729259986953) (lf 1125977980356444174) (lf 57729259986953) (lf 57729259986953)) (lf 69826438094895) (lf 6346391615862070296604)) (node (node (lf 128104447402149) (lf 107762944606228) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405666967695) (lf 1044925280483164196) (lf 131405666967695) (lf 131405666967695)) (lf 1144052860663316666) (lf 8043591150937750011934))) (node (node (node (lf 112711552868493) (lf 7600878309163263246382) (lf 112711552868493) (lf 112711552868493)) (node (lf 104465954168982) (lf 1157555959272161348) (lf 104465954168982) (lf 104465954168982)) (lf 6241869853) (lf 3359031)) (node (node (lf 118207768879239) (lf 9372026955618059157562) (lf 118207768879239) (lf 118207768879239)) (node (lf 499769) (lf 1071931485487251464) (lf 499769) (lf 499769)) (lf 1876133) (lf 3383707)) (node (node (lf 7010483411371519295630) (lf 1125988426656464904) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8560262142083443769480) (lf 909817289648668692) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 62129856946281) (lf 8043537106642709839900)) (node (node (lf 1523884) (lf 1044923634303172630) (lf 1523884) (lf 1523884)) (node (lf 7583965257) (lf 1044925281423130660) (lf 7583965257) (lf 7583965257)) (lf 1153061709118423230) (lf 9371783745845017919518)))) (node (node (node (node (lf 303113) (lf 7527046293573482151976) (lf 303113) (lf 303113)) (node (lf 61027123585039) (lf 1125988427864424474) (lf 61027123585039) (lf 61027123585039)) (node (lf 12544200349672429617172) (lf 1126007667169984562) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3211535)) (node (node (lf 113810124955783) (lf 9371765743541136310324) (lf 113810124955783) (lf 113810124955783)) (node (lf 33539064487963) (lf 141302814392424) (lf 33539064487963) (lf 33539064487963)) (lf 14967070935) (lf 3457357)) (node (node (lf 1269787) (lf 9372062994310682837068) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 882782497342373900) (lf 1613893) (lf 1613893)) (lf 136905372803241) (lf 7896026197850478526480)) (node (node (lf 125355869667493) (lf 1157562552583929868) (lf 125355869667493) (lf 125355869667493)) (node (lf 121509793849541) (lf 1126007667169984532) (lf 121509793849541) (lf 121509793849541)) (lf 15369674933) (lf 9150422815860589019164))) (node (node (node (lf 13355901063) (lf 7896107275837910876200) (lf 13355901063) (lf 13355901063)) (node (lf 3288670225) (lf 1157533967026012198) (lf 3288670225) (lf 3288670225)) (lf 5973385241) (lf 3490073)) (node (node (lf 82209907429036952849072136) (lf 9371864823832450269238) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8389107741) (lf 639585917232857096) (lf 8389107741) (lf 8389107741)) (lf 729121) (lf 3178861)) (node (node (lf 981886983952629915) (lf 9298276025712291807322) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 127008023060679) (lf 738668412133474318) (lf 127008023060679) (lf 127008023060679)) (lf 132507057627309) (lf 7600770210677578252312)) (node (node (lf 1035923583082487942) (lf 1157554856136638478) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 61028197556295) (lf 9224281846451064619030) (lf 61028197556295) (lf 61028197556295)) (lf 1153058409375531192) (lf 9372080982320913285148))) (node (node (node (lf 756688309946753158) (lf 9372026945722454507560) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11363464596172608667668) (lf 141302814277682) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14832853195) (lf 3408169)) (node (node (lf 1237015) (lf 8043681238323460374586) (lf 1237015) (lf 1237015)) (node (lf 12819325111) (lf 7231862342004387381256) (lf 12819325111) (lf 12819325111)) (lf 1712289) (lf 3506553)) (node (node (lf 34636696870935) (lf 141296371138568) (lf 34636696870935) (lf 34636696870935)) (node (lf 119310502125765) (lf 882787994900283412) (lf 119310502125765) (lf 119310502125765)) (lf 132507192058031) (lf 6862900449926877265948)) (node (node (lf 128104447402121) (lf 141303082745876) (lf 128104447402121) (lf 128104447402121)) (node (lf 122609439694991) (lf 7305793448880598712356) (lf 122609439694991) (lf 122609439694991)) (lf 14020102025499227553884) (lf 7896026205547059920926))) (node (node (node (lf 112161729937549) (lf 7600959373956556062766) (lf 112161729937549) (lf 112161729937549)) (node (lf 8120639543) (lf 1157562556342026308) (lf 8120639543) (lf 8120639543)) (lf 6241755165) (lf 3375425)) (node (node (lf 118209782145171) (lf 7600977402648716738632) (lf 118209782145171) (lf 118209782145171)) (node (lf 96718788214909369626001440) (lf 909801899438981128) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 15638257831) (lf 3506559)) (node (node (lf 8191210140627843072142) (lf 1157507577001721868) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 181425459003467) (lf 882796790993436692) (lf 181425459003467) (lf 181425459003467)) (lf 111225898279994892218925104) (lf 9297933718055750565916)) (node (node (lf 11068316686594672459788) (lf 1071945232067444758) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027448521) (lf 882796790993535014) (lf 14027448521) (lf 14027448521)) (lf 1056895) (lf 9371864810638310735902)))) (node (node (node (node (lf 565261) (lf 7379517376979811090472) (lf 565261) (lf 565261)) (node (lf 97318524477583) (lf 90170758414372) (lf 97318524477583) (lf 97318524477583)) (node (lf 1810645) (lf 1126008766681628722) (lf 1810645) (lf 1810645)) (lf 3408145)) (node (node (lf 927837190414786694) (lf 9372080995515052818484) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16845873339) (lf 141303082827884) (lf 16845873339) (lf 16845873339)) (lf 17114587351) (lf 3391829)) (node (node (lf 50031738740763) (lf 9371909873022863589454) (lf 50031738740763) (lf 50031738740763)) (node (lf 1026937276964864197) (lf 1125976880844816396) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 9150666052579048063144) (lf 8043681215233716191248)) (node (node (lf 30239724216359) (lf 1157509776159227918) (lf 30239724216359) (lf 30239724216359)) (node (lf 130306155323589) (lf 1044946171204288532) (lf 130306155323589) (lf 130306155323589)) (lf 136354744402100) (lf 9371846795140289593372))) (node (node (node (lf 22541666230281) (lf 9371864816135868874792) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879702697) (lf 1062940782329954342) (lf 11879702697) (lf 11879702697)) (lf 14564384981) (lf 3440925)) (node (node (lf 114908697059465) (lf 9371873831031705026614) (lf 114908697059465) (lf 114908697059465)) (node (lf 12685058221) (lf 882780298318872584) (lf 12685058221) (lf 12685058221)) (lf 1827033) (lf 3408241)) (node (node (lf 33537051025429) (lf 9372063014101892137072) (lf 33537051025429) (lf 33537051025429)) (node (lf 118211393151111) (lf 891790796242960398) (lf 118211393151111) (lf 118211393151111)) (lf 1135039063399366860) (lf 7896026202248525037592)) (node (node (lf 22542605918217) (lf 1125988427059118094) (lf 22542605918217) (lf 22542605918217)) (node (lf 61028197556239) (lf 747687701452734500) (lf 61028197556239) (lf 61028197556239)) (lf 69827377979451) (lf 6862963501421172195358))) (node (node (node (lf 900812294652559497) (lf 9371765739143089799212) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 30239992635415) (lf 141303216980018) (lf 30239992635415) (lf 30239992635415)) (lf 16846119115) (lf 3391789)) (node (node (lf 47832447049751) (lf 8043708259921224646714) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819292335) (lf 747672308289945608) (lf 12819292335) (lf 12819292335)) (lf 15906709733) (lf 3375485)) (node (node (lf 52231030431771) (lf 1157532865501102088) (lf 52231030431771) (lf 52231030431771)) (node (lf 128106595147913) (lf 82471291109396) (lf 128106595147913) (lf 128106595147913)) (lf 140203773452495) (lf 7822131141761518780444)) (node (node (lf 6789194545579406164104) (lf 1157509776696098838) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8781650092566125297862) (lf 7453376408669798318116) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 14020102025498287898684) (lf 7379535385880762466334))) (node (node (node (lf 1171471) (lf 9371864819434403758126) (lf 1171471) (lf 1171471)) (node (lf 8120639529) (lf 1071965573770756166) (lf 8120639529) (lf 8120639529)) (lf 14832804045) (lf 3506497)) (node (node (lf 7896026205551489900690) (lf 9371873840927309676616) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 2105535) (lf 738667307118788620) (lf 2105535) (lf 2105535)) (lf 1071984270166769830) (lf 6862891436130552741904)) (node (node (lf 270361) (lf 747686058225090572) (lf 270361) (lf 270361)) (node (lf 13826097355) (lf 107756703334420) (lf 13826097355) (lf 13826097355)) (lf 9445818464107209818288) (lf 6862999529118679597084)) (node (node (lf 11879686285) (lf 1125988427595989014) (lf 11879686285) (lf 11879686285)) (node (lf 16174948557) (lf 91267384360998) (lf 16174948557) (lf 16174948557)) (lf 2105599) (lf 9150512888952648220702)))) (node (node (node (node (lf 9597689991) (lf 9371765736944066543656) (lf 9597689991) (lf 9597689991)) (node (lf 12819226767) (lf 909817295487451172) (lf 12819226767) (lf 12819226767)) (node (lf 65427317907479) (lf 909834884787814468) (lf 65427317907479) (lf 65427317907479)) (lf 3522833)) (node (node (lf 9346855575561) (lf 9297996782744185028662) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094124085) (lf 1126030759531855982) (lf 4094124085) (lf 4094124085)) (lf 17114587295) (lf 3375457)) (node (node (lf 120407060603027) (lf 9372081009808703979598) (lf 120407060603027) (lf 120407060603027)) (node (lf 125358554316997) (lf 882783596853755918) (lf 125358554316997) (lf 125358554316997)) (lf 1941613) (lf 9371873810140984098832)) (node (node (lf 100617059377319) (lf 141296774037518) (lf 100617059377319) (lf 100617059377319)) (node (lf 130306960629901) (lf 129750291808276) (lf 130306960629901) (lf 130306960629901)) (lf 8121147447) (lf 8043735265026314502172))) (node (node (node (lf 92918464454791) (lf 9371873823335123632168) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879686289) (lf 141298385207334) (lf 11879686289) (lf 11879686289)) (lf 14564368585) (lf 3490079)) (node (node (lf 10403111059) (lf 9371909859828724056118) (lf 10403111059) (lf 10403111059)) (node (lf 16980091053) (lf 1062924286098046984) (lf 16980091053) (lf 16980091053)) (lf 1810649) (lf 3506545)) (node (node (lf 51129237020685) (lf 88520216551438) (lf 51129237020685) (lf 51129237020685)) (node (lf 1035945575865442438) (lf 1125977980355887118) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1957999) (lf 7896134288639582126104)) (node (node (lf 89464347826477860678582280) (lf 91270269943828) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 100948774286038799349235726) (lf 9224119724561060380708) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 139105067032763) (lf 6862972508620426952734))) (node (node (node (lf 42333143965709) (lf 9298077842039919706156) (lf 42333143965709) (lf 42333143965709)) (node (lf 93696104730989123407757334) (lf 909834887673495620) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 9224371956933029609626) (lf 3359023)) (node (node (lf 100615582834835) (lf 9298140900131284402234) (lf 100615582834835) (lf 100615582834835)) (node (lf 17114325151) (lf 882780298319118344) (lf 17114325151) (lf 17114325151)) (lf 1941733) (lf 3473789)) (node (node (lf 86441664369572614550798358) (lf 1071945231127920648) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 119310502109321) (lf 747687700647411732) (lf 119310502109321) (lf 119310502109321)) (lf 1144046262788341966) (lf 9150296715071022415900)) (node (node (lf 8560118009301034123400) (lf 141297310908438) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7583965263) (lf 8707773020082839044132) (lf 7583965263) (lf 7583965263)) (lf 69827243729007) (lf 8043618172535514284062))) (node (node (node (lf 43433863667727) (lf 9298086850338686091310) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639129) (lf 1157562556476244038) (lf 12416639129) (lf 12416639129)) (lf 6376087631) (lf 3227975)) (node (node (lf 13745439023113) (lf 9372026963314640552008) (lf 13745439023113) (lf 13745439023113)) (node (lf 2105533) (lf 909804095509004300) (lf 2105533) (lf 2105533)) (lf 62129453998121) (lf 6346391609265000529936)) (node (node (lf 1319065) (lf 882794047046451212) (lf 1319065) (lf 1319065)) (node (lf 59928551710789) (lf 129749620244500) (lf 59928551710789) (lf 59928551710789)) (lf 974899) (lf 8043600157037493141532)) (node (node (lf 15906218149) (lf 141297579343898) (lf 15906218149) (lf 15906218149)) (node (lf 14430150803) (lf 8781559997477323096102) (lf 14430150803) (lf 14430150803)) (lf 3219847) (lf 8855419026968287068190))))) (node (node (node (node (node (lf 1196166) (lf 9298239963929923944478) (lf 1196166) (lf 1196166)) (node (lf 8707709976289488437388) (lf 1157554856941944858) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14631469202) (lf 1062957271447273522) (lf 14631469202) (lf 14631469202)) (lf 3514795)) (node (node (lf 96217938927759) (lf 9372026949020989390894) (lf 96217938927759) (lf 96217938927759)) (node (lf 16711622825) (lf 1157562556744679498) (lf 16711622825) (lf 16711622825)) (lf 8523604047) (lf 3293515)) (node (node (lf 972878685320454294) (lf 9298239989218691383372) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 2105521) (lf 7453223273088327909388) (lf 2105521) (lf 2105521)) (lf 128108608430249) (lf 7895918111459421437968)) (node (node (lf 99517413531813) (lf 88520082243596) (lf 99517413531813) (lf 99517413531813)) (node (lf 100344827939109294114897932) (lf 909834881834975252) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16980418773) (lf 7822257242551085383708))) (node (node (node (lf 11208351879) (lf 9297996775047603634216) (lf 11208351879) (lf 11208351879)) (node (lf 7583703087) (lf 1157562554194542628) (lf 7583703087) (lf 7583703087)) (lf 999917878962077846) (lf 3408153)) (node (node (lf 44531361882121) (lf 9371846809433940754486) (lf 44531361882121) (lf 44531361882121)) (node (lf 8389107765) (lf 630578722541502472) (lf 8389107765) (lf 8389107765)) (lf 761937) (lf 3514795)) (node (node (lf 120409073868947) (lf 9372081014206750490710) (lf 120409073868947) (lf 120409073868947)) (node (lf 118211393167559) (lf 738668407570071566) (lf 118211393167559) (lf 118211393167559)) (lf 1639371844329504812) (lf 7895909108658213191704)) (node (node (lf 127005875364007) (lf 1157536164438687758) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707854107422429315212) (lf 882787994900512790) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13872528070710259286072) (lf 9371927859933582409756))) (node (node (node (lf 110511187435657) (lf 9371927866530652176424) (lf 110511187435657) (lf 110511187435657)) (node (lf 1378133375436881971) (lf 141300532297778) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 16711884953) (lf 3260711)) (node (node (lf 46731190542357) (lf 9298276005921082507318) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228309023) (lf 693629112761401352) (lf 4228309023) (lf 4228309023)) (lf 2105561) (lf 3424633)) (node (node (lf 8117414157133615939724) (lf 1157502079175065608) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 57729259970569) (lf 738672804676943892) (lf 57729259970569) (lf 57729259970569)) (lf 1648379043718479918) (lf 6420178592157042720796)) (node (node (lf 97318121824393) (lf 108862456250388) (lf 97318121824393) (lf 97318121824393)) (node (lf 122609439695047) (lf 1071946878650040356) (lf 122609439695047) (lf 122609439695047)) (lf 138555311210682) (lf 7527091324072197799966))) (node (node (node (lf 112711552966797) (lf 7896026214343152943150) (lf 112711552966797) (lf 112711552966797)) (node (lf 101167352037526) (lf 107762945015876) (lf 101167352037526) (lf 101167352037526)) (lf 8389369941) (lf 3522871)) (node (node (lf 118209782161559) (lf 9298276008120105762874) (lf 118209782161559) (lf 118209782161559)) (node (lf 499761) (lf 74774709944328) (lf 499761) (lf 499761)) (lf 15369543845) (lf 3408255)) (node (node (lf 8191075032088930599054) (lf 725157614727577612) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8560262142083443753096) (lf 1044925280483049492) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 111225898279995991999184944) (lf 9371702679952213475356)) (node (node (lf 1523886) (lf 1157552657650221078) (lf 1523886) (lf 1523886)) (node (lf 5436416017) (lf 1071946879187402788) (lf 5436416017) (lf 5436416017)) (lf 9445881521099197104318) (lf 8043681222930297585694)))) (node (node (node (node (lf 565257) (lf 7379481348182792060968) (lf 565257) (lf 565257)) (node (lf 91277957943850287122137102) (lf 1157562553523453978) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14564368581) (lf 909835981346619442) (lf 14564368581) (lf 14564368581)) (lf 3244303)) (node (node (lf 113811198697607) (lf 8043618184630142189620) (lf 113811198697607) (lf 113811198697607)) (node (lf 67624193450011) (lf 1126027460996972648) (lf 67624193450011) (lf 67624193450011)) (lf 14967070927) (lf 3490125)) (node (node (lf 32437673631771) (lf 9372081008709192351820) (lf 32437673631771) (lf 32437673631771)) (node (lf 117111747322053) (lf 76973733199884) (lf 117111747322053) (lf 117111747322053)) (lf 132506789159081) (lf 9150404794865009737744)) (node (node (lf 125356406538405) (lf 88520215658510) (lf 125356406538405) (lf 125356406538405)) (node (lf 130305886871749) (lf 909835981346619412) (lf 130305886871749) (lf 130305886871749)) (lf 138555109966036) (lf 9297996768450533867548))) (node (node (node (lf 13356032135) (lf 8043681228427855724584) (lf 13356032135) (lf 13356032135)) (node (lf 7583703081) (lf 1157536166049300518) (lf 7583703081) (lf 7583703081)) (lf 8120901705) (lf 3522841)) (node (node (lf 82209907429036952849055752) (lf 7896134305132256542774) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685107381) (lf 738665108095533064) (lf 12685107381) (lf 12685107381)) (lf 1056849) (lf 3244399)) (node (node (lf 981886983952621714) (lf 9372063002007264231514) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 118210990497927) (lf 747675606824828942) (lf 118210990497927) (lf 118210990497927)) (lf 139104127590605) (lf 7895918115857467949080)) (node (node (lf 1035927981128999046) (lf 1157555955648282638) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 43435743043599) (lf 738675004639838234) (lf 43435743043599) (lf 43435743043599)) (lf 2056315) (lf 6715371534432717832222))) (node (node (node (lf 900803498022609030) (lf 9298275998224501112872) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12416622757) (lf 129753177489458) (lf 12416622757) (lf 12416622757)) (lf 16846135515) (lf 3424553)) (node (node (lf 30238650343447) (lf 8855337977568157040698) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819325103) (lf 7453223270889304653832) (lf 12819325103) (lf 12819325103)) (lf 9445732885817342951584) (lf 3539321)) (node (node (lf 52228882915351) (lf 1157507576733286408) (lf 52228882915351) (lf 52228882915351)) (node (lf 128106595147973) (lf 891795194289242132) (lf 128106595147973) (lf 128106595147973)) (lf 140203907735759) (lf 7379409283991684235292)) (node (node (lf 97318121808009) (lf 141303216979988) (lf 97318121808009) (lf 97318121808009)) (node (lf 131405532717199) (lf 7453367401470543560740) (lf 131405532717199) (lf 131405532717199)) (lf 14020102025499227553852) (lf 8043600158137004769310))) (node (node (node (lf 918828892453732493) (lf 8855337970971087274030) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3825639449) (lf 909835987185123398) (lf 3825639449) (lf 3825639449)) (lf 8389369885) (lf 3408193)) (node (node (lf 118208171532423) (lf 9371864833728054919240) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564857) (lf 9224281838754483224584) (lf 1564857) (lf 1564857)) (lf 16040911047) (lf 3539327)) (node (node (lf 1318945) (lf 1157509776025010188) (lf 1318945) (lf 1318945)) (node (lf 181425459019851) (lf 1044926379994693652) (lf 181425459019851) (lf 181425459019851)) (lf 132507192107241) (lf 9371720694350722990108)) (node (node (lf 11068532865974057410572) (lf 1157555956185153558) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 16174948559) (lf 891803990382493734) (lf 16174948559) (lf 16174948559)) (lf 1056893) (lf 7896134291938117009438)))) (node (node (node (node (lf 303125) (lf 7896026211044618059816) (lf 303125) (lf 303125)) (node (lf 12819226791) (lf 141298250432548) (lf 12819226791) (lf 12819226791)) (node (lf 1745093) (lf 1071967769371164722) (lf 1745093) (lf 1745093)) (lf 3440913)) (node (node (lf 927837191354318991) (lf 7896044233139708969014) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16845889723) (lf 1126029660020228204) (lf 16845889723) (lf 16845889723)) (lf 14967038111) (lf 3424597)) (node (node (lf 1270064576834289691) (lf 9150666037728258162766) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 116561924391109) (lf 675618010907705358) (lf 116561924391109) (lf 116561924391109)) (lf 9150634525732254580904) (lf 9150485859658302554128)) (node (node (lf 161631296618535) (lf 738678859104550926) (lf 161631296618535) (lf 161631296618535)) (node (lf 114912724033677) (lf 1071967769371164692) (lf 114912724033677) (lf 114912724033677)) (lf 138553767657652) (lf 8043699236229295472668))) (node (node (node (lf 40133852274697) (lf 7896134297435675148328) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702673) (lf 1157554857747251238) (lf 11879702673) (lf 11879702673)) (lf 14564384969) (lf 3490077)) (node (node (lf 7674638256168252850316) (lf 9371900852629469298742) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685058205) (lf 891787497707831304) (lf 12685058205) (lf 12685058205)) (lf 1827025) (lf 3441009)) (node (node (lf 51129237069845) (lf 9372081028500401651824) (lf 51129237069845) (lf 51129237069845)) (node (lf 963883583378350214) (lf 909805195020877838) (lf 963883583378350214) (lf 963883583378350214)) (lf 1135039063399366828) (lf 9371765728147973521432)) (node (node (lf 57727112241189) (lf 1157562552718147598) (lf 57727112241189) (lf 57727112241189)) (node (lf 61029271330887) (lf 7231871364596804927524) (lf 61029271330887) (lf 61029271330887)) (lf 68727731871803) (lf 7527046288075924013086))) (node (node (node (lf 1155085) (lf 8043618180232095678508) (lf 1155085) (lf 1155085)) (node (lf 65424633258023) (lf 17247944754) (lf 65424633258023) (lf 65424633258023)) (lf 14698504347) (lf 3457325)) (node (node (lf 1252030385236410391) (lf 8043735281518988918842) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12819292319) (lf 7231871349203642138632) (lf 12819292319) (lf 12819292319)) (lf 1908965) (lf 3391869)) (node (node (lf 52228882882575) (lf 1157533965012746248) (lf 52228882882575) (lf 52228882882575)) (node (lf 128107132035269) (lf 738675003700232212) (lf 128107132035269) (lf 128107132035269)) (lf 140203773452463) (lf 7895918118056491204636)) (node (node (lf 8560118009301034123428) (lf 1157515274254319638) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8191291231262545068174) (lf 8781541981979301953572) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16980599021) (lf 7527109338470707314718))) (node (node (node (lf 25840603766799) (lf 7896134300734210031662) (lf 25840603766799) (lf 25840603766799)) (node (lf 8120639513) (lf 1157555959406379078) (lf 8120639513) (lf 8120639513)) (lf 16980353229) (lf 3522881)) (node (node (lf 7896026202252887867526) (lf 8855401035659521736776) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548473) (lf 76969169551372) (lf 1548473) (lf 1548473)) (lf 1908841) (lf 8043483056850111528976)) (node (node (lf 270353) (lf 1157516373094875148) (lf 270353) (lf 270353)) (node (lf 14631403723) (lf 108856349179924) (lf 14631403723) (lf 14631403723)) (lf 9445818464106941382832) (lf 8043591149838238384156)) (node (node (lf 15906250925) (lf 1157562553255018518) (lf 15906250925) (lf 15906250925)) (node (lf 14027432081) (lf 1125991174495420454) (lf 14027432081) (lf 14027432081)) (lf 2105597) (lf 9371873817837565493278)))) (node (node (node (node (lf 10134560903) (lf 7379535391378320605224) (lf 10134560903) (lf 10134560903)) (node (lf 16040452239) (lf 1157552658589745188) (lf 16040452239) (lf 16040452239)) (node (lf 65426780905495) (lf 1126007667170394180) (lf 65426780905495) (lf 65426780905495)) (lf 3277079)) (node (node (lf 26939175854093) (lf 9371783759039157452854) (lf 26939175854093) (lf 26939175854093)) (node (lf 4094124077) (lf 1157562559160598638) (lf 4094124077) (lf 4094124077)) (lf 778333) (lf 3408225)) (node (node (lf 120409073885339) (lf 9372026969911710318676) (lf 120409073885339) (lf 120409073885339)) (node (lf 1630279) (lf 891790796242714638) (lf 1630279) (lf 1630279)) (lf 68727060930637) (lf 9372026932528314974224)) (node (node (lf 96218610196615) (lf 882794047180668942) (lf 96218610196615) (lf 96218610196615)) (node (lf 8707854109071898132676) (lf 137447141720084) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 69827109511255) (lf 8043744272225569259548))) (node (node (node (lf 110510650499207) (lf 8855401018067335692328) (lf 110510650499207) (lf 110510650499207)) (node (lf 16174686381) (lf 1157562554328760358) (lf 16174686381) (lf 16174686381)) (lf 16711885013) (lf 3178789)) (node (node (lf 1237139) (lf 9298140897932261146678) (lf 1237139) (lf 1237139)) (node (lf 4228341815) (lf 1071931485487005704) (lf 4228341815) (lf 4228341815)) (lf 1810641) (lf 3539313)) (node (node (lf 85837127663781805736280084) (lf 10805583892) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1646665) (lf 882783600209592334) (lf 1646665) (lf 1646665)) (lf 69826572574799) (lf 9372026936926361485336)) (node (node (lf 89464347826477860678565896) (lf 141298384551956) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 100949364644900102929432590) (lf 882795691481907236) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139654890217690) (lf 7600842271570151194654))) (node (node (node (lf 42334217707533) (lf 9371864818334892130348) (lf 42334217707533) (lf 42334217707533)) (node (lf 101717107859607) (lf 1157552660737228868) (lf 101717107859607) (lf 101717107859607)) (lf 6241869909) (lf 3195187)) (node (node (lf 118207768879251) (lf 9371927876426256826426) (lf 118207768879251) (lf 118207768879251)) (node (lf 516157) (lf 909801896485994504) (lf 516157) (lf 516157)) (lf 15906676933) (lf 3506557)) (node (node (lf 86441664369572614550798350) (lf 1157555955245629448) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 128106595131529) (lf 90163309215764) (lf 128106595131529) (lf 128106595131529)) (lf 1144046262788341934) (lf 9297870667660967264284)) (node (node (lf 8560118009301034107016) (lf 891801246972297238) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5436465169) (lf 8781559996377811468324) (lf 5436465169) (lf 5436465169)) (lf 69826975227999) (lf 8855274911780210950174))) (node (node (node (lf 1216014782356914191) (lf 9371873826633658515502) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 16711622839) (lf 1071967772794011722) (lf 16711622839) (lf 16711622839)) (lf 8523604059) (lf 3293511)) (node (node (lf 84628054252200188107210772) (lf 9372062992111659581512) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1515697) (lf 76973732954124) (lf 1515697) (lf 1515697)) (lf 66527500509225) (lf 6715326490739862650896)) (node (node (lf 1319057) (lf 1157532865769537548) (lf 1319057) (lf 1319057)) (node (lf 42336231399437) (lf 130849266090004) (lf 42336231399437) (lf 42336231399437)) (lf 1007667) (lf 9371765730346996776988)) (node (node (lf 12684992653) (lf 882794047985975322) (lf 12684992653) (lf 12684992653)) (node (lf 14698586259) (lf 909818392113397798) (lf 14698586259) (lf 14698586259)) (lf 3350935) (lf 9150566932148176764958))))) (node (node (node (node (node (lf 106505) (lf 9372026940224896368670) (lf 106505) (lf 106505)) (node (lf 1433647) (lf 88521021767706) (lf 1433647) (lf 1433647)) (node (lf 14631485586) (lf 1071964470836232242) (lf 14631485586) (lf 14631485586)) (lf 3547567)) (node (node (lf 113811198713999) (lf 9372062977818008420398) (lf 113811198713999) (lf 113811198713999)) (node (lf 16711622809) (lf 1157554862176436328) (lf 16711622809) (lf 16711622809)) (lf 6375989279) (lf 3342667)) (node (node (lf 7969822190145161576584) (lf 9372026965513663807564) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 2105505) (lf 738667312621846540) (lf 2105505) (lf 2105505)) (lf 128108474212521) (lf 8043492064049366286352)) (node (node (lf 125905692598437) (lf 141296640376844) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912724082885) (lf 1071964470836232212) (lf 114912724082885) (lf 114912724082885)) (lf 16980418741) (lf 8043618171436002656284))) (node (node (node (lf 13355835527) (lf 9371783751342576058408) (lf 13355835527) (lf 13355835527)) (node (lf 3288702993) (lf 141298384650278) (lf 3288702993) (lf 3288702993)) (lf 8120901719) (lf 3424537)) (node (node (lf 82208726765350394861289480) (lf 8855355989767643299894) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4094009373) (lf 639585915219591176) (lf 4094009373) (lf 4094009373)) (lf 729169) (lf 3539297)) (node (node (lf 837756402579759250) (lf 9298239996915272777818) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 127007486189767) (lf 7231862345302922264590) (lf 127007486189767) (lf 127007486189767)) (lf 139104396091597) (lf 8043483061248158040088)) (node (node (lf 127005338427527) (lf 1044923633766301710) (lf 127005338427527) (lf 127005338427527)) (node (lf 8707854109071898083468) (lf 909809593067388950) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 113643749955258445145505848) (lf 9372026939125384740892))) (node (node (node (lf 110512261177481) (lf 9150666016837537234984) (lf 110512261177481) (lf 110512261177481)) (node (lf 1482805) (lf 141300800766002) (lf 1482805) (lf 1482805)) (lf 1794139) (lf 3309863)) (node (node (lf 46732801155093) (lf 9372062982216054931510) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243487) (lf 6125057697579801018376) (lf 4228243487) (lf 4228243487)) (lf 1777825) (lf 3449251)) (node (node (lf 990895282853224588) (lf 1157503178686709768) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 99135754527527676485861384) (lf 747680004065902612) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 140203907735783) (lf 6641539521041959993372)) (node (node (lf 101716168335497) (lf 111061479538708) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405532717255) (lf 90167872733220) (lf 131405532717255) (lf 131405532717255)) (lf 139654822838458) (lf 7600878300367170224158))) (node (node (node (lf 94568470151309) (lf 9150404811357684154414) (lf 94568470151309) (lf 94568470151309)) (node (lf 855785096552431766) (lf 141300398473284) (lf 855785096552431766) (lf 855785096552431766)) (lf 6241820701) (lf 3359035)) (node (node (lf 100615985488019) (lf 9372062984415078187066) (lf 100615985488019) (lf 100615985488019)) (node (lf 466993) (lf 1125974681821003784) (lf 466993) (lf 466993)) (lf 16040927463) (lf 3441023)) (node (node (lf 8191210140627843104918) (lf 88520081440780) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1663051) (lf 90167872618516) (lf 1663051) (lf 1663051)) (lf 111225898279995991998988336) (lf 6862963500321660567580)) (node (node (lf 1417261) (lf 1062938032812687382) (lf 1417261) (lf 1417261)) (node (lf 7583965201) (lf 9224443983734231646244) (lf 7583965201) (lf 7583965201)) (lf 1153061708313116862) (lf 9150485867354883948574)))) (node (node (node (node (lf 172045) (lf 8855220874082240544808) (lf 172045) (lf 172045)) (node (lf 11879702695) (lf 747687708901818404) (lf 11879702695) (lf 11879702695)) (node (lf 1777877) (lf 1071965570347876402) (lf 1777877) (lf 1777877)) (lf 3293455)) (node (node (lf 783713206245908614) (lf 9371864822732938641460) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 67623924949019) (lf 1157562558757945448) (lf 67623924949019) (lf 67623924949019)) (lf 14967070879) (lf 3359055)) (node (node (lf 50029859676187) (lf 8855401038958056620110) (lf 50029859676187) (lf 50029859676187)) (node (lf 125907840344261) (lf 1125976880844259340) (lf 125907840344261) (lf 125907840344261)) (lf 136904835670185) (lf 9371765723749927010320)) (node (node (lf 125356406571173) (lf 141296773791758) (lf 125356406571173) (lf 125356406571173)) (node (lf 112713566560397) (lf 1071965570347876372) (lf 112713566560397) (lf 112713566560397)) (lf 138555109966004) (lf 9371783744745506291740))) (node (node (node (lf 1122313) (lf 9371846801737359360040) (lf 1122313) (lf 1122313)) (node (lf 7583703057) (lf 1044926383820439590) (lf 7583703057) (lf 7583703057)) (lf 5973286937) (lf 3195163)) (node (node (lf 79724190736521) (lf 8855364996966898057270) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685107373) (lf 747672307484491784) (lf 12685107373) (lf 12685107373)) (lf 106390194915959185433296928) (lf 3285391)) (node (node (lf 1286173) (lf 9372081016405773746266) (lf 1286173) (lf 1286173)) (node (lf 127007083520135) (lf 7453232281387094294542) (lf 127007083520135) (lf 127007083520135)) (lf 139104127590573) (lf 8043492068447412797464)) (node (node (lf 1035927981531652230) (lf 88520216461326) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 61029271330891) (lf 7231862351899992031258) (lf 61029271330891) (lf 61029271330891)) (lf 8523849851) (lf 6862945487022662680606))) (node (node (node (lf 900812294115631238) (lf 9372062974519473537064) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 12685058213) (lf 141303082745906) (lf 12685058213) (lf 12685058213)) (lf 14967070923) (lf 3457321)) (node (node (lf 47830836387863) (lf 8043699252721969889338) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819325087) (lf 8781388844198808289288) (lf 12819325087) (lf 12819325087)) (lf 1892581) (lf 3187075)) (node (node (lf 34636696870927) (lf 88519813251080) (lf 34636696870927) (lf 34636696870927)) (node (lf 110514274869385) (lf 909809593067159572) (lf 110514274869385) (lf 110514274869385)) (lf 140203907735727) (lf 7526983236581629083676)) (node (node (lf 101716168319113) (lf 10805493780) (lf 101716168319113) (lf 101716168319113)) (node (lf 131405532684431) (lf 882795694837497892) (lf 131405532684431) (lf 131405532684431)) (lf 14020102025499227422780) (lf 9150404802561591132190))) (node (node (node (lf 112161730035853) (lf 9150485876150976970798) (lf 112161730035853) (lf 112161730035853)) (node (lf 8120639541) (lf 1157536168196784198) (lf 8120639541) (lf 8120639541)) (lf 14832853205) (lf 3440961)) (node (node (lf 6715326495144419672198) (lf 8855365006862502707272) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564849) (lf 1125974681821560840) (lf 1564849) (lf 1564849)) (lf 16040911015) (lf 7895891089861657165840)) (node (node (lf 270367) (lf 738678858970333196) (lf 270367) (lf 270367)) (node (lf 120410416455883) (lf 91267384262676) (lf 120410416455883) (lf 120410416455883)) (lf 9445818464107210014928) (lf 6862972507520915324956)) (node (node (lf 90673421238059478307602444) (lf 88520753332246) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027448465) (lf 909818389160411174) (lf 14027448465) (lf 14027448465)) (lf 1056889) (lf 8043708244528061857822)))) (node (node (node (node (lf 565269) (lf 8855256902879259574312) (lf 565269) (lf 565269)) (node (lf 11745419407) (lf 882795697723179044) (lf 11745419407) (lf 11745419407)) (node (lf 14564368581) (lf 111058593857586) (lf 14564368581) (lf 14564368581)) (lf 3457297)) (node (node (lf 927837191354310790) (lf 8043618185729653817398) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16845856923) (lf 1157562559026380908) (lf 16845856923) (lf 16845856923)) (lf 17114587343) (lf 3539285)) (node (node (lf 102815008792731) (lf 9372026966613175435342) (lf 102815008792731) (lf 102815008792731)) (node (lf 125358017413317) (lf 738668406630416398) (lf 125358017413317) (lf 125358017413317)) (lf 9150666052579047833768) (lf 9371864802941729341456)) (node (node (lf 161631833489447) (lf 747686058359308302) (lf 161631833489447) (lf 161631833489447)) (node (lf 121509793800333) (lf 111058593857556) (lf 121509793800333) (lf 121509793800333)) (lf 1135043460841767092) (lf 9371864809538799108124))) (node (node (node (lf 40134926016521) (lf 8855364989270316662824) (lf 40134926016521) (lf 40134926016521)) (node (lf 16174686383) (lf 1071947981584711718) (lf 16174686383) (lf 16174686383)) (lf 16711885015) (lf 3359007)) (node (node (lf 7674638256168252850312) (lf 8855401025763917086774) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16980091061) (lf 909801896485748744) (lf 16980091061) (lf 16980091061)) (lf 2105567) (lf 3457393)) (node (node (lf 33537051025421) (lf 9372081032898448162936) (lf 33537051025421) (lf 33537051025421)) (node (lf 1035941177416278150) (lf 1071934784022134798) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1135039063399170220) (lf 8043618169236979400728)) (node (node (lf 57727112241161) (lf 141297310679060) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028197523471) (lf 7453232293481722200100) (lf 61028197523471) (lf 61028197523471)) (lf 8523833403) (lf 8043555122140730982430))) (node (node (node (lf 1946296333) (lf 8855355984270085161004) (lf 1946296333) (lf 1946296333)) (node (lf 65424633258007) (lf 141304022384690) (lf 65424633258007) (lf 65424633258007)) (lf 16846119067) (lf 3506477)) (node (node (lf 1252047979033116695) (lf 8855419042361449857082) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12819226783) (lf 747672312853348360) (lf 12819226783) (lf 12819226783)) (lf 15638241477) (lf 3416479)) (node (node (lf 52231030431767) (lf 1157552656710696968) (lf 52231030431767) (lf 52231030431767)) (node (lf 114912455598217) (lf 84665750994964) (lf 114912455598217) (lf 114912455598217)) (lf 131407143362735) (lf 8043492070646436053020)) (node (node (lf 8560081976655523119240) (lf 1157516373765963798) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8781650092566125297806) (lf 891802894092255268) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16980484285) (lf 7600896314765679738910))) (node (node (node (lf 43432789811215) (lf 8855364992568851546158) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639157) (lf 108862456643654) (lf 12416639157) (lf 12416639157)) (lf 14832738461) (lf 3547567)) (node (node (lf 7896026205551422750854) (lf 9150548940839411433544) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548465) (lf 882782497342128140) (lf 1548465) (lf 1548465)) (lf 66528037642313) (lf 9371648630159615164432)) (node (node (lf 1319071) (lf 88520081686540) (lf 1319071) (lf 1319071)) (node (lf 14631420107) (lf 111055640870932) (lf 14631420107) (lf 14631420107)) (lf 9445818463007429755056) (lf 6863008536317934354460)) (node (node (lf 12684992677) (lf 1157516374034399258) (lf 12684992677) (lf 12684992677)) (node (lf 14027399313) (lf 882796794349125670) (lf 14027399313) (lf 14027399313)) (lf 2105593) (lf 8043735266125826129950)))) (node (node (node (node (lf 11208302727) (lf 8043618178033072422952) (lf 11208302727) (lf 11208302727)) (node (lf 131403384938639) (lf 1157554857613033508) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564384967) (lf 8781695125257353756746) (lf 14564384967) (lf 14564384967)) (lf 3293463)) (node (node (lf 44531361898509) (lf 7600959378354602573878) (lf 44531361898509) (lf 44531361898509)) (node (lf 4094124061) (lf 137449758998646) (lf 4094124061) (lf 4094124061)) (lf 778329) (lf 3440993)) (node (node (lf 102815008776339) (lf 9372081013107238862932) (lf 102815008776339) (lf 102815008776339)) (node (lf 179225630408775) (lf 909805195020632078) (lf 179225630408775) (lf 179225630408775)) (lf 68727060930605) (lf 9372080975723843518480)) (node (node (lf 127005338443943) (lf 1157532865903755278) (lf 127005338443943) (lf 127005338443943)) (node (lf 8117504253868195217548) (lf 738672805616582678) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 69827109511223) (lf 8855419025868775440412))) (node (node (node (lf 92919001325703) (lf 9150548923247225389096) (lf 92919001325703) (lf 92919001325703)) (node (lf 11879653521) (lf 107762944606258) (lf 11879653521) (lf 11879653521)) (lf 14564368537) (lf 3162407)) (node (node (lf 1269907) (lf 9371927874227233570870) (lf 1269907) (lf 1269907)) (node (lf 4228341807) (lf 74774709698568) (lf 4228341807) (lf 4228341807)) (lf 2105565) (lf 3252619)) (node (node (lf 85837127663781805736280076) (lf 141303082745889) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259987013) (lf 909805197973864462) (lf 57729259987013) (lf 57729259987013)) (lf 69826572574767) (lf 9372080980121890029592)) (node (node (lf 101716168335525) (lf 10804936724) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912858300615) (lf 891802890870865956) (lf 114912858300615) (lf 114912858300615)) (lf 139654890217658) (lf 8043564129339985739806))) (node (node (node (lf 42334217805837) (lf 9372026947921477763116) (lf 42334217805837) (lf 42334217805837)) (node (lf 855785096552431766) (lf 1062957275004371012) (lf 855785096552431766) (lf 855785096552431766)) (lf 6241869901) (lf 3391797)) (node (node (lf 100615985504407) (lf 9150666026733141884986) (lf 100615985504407) (lf 100615985504407)) (node (lf 516153) (lf 1044909887320375304) (lf 516153) (lf 516153)) (lf 15906676901) (lf 3539325)) (node (node (lf 86441664369572614550765582) (lf 88519813808136) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8560262142083443769540) (lf 882795691481792532) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1144046262788145326) (lf 9371657643955939688476)) (node (node (lf 12550791341) (lf 1157533965952270358) (lf 12550791341) (lf 12550791341)) (node (lf 7583965261) (lf 909817292601770020) (lf 7583965261) (lf 7583965261)) (lf 115457138711704186634616894) (lf 9150422816960100646942))) (node (node (node (lf 1216014783430770703) (lf 9150548926545760272430) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416622761) (lf 1157555959674814538) (lf 12416622761) (lf 12416622761)) (lf 6376087583) (lf 3342663)) (node (node (lf 84628054252200188107210760) (lf 9372081006510169096264) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1515681) (lf 1125976880844013580) (lf 1515681) (lf 1515681)) (lf 1621357445551554600) (lf 6862900443329807499280)) (node (node (lf 1351717) (lf 891801246301208588) (lf 1351717) (lf 1351717)) (node (lf 59928551710733) (lf 7919255572) (lf 59928551710733) (lf 59928551710733)) (lf 16980582613) (lf 7379535384781250838556)) (node (node (lf 15906349229) (lf 1157533966220705818) (lf 15906349229) (lf 15906349229)) (node (lf 14698602643) (lf 1125991174495977510) (lf 14698602643) (lf 14698602643)) (lf 3416479) (lf 9298140884738121613342))))) (node (node (node (node (node (lf 172041) (lf 9372080983420424912926) (lf 172041) (lf 172041)) (node (lf 61026049777679) (lf 141297579900954) (lf 61026049777679) (lf 61026049777679)) (node (lf 1531274456747122708) (lf 107760058925106) (lf 1531274456747122708) (lf 1531274456747122708)) (lf 3383707)) (node (node (lf 96217938911367) (lf 9372080992216517935150) (lf 96217938911367) (lf 96217938911367)) (node (lf 1531963) (lf 1157555961688080488) (lf 1531963) (lf 1531963)) (lf 8523603999) (lf 3391821)) (node (node (lf 972878685320454280) (lf 9298276018015710412876) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 9445588753034933305504) (lf 9224119711366920847372) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 136905372803273) (lf 8855148803294062952464)) (node (node (lf 125906229502117) (lf 1125988426924900364) (lf 125906229502117) (lf 125906229502117)) (node (lf 130306155323595) (lf 107760058925076) (lf 130306155323595) (lf 130306155323595)) (lf 16980287669) (lf 8855274910680699322396))) (node (node (node (lf 11208417415) (lf 7600959370658021179432) (lf 11208417415) (lf 11208417415)) (node (lf 7583703085) (lf 891803996489564198) (lf 7583703085) (lf 7583703085)) (lf 8120901717) (lf 3473689)) (node (node (lf 82209907429036952849072140) (lf 9150503894947532996662) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8389107757) (lf 6051171642093026263048) (lf 8389107757) (lf 8389107757)) (lf 1056857) (lf 3178857)) (node (node (lf 981871590655615122) (lf 9372026973210245202010) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 113812943986823) (lf 7453223274187839537166) (lf 113812943986823) (lf 113812943986823)) (lf 139104396091565) (lf 6862900447727854010392)) (node (node (lf 819750800968704134) (lf 1157552657113350158) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1695823) (lf 8781559988681230073878) (lf 1695823) (lf 1695823)) (lf 13872528070709319761976) (lf 9372062967922403770396))) (node (node (node (lf 110512261243017) (lf 9298239969427482083368) (lf 110512261243017) (lf 110512261243017)) (node (lf 29140480991253) (lf 127554154201138) (lf 29140480991253) (lf 29140480991253)) (lf 67626072629275) (lf 3326247)) (node (node (lf 5704491029) (lf 9372080996614564446262) (lf 5704491029) (lf 5704491029)) (node (lf 8523341855) (lf 738665109035188232) (lf 8523341855) (lf 8523341855)) (lf 2105553) (lf 3473785)) (node (node (lf 17044242358287) (lf 88519813005320) (lf 17044242358287) (lf 17044242358287)) (node (lf 114912455614661) (lf 82466727706644) (lf 114912455614661) (lf 114912455614661)) (lf 132507192058063) (lf 6715326497336932417564)) (node (node (lf 128105521160359) (lf 141302814277652) (lf 128105521160359) (lf 128105521160359)) (node (lf 113813078204559) (lf 1125990074983792676) (lf 113813078204559) (lf 113813078204559)) (lf 2072701) (lf 7822239229252087496734))) (node (node (node (lf 112160656195725) (lf 8043618181331607306286) (lf 112160656195725) (lf 112160656195725)) (node (lf 104465886920854) (lf 1126007669787672644) (lf 104465886920854) (lf 104465886920854)) (lf 8389369933) (lf 3350935)) (node (node (lf 118208171532435) (lf 9372080998813587701818) (lf 118208171532435) (lf 118208171532435)) (node (lf 1056825) (lf 882780301674709000) (lf 1056825) (lf 1056825)) (lf 15638257863) (lf 3473791)) (node (node (lf 8191210140627843104910) (lf 141296639574028) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 181424653697099) (lf 91262820859924) (lf 181424653697099) (lf 181424653697099)) (lf 111225898279995991730552880) (lf 8043555121041219354652)) (node (node (lf 59926403915789) (lf 1157554856673509398) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448525) (lf 1125990074984349732) (lf 14027448525) (lf 14027448525)) (lf 2105473) (lf 8043699237328807100446)))) (node (node (node (node (lf 303117) (lf 9150368779262130241576) (lf 303117) (lf 303117)) (node (lf 11879702671) (lf 1157516374705487908) (lf 11879702671) (lf 11879702671)) (node (lf 14832804037) (lf 108859570569266) (lf 14832804037) (lf 14832804037)) (lf 3375377)) (node (node (lf 927828394321764486) (lf 9372026952319524274228) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11585104750433446281242) (lf 1157555961956515948) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 14967038159) (lf 3457359)) (node (node (lf 50031738724379) (lf 9150548944137946316878) (lf 50031738724379) (lf 50031738724379)) (node (lf 125908377215173) (lf 882782500697964556) (lf 125908377215173) (lf 125908377215173)) (lf 9150666052579048063176) (lf 8043618164838932889616)) (node (node (lf 1368103) (lf 1157507577135939598) (lf 1368103) (lf 1368103)) (node (lf 130305886871693) (lf 108859570569236) (lf 130305886871693) (lf 130305886871693)) (lf 138555109834932) (lf 8043681221830785957916))) (node (node (node (lf 1677860873) (lf 9298077839840896450600) (lf 1677860873) (lf 1677860873)) (node (lf 11879702701) (lf 1157552658723962918) (lf 11879702701) (lf 11879702701)) (lf 8120901657) (lf 3391773)) (node (node (lf 97316511015049) (lf 9150512902146787754038) (lf 97316511015049) (lf 97316511015049)) (node (lf 12685107357) (lf 74770146295816) (lf 12685107357) (lf 12685107357)) (lf 1827037) (lf 3309935)) (node (node (lf 15944730714125) (lf 9298276037806919712880) (lf 15944730714125) (lf 15944730714125)) (node (lf 127008023109831) (lf 747675611388231694) (lf 127008023109831) (lf 127008023109831)) (lf 139104127393965) (lf 7600878297068635340824)) (node (node (lf 1384489) (lf 141296774594574) (lf 1384489) (lf 1384489)) (node (lf 52232104534031) (lf 738675009203240986) (lf 52232104534031) (lf 52232104534031)) (lf 69827377979483) (lf 8043537107742221467678))) (node (node (node (lf 900812294652502150) (lf 9372080988917983051816) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 103366442524836) (lf 130852689133618) (lf 103366442524836) (lf 103366442524836)) (lf 16846151899) (lf 3375405)) (node (node (lf 47832447000599) (lf 9371864826031473524794) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114325179) (lf 738665113598590984) (lf 17114325179) (lf 17114325179)) (lf 1884388) (lf 3219847)) (node (node (lf 52228882915343) (lf 141296371384328) (lf 52228882915343) (lf 52228882915343)) (node (lf 119310502125705) (lf 1044917583901540372) (lf 119310502125705) (lf 119310502125705)) (lf 132507191861423) (lf 7600770212876601507868)) (node (node (lf 128104447385737) (lf 137449758998548) (lf 128104447385737) (lf 128104447385737)) (node (lf 131406606491791) (lf 9224254832549881741348) (lf 131406606491791) (lf 131406606491791)) (lf 114852675792889672121417788) (lf 9371765731446508404766))) (node (node (node (lf 918828892453732493) (lf 7600977388355065577518) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3825541145) (lf 1157552660871446598) (lf 3825541145) (lf 3825541145)) (lf 14832853197) (lf 3473729)) (node (node (lf 7895918115861830975622) (lf 9150512912042392404040) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564833) (lf 639588114242846732) (lf 1564833) (lf 1564833)) (lf 15503777959) (lf 5829873768000938803216)) (node (node (lf 270365) (lf 1157515273583230988) (lf 270365) (lf 270365)) (node (lf 119860593524939) (lf 1125991174495322132) (lf 119860593524939) (lf 119860593524939)) (lf 9445818464107210014896) (lf 8043564128240474112028)) (node (node (lf 11879686309) (lf 141297311465494) (lf 11879686309) (lf 11879686309)) (node (lf 14027432137) (lf 1071947978161668134) (lf 14027432137) (lf 14027432137)) (lf 1056881) (lf 8855364983772758523934)))) (node (node (node (node (lf 565285) (lf 9150404808059149271080) (lf 565285) (lf 565285)) (node (lf 16040452263) (lf 891802896977936420) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 1126010965704917042) (lf 1761367) (lf 1761367)) (lf 3490065)) (node (node (lf 1187857) (lf 9150422830154240180278) (lf 1187857) (lf 1187857)) (node (lf 1126004373065261210) (lf 141303217045614) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 14966972575) (lf 3318163)) (node (node (lf 102814874558611) (lf 9372062995410194464846) (lf 102814874558611) (lf 102814874558611)) (node (lf 125358554284229) (lf 78068681179150) (lf 125358554284229) (lf 125358554284229)) (lf 9150666052578913616040) (lf 9150512881256066826256)) (node (node (lf 161631833538599) (lf 1157516373229092878) (lf 161631833538599) (lf 161631833538599)) (node (lf 130305886822541) (lf 127551268519956) (lf 130305886822541) (lf 130305886822541)) (lf 8523817079) (lf 8043708243428550230044))) (node (node (node (lf 40134926082057) (lf 9150512894450206359592) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686313) (lf 1157555957258895398) (lf 11879686313) (lf 11879686313)) (lf 14564384921) (lf 3408159)) (node (node (lf 7674638256168252833928) (lf 9150548930943806783542) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12684992669) (lf 1044909887320129544) (lf 12684992669) (lf 12684992669)) (lf 1826977) (lf 3482023)) (node (node (lf 51129237069837) (lf 88520082333708) (lf 51129237069837) (lf 51129237069837)) (node (lf 1035945575462789254) (lf 78073244827662) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1135037413527748780) (lf 9371864807339775852568)) (node (node (lf 57727112224777) (lf 90170758299668) (lf 57727112224777) (lf 57727112224777)) (node (lf 61029271330831) (lf 747687706016137252) (lf 61029271330831) (lf 61029271330831)) (lf 69827243499579) (lf 9371720695450234617886))) (node (node (node (lf 24740957921293) (lf 9150503889449974857772) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424633159703) (lf 1157533969039278148) (lf 65424633159703) (lf 65424633159703)) (lf 138003407790235) (lf 3522861)) (node (node (lf 87421443301523) (lf 9150566947541339553850) (lf 87421443301523) (lf 87421443301523)) (node (lf 17114325167) (lf 9224119709167897591816) (lf 17114325167) (lf 17114325167)) (lf 15638241445) (lf 3441021)) (node (node (lf 86441664234464075638292494) (lf 1157554855733985288) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 128107668906181) (lf 84670314397716) (lf 128107668906181) (lf 128107668906181)) (lf 140203773255855) (lf 8855148809891132719132)) (node (node (lf 8560118005452542083208) (lf 88520752775190) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8781650092566125265038) (lf 8560199067492894195748) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9445872513899808129212) (lf 7822257243650597011486))) (node (node (node (lf 43433863553039) (lf 9150512897748741242926) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639145) (lf 141300532691014) (lf 12416639145) (lf 12416639145)) (lf 6376087639) (lf 3211591)) (node (node (lf 1253401) (lf 9298239987019668127816) (lf 1253401) (lf 1253401)) (node (lf 1548449) (lf 891789696731086860) (lf 1548449) (lf 1548449)) (lf 66528037642281) (lf 6198817656675055681552)) (node (node (lf 1319069) (lf 141296639819788) (lf 1319069) (lf 1319069)) (node (lf 1679437) (lf 127550328553492) (lf 1679437) (lf 1679437)) (lf 1007735) (lf 7896026204447548293148)) (node (node (lf 11611185293) (lf 88521021210650) (lf 11611185293) (lf 11611185293)) (node (lf 14698602709) (lf 891803993603883046) (lf 14698602709) (lf 14698602709)) (lf 2105585) (lf 8043744273325080887326)))) (node (node (node (node (lf 13355786375) (lf 8855274917277769089064) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959783715618958) (lf 141298250989604) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14967038151) (lf 1126010965705277514) (lf 14967038151) (lf 14967038151)) (lf 3326231)) (node (node (lf 26939175854089) (lf 8855337975369133785142) (lf 26939175854089) (lf 26939175854089)) (node (lf 8389107771) (lf 141304022384758) (lf 8389107771) (lf 8389107771)) (lf 778321) (lf 3473761)) (node (node (lf 120407194820755) (lf 9150666042126304673878) (lf 120407194820755) (lf 120407194820755)) (node (lf 179226167279687) (lf 1044913185855012878) (lf 179226167279687) (lf 179226167279687)) (lf 62129722466349) (lf 5829873772398985314328)) (node (node (lf 127005875314855) (lf 891801246435426318) (lf 127005875314855) (lf 127005875314855)) (node (lf 8707800064226900869260) (lf 7231862349700968775702) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 66528440148023) (lf 9150566931048665137180))) (node (node (node (lf 110512261111943) (lf 9150566937645734903848) (lf 110512261111943) (lf 110512261111943)) (node (lf 16174686377) (lf 141300398063666) (lf 16174686377) (lf 16174686377)) (lf 16711885001) (lf 3211559)) (node (node (lf 1946361877) (lf 9150666024534118629430) (lf 1946361877) (lf 1946361877)) (node (lf 4228341791) (lf 6051207670890045292552) (lf 4228341791) (lf 4228341791)) (lf 1810593) (lf 3375481)) (node (node (lf 85837127663781805736230924) (lf 137449759055994) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 40136939708425) (lf 9224281842053018107918) (lf 40136939708425) (lf 40136939708425)) (lf 62129856700463) (lf 6198817663272125448220)) (node (node (lf 92919941079177) (lf 17247387668) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912858300559) (lf 909817289648783396) (lf 114912858300559) (lf 114912858300559)) (lf 1144052860663316666) (lf 6862999530218191224862))) (node (node (node (lf 95118293082253) (lf 9372080991117006307372) (lf 95118293082253) (lf 95118293082253)) (node (lf 104465954168998) (lf 1157554859760517188) (lf 104465954168998) (lf 104465954168998)) (lf 8389369947) (lf 3424565)) (node (node (lf 118208171548823) (lf 9298239979323086733370) (lf 118208171548823) (lf 118208171548823)) (node (lf 516145) (lf 1062924286098292744) (lf 516145) (lf 516145)) (lf 1876165) (lf 3359103)) (node (node (lf 87421577519247) (lf 141296371941384) (lf 87421577519247) (lf 87421577519247)) (node (lf 7969930299079227113608) (lf 891802890870751252) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1144045712428351662) (lf 6862945485923151052828)) (node (node (lf 1425580) (lf 1157536164975558678) (lf 1425580) (lf 1425580)) (node (lf 5436448785) (lf 9224281854147646013476) (lf 5436448785) (lf 5436448785)) (lf 115457138711704186097745982) (lf 9297996769550045495326))) (node (node (node (lf 96216999387271) (lf 9371909855430677545006) (lf 96216999387271) (lf 96216999387271)) (node (lf 16711622837) (lf 111061479899210) (lf 16711622837) (lf 16711622837)) (lf 8523604055) (lf 3457353)) (node (node (lf 84628054252200188107194376) (lf 9371927886321861476428) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 2105529) (lf 738667308058443788) (lf 2105529) (lf 2105529)) (lf 136905372803303) (lf 7379409277394614468624)) (node (node (lf 29140078370853) (lf 1157552656979132428) (lf 29140078370853) (lf 29140078370853)) (node (lf 100344237589254090412032012) (lf 137447141163028) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16980582581) (lf 7527109337371195686940)) (node (node (lf 15906218125) (lf 1157536165243994138) (lf 15906218125) (lf 15906218125)) (node (lf 14631485652) (lf 909834881834975282) (lf 14631485652) (lf 14631485652)) (lf 3449251) (lf 9371927861033094037534))))))
set_option maxRecDepth 524288 in
private def p22560 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x60c0e94cc7916212143e74cc58616162a65fc4c3060a0bfc081801b020d32ee25e830505f20512659c2f905e217e414b4a8f996632ec547480989ee202265dc5f70be632fc2768531146632ec661c5f30be233062dd84550bf118b6323862d063d32fe2fb8cbd8be2156265dca95197315ec5264a8f996632bc5474cb7817a000a65aca9b0af62942659c5f70be213342ac84d9151d32c626c8caf8bee17cc2984cad846e060c0e84769995a0a7c14d8768995b1d94153878a995732243364ca387de328a647c4b50be2323a44dc59f0b361dec44d810f117932a617884b502cd329e0bb8140822f045c001452b8a56133a652c2b302ee04640a04ca386160d7a092c0bd024932860328c9f8306093a649c3e90916326464984cb06da10e418c4c9d833607424bdc97912f60c1a64dc30b08e20e72636c50318d915d62fb8574993311b42378318992f19ac17445438ac2150a649c3e91926132a64ac1d103b613a40d64c7f98fe0ba2649c34907a532461938002991f156c1eb4c8d8c0a1a92645c19904b932262ff86c2990f1b543284c8582ee11d4031814299071b5434846a18c061a842564c8188ce14840f683830caa1a2e351868a98ff19a436fc6e10dbd31f636a865c98f70764015836098c300ac6304c7989aa0c5a63bc4ef099d31d614981e292df25bc4b6830694470b240f14a219442288c1834c7382f23174261830698e314342c54c6f827e0924318865f8d8a197a636c505099d31ae27484ce89a313442674c69856208dc1834c6789ba138c1cd410182f20402632c3ab0639318e4dc89bb060d318627781ac98bf137c2674c5d82f204120b0c175059a0582304c6090d9e1a02629c07d18a619e262dc4eb099d190603e864118a71af43054c4b89c6133a615c5ef0ace27e617486b50d6e19ba4afc6d50d61253e0fb8064923f1384267468d8dc21a32354c6cd0d511ab6321861b8d5a186a438c5f70be617c444388830a3621c240fc4c7060a0c0c03080b2903717dc2fa8821103613d440f47c38d2e19ea31fc019011d18ee31d863c8bf717dc2fa891e8bf317ec4fc82f10c7e17cc2f885bd0b7611140c785f7098e12f425a830505fe097c5298451148a17e40ee821b02ce26644a78559099e313c26c84df13b2293451f839b028e095c1bc87c2929f17dc2fa85f3099a13ac27285550b1614cc4a745f98bee17c42ad855d09d613942fc8a488bf718fc2f985f10b7611142fb85790bf6086c2ad855d099a13ac27283a7079629dc5448a8112be0dac474cc2b063917ee31f85f30be216ec2fb84c7096a17ec2ad855d09d611441e945fb8c7e17cc2f885bd05e2077410284b5060a059c2bc818f05fe097c4d785790be617c42dd8451150217dc2fa84c7098612f42fd8559099a13ac27285330b1629dc5448a9108260eac1cd835d14ca312c47445fb888a0e9c627836b18b21a140cb85fb0c8d314632383210c5b17ec33e4113828e044c03e862d0d9e1822627c4c7096a114405d83d3084200a407a4c4b86760cf418a8a6492bf0cec19e834114ca257c00c8977062d30de2fb85f509f213ec45f491f89f213ec48f494f949a292452184c7098612f45228413075628fc1ae839b067a23a61bc88e88bf3290c52284c7096a0e9c1e9836b0d0217e433b831d06420d0420d894f13b20064613c0bb000518fe2f985f10c7e16ea530c38d063126762fb85f31339284e2a0853d115926fe00d8002933b07e4299486f840e065a31fc445031e17dc26384bd05fe0bc4228863f099e097c437899d186e31642bc8a971502134c26c84df15122a441cd8a650ac20de4452499d933a15e4540499d933a0dac2bc8a97075229da4cec6810bf219dc2bc8a9714ee134c26f83a9151229944c2c33d063921be267886f09c2284a437c013137d18fe2f984510bee133431f886f18a62932437c4cd0a3221bc6288c4c92ef0fec001486f92ee00344df463f88a217cc2f8863f0b79196e26685f70bea131c26184e706be145a31fca61189614646278c51099a17d42f9858b0b1a0fec2098245130a18fa121c243032e309c32d463f899a0a1c26384b5060a0c0c178818903ba000c31f8021004a00640b283d1016e024a31fc4c7096a0f5443782530486196c2fc863f032e081c4ce80151319261612281af0306316c0ef486f8a3212f426383a1150226bc4c283b1040e0df44374c5b850e063c18182f1040a087c0018021032618fc2fc865b048631662bc8c5784a227ba628c4cd0bea17cc26384bd18a20e6c62ac4130b15314e29981f9189918ee366863a98a312f418282f903ee05040364c4f899a31362fa85f305fe0be46244c4b899a17dc2fa85f3189614c42c584131392005452f4c4b899a063c26384bd060a0c0c17c82f10282312c1d089c9189a077c032821f015a001c4ab4c4d83ee004c50e4c4b8bee17d42f982ff05f214cc0fc8c49849e1632530c9cb099a17d42f9858b082600545304c47807602d2622c0ad00320242442c5a11109310e2cf89168d071a5c3414c41804a000a61fc36b187b0c84615cc2b0d0130ee209831898730fec2c54c37817600a40014c3585fe0bc412f4c33950215e45224c318042000a617c019000530b62fa85f30b1930ae3678676985310842024c278d9e18fa612c5f70be2085c2ad4c23898e130c610c32306b9) (ReplayFast.packedGroup 6 0x231404188a309ea271c2f988c703022a1428e8851098612f4182830305fe0be4101897f028a1dec0978a01061a1ccc0838103017226fa186c17d0be217dc46085f5118a020c45184f50856179c13980c10b4e222436381830c022064326822b006e06ea0aac4df062d020e2638155005a130c041836109e6196c18485f10bee230418688a907ba17cc463851b08ce179c3e7805307061a1c34485fd0c021ac436c856905c61742041c65b061206042f885f7118217cc463830d1152146c49e83dd08ce055401685f5118a179c18182ff0696158c54284f71032076c0ec84ef035a1f3c029838308321a1c2fe869b095a020c459c1f700d1020e2f884c7060a0c0c05a80850106331a3e7c5f1061a22a40aa802d098e0c1418180b719aa1c3232dc155005a130c263835f0ac617c42fb88c10be6231c18688a90a36060418282ff1392041c39980f913ce02ec21080f28ac717c42fb88c10be6231c18688a90a3605540168181096a0c1418182ff05f20bc40128029065605a463989e711721f3c0668732861b055401685f70bea131c261830d0ac60c2c1b1865b0b2b134c28845638be217dc460830d1032055401685f3118e130c18282ff0ac614744288ccf0e1a00c467245638be217d446285f711820c3440c84f703022a142698594861b055401681810be2131c26184bd060a0c0c17f82f9061a158c279836306c20764185802b116627240838733018603e43bd89e7028222c605c80028b2b17d42f9858a8ac706041868c6d15090c360aa802d030217c42fb88c10be6231c26384c3097a14746738851199e1c3418683a506c6014c03184f30ef60eb420cc155005a17c42fa88c509860c1417f842f19c90eb62f985f1118e0aa423585f711820f9411681730bea23142f383050b4e1b0436185fd0bfe18bc309869d027a029c2568109029e01c465487ce861b17c42fb88c10be6231c28e885119ce055401685f5118a179c26184bd060a0bfc17c8309061622cc2138463061a13cc2d386c10bfa1a4420481070e66030c665430d8be617c4463830b0bea0c342fb88c102aa00b428e885106060bfc66c81da82ab06042f885f5118a17dc46085f3118e131c261830305fe158c27984f7103205544ab836303b6147428d84e310a222a40c1830b0b2905562f885f7118217d4462856309ee206427981810be6231c2f38cdf19c6011c02287330e1a05c421783e502aa22a4233851b19aa014c05586110c26185430b85fd0bfe180430186870c4a1a7c35c8383070203f4256856506120eb44588c23117210645484cd58be217dc46085f3118e146c0c0898100b233820aac5f10bee23042fa88c50ac613dc40c80450e1a011c3998ce319be060426384bd02aa0e94185830d19aa336c428805719c332ec3bd4cdb8be217dc46085f5118a13dc40c81810be60c0c17c820319b3060c2ca4cd58be617c446385f5030217dc460830305f2260428e859510a2060c10141558be217dc46083e50bea231421781710be6231c02980ab0c22184c30a85fd0bfe180431786510c4a19bc34f80fd02aa1dec03188510a3a0a9c0f54155819217cc2f888c70bce12d418282f108d60aa4256813d05d2055408481650f9d158e0c085f10bea23142fb88c10be6231c26384c3097a0c1417f85630a3a146c42888a919ce338466d83a500a60184031870d0ef605cc116846b0552335430885fd0c5e04f409f8cd9084a10bc45c873307f2337666e89bf0205339e2f885f5118a130c18282ff04e6338c672c1070e6533862fa85f319c22554269858a99c317c42fa88c51166109c2f988c70bce169c36386010c9a1b0c2ff86130bee23042b1851b115214744288181098e12f418182f919be33541d28203061a05f40dd85950306206266ac05300c21c340b98cd48ac717c42fa88c50302255c6718a8506a20d6c2fb88c119be158c35985ff0c96297c670842f0e66011c40c80170375338e13882731032011c3994ce18302255c542835106b617c42fb88c119be158c35985ff0d8617d446285e70b4d158e0c085f10bee23042f384c7097a12d42b4856307ba0f641f28539115222c438683a5015a0f5a66fc22b045a2064022870c99bb130c18282ff020d336e0c085f10bee23042f988c7061622a428d895706b62a1266cc109030217c42fa88c50bee23042f988c70bce131c25e830505f205043bd85a70a6204bc361851d0a3617fc42888a90c260e94030870d19af08b466ac3e50155060626c818099a708b41f2856899a30a8c2e84ccb8ef6018c0a24531855211ac2d385d10d82129636a86d2830306040be8c4c830317c42fb88c10302206411585f5118a09c466585190bce130c18282ff0a62169c252842f0ad21ccc35981070bfe00b432581ba999f131c1828303199d14c62f885f7118208ac2fa88c504e217cc2988533199614642f384c7060a0c0c36186c70bfe1804359864d0ad206ec1f2802d0e1a333e03080b68c7709142c641818bee17cc29981e5199617d418182ff05f20bc40d7858d099e09140c18ccd09d2333c0098c63030218ec0ca4ccf86060bfc17c82f1141e287c66185771441333650d8013138d332e2f885f5118a17dc46085f3098e130c27984f709ea206445184d90a6614c42c58cc906160d72315c6050c5533262fa85f306060bfc267858d09de)) (q (ReplayFast.packedGroup 6 0x20a462c4df073523062238926865717dc2f884c7060a0c0c198801f0656245405a88f90e3600cc03a89448cc717c42fb84c706060c1405a871b098612d41ed83e307be245447c806f07a60e341af4605997e22f40018269819217dc2f885f51262179c06b88c101b6036405c88050f4a248404184250b3e09a41618a07021623842d18cb30d9609643028662918312f418282f9117a02e40a048bd860a0bfc2618102917314642e848b38bce131c25e862f0da60cfc2e880530a320e92418c6a30c5100d627c80348683008c001433f855204fa186c33f061a295c1a08a5a903317dc2f8881909ea20c240cc5f70be2206447c424189ee0902454c5f70be6228e26c8532911b12b4444c6250d8a1a72438c6010c29056e31a815a90b71b8431a451f8bee17cc2f888070a3620121a1c25501050cfe1868343067d057e2fb85f30be2057c28f89328a2f293454882ff05e2145a428c0b70e3520c627d8848905b29941bc8a80903313dc4164035806a25523f4c5f30be217d449a85f71266131c261836311fa13d401989548f9f17d42f985f1126a167c4914795895a169c644869c8a3f147c42f477b910e14fc48c415f8bee17c40af433f867e29ba39bc5f70bea0d142f889310e76212447c84fb006e2552290ca5318ae28e20afc51b0a422172037c06f09a6057c626471585fe0be41788261033202e414b81e28ccb169c32e86d50d81186617f82f9049d07262fb85f509d20724288460f842a06a2104c5f1196217dc48285f312160be4181815f0406216c28e8a1d05fe27241048a4c851f181430c42478bfe1b0c2d3424180622552037c5f50be224242fb890500de20c427b8a4902be286c17f82f9138e0826127824080df057c2fa85f1121217dc482806f06060bfc0ed81d3003a082447584f514360be44e3824f14920906123888c841332c417c830302be080c2f8800300a600b42fa89090be6242c2fb8905097a0c1417f82f1008a011c38a80670e6e05cc11683e5015610bc139860f0c26181c2ff86650c4a03f406481410212045c08c824f04c2233c47f888d01060a7c12085b3051d01be0af8cb10be217d448485f3121617dc482830305fe216c28e8a8509ea13dc475883103b6011438a806f0f2a01a465d415f996217c42fa89090be6242c2fb890502be20c427b820910b6062428e84d7150908260fb82088e6728e4386c57914491b1e52485791511193e270818a82bf0824029817d0be217d448485f3121617dc48285e702be23ac1f084f50c9e216c0c181851859193e113851d054e07b42b4895f0ca1057e2f8815f008a1b1c38a422b804202d20afc20900a605f42fa85f1121217cc48584c3060a0bfc363871502be1e54036846b0552060c446826d0c9e0304115464f82de31ba0afc4c706060c1405a80710412014c0be8cb10be217cc48585f7120a179c26184bd05fe0be402f885b044e1474153893d12ae07b432786530c0e180431a86d9020e27240a085d10e6e03e4084849b13ce055c0af87e88d8f025c45982088cb70984041420982fa32c42fa85f1121217cc48585f7120a131c26184bd060a0c0c17f82f9041213cc27a84f711d620c4324871502e6196c0c1888d054605143ca86c706c2076408384ef0e6e309406089cb0ac22722363c26d005a011c39b842f018203fc1248c7d0c451ad626384c306060bfc01f8c7a8cb717c42fa89090bee241410484f511d613dc41886490e2a32c42f9890b097a0c1417c885b0a3a260402b81450f29192626383050606011405b44198be617c41298cc1153d082620c867f0be2135c0be85f5121217dc25e830505f205143ca865b10620d1428884e504e217c42f9890b05f212f418281450f2a0aa4235816f09860bfc35a8715041200b4018822b820e1cda104c5f70be224141f2822b0be6242c2f3830305e206ec324864b0bfa17fc36986130cda1acc2e880a905d2159c0388209043e21c235ac5f70be2241411585f51212179c2638305060602dc016804303761cdc326842f0c021b1c2d3465b8be2196c4468419196217cc48585f7120a131c18283030306073c42d80b700de1c5233fc4d70bee17d427481c10a21145e28b8a328cb717d42f982450832135c2c645638aee173228bc25f0a2b094c041441989c20be465885f10bee24142f9890b150a147442d897f0bea24242f384bd060a29242c68183106205144e382710f2a04bc23582a9140202f40018cbf0e6e10bc2d386c10bfa15ec36985cc875b18bc36a8622825b180435a406f825a079428e805700de26021a2c517099a1452186c95312a20cf44aa41878b4e0d1436386b70cfd06062fb85f5030e060c28b40838be217dc46085f5118a020c45184f508560f842f988c70bce130c25e830505fe0604269858d061a2144113851d054e15a435886b30bfa17fc36986c30ba2169c235845f04e61dec45e8733194a3372186c18109a617d42f985f70106163428b82ff05f2327a0c0c5f10bee23042fa88c50106228c27a842b030217cc46384c7097a2a1428e851b10a222a418683a500a60184031870d0ef60eb4138826d103222240c18ccc861b17c42fb88c10be6231c0c085f5118a020c45184f5150a146c454851d10a210ac17f82f909be0c34029806100c61c343bd83ad0b1a09c464f8818861b17c42fb88c10bea) (q (ReplayFast.packedGroup 6 0x364490859f010503a665f8002814b09b40b7842f018203ea044c5f30be217dc49985f51262014c302873b02e210bc13980a5111e03a41d980e90be217dc12c88050112181439d8171097a0c1417c81410212045c330800311c21b4408c82bf0c0e249c31a847d02b119862f985f10bee24cc052888f054602242f381170006238408c892708be16cc2e640e98be217dc12c88050c0a1cec17f82f1019203a232dc17108d6030419f464d8d6e1932052c0a505fe0be412784e10c4b07dc0c440e98196196a052c0a505fe0be4127867f09c206fc0c180e9054f17d42f98c5481d317c42fb885d014a022426384c305fe0bc41b188f9061a13bc19a8337054e09840748002854f17cc2f885f712660a9c12c8805014a02242fa89310c0a1cec139842f02e2179c04181ad01960b0c287871b044a00cc30ac2e901fa19b4300c6c50c49143e26383050606021405a425981120bfc17882590a0b0984072800284b3020c044825900050ece3d2846b01820cfc1d680fa865719b417442598be217d42fb8931096a0c1417882590b3e248407380bd02c9096605e84b5060a0bc40b280c9014a063c2f885f50bee24c4302873b04e610bc2f989330bce12f418282f905e205043d285a308d60aa435f86c10c0e17f433086d304b2173415d85ab03370a5c47040a5814a022461340a5811217c42fb86050e760294001819b048f17dc2fa85f30be20bfc17884e104ba162c04180cf07f224820cdc6050be217dc0cd80890006186412385f5126217cc25e830506060bfc17c82f10b1e163426981d300920fec05e83f9015a16ec0a08297124209744c8889b135d091e2f985f5098e130c18182ff03a21cdc2c7858d09a60c3c1b1419b814a17c42fb86050e7612d418282ff05e201c40b488ea82b713cc2d341158b4e32ac17440a593aa0bfc178825d13b2316404140898be217dc302873b01120294012802100fe020448a855d022a27744f583a913be077c0308370822b17c42fb80890c0a1cec05280250046008446740a58be217d42fb8931098e0c1418180b50036007c00e803b007220641a288cf13c502262f885f70bea0c0c178871b0a0a022400c801b003e007401f80a5022a220c10f84e509a6143a08ac5f10bee12d4178830502d2201430281150e7502962f885f70e361414044803f11f20f8c00e802d06060bfc05281d2822b01cc467898e814b05f42f885f70c0a1cec0b880530be624cc0fb885d054e08940f480ab0ca21b5430840898a0a17c42fb871b0c0a1cec263830305fe0cac04488f900660f8c052811502b60764186819b0342323c1d9415b8bee17d42f8830305fe139428784d7193a156a08ac94512a617dc2f884c7096a0f5c4ad83b5122902960108023119e252a044c505022a17c42fb871b0bea24c4302873b04e610bc0b885e7097a0c1417f82f90d6a13cc30080710046022448a83db048e220c0438805090a029416f822510ba32b444780c10b4e1e9435f81410c0e04240ad40a58be217dc302873b02e2014c05242478be217dc302873b02e2014c11080a5848e029a044c60100e2141435a84f30be217dc302873b0e3604542fa893104e610bc0b880530bce0224045880511060b141108247014e029424f80f902ba18d430386bf0b4d091e2f885f50bee24c4139842f0bce091c30946018be217dc302873b0e36141419584c3098e0d7c35a8503096a0c0c17f866307660f4c647838d033601a40fb81d0876714142f885f70e3617d449886050e7610bc0b880530be624cc2f389150b2a220c2ae8077044226ac4d080a707660ea430a89a30c020e3434f806f08ce12b22cac5f70be20c0c178819b0ab2087a195c0010bee17c42fa84b5060a0c0c17f82f100520094015816903b2074440284e709ae0cac28789211922033448a8075131d14162f885f70e360004302873b02e2014c42480310452141439b85950bfe184c05580a507b601c448a8c910cc5165611480310be217d42fb893104e610bc0b884c70986189432580fd019216541b084f30372063c4674595800217dc2f884b5060a0bc46488025122a25140b48075100914162f885f70e36212411486050e7600c42fa893104e610bc0b880530032006c00f801d00a2141405586130bfe189446780fc8a0b17c42fb85f5098e130c25a83df07b601bc48a83d307ae0e341ae84e50b2904562f885f70e360004302873b022a19941ef83db07c601bc48a88f91922141442480311292006c00e89088a0b000464885f30bea130c01f86b5194614142c541158be217dc302873b044208a41128883109221740cd81151292006c00f8909919e26d2332c5f10bee1c6c2fa89310c0a1cec139842f00a60c0c17f8905005a00cc01888f910921ad4279890903a2045442e85f30be217dc49982a702fa17d449886050e7609cc21780530bce169c36085fd0ca207a208ac02d05fe0c0c2f885f70062212448481d102fa00cc47c86b509e617d44988273085e179c08a8cad111e199412449098bee17c425a830505e2008c013819b131a05a44418073100904562f985f10bee24cc25e830505fe0be415482a3053e1e9444788e1028232b408a8023033620144c68073110524160b880ff015623fe31286c50c2523ae40280cb04ba020a467c5f70be2130c25a82ff05e2108c1328921019e) (ReplayFast.packedGroup 6 0x3662f885f701b2038c229892681c7010c06485f10bee130c25a830505e2038c23c847d08ee2454402892102d20f1c21140e3888a036408483730232010c06480890bee17c4261830505fe040c4b380e30e75046602180c9011217dc2f884c7098612f418282ff05f2040c39d80c10186223c48d824f09c22674074c4130749038617f82f104c1036602180c90bee17cc2f884b5060a0bc40b2880501b2249c08680e10b76282a070c5f30be217dc49982f905e20382071c5f10bea17dc4988273085e17cc49982a908d605bc04485e7098e0c14181813b0c5e17f4311869b01fe12b401680a310a103862d585b30335036602180c90be217dc261830505fe036406ec1030e7503662f885f70bea24c421780d90be624cc154846b02de021448d80c3027618c42ff8693080d02162f885f705e212d402180c9060a0594042880481b317c42fb82f1096a010c064830502ca201408588e105f202762288296813713641d24085819a0fdc490404789be0a9a021c5f30be217dc49982a908d6179c02185fd0da622e404280430bfa02242fb85f1098e12f41d280d912d2011c4df809b013a246c18588f8808f17cc2f885f71266010c2fe862f011225a402382ff05f209a439d824f0cb6223a06cc0d90be217dc04482f90606011c101885d098e0c1402b81e70e36274c05980b7137e077c0f080b9042a32cc50740d98be217dc02185fd0da617cc49982a908d6179c2e84085808e02242fb85f106060be40378cb1040621740af805d1301011e02185fd0da617cc2f885f712660aa423585e71172021402380430bfa1a442f985f10bee24cc23580890bea24c426384c3097a0c1417f80dd074a0c24185891b084e1024061873b020603644df40dd810a011c03780e101ba02ec05e89b5025e2742070c047011225a406fc01b184d03762fb85f100b21c6c01d800281af138c18b40a582be01ba042c5f10bee029406b8085111e0304302873a81b30c1417f84c304d2040a06bc047011217dc2f885f5126220641a289e312fe006c09788b114010216023817d008617f436986510be617c42fb8933055211ac04485e7098e130c25e830505fe0be4178818310ba035c00c85cd0ba216ac28c815f04120e8400181df03c20a5c05c812302060dd4042804a81af17cc2f885f712660aa404484c7060a0c0c059871b00ae08940f440a58be217dc2f98933008617f42fa8931055219740be80a5111e035c0c081831032271a06bc5f30be217dc49982a9008617f4369846b0bce1744023816f0c5e04ec084808902be082445984e3031206fc4dd8cb303c102961368248808f17dc2f880430bfa026c48d84c706060c1404480b70e361b4c31785f312660aa423585e709860bfc2e88519014a041c39d80c1111e035c0238363061601bc02c815f1286060c018884881af17c42fb830505fe130c083873b0182223c2638303011202dc38d88f90e6e02740c1805710b902962f885f7098e0c0c1828089016e1c6c2f9893308d605bc25e833f00b208241d2830b11f217c42fb84c706060c1404480b70e36130c17f8107129200cc39d409b8be217dc2638303060a022405b871b0da61a4431785f312660aa4235816f0bea24c42f384bd084e174428c809b067e102402c8309074a082204dc5f70be2130c18282ff0186026a04ec5f10bee131c1818305011202dc38d84c305fe250c019809b820e1cea023c67f0be217dc2638303060a022405b871b008617f4343862f0be624cc154846b02de12f425a804706120c2c037805907be04f44b9837f021217e41b2898908b22302023c4d70cfe17c42fb84c706060c1404480b70e36010c2fe86d30be624cc23585f50bce130c25e835f09ce1444023805700b221741048183074a223c28c8cd0808f130c18282ff12d200a408380bb084230d407940438be617c42fb8933055205bc04485f51262179c26384c3060a0c0c31186c10136223c021873b085e09cc07e80fb005a030c05b891b0e3600c4019884911f2011c0be818310ba015c04e815b06c502761128309061601bc1ef8c80808f179c18182ff02b6076a021c4c3060a0bfc08186c1011217c42fa85f71262179c2638305060602944908425008e1c6c05b80dd0082010c424834504e225fc4e385a5025e0272023c5f10bea17dc49880a51242035c13880471091035e2f885f7014a24843608cbf0be217d42fb8931084a179c00180d90b45011e18282ff0986041c65f85f10bea17dc49884250d3617cc499846b02de179c02388f907c612b4240880501ae000a052c0db01c2000a04dc66b0c6e188c2f985f10bee24cc154816f011217d449885e7098e0c14181826d014a1cec074849d084a10ac49088f9117a037c071880501060b0c174815d00e202cc38d81190bee17c426182ff05be08a404d884902ba011c40280df18b904662f885f70bea24c4074842b11f21094490849d0c46029439d826d0cd618dc2f98933055205bc04485e712d2037c071880501060b0c174815d0452027c42480471285037602080431031027634d86370be617c42fb893308d605bc04485f51262179c26383050606167c04180dd100a1204256815700e20274059871a81b317c42fa85f701b224c2074c5f10bea17dc498826d0bce1b042d18623014a1cec261830505fe040c07480d981b6)))) (q (q (ReplayFast.packedGroup 6 0x502022c3050be617c42fa8935008612d417f82f1197e1cf4022801d003600640b4880700be23f427a89e301960974463405f808a007c06e40458be217cc65f873d0bea24d40218305098e130c181805f11fa1ad41b0884f004a090405a871c808317cc2f885f5126a010c18284c70606010465f873d0302017c02288fd016e1ad438e8241109d06062f985f10bea24d40208cbf0e7a00043d48043060a12d4178801f003600640b4880701ba23f427a89c713c6269c06180cd028e24744918a0107ee049a06ec4c70137130c031c04706b901162f885f3008232fc39e8305098e130c181804500be23f41b08063004a02d4033405f8be217cc65f873d008a0c242fa893504e6010c2f38305098e0c0c27a805f138e00cc07c871d0456278a022c5f30be20c1426384c306060d8c3f488fd0e3a0c3401280b4808317c42f985f5126a010c18284c709860bfc0238041020e0d8c39e88fd09ea271c4aa80f9184e278a020c0470be217cc02088910bea24d402184c70986037427a84f711fa213c1ae804501360bfc17c8ca081bb17cc2f885f5126a03742178273005a1ea40b785e7060a12d417889c70b4e030c364891d0d4618a407e80c9000602f41fd8165140224b4086880682ff108c49140dd860a0bfc26185f10be61cf406f810280c700d42fa85f31989017e1f084f50856061a020c0350bea17cc31d40358be617c418284c305fe0bc426f84e109a603740c085891122010442f80350f52017c00180bb07f2040c39e82610149017e2f985f10bea24d402184c7098632fc39e80c1138e13d427b88fd109e00fc1b140358be617c418284bd05f2017c03181410e3a02f4001803502af114c1b940418be217cc0c085891122138426984df0bea24d418284c7098612f418182ff05f205fc0208141017a000c00f801d06ba074c0ab417f8be617c42fa8935098e130c18182ff03b60d8c0abc84f1032055a020c0dd09c2134c0f280650be617c43d481810b1222442fa89350086091c47e84f51436271c0bf80c1109e010439e424789c2134c2f985f10bea24d402180450302213c2c484f71122055e0bf8a1a81bb137c2f985f1060a12f417c824702ae051442f890b01ba01743d4418185f20bfc27085f30bea0602134c0e1014b029446340358be617c42fa893500860c1426384b506060bfc1788269006a007400d801903a60f4c0b4884f1232201c27b8075134d00d602185f30be2131c261830305fe076c1b0884f006a23f2134c5f30be217d449a8043060a130c18182ff005600a400f81d3020a213c120873c828711ac19f81430ba1089e21080ee81bb17dc2f980dd00dd0606127858e82bf0d3418a4157898e12f445483a4814b17cc2f887cf014a248a0a1c6db02771a8c319410988a60dd204dccb7013503661a6804e814b033c4f7409b85f20bc404d8297008617e406c80a5027617dc2f984cd09de139c275853302bd02962fc810909de139c51784f3008617e42fa8247014a12f417c8305028617c418182ff05e213bc664897318c604bc0ab415f946e28bc2b08a3281b317e42d5804301b2091c0848caf09de139c2758517146e158451740d9808601bc1ee84bd05f20c140a185f70bea17cc2f885e70a6a057c0c089810f4e1ea43b580d908ce172411386f50da617f4358856909ee13d43b186490f21029626384bd04d217e44fa84ef099e137c26c8247074a029450142698136096617c82f1052d04ee26384bd021222a462f83a48213091c26740e381c61e8c3c681110eb9038e09d87e1021a236a04dc0e3013612f417c83050286010c2fa85f30be2131c18182f103c2078c123858d099e13bc275821f041218640fc83a10a2e01bc28d81090f5224b408788e6848f0c0c17c84e109b2080a071c5f30be216f204dc4c7097a12d422c81e103c6038c12384df0135091e2fa85f312ee162a071c30305e2038c1b884e1078e0f1426784ef043d08261e3837483d30c2c1d2419b817630a20c0ca03130204bc4e4415b93f215a20abc7a709ee1d8a09ec0430bea17c447284f7104904ee087810b0ffd04660c18c2c81c70c0c17c8cb10405036602c805b0ed502265178a8904a62922021c5f70be212f418282f90112010c0a287a4810b007c0014043811217c42fb84c7060a0c0c17f82f905e2010c0648085016e31cc38d873b01b201bc02c894301f2259a06ec53502be260206cc4c70112036425e839d0742136c153408581b217c42fb8089098e12f40168119123602141048413073902160b785f30be217dc499846b055200b408c891b010a04ec09e80dd0e7617d4498842f04e6038c060888f0086032404484c7060a0c0c17c805900ba1c6c42e80b30032055c10181830006091c10a815981c2069a0abc377196104ee31986030db618bc2fe86c10be217dc06e873b0be624cc23582a90bea24c421782730bce158c2d1410993fe0df44b540e382de038a06ec043019222f2042c043019217dc2f884c3096a0c1417f82f102120594402810d124e021406e411981b2010c06485f30be217dc49982a908d617d449885e7098612f425a830505fe0bc4213811902120594402810d124e11642d585cd0dae17fc34984070186037208cc5f10bea17dc49885f31266010c06482a908d6130c18282ff01ba109c0b782730186038e07f83ad0275) (q (ReplayFast.packedGroup 6 0x245c27b88388bfb0bfc1788a2f1472136c2d0863081730c1425a82f102ce02e40b4445788ae17e2123c2470bee17d42fe84da8c63097c29f462f854e01c427782f1060613ac10f84e705fe0c9419783f7145e2a1c544820704be0722316c4ed09d217dc2fa85f1121a24444878427152e2a1c2ce84f71156067c41945fd8a0617f4215462994de0ed454345958b2a24422c4c5f50b1117f629e85fc8a0717dc2fa85028a2f17dc2fa85168833106452a460386060bfc4df81d88b1f131c26189bf06c1158e51483b5146d0f862b183e114e516262c4858f101e13d440545fb907e13d441543f78bea0fdc301456387620ed453645358b62212a1fbc5f50ac617ec1fb43e1875629f2153c2a7133215e44d742a787c2008c00183e10046085429a85f10be616f414a85bb060a12d4178845101760a9c0b280948acf159c54b453587c214d4011800300020f8427784ed099a17d42f984c7096a0bfc17c82f1042a077c0f18297024602e408e80e1012a02340d383d106e6333c0df8c488c07158c47a84f710510f862f985f10c060f8230cc5d90106136c517825713c5185e2fa85f1008624ac27b88428c0f12f425a80bd08b10dfe1bf835f0be6020c1bf85b1117518162fb85f3008624942d888d48c0716f414a85f90e6517fe2ff8678848f17dc2f882468bff1af435545fd89f6244a288c51114f116262fb85f50b11145617882ff04be29cc53c8a771452145452145e784a60ecc52a45a594e62a5c20d89ea8b3f14f448944278bee17c421388728b2b22ac2ce890e8ac717dc2ca45218ac6275429082551449109626d842487b3136c2fb85f507b216c440d88dd09f6232a1ecc5f70bea17cc1ec4595907617ec47944db8bea17c4021881909b613e447d458f89ee13e443645899102203427d886a8b07114c20245158bb214522b3c57914a114fe2fb85f50a7e30dc44f84f71141158e290825304ae27622a0c3b3151914fe2fb85f5102a205c27a88108a6b26cc2bb89ae8a2f22d440984f7116d14462bd8a428a0720d441b84f5104d136e2fa85f1103221320e4c5f50be2072221bc3b3153d10ae2fb85f510ee21d427a886886872a1c4f18a490bb20d0a213c9110a7a24320e4c1c9084e16742cd8862884f17c42fa81c90106167c43f442585fe0bc412f808901050fe6628819687ef13d441e4047808e29921f0c3b307bb2a7c2bc8a5487b324bc42384fb11ed0ece2bb83ad8af6294a1bfc5f3010622542d7889886bf16dc2d98034867f15dc544430d8b5a2362153c4c7096a13b427783d084e3150429f804284db01d403b87bc84d317dc2f887f30fde14f43dd424790d223c429e88ec848305bc061826f01fd08ae2c184ce844708e405941c990ca221443e4105825610142498168807b00f408241bb87de11bc26541878bde159a0c0c2a90b9d05fe26d831882a712bc25983a0828b10cc24783e909950506010808c827305cc02c8469027d03e6139842f095a222407d40dd886e040a05ac62d0329029610a81e2813313744ce408184e206ea03fc38d00cd0116351861680830c142638303188d00d62f985f10bea24d402185e7008213cc01a8cbf0e7a05c4139842f0b4e1b0c36286130d660114029807f00761c7411683e50ace02ac29c8033006223f44278503010224642ca80dc8103131c25a832707ad00ee2fb85f5060a131c18180b5007600e41a2407f808a014c2f985f10bea24d401a8cbf0e7a09cc02084f30bce10bc2d386c30d8a1acc3098171008601c402f871d00fe0204443891904460f6429f856680bf08b41f280a6808b17cc2f885f5126a00d465f873d04e6010427985e7085e169c36186c50c2605c40218305098612f417f82f9028a1ea4022871d045a0f9402f809900e2009401180a70152015c02c80330062217c48588fd109e32b4651858e8133010c2f885f3006a011438e822d0bce17d449a8cbf0e7a09cc02084f3085e169c36186c50d660f942b38539098e12d418182f1014a0264014802707ae087c3bd40dd8a7e221a04cc0dd0132263407c898e81bb259c07c8968814b17c42f98035008a1c7402f804307ca0be425e8305028a1ea42fa8935197e1cf4139804109e6179c21785a70d921a8c31486c30d8a1a740b884b505e225144a1894901fa04e406484ad02d2054c403405f808608b42f385f30be217d449a8035197e1cf4139804109e610bc2d386c30d8a1acc1f285670a72184c0b88305098e12d418182f1005a007c00e801b003202a40b483d7043e201c48c8079110d011618284c7060602dc00c80b2806b010427980350be617c42fa89350bce0c1426184bd096a0bfc17c82f1008a00b40e4805f06a203740a287a902de050439e8273085e169c36486a30c5203f4064842304ca02920a0c30509860bfc0a040dd8be617c418284c305fe037439e8141984e040a06ec053008a00b402084f30be617c42fa89350086179c0b88273085e169c36186c50c26037466b871c81bb17cc2f885f5126a10bc1398045005a05c402084f30bce169c36486a30c5203f4064805f06a20c1426184b505e202b40b48807019a05fa02fc035008201142f985f50bee0bfc17c8345039e3122022cc270be617d401a80450b160fe400140458be217cc18282ff0986041c39e85f30be209a2020c04505f212f41828041196e) (ReplayFast.packedGroup 6 0x17e41d3803b05e20bfc12f83051952010420b80bb01e232fc07a4041807217c42fb855b040a15641d385e707f100ee65985f90a4201040318a7714f2290c4fe828d0075018e17882ff04be14840418cb30bf217d42f984370076166c20d88c30b6227ca020c041132e28a44ea89f50642051c629404187f226844fe89dd028e19040cb403f8d2e183201ec4c709860c3c1ae4039807213bc020830309ce0bc4153807109d6087c2668cc903bd00e601c8041033a06840f18cb7054e00e42768041034217cc2f882f905e20a5c2dd863707c2000c25a84c7054e01c401c84ed07ae01040cf819d01760ff431681a50b4900ee17882ff04be17d426184b50a42108c04188930b36225a01cc2a700e2131c25a830305e200e41eb821f03c600ec1f08563021232ca01dc2a700e20bc41818039043e078c25a84c707ae0c1401e803f017a042414a851500c600ec0b48121080a03ac0014063854e01c41788303043e01040d785f30be2068c51c8a81153e21ec43c81930b5e191c1b586670d0900ee17882ff04be01e4190867b0d2e191417882ff04be0a9c0388303043e091c02081af0bee17d42f8803b01c2026c2ce8a13032a28da01dc2a700e200ec001403f85e20bfc12f82a700e20c0c01c821f03c612d426383d7196628a451c827100f230f201ec2a700e20bc41818039043e077c02084cd0bea17cc17f80b903a500e602082a70bea130c25a830305fe0bc427281d904be072401f803d013a02f40848603000614842118039010613ec08c859b00c629da08cc7c900ea1c2204ec4e5039200fc01e830300820bfc0e984cd0bea17cc26184b50232180c211840504d2027405c81e084d30a9c25e84b504d2330c22c4119839213342fa85f3023230e41ba411989ca072401f803d05fe0c0c02081d3054e09a4659811903c109a651483ab1455046602084cd023102e60c1858c807f01041538071060a12d417881690172180a01ec30300820bfc0ec82f104be17dc2fa8305098612d4134860300061484211803d007e22bc45687c50e5e22ac44e80cd09ea278a134c2f105fe097c18284c3096a02ec290842302061f1439788ab019a01e44f741c989ca01041538071098e130c25a82f905e20f4c2aa863703c60a5c05e85830c06108a0d2c30500e232a41348079140e051c4f741a39472081c54b40e18fe601cc38c409b8fe201cc38b40798bea17c403c8c43010501e62cd85a1115d01061538071098e12d402084e909da13bc1eb8079151218a404d80e1034a000a070c04109d213bc25a84c7054e01c427683d700f22a24314809b03c6068c14a8a8d004e03841a141a389d213bc25a84c7054e01c427683d7151218a404d8a87060a32a45008269028e278c013c0270005026e52482a700e202ec05c80bd01c2278c5008255028e1f1203cc04109de12d426382a700e213b41eb8079040a026c53b8a97076a064419d81c9063a02ec05e867913de281c35e81470c1601f204dc04100f206940d184ef096a131c153807109da0f5c04d84db032214fc1f085a106ea0fdc0acc3fd0005026e02084ef098e13a404d4079808213bc27484c7098601e41b081c9003a02ec0ac4079860a0a9c038804109de12d426384ed07ae06441f0810919520dc42fb81df0b12207c03b80790e0e1bfc27c86f6839313bc27484c709860d84044c01d0005010639980410111018e1d58a808083330c153807105e20c0c031821f09ca1504153807105e20c0c031821f05fe097c66184eb09ca15542fa85f3060a0be40208425032214fc2ce825314aa290c1d58a4506e2042414b8ca903c20f6440f81c909f214d44104041854e01c4178830300c6087c17f825f09d613942aa85f5060a130c25a832d0b1e000c211852102d2010428b80830b3622bc27dc7cd00ea1c2a196c4c3054e01c4178830300c6087c27584e5098e0d8417f825f0a7215542fb85f50be60c1425a82f9000202ec05e84230a42040c14b8517010601240f0859b103e22fc4618a8f0a36229a0e4c7e500ea1c4a0c8c5f70a06064427d84f711d906462fb85f5122613e4477406380c628e40318089998610da031c19100c6139c61a81c901120ca46618589145d022627384eb03920ca42108589150e1864546406383220a9c03884c7096a0bfc178808900c613941eb856304be091a031c0890322131c2618a2f00c61622044c19103c60a9c03884c7098612d417f82f104be32cc0e480bd082e108c04484e507ae091c08483e0811317dc2f884f10b1e15742c483a714de02241fc424790c217d42f8887b0b3a21da0c8c191048e1c32138c5f30be20be417882970b7618dc222836b1455091e27282a71986081c2bb8a9a8133131c25e809903ee0e920c8c1e3054e01c418282ff05e20644275825f0c7628dc51782710bfa18c41238295065a0ca465489f504d2051c4ea80bb01e917f619285fd0c5d18ee17882ff04be13ac153820719662a1c52880bd04a614fc19680028323078c15380710bee17c426384b509e215741e981910e1918de2f985f10c6b11442dd409d85f20bc420285830139064617882ff04be130c25a8cc3196602f422985830846163c21281910bf715e452441918bee17d42f9853f0322094c2ce884b108a17ec2d78a548c6715dc51d46318bea17c41388207145e28e451d85d90086))) (q (ReplayFast.packedGroup 6 0x96454a8a211312079c090885510ae074c404415789e60c0c17f861702ad096601a862d098e12f41d085ad00dd074618182ff05f20bc40e8837d12f60de40e8c62d14be0dec4c040438cae159c26980430ac21b1a021c159098e00d425e862d09be0e6c32b84e100860de44168579147d010e02185f70bea24042cb8a65002e287a0acc0351865055e2fb85f50be6240c41784f7120d045e18182ff003e0742082c019196d00d608b81590cc218dc2fb85f5096a0bc401383c702d20c14082815713e62a7c5058147006a09642cb880084b318b454a85610323134c54640358c6e045c0138159078e0c14330815713e6041450581470c5a2a5425a82f102d217c402180350a3e147403787b706da064412c80e282af19242bb815680fb00fc03e41578c6e045c0138159078e0c1433089ef020a281c0a384b505e205a42fb85f309a60cc454485611005041608281568663045c26985771512158432543058c5a26a44d989af0bb2010c2b084d3134d045e31b80270c7232d2082c15906da02f42028661060a130c25a82f102d2041409381170662108a0b6c5af0fc1056631b82f905e2042414b816d0072009c0f18635067205641ba4663871a0dc2330c0bb000600a4013465d8756196e47483668cb300ac19b46578c5a2a442bc8a4c8ca7165c28a46518aaa0eb2327ca8306f229a2325c5ad008519263168cb88c2f04840e941938366064a302c1bf031114fe0ff839c86bf0bfc178825f064e00a4290853e827b181409e835f0c2d191e00082f905e2045c14b46058bee17d42f9860506be16bc46f88e309ee208a302c5f30c0a191c27b88410b622072323c5f50be624a42d888d68c33186422b463b828e01f231cc0390bee17c41e285588c6b0c0c17880250056087a319c1b3032918c610381928c5f007c19b462d807218a626c84ce8c3f03940b2461d894a0eb20e8c02b03a1186609686e68c1b0e3c1b8460b89ba133a301c6db09f117f613d81a48bf7115405e84028bcf025404785e5846602da2f1c3a906cd17864f189e1060d177e27d84a5192d177627284ce8baf115405e84048ba3059404a422f856208bc18345cf86fa0de4584423b847609a22e5c4e90b95173664485168b9707040d445c998fe14422e0c27d03b1092e125864e84470fcc11145a9899a0cd22d3c5a70016001c5ae45a79592005455545a58806100420e844a84cf0ffc20b831706760c7a131c26705d6098a2d1c01516b5168626f8c3a8897112c22784ca8b3f004c5b4459589be0c5227ec56109f9163e1ad8c788b13095c0cb4583869a0c5a2b9c347066915c6273834b066915be273834b066d15b626a84ce8ad311141b44565875630f41b3456384ee09820dec24b037a193a2aec4e30319155625284fa872b0e5418c45418d421ba20b8c34d003e012a0b7c457025a0f62082c0bd020903e60b880f8828705bc0a145318bd614c2120c429048106062f581808a6b09f463445178bda169a09fc16f027d14562f485dc8a2317a42ef45058bda168a0b9c5eb0b9502ae0b980aa814f05cc05345038bde15a207fc17101fd03ee0b880fa81fb05c407e44fb8bd6173227cc5eb0ba1136e2f585c8895b17ac2e744578bde159221bc6750cad10ae3518638884f199c30f44258d2e187220cc6b70d1d0ff635b868887ef1adc32943e18d9a1a9a1eec6a509590f6634f84ac87671a7425643ad8d3612b21b5c69909590ba633882e8868719bc174416d8bee00e465e40a982e602a20aec16d02b9088e0bd822281bb05e406e405f82e6017a196c5ef19a50c3e21c8ca2854f09f4656428d87de326a05bc17b016d02ce0bd80b282d305d40b4416582ea0592138c5f70ae509a62fb8570848f17dc2b741c98bee15b2083c179020d040e0bc8102835f17c42f241a58bea16a20b1c17502c5059e0ba8166834717c42f141a18be217820cfc5f30bad064615b8c84824313b461241198d8a192a070c2e9095a323433940b98cd20ba204dc2e90cea19ca04cc4eb079a009419c4079815a01a2023c0ad011d00f63708658804f009c01c8062804f009c521857914ed00ee10a80230129009e2f985f1004e18d401383b3013600ec26384b506060bfc17c82f1147602e414b81e303c208541eb8371024229a404c80171441009e1d9809b007600e42f985f1098e130c25a83d10e6606840cf80e107ba133c2dd8445008e00f421183fd004d011e5448a8106d61a043678677130a011a01ec2ff05e201e413080bb080200f42fd80790bee17d40c881190332109c215859b0b3d068601d8566833f00e417f82f1042a008c04e8505012901e603c85f50be21652090c03906060be41c5838d1896080a08cc5f50be2010c48b84f511e103c60ff81e081c30f841d489a2817300ec26384b502120f5c01c8215004602740d487150005027610a80230359026e1d98cc307b9020e14a81e2808300e4267403b8072309439984c70be200e42fb8559096a156c10d83d30076020c28884c70be200e42fb8559096a156c10d83d30076020c0208417017a160a020c0390be217dc2ad82050ab20e9c1fc8041075a1062041c5f30be20a5422b85c080c7134c267403b898e17c401c85f70ab212d42ad821b07a6309401d8a390be617c431a8632807717e428885f9086e00e42f885f70ab2156c10d8c25040a) (q (ReplayFast.packedGroup 6 0x14e40bb876102f61bcc11681750eaa0bf42cc87790b921dbc2f88073041603240c782648b930bf418085530332247c0e945c782ee04543d084bf05ee17140cf43c5897e0bdc0cf85c5047712dc1778668822b05d40bb8755057e05ec37986750992171c14f86850f3e09cc21785c90b7e0f142798115044a088411687670ede1e742a6823a822b10bc13985eb02d604521e2c5c704e610bc2e485bf0bd605dc0bd86f3096e05ac264830105de15d43ce822d07ca026c1e28c2b0a3714e40d743c58dba171c2df830d02e605dc18084c90aea1e7427a878f0dba05d4186851b022613ec26284b702ee132425f82ef08c61e6418581af07360d741e283748b9317ac0bb817b0de605d43aa830d096e05ac264830105de2a4c0d080e3090e1a2427985750f3a08b42b085c88d1305dc2f5817b0de605ac344879d045a0452344c17502ee1d5424384c9060209a429c85110b9a1b92342c5c70cea131417e86850b7e1a240d2468f8b021e62344c30d02ee05ec37981750eaa1a1c4b0803300621e3c28687608d0f05ec0bc86870d121434024468982f605e402546878032006c4d8814713e11a162e384b705de170c0d0430d896e0bbc2d581a106191a060bd81750dfa08b43ed467f82ea05dc3ee810d0f1104860ba8177024119f60ba817702f21c8408687268cf7017c09780fa8cf31e7c08587fa8cef042c23587fc8ceb05d40bb81790e5a042c392467389920c042848574861b05d40bb830d01c519c6054887106850c3625f82f70b56067c33785af061919be0ba81770b6e16c409e45af82ea05dc2d7812182421f7a0f3c38d0cc60dcc16881e7062919b616b8553035d19ae21e81068707003c00b83828cd30c1c0d746678926059211cc239016d199610d81e281a7051c069466186e60f9c1ba462f8ba6170a2a3c46f07410fae2a383eb04e108661a6862e841f086410781908ab313742ac465786920c5a1a2c3e7045e10141a284028c9f102c63c40cf82ea05e439480cf0fd518fe0bd81750c7d192e0bd8179009119260bd8175004a0f1c0474647941215dc502422782ea05e405d82268c730bf40bd830102f201240258c6d03a518de300832a8c6b0aa427d462d947a15e4531461784020632303c351003e0cd22fcc70301961bb22fbc22d07ca061a2fac54d035d17ce139842f01fa23fc05445f180e60b140ae45ad84ee08c40cc81d88a0b09cc28242d1878e0dc20d5c1ab05a209d4013407d80fa1aba24cc5ad09320ec41da8c0a8933304c1d58c0c85b30b6424c81668bbf067c2c941f583c2078c0fa81ef042606422d6cb3516620ea4599453583ee077c0f082f10a6916960fb81f90749159e21f843b01ad157e1688a2289130dc41ba8335067206ee24481ba8ab71584291453583ee189429a855b031915660f081df031206342ac82ab0abd156e155855a8abf0b2c2adc231032115660c6827d031114d60fb862504fa0632290c02309da08740d6451f88e207221d1c02b06710e7e1d184bb073d14760fa894f0566063200ec01d038a069a287c50d03b512f610a802309da12f4052450189d2018a156c1e3055a077a269c21703bd06ee21981ba83fb07f4265c29103c1131e1c483490391130e277802b03c612f60d484b583be0b2413b823682d3124c0b444a9892e12642af4237846e0ab40c8444b9446069a1bfc02306fd110e0bd8179003a06fc024442782f605d41bfc21501190dee0bd817502f21ce437680750e550c8606a832106bf109c33e434588620cfe24781c8866311441b942b7815a01e403382b7194d0c9e21a81a4860f139403143058942129c25485b10582177a181cc8703d50ae615c852f033d0bfe221810285f315d4280806285e3077c16581e0845f11bc2388402804f009c1174259804e169211ac027089506ee01381ba828b009c0a241e7804e324a0e8c0270a69072601384ca8323009c183415984e2072411a815783e6077a09ec0350ff90486086878a82370b1c28841178ea6032c39141138f261f9c08588cc808302f422a8126804f009c02040b58e821ed408787b080df02b40254043852a078201cc41b04ae02d201ac8d902161e82013c15900de009c2f885f30b7a064401385f70be200e4021855b024228ec08b830305fe0be41788a21040a15641d380350326191434184df02ae0d9a037c0350c5a131c25e88c50bee17c401c80430ab60774037811303cd045e0378035098e12f463381f70226045a013c06f006a131c25e85ab004e319c0fb811783ce0782013c5ab0bee17c401c8043004e15642fa81d102360c9c08b81e7068a04f419f411b800616ac08d81d103ce010c09082ff05e2097c1bf80bb0a4104f62d580430242009c2f880390bee156409e835f0235079e03780270bee17c401c80430ab615640ee806900da143c323808483a300d431684c7097a23120abc62d0c9e2a5208dc0350c0e000a089c5f30be216ec2de8113023601b2037c5f100de17cc2de8295022717c42f985bb096a17e42de8287088a17dc01c80430ab608142ac83a705fe0bc4090821b13ea265c0b3825f0226313c4ea406f80de137c0e8406f806a18b426384bd074201bc17c830309c2080c2f981570322134c5428a1b12fe079c2d6885882af18b417c830309c2080c01a84c7097a0e8402185f70bea0bfc17884f302ae) (ReplayFast.packedGroup 6 0x5dc01e874908c205ac35083dd0db618ac01a817502ee00f43a484610cfa0c340ba817b0dfa05dc3a486350fbe15f42bf87d70f7e09ac240403d897e0bdc01e819f01f2171201ec03d02f605dc01a810d0de202043c383e502ea03e407185e908fa19f4186816b024216fc22f8a931532158454580fb0cfe09cc217879481f705ec0bb86f10d0e258401980310efa14343af403d82f605dc01a810d0de202043c383e502ea03e407185e9007a11f433e830d02d60bdc25f85390a221ba42e2819f0242117c350842f0cfe1b8c25286e902d605dc22f84fb0d420a8c21487710b021e0a040c4c90602020207cc177006a0434264830101f202043c340f9806a131425b82fd05de03e408d80fb0a8219fa07dc17b02ee0434378876d00e60f9411685ef08fa19f40b5842f01f60f74147802f015103ee0bb84c502f605d4264845b0f060c1c07d84eb0aa2024c4d284f508260d743be411b896e0bbc0d740f9806a12dc17781af02f605dc08686f108fa19f429c85530aae1e0403a80fb01f2166433f40f9885e03e207dc17708be116c3c5822b0f0503e60bd81770de20f9411685ef098a05ac26486a106d60f7435c868d051e061c1dd80a909e613d418d802d06c21df201ec17b02ee00d408686f10cfa05d416f82c7029a052416282c301c61db43ba83c50b321e1c33f83e50be600c4242875e806b00f42648301006a2354040c269060e15d2031c487023500d60bc803d0e6a020446b842f04e6018c0bb878502f61c3c0ba87d905fa05ac180822d07ca03e401a80fb00be0a841528131026a222c42989050b0a00b4018881d03060a9c63581da81f705e439a817b0e1e05d43ec8177058e05340a482c50586038c2f98867112a08ec01680310b5a207202fc14b07ca08b407082e9026604dc022883100be051c07d414b845a052a07cc22d085e09cc15480f9029705440a7814b05d20114418867a81f30aa423583e5045a10bc13980e107ba05340a4828f00be04bc07c408180c600f40bc873502ee05ec38781750fb20c342e6808104de09ac40e888b0ce6166446a80e307ca121c0bc873502ee1e140ba87d902d616042bf88d3006a1194214865080c700f40ba817709920c042f785e911aa038c13485750a8a018a040c03d0bb6173404081790e6a05dc3c2817b0e1e05d43ec830d02d60ba464b8831094a172440e80310482092446945c9807a176c2e6808102f61c3c18686730b920f9446a45db82ea1f640bb82c7022917360bb803d0f0a05d43ec82a10552222c2bf80348b9305e439a81770f0a05d43ec816b05d2325c41884a50492234c2328429018603840a580fa894f20c4022842d041509262be803508d613ea040c17b0e1e08a4116881d0ce6235201ec30d02f605d40b58675007a042c14e87050102129c2508429085a10bc3fa87e30ff604e40ce8289013608a411687af04921fe2144c17504d616043e0419d82ea1b742be8288827305d40bb82c1022b1664071408182ea00f4085817b0e0a0a7433a830d02ee04543d78031045209bc09c80e30b921fe41f285990ff613dc04080ab0b9a184a040c26f045200c40ba817705ee0c040298057025e02d407f82030c4e05f43268080827709bc114803105d20674022813a8b9305ec0ba870502d6132418082690a960f143f680930f7a0f6c13682bd127219c209cc67504de05ec0ba810b0e0a08a4018829d02d6132418085e90582067404d82e9025e1bac02280ab093e0f9428887f90a7209a208ac175007a042c33a830d02720454139826b0ff61f0433987f90b8f05d40bb810b0b32038c0bd870507ca0a7426282fd02d615fc0d286770ffa16fc2798a9d09f61b6436d812d0d42176c2fb4599898a12dc17e82ef0a8319a40d24115807a042c0ba8177022a0af415d82c10f7a1f2c24280e28a1f12dc1778482890b12dc177823b0b9206ba241c5c303450f1626483010a9a09a208ac03d021604e40bd81750e0a0c340b5817705ee132425f8301022a088411687bd0ff209a412485390a9e15343f187ed01c617141f18483033e144433b8540822b00f40858175022a1f0433a817b0e0a05ac09c829d0656180404d86dd078a161c24087f4822b05ac01e810b02720a7419586010cea030408a80fe8903030c01780fe878b00f414e810b061a05d433b828989f61ff2124c4c90602142c2ba420b80660f8c09fc0ff027704bc055413982ea17bc2f687f90ce61fea08ac175007a042c0bd87050cea132418080330fc604542f782f90ff1045601e8175021619d40bd870500661f8c01680c1053a13140b581770992026c1748695027604e408981150fea0c2c6368362822b132425f8465027e014c1d28309081100f633a82fd02f605d40b5817706021d5437982bf022a1e8401e857f0afa1dcc3cc829904d60314214893b033a1d84339879d045a0cac300865f01fe0924016803302fa143c3c7419d806208a431b80fe807b05dc08a87a102ea1d5415f867509920c043cf83c50aea1e742e3803d05360a6414487670ee61614267819d0ec213dc523419d85fa0c040c181d3033a078a01ec17702f61bcc1f2822d085e09cc2f6816b013602e417486cb10b600f402285170a0a13d427b878f041605dc0bd86f302ea1d5426284c9090a12040a787970f3602a4191802d06c1082e25b82ef035e))))) (q (q (q (ReplayFast.packedGroup 6 0x5ec0ba812902161c1401a8519096e05dc1778137014e126c02b8059016a044c2978529027a053425680fb0b5600e429c81a2826305ec0ba812900be042c382829d006a14640bb83df07ca044c0a68529016a015c181405f825200d40bd817502d605dc18081790fb21cd43878131026a050c0a585ed085e1364317808101c60b1c02f88d502da13cc11d88d107d6133a11dc16b025205d43ec817b0e1e05e439a8143029617b42178135026205dc01a862f0102038c163805f11aa121c28c83db00ea04dc11288530a4e04f423586a10c0504de1a180e110e204dc053416d8bda1464298851711b21b2c293809b044a214a0a1c1290bb604d4098817b0e1e05e439a81750fb200d428c816b02ee18bc04080e30bd2050c46a822d00be026c25084290dba234c27c857d11b1050e0ba8177025200d4317808102da038a09ac13102f61c3c0bc873502ea1f6409480350a3205ac0bb82e704e609ac0a5888b0b32038c243857f0b0204f4469846b0852030c27c81430db6015c02c86a110a6044c1f2852911a904c6094803505c20b8c1528135054204c415488531116236429388d5047605ec38783e502f21cd44828429085e234c2c0814a8477214c445817b0e1e05e439a82fd060200b40188033103a2324105c18318da076a0f4c4f907be18720adc22d07ca056a0dcc17702f61bcc3c28129006a089411687670a4e05320a8c5250b5d028e0ba8177025200d431781b9018a043404080e308f617a40bd86fd08c219f40b5857d0afe1f5c3df8429018609ac05140c5825206e433e80350c5e14640bd817502d605dc3788749010211f407185e902a215f42bf87830ee2116c214826b018a028e4e78447138a101c04586951906259431583ad014603fa0a8c17502ee1d24163847d02f61bc433e84c505fa05e409085af08be136c36886d90dbe04b42888539034a13cc19687870a12141c0a8875e837300d431781290a32131417e817b02ea05dc0bc810f02221bbc38f808101c616dc23d82c103721d6c14f81730da21b6436f812d0a2214e40d284f3065a1d5c284850702a21cfa0dcc17502f205dc38f857d0afe1d443a28187818a273a0a6c17502ee1e7408587f8806f05d40bb8129096e0bbc0d080e3098a0bf40d28675006a05ec0bc856b0a12141c028816f029a00c401b871082df05d40bb876102161eba0b6c4c505fa06940bd870f02f21cd401a856b0a12141c40e815180a200c40a6c96112ba17644ac414b8252052c46b413d825205d40bb813c829705d40bb8678829313942b64129806a18bc0ba81770252191a08cc3cb06e903ee116845681f308b41f2816e81170e3c1b94081896e0bbc0d04077839e062201ac17502ee04a401a803d940a15e44fb4039807216cc2d887fe807305b43ec403582ea05dc17b84bf061a00d401e8111021e03e407d85390072038c2e282c1033e14443ad86e308be0a7c2aa403981f614e407c8177006a00f4088817b02ea043c37780810eae0f942f7816b029200e403b85f70d7204643504077806a00f4088810f01f603e40bb817501021d5c279803902ee05d40bc871f098a0bf40d2875904e613d427b874b0e7e01dc045811988be116c3ad822b0ea1022e0a4817702f605d437783e5045a17bc0bc871f02d60ecc1ec860110e2022a03bc4c505fa13241808118807305dc0bd81750dde0f9411681790e3e131417e84e509d613b42a98551034a1d0c049874f0eb201dc4d6899f134a265427a84f7007200bc2f9414982ee05d40bc871f085e16643ac40fb81f205dc01a803d022205ec0ba810f0dde02043ab83e5045a17bc0bc871f061a05ac07d875b08be0a7c27d86db0d4210a421787510eb216042cc874501c609ac18240fb897e0bdc0cf811b0b8903e601a817702ea12dc177847b01c606bc0bb8035007a043c088817508f21d3c23d80e30aa203e414f82990eb61d142c284ce81f300f401a8111021e05d40bb847b01c611e43a785570e860af429c81790e3e11dc3a985990eb209cc24e817b0dde02043ab83e5045a17bc262816b099230ac17484f309ea0114418874b06460d84016808b8156003407f403d82f605d42648301007a1bf404583e507c61f6c17c87d0811705d401e80350cfa05dc3a4808b0cfe10bc07d846102d603e4071847b027f1a8436485970a0903e625b82ef035e03ec01a867d011619fc217817502ee00f43a4846102d603e435086c904e61324180813f0aea13cc28b413f82ea00f429c80fb006a19f4045867f085e05dc3a4846102d603e41ee862b051e1a8435c827302f61bf426282fd09920c043ed8681060e061c105811509ee1f4401687ad03b60d8c1b084e318b5046601681db18960d8a08ac62b051e04fa07cc03502ea00f423c87d50236155c0f1408b81f605d401e803502ee052404580f908f6045207dc175007a05dc26483010bde17a43ed80e3047615d2045c175007a05dc01a867d061a131417e8429085a1f5c3e8859901c6052c0d280fb0d0205d43ed8599029205ec37e830105de05e4279850d0f5a00c413780ab0c26011408c86b90372061c0c785390a7a14ec3dc87d5043e022c2e2804912c1052e0ba817b0dfa05dc3a484c9097e014c02c81e90fa503ee264830101f505260ba817b0dfa132418083e507c61f6c3e880fb8a0e15d207cc03502ea) (q (ReplayFast.packedGroup 6 0xbf40bd8177006e1e143798039045208b43b0814d005a052c28481a4805b00d401b8039025205dc3c2817b0de608b40a6802d04521d84110876f05ca05d43aa81790e4a0bf4177842f00a603f406480cb19161de2029c037007206e409e817702f61bcc1128767006a04a43c2822d029a14a43c9846705c6146431184a500d612b2022c147029e223407e402d82ee05ec37982290ec208843b782250ece05e439282fd09920c0401680330142027c3c7850b03b607641388201043a258a01cc17502ee00dc3aa81790e4a05ec379878502520bf41808053008a051c02f82e105360a643b387730afe052c217803901fa00b401880330ec2082c3c74039806a05dc01b8053008a01c40ba875502f61bcc039876f00ea1e5c05c878500be0a643b9857f029604a414d87670a4e053407180ab029e00e415f85190c42189c36f812d0216140c27b816e80bf05d40bb8129006a00dc029804500e21d540bd86f300e61dbc03a87970172038c2f481470f0a0afc0bc872502d6018c089814b00be0cac30080fd085215f43cc4113885e09cc30a40b9896e13242ab866d07aa14ac1b94063815605dc01b81750eaa05ec379804500e61dbc094814f00e2014c3c282bf02f21c9401a84b705fa05ac180802d006200cc3b0878f00c6052c2f6827301721b7c08580e30cda31b430581da821705dc18082ef0a2a14442ce85390ef2066410f40ab82ee00dc0ba812901561e12022c177006e1e140948175008a02ae2d580810b6a038a022c17902ee00dc392817b0de60114018876100661e3c0168035098a0bf4264830118da0d840ec81db09de182a031c17902ee00dc39280350c5e15fc2be8773030e1e62022c053007205dc01b878502ea1d5415f817b0de600d40b580a9008a018c0a5805f0afe18bc3b9893f05320ba2031c17702f600dc379803902ea1d540bc872505fa0bbc2f980c9019609843bc405f82f205dc01b872504d615fc3b94053807205dc01b817b0de6014c031805f0151018e0bc81770e4a05ec01786f280bf01ac0bb80370f0a04f414f80350a32017c308405380a616fc0ba8177025201ac01b875502f61bcc25b84c900e2051c03a89f10f2e018c1eb80a78052089a031c03702ee05d43aa817b0de601d43cb80730ede04a402980e300d600e43c280350a3214e42a780630c32053202fc4a502e5014e0bb8175006e1d540bd86f300a61e5c02f80730ede155c287405f806e05dc0298797027a017c231879902ea04a4233811309361e1414f85eb00721d5415f81790e4a05ec379816b0b32052c139834305d221c421580a902ba00b401980cd0f1e1e6c191830e80a705dc01b813d00be118c3cc81750252119c089849b0f0a0a7c2f580390eaa0afc0bc872502f61bcc0b580750b32052c139834310e2106405480a7005a00cc029878f051a0c3c1b2831b0771017e09e805f00d716ac25b82ef02ea05dc094813d006e1e142d881a101c5017e0bb80370f0a0a7c2f5803902ea1d5415f81790e4a04a401a851902d612b436d86dd013609cc135814b0ee6166407184870d4210a4347403982ee00dc3c281750eaa0afc0bc872502f61bcc09480350a3205ac18084ab09460f7c1f283db022605343cb85290a4a04f43b48039095a1b7404d826f04e61d840a5850907d618a201cc129096e05d40bb82ef0b5616c4071854b034500de09480350a3205d402f8675007201ac01b82dd051604e40a5842f015604f433b81810dae180408580bf01fd042e094805f021605d40bd87050cea00e4035803705ba00d428c828b015619dc09e81810db6129c3f186d9025a0af43de82bb0f9600b401887af0b5a13cc285832d029902ae094805f0cea042c01c806b006e04e40a5842f02ea05dc16080e3057a1ef415d87cb02f61c1414e80350a3212dc0b584c9026205341f280ab016a14bc3f3805908d204cc35c80450d161a840538381075e01c41b287ed0aae0f52099c17b02ea1c141f284b705de146c07d40ab87ca015c0f58655190e011435880ab0a0600b401884f30b5a1eba098c4b705de17d2035c17b02ea04a402f810b0e0a00d40bb85ef0bd605343fe85250a4e1f9c0358059126d00e60bd81750252017c0858705006a12dc0bb82ef044a088411680b50f7a0534293803901c31534241403982f605d4094805f02161c14116814d006a05dc11280b50a521f9c02c8527027a16fc01c80f1130d00de0ba812900be042c14e867502d605dc01b84a1085210bc3fa814b0b320a24071809b033a15f4337403782ea04a402f810b0cea05dc070827304d6052c3e0859901c615fc2df866f006e171c0a640e182f605d4094805f02161c1414e8675006a1464262816b02ee13241a1809b192e0ba41fb83fd025a1b7441884a70fc604c409d8135026e038433b84690266119408980ff0fea1494016830b029a0d8c279815a826f04a402f810b02ea1ebc3f1817b0e0a0a7401a851909920c0424d813708ae05342858271028604f425680390a96153413687ec828705ec0ba812900be042c382829d006a14640bb85270a4a02d43f38057070607b209bc49b00e205d4094805f021605ec38280350a3212dc0bb84c905de14e41db87ed07aa0f5c1b28323064a1fdc23f80e30346170c29587e700b20e0209ac16b00be0a7464b813101361b741a1812d10e2) (ReplayFast.packedGroup 6 0x106c12a83208287050c5dd415d802e168a0adc41b01a9054600b801516b1052e270814b02a204ee09d8b5a82a313842bc8bcd09c2053e00a8b64829b2f042bc8be08297005c09f814380262dc209fc579027b004c5c3413b802a2eea09cc40d07fd04de1288632826b06b413b81a8826706cc27e4131884e133410a809d015212d4052412d8af62f3a094c5790af62f9a090c5791675046e08d85790af62d0208dcb390aee2cda08ac0ad000201bc029c053009904060808048822700240098ab0822300040568c45011e043e16a81648207085c0d641018202040c220804c80d301940348475194d04360008351009d042e0bb817b00c903fe164819081fb0abc65340fb86ea198419f40f9891a058a071c36d07fd0386236847106e503662288331068a0dd2062c01f06a20cda061c1fb099503061a384c6808b0f9c02240b98426112a05ac4c318c102ae21e81028153008c30740a383ae0bec0ea40a186ae193a04fc1f90ab1026e25e85208117007c06c408189de0e8a03ac4e70c0d01ce26e861680d713bc32c4063850a0bfa02fc4730571014e1408102808b0fa42ca403988260c5a01bc3b5040e0fe201ac41b063d00ce17d82f5049d00c62668385062a00be1f48370805b12dc0ba817705de00d428c8129005a00bc0878111006e038c01980310936127c23c874f00721d6c14f84ad0db204b4241817702f605d437785390a9603ec3ab403982ea05dc094803701c600b40178111021e00d4019803108f21d3c01c84cf0a5a078201cc4b705de15440d740338b560202018c17502ee04a401b80e3006200b4017810f02f2044438f842f02f61bbc2f680350a3212dc0b582ef00720b6c15e8743008a00cc3ad84ad0db61a841f280e10ead00ce01a80310bda04a4016802f021e04440ba817902ee1c7c217803905b600dc07182bd0e860114019843705be05ec3778519096e05ac177805f0e9a018c02980b480c7016c0f5404582ea05dc22f845b0eb61d4408d8553045500e60ba8177025200dc0718031005a00bc087817902221c7c217817b0dde17b401a8519096e0bbc01c86bb008a02d414d82250066128c22f845d0eb61d3429287570a36115a019c6dd0a3205d40b5817707ba12b4019875a808b05dc0bd81750dde05ac02283dd07be0f943a685290ead01160ba817700c500e60188129005a00bc087817502f205dc088871f04e605ec37785ed006a05ac02280b50072018e22f845d0eb614bc3a64039825205dc0ba802d005e04440b580310bda043c0bd86ef02f21c7c1398045016a00dc071842f006a146425b82ef00721d6c029c5270eae146c07c40458536089404d4039806204a4016802f021e05d40bc817702221c7c139842f02f61bbc2f680350a3205ac14f84ad01361b6c11682250d421d5c05a83df0a521d3201bc031025200b4017810f02ea05e40bb81110e3e09cc217817b0dde17b401a851902d616dc23d82c1006e1d6c22f829f095a1b6c36e86a101360f7c1f282250e9a1d5c29480b4806f00bc160802d08f616dc0188129021e05d40bc817702221c7c139817b0dde17b401a8519098a05ac264803708ba116c3a687510a4a14bc3ab80b5045a0a6c0ad809b09e613d4375874b0a221454185853b0b360d743a783230ea500de01a8129005a00bc087811100660b0423d85b7006205d40bc81770e3e10bc2f6816b06d61b7c329403382ee05ec0ba86ef07be0f943a685250ead00be01885ed005a04a401a851902f605d40b581770cfa10bc139862f008a043423086fd0102038c23d802f00660f8c01c80370d420b8c11286db09f202d42938120805f00b40ba8177025200d43178045021a0204071847b02f61bf423080310cfa10bc2f6816b005e0f7c09f402f805a04a4022810d02ea1f440bb803509b218bc04080e308f61184018867d04e610bc2f68519098a132418087d3005e014c18480370a4a048429884f306ba316c138403782ea05ec37e816b0fb61a041f2803680a705d40bb8129006a18bc0168045021a0204071817b0dfa1184018867d04e610bc17e82f706020bbc02987d70616299c22385af14b214bc04580b500ae25ea029c0c301fe10246418622805f05d40bd802f0df90116094802d0cfa05ec0bb86f1005e05d40bb8129006a18bc04080e3005a1d2423e817b0de200c433e8273085e17b428c816b00c601ac3c3804505c608943b285290a4e1dfc0f48120808b05dc0b5867d02f61bc40ba874908fa01ac3c382c7008a0f7c02981510efd01ae11683e50089018e0bb8129006a00b422f845d02421dfc02fc52f03c1011602283dd051e02a2029c17b02ee1bc428c816b09460f7c3bf85290a4a1da4090809b0dba12b201cc03307c600de08a83dc806300c40168129006e04340ba810f0fba118401a851902ee1324180862f0102028c071812108f616bc15484f90da21b7c01c82df0d021444284853904e100e601b8129005a043c08681750fba028c09082a908c200d428c84f90db204b4018817b0dfa131417e81a509e6142401c85030fb500c60168129006e04340ba810f0fba05e4393817b0dfa118401a851902ee1eb4018862f0102028c07181210b5e0aa427c86d70c0209043eb85810f7e03044e7403987ca0f8c3ed85070fa100de0168129018a05d40bb867f02221d62016c129098a))) (q (ReplayFast.packedGroup 6 0x5ec0bc835b039e014202ac0430036131425b817b02f2016402b8067001a00144a3817108460034002894702f2010c0bd81711386097c05f80550836273202ac00d000a251c221801b05fa0bbc132817b02ee1ddc02a8708817f097c0bd817502ee05e4068811700aa17e2033c06712fa05e4021817b02e22504003896480cf259402c80071282110c4b8831b04be006c26284b705fa05dc177817904ca260c211841b04ae1ddc05f873080af016402b80430826035a02bc05900ae019c209804280cf097c00d82fd02ea05dc1778965000e2504221897112ea09741288747018e1f1a02bc25f098a05ec0ba8177099200340028067025e0d8422189bd00ae26e2097c04302f605e40b8894680cf006c14e405980b2003c02ec01312c9016617e82f706020bbc4b7800d136d010e021862d058e132425f805902160e9202cc05900860e3c13a862c80b705ec0ba801901190166021817b02ee132425f839d0502019202bc2510e8e015437d404380b2019c020805b00ce074c4cd824f12f2097c0ba817713f6051c021874d025e2702021c05b00862964127897906fa29740fc800f1429010e02d824f12f2015c02d806704be074c021899b028e27ea02dc24f04e90166198806680af015c02c404182ea05dc020405782f605d40bb805b0e9a015c380405b82f605d40bb805d00b61bba121c4d9054501660bd817502ee1ecc3a080590df104960ba81770249019e03382451479019e121801102f605dc0338974848715ec1218011130d09162bd8a668487093c163810a83df05ec0bb894e83a705ec0bc80df003218fc13881d3064a012a0e9c4c9098a0b3c06f817b003205e40ba837f05fa0c0432581d300960d7419d827103de1334046821b040a18fc1d3833108a20e2c016828703ba063412282431482291c52782a11495090e00d82db1462090c4f242db80360bf417b830105de0b6c4ed89e90542178216dc243144e28d41508a2c8487094412142cf81be00640bd82da84bf006c16f40df84be0014004800701bd07be25b817b02ea132404781ef0119097e4a6857912b9037e0bd817712ca253c4db401b8036037c4a680071379093e0bd817700cd07be10d83d081db264c009898a814f251c002896480430ea432d401b804215e4053801b0826298a00dc0bb098a0bf40ba82f705de05e44ae8a630036137c12f858f0886093c16740a78af200544e640218af615e41718a9d0042002c5314021814e02ec17e817505de05e420982bb0806105c222845114fe06e44d6802101da07bc12f42e3814e29d2170c007001a2502065c4b709920f4c0ba82dd06f622ac06587ea85bf275c2bc89ec85bb0b7c53582dd14e10b7e1d583b514f5033e0ba80cf0f890b761d483b1133d0b6e0bc804b18da0122167c1a50b210b1e26484bf0612169400b8015136d0a0626484bf0a7e0e6a13ac015002225920f7c4b702f605d42648023011a023c10e83d081270234049802507a1037614080dc830b159c0d24183886630820b1c183030a164a03bc4d700ed03ce16980f302c5006e00d80ec839707bc0e5818881ff09d407f40998132000a162c4e7099d03ee07080fa858712e42114173811a05cc04842c18046069a106c1ef041a077a15fc0010802137c15742bd8b26162c21f827f03490aee209840081f710c407d42af855e0c5a15cc27504f616320ddc1bb071205141ba42af863206ec20142a989160722153c317062a10c428f416f871a0c52031c4e700c5040e2768102818b00440b7403989be00e2037c01900dd02d627380c48137026c0118426809b02b400c804c8153085c27681a8813b027405480a50592158a015c02b084e02d2152c5d30b7504c601181308317135c0c541c789d2071a0fdc02503f50a8e2e985368543150c2ff831c838f109c10a80a50152077c14981c7046d062e274818a853f12ec15b426d8ba609b4317410d869e0cca06dc5d30b25018e03180c5039e036c0864249802e0922112c22517d909ae2b0826a80c7073c1a8810d00c6144a14ec2ef05fa098214dcaaf053315e455e41c18af22e5a0d5c57917c5062e2e581c1031606ac0c4428f982e15dc60a414d84e2139c0a641af859e06ba0f5c473074902d610a80b4813302640f5428d8b26162c13f8326851715e42bd8b9a85132f142bb8bc684930054124814b16b626f4008853515e50a165bf857716f9092600a82490af2052c4e6853500222bea139cbf30aee2fc2138c14b099d09be05d8b4a84db16ec14981ae8133000404c40e7817615e45a84099879a086c04c80e7012909a600a8268830f061c5d5407d828e0ec403e426b8a461aa431e426996b609262bc8b6484832efc11dc57917b908b65de822b8af22f52105c579165107ae10581ea845315e45cc4227839208d420883fe844b15e45fd42218af22cba109c579172901f6103807d0a85082e000866504360f3408e809483f70f1c324848883db094443741eb80020f34332809904360254166866683d312e4260839b056d076605d8b9c83af02b40008c45011a078c24b8165859a05920eac0bb168d06e61d58c3e835b15e45e641a381762d220d0c0bb169d067605d8b4c833302ec5a141878af22eba0c0c16f160105b6008816c82b7051c0ad4173892e05920b7c00f001a2d720b6c01515e1052e26f814a82d7) (q (ReplayFast.packedGroup 6 0x2ac212ec4f1099d09661278017001e004c57a424f88a2033211bc38508e20e2c07441b18362077a0ecc017028504e60ec808918e90306228813906ea198419783c3018104e620e81388393005c08940cd819a08ba077c0ef084605a20c3c187039208da122c377067616520e4c5790391090e05d8c308473104c2c1417580be05d211bc01316a908ce1cb807883df0cec1bb865a83d7055420a8114808b007c0224067882607cc03340b583d602d20e4c01316ad02d6068822f0b42072405a833883d7107c20e84df0826087c0f98056832b1384063417b867a05ea0c5c35903dd008620985a102aa0ddc19d802082230dcc33081ea80a7014c02540f3887a10e402540ef87ce062a071cbf10af62ff206ecc51032901be07980ee809b02f405d8115009a01bc25c84b101ba10f415b80e30221088e152849504d907b60f6840b06920c4a0f6c05104460f0c0f6412788e2049a0d2c1b9034a0bcc13f85de837306e4119858a846b007c199419f80be067c15a855c84670ad40cf422f88260ffa113c3ef06b906ee638828c819f107420f81bb0446107c20e81bb077a0c8c0678312844701440e1836e82ef0fcc1f68176843f137c14684730b41083e1a68154825f137c20985a103f204bc18b41f9881e0e520fac5c3022e16ea0f9c347062d07be1aa8056819b16840668038816f03b405b85e505da17420ddc389037507b60b88056805f00bc18841e785a211bc10440278826009a0e1c44d0385078655e800916c9077609884ce83b30154044801903a702bc0b94035806a095c1af815a838b009465b416f840e03d40f6414d80c2088a070c663077e0382053c2ed038900de0a580a6806309a40a681d303b22d6c5dd8bc1177a00c427284e917862f145d88037164603840068afe81c3052c530816f0cc6038421c83c900ad074e2bc8269179a2d940e8800d160907460a58a61071a0fec1b941c98692107419b41c7800e2b120e2c23d02e5023600080ad02560b34046417582ea07820e1c44900ad06de2c68593087617f20dac2d30c3d01d6237815308b1011610c834d008a01d419a4045808a15ca041c455010502660128098807b007c01e418387d2060a0d4c023038d018e26b8062826b13b409a407f84ee01fa05ac46f0169036605e80d882ff0e5c100807309c605fc2c3853682b3000407dc4e701f5023e0008095011e06a40ac85e4835300040da85e6826b0004081821709a606a409a807f03c506c611982f1043d06be00980150301049604783cf024905661f98314824b0f0402b4117892206ba06dc11703620492013c5d301b613642c5827f02b20ac40f98055052616f40f182d7004d056626c85d30a66162c0ac84ff09a10566314824309b2174c29983f102b215240ef410b840e042a0b4c05d07fd05460a8859f1765024610d81df00860242095c019015a05ca01bc41b04ae00da07dc34b01f5043e2e988a281db023c0878090810f137c0764083852a020c001812b010e0b540b441b1836206dc5b54117956e045c55541bb870a015a06dc4d901b501461de8050819f107c2078056806700cc06741b9899a16420dac3e907ea023a07dc4d5066e0cd407d84d500e9064605d82ba831711c402b415f8a3a01a2083c257020d037e00a800b0535033e15580ce816b122c1f3805680eb123c06f404f89aa02d42c7815f00ea10c4238848f01f6015a024c04f00920fd41ae40eb81d604aa0bdc3790cb9036622980d9080905e62bd85791835036622980d9080505de00f815f069a16a20bac2970596077a0b8c40f09be0c6203fc2c900fd059e1498054828b12340b3412f87de015a021c3f30085049e205805681a3104c068412596b206d45b1411783662ab2079c0f302cd042e2c480f5828e1902020c0ef01ea10f40204107832e1ab406a40ff8386071402a40fb87ce0d4c18a40ed8826006e200801b055d037e00d82a681b3006c07d40d180360afa067c01b01fd033600d81ba8197006c0c540c7803614d2060c01b044d02fe00d80d8814f006c0f3409f803607d2049c01b013d022600d820e80ff006c11b407180360302013c01b004d019e00d825880bb006c11a405b8036051202cc01b03a1015e00d81c880ab006c0c84051870a0dc2021c0610471010613c8106807b006c05d834d08420ccc19b84cd007a0c5c0cd822f07ce102c154403d899a0c9418a402d89ce15b200dc01b05fa0bbc13080df02f600b40ba8051008605dc03f803d06fe015c00081030036131425b817902e2108c16e84b709920f5412f8179019e032c0688092807b00b404480de805b006c17e82ef04ca019c06f80590002010c0bb817b00a201fc0168071096e13240bc817107a6015412f817500b6051c01e81270082111402e8a0d142e28441d581b904a2024e066872e80bb004c4e7857b1379016e033804302ee05ec028807f005a01c425b84c902f2037c0b883d300aa097c0ba805d002626e44e1805b1379019e02a804302ee05ec028807f1432004c4e2405d84be05d45068a171422016e1d582510f89016602a8638805b00b402b821b00b6037a016c051008605dc0bd807f096e12fc02b810b03a601640ee802d024a116202cc4b702f605d4264809280af03b402ac1ef00a301540288057001a003c4db405780a201744b6405180a20b8405340518086) (ReplayFast.packedGroup 6 0x2f32090c121002e082a06fc0df15b2001c5b841af81be2b4c0038b6881e707242d340c5818a06bc0798af4833f067c55380131549067e0048007162905160cf81b9028a07440e08c09002a2dfa0e8c4e3018d07062bb8249180d05160a281b9022607042bb8b0d002230220e0cc0700222c2a0a2c1b9028a2b940038b7e828b067c1b281c1028a06e42bb8c0700162b8a0e0c1b90aee2b8c0028b0a837306e42bd85790226306c00a828a8373067c1b2857b037207040a2c17f028907060e0800b02f106e60dc81c18af22bb20dcc005000e2bf20a2c199028906ce0d98ae700222a8a0d9c00500162c3a0d8c1b11546003455e41b1800a001c57d41a3959e001c5b2419f83260a240c9819d80260a120cdc57716fd064e0948013051505c62bc8b9a82db05e402e414589c61684209814500de045432b828d07fe32640d2415b89c21684209814501ae195c1f78159865205a20a2c06f016905061c88310807b2c5c1d88b7a8053108405d803d0bae00a209fc221165504de2bc8272810b135c162406380c60212099c4cd037104ae209821e814f08c4053408f8296023a033c15900cd00be1c2802e822b11cc0cf411389be08e2079c01702d9039e1c48170807f05f401f40c989de02d2037c4d501a201ba041c0c901062fca064c57b04e502861058b22812f15e45f340918af6020e2bc8bfc80df15bc2b88413083e07cc1ea405d980e15dc6044041800e2b1a01fc03f0082025c00981c0807f0024009803f0062020c02e80bd00dd0176018803f0082004c004808300de005c00780130012052c05d819d01ea2e0c57c80d3026e07e432282b7082607ac3e1839304ce0d6402e40838012004c00b803f010632dc05e80a0810700fc04880828143034412f40918082039c01f80410012004c0078017012e04dc322863d0f861a0c1f086a90122032405040dd844e0a7c1ae40c9863602ec0a58045099e063c061813905d604ac10d84f0814309940a580a104722bda050c0bb0296030c05680a103f204e403482b705d607941bb812b0436066c2ad82288123052c00080090026005c08980270b42104c55c837702aa0da41b3833b088a0e9c09982670122066a001c0bd000502be05781408083025c01f80dd019201040a5800f002600240ec8b77017a2bcc55780c303f202b409c80a1056e01a41758b7906ee079409582050436064c1358b7a808300fc00980090081037606e801303a9037601f801318622d1a050c1ff0465025e01f809701ba028400b800f00260024073813f017a094406480f30296177412981150c8a065c2bc820515f6075c55e41158f861a0c0a240e78026039a079c115019200040ad815915662bdc2c7835b01e5056e0a582c51701045613781590492068a079c0f30229028604b803f01760764050815a8343004c5b9415b801e004c0048af3155e0d6c08a41458752178c122831c81ef09245ff40dd80620374075c013172903762bc803100262dd2069c01300122ad204bc03f0107004c0048c2f0532010203dc21316e901be6178ab4808330bc557403f807e061c05e80408097104c2fd40458af22bea020c03f030e000e22a85d7052a020c0758002807f00c412c814b028a02ec02280dd002e004c020803f00de2c6432285a108261f0c34183770ad2099a01fc009002600041d5815b01ce09440a3816b026e19143e1803f084a319403d80d30676025c07b804b1579056e1d581a102d62e5a020c0130082056c5ca40dd80262dd458b8b7703aa0eac0d980dd16f9011612c814b0062011400b8013001203d40d88aa5163208e458d41b18296039c0b784cf033613ac2bc8b8e83372e345c28239157503d65c58ab504722e0a022c259028a052c0188017002600240a18b75162e2abc5b98b7703aa01140d980f509d62dea07ac3b1040e03d4318414584b2052c0008031031e02ec2ee81450336005c007801300120744129826d15de2c6455280a106b616540d8805284a72e141298aba84db05bc07341d18636050c24c8b17168e2dec557835b0b2a081c1bb863b0c12178a0cdc14504b2052c2ee80bb002e004c0cd81d104da05bc58d8159163109b60008b8501f62e320e8c001169203ec137419b8002050c07d8b72828b09640a585dd017600c40a28013163a2d345c981d116e9051600b8013171605645c14035966600c401a406f96262c5c09b8b1e8083004c58e40298052066c210844f080201bc020866b05d60512033c4d500cd096612c85790026005c0438b8682df0ec40b74261974e04dc60e4259802e004c0438b7084a7104c2c7416b828e05aa0adc25300262e445a681370d5a056a0e8c3b502dd06662758c5e82af15e458740358af22cf2018c1d108a2055c05f8373017a0e34018803516a600545d64031817e07440a584cf006213cc2288181031e0464278403582ae02fc2288375074e0dcc1c680bb0302074412c8035164a2eec5cf814702d62f3201ac1d102ae060405f845106e60e3412c814b099e00c400a833d03322c5401a8b6484b32d7c00a8bc882af07440ab823788a2052c1988375046e0e241ff805b062d06060a580c1099d055e0b68180811307f402a808902ad03ce05680f281bb095c20d80dc83a3096413080bf03a204fe00b813e84cb15e45c341b180c206c2130c259017e07440ec425f985e)))) (q (q (ReplayFast.packedGroup 6 0x60c026800280cb01bc1a0405980ca028a02ac4cd0826015420083ff063202f423784590962069202ac413099a04ac03381a4807b008c07f81a7007a02340398202807b096c072805900a900ce01e8215014a0a4c15681310352174c019403d842a0294149808900d604c40d485d30572163401e82c08067008c07f81a7006606da039c0230422074a038c4ed18bd018e007801315f9018610a82ad03be078c01181f100c20a5c175855f01720b340318c9480c308540ef81e3023a048c1bf806106e501be011821d09da148408c83cb012a047c25481b480d70a0c13d82c080b308440574057815a0402028c24d0b2500de29c8036807b09f40ed8059047e043a001c21503be02941498023000602fc19880bb008605ca01bc001000a08b201ac0e1046d00060008034805300a4000c269007a00dc04380210176052c0008003049e061c5df8b61174200340038b03159607e40358bd900ae2c9c028816b17b9015e061824f1742000c0568139056e01a4175837703ca05cc1028215176a09440cb863d08261aa42c7855b17ad00f601e802100ad01b60e38b5880d707e41cb81ff01e203f4036405781b600be01884df082603340738155005e09c42268057087e04ca033c4350265019601180a5042a07740ef82ad01b213a414b82eb05da02e416681db0406018e056837e80a30ea41da8b26809f13a4268403d825a2eea01bc1ad177500d60d58bc280630e2c2d0402d977e2ec4018828880570e342d0401f815a0804039807900ca0e641598ca6800b007c00280bb18810096008800d16e1001600f8025005a013c0158035006e00146034037802a2df201ac04f003e00ac012802d006a001607d8113007a001201ac01f009e00b40158263032a00dc06f8035003e02640318093029603dc1cf81cb048e09245d18c03180a300412b85cf0ac22292027c02d0082044c0ae8142806f09245f4402d8af201440168085003e00940c78037022600f40d84037831e007c0128037036600f665b81f702960624027818c806f007c0e2814b006e09240e0403783ee02b40af4035807a00da016c579006a00b409e403580a215e409e8113006a00fc0d140518af2007c035802b003e009402880fb00c606ba01bc01f004a0f1c0fd82d10412079c01b405181220144033406b8af2007c0358bb702a2044c0048ad4806f113426680d901da031c01b83f3074900f600f8025078e042401e406b89de027201ac08b0069019e1248bf480a3138c20980b501ae195c1a38158806f007c01283c700a201bc1048037089a02da01ac01f0226137c05a8035010200e419283290b4208bc64c845900e212341cb808e809f029c2e0403d86e208243068387089a070c05b841d021900d601a801f004a0f1c10481e706e2030422680ed07e6070c20e840d06660d3c21f80b70c1a04ca01ac1fb003f007c01a81ed071a08dc0594035849205b40c0801f815600d400f84e318b6007c0ad8034803f007c01e8c19002a2e5201ec249003e15e45ff403580ce00f401a81ed071a08dc08d403580ce01f400f803d019200d201ec067009e00f40f68031016500f601e801f17ba007c035803d809e019c01f803d03da02ce1c58389005a01c2037c1ed019e01441a6823502960c5c1e18126807b013c00f803d182a00fc00f80b2807b019c0cc806700de019c0cc804f00ce007c01e8421032100f601f803d030e022e05e808189be02d420982bb0256107420f832900ae05040d2403d807e022c184831b028e00f420b8081099a002400980f4810300fc10c857701f100f612b818f020e0354103861b0c8600f203ec19900dd01ae2bc8bbe809f019c03e804f019e07b41c6806b046e038a027c07d00ce007c5fd80c9009e2ba40038b9480fb019c03e80cf03da0e3411b806b026d01c626f80b5082600e41a481a480d701ac04083c300e10326064806680fb007c025807c806b2cf401a8577167d019e08580670512042c03381450aee005c6034145802e3022085c0670252019c00b817881f3002457540db977e15ec5ef40b38af6307a055c01f01470a3c2bd8579183d022e5d4857b1749019e0c0804b003e019a03ec57917d900d601a8b2c80cf054401f8b61002a2f2a025c14b18ed00f65fc8c1304c22f6a014cbe30aee2f9200fc1450372022c014801f000b0014003800d15410016557800515e500a60458145037200a401e8b47000e044c560403d8372022c0eb804109c6316c0a281b900ce022c0eb80c90082012c0bf803d000e2b7c56e8ad115522b8403e8ac2807b00f45aa404180822abc0048b5a8083004c020403d962e2df45bd8b67007a042a045c1b90116138c62d81450372022c1b2815a811705140dc80290116075c0e480a30026001c55f40a3968600fc5a2408b828a06e4051801f0af206c200fc029003e0d34107840b00a605dc01480b305f608f4055808a814706e40e88145037200a40ea826303ae06640cf802900ce012c0c380a302de0782051c255033e028c0c3814702de036c3d582d901f205842e2416f8026001c566816f1589075e08981b883ab05140dc81c980ce03220dcc1b903920054008815d032a2bca0e4c1b916e2004c0068bbb032a2c220dcc1b9039200540088044839306e42bc81c1961e00345c341b9832a053e2bc813d827a005c0a7413d827a) (q (ReplayFast.packedGroup 5 0x5418484e100560a2a00cc01500220c245be800b09c200ac0cd40158022002c270801516e200ac01e40118016138400a802b002200340194011800a004200ac00b046e00ba008c00b031e00a4025801500b9002e049801b00f6065400280490016006c022857900222e1a005c01b16f2013401280050016037c0fb80768017006c5b98b7116ee05ec58b801900162aba012c025009b0654027403182d2124c092402d830a162a00fc0ad009a0414018801f039e00642d08413022a00b40b180688037065400d4031848600c200cc243020a02b400c801f03d20374029401b801a0054028801b02ad0146012801b89c2024c00d404f89c2006e209801a809b0734125404989c2021c2d084130176054c024831680570cc422884cf06ea198408885c300560ffc2dd8551022d012e02584d708a208dc2ee83310cc2044401581f507fd012e228827106ea04442dd855109e209c200dc005062e0c6400d815307de151c05d83a105860ffa012c02515e600545844027800a009c20980870b420c5c05d823702a601261f7854707420b0c1174037896210cc22c822e806715ec2bc8b108063006402b402d89c20142000c0010061000e001800e805711c4074401d803a0282010c4df029200ca00ec005045a0074010824f025200aa010c02b004208ea015c00f005a0086021801d829e04ea007c01d001e00042768270801f004c0078b17001e048401b800f0026007403880211641003e009801700922dc40248013001e0074579802b00862dd2024c14f003a00dc021c3ab0077137c20985a103de0c5a01bc0670026005c01b803b007b15ec5c4403b805615ec03140378026005c1278264806b02f40434029849e00ba011c2170152040c269807f03c5007600e804b03422ef200ec023009615e400e4023800a08aa00ec013171d000e00180290682052c01a803700860d9405e80bb000a008c01e804f042a078c0fe8293027205cc07f801d016209e402484b102ca0f4401d403d80520d0401e80368087009c01ec0bd042a078c15681df052600f201bc341005206a410a80bb017a008c0f1829302e6077c02180f30296001418c859508160fd41b04029800a064c01b809b032606740144037982215dc607403380aa133a018c03717a5000e00180330006028c032803108a2088c1ba4031868200c403080c4806b13b42674003800a01640018035017a04d4026806b042a077c15680a50526002401e8ada80d7001402c8003026a0134033c57901d501360008bd0806b00d402c8003185e034a01ac0590482000e0028451006a02fc198850106ea198405d83c901de12e420683a507fe) (ReplayFast.packedGroup 4 0x5d2001c087000e002420980d1000a05542d0800f0006004e1f784df019606f41b0860500be00b2007c41302aa02f40078009097200da007c009005d003605d8086800f00640048b6f001a001c56b400d803200245b7841317e600740068b068013006426f80d1049e002404385a10176004c00780170449003e0078605037e06f400a40178032002400980170826137c002804317d6007401340138826137c18b835506b205a404380bb01a20014211801b0926123c023400980360654001806d002600245564019803e009426f8005001600fc00085dd0032104c2d0831707de0af41b0843307fe16e43324025800a002c01f80010032137c20980d10036168418b81f9015a0e4c1ac80310315007e00f801302e22dfa00fc00b178e002c04b401d89be0c5c1aa83590b420ddc0688a61025e08940fc801f000a007200fc33b003e05a420b805b0926011c2b2813e803f00145b7865d002604fc00f8bb8803b15e45fb401b8296009a00bc01b001e06f400b401b827e0066005803f0039005e106809f0522059a00ac14d02010046002817d0006004400a8bed17de2fac00183a90076054200ac17d000615e40098b6c802300a4008817d0006005c5f4401182fa000c008824f012100460be80030af2005c5fa400b832a024c00580110032))) (q (ReplayFast.packedGroup 2 0x40498115074206ec312400f886600e2006c005001a108a005c007000616ac06880230105001e00185ab09be104c0058149005e0084007803905760c6415e80bd000d003e005814909be104c1468035000616ac0178021000e1682005c413031e00242c7800b000615ec020400989be001412e40078baa) (q (ReplayFast.packedGroup 1 0xe415d822f063202f42378011006e00040098093022a002403a858b0a1a1892006c5a10016001c00185ab09be104c002800f001a12bc25980390022) (ReplayFast.packedGroup 0 0xdc80030b56137c20980d1000a001c0058029001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22560 : (runProg 6 (evenMask 217) (s22560,get4 s22560 0) p22560).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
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
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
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
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h57 h69 h74 h85 h89 h105 h117 h122 h123
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s22560 := ⟨⟨⟨⟨⟨⟨(R u65 Z25 65),Z5307,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1140,Z6328,Z1140,Z1140⟩,⟨(R (R u105 (R Z2133 u97 97) 105) u121 121),(R Z7691 u89 89),(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R u105 (R Z2133 u97 97) 105) u121 121)⟩,Z3335⟩,⟨⟨Z333,Z5581,Z333,Z333⟩,⟨(R u96 Z1456 96),(R Z6624 u123 123),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2408 48),Z3663⟩,⟨⟨(R Z612 u74 74),Z5811,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1655 96),Z6949,(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2660,Z4775⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z6084,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1948,(R Z7248 u74 74),Z1948,Z1948⟩,(R u122 Z2988 122),Z5140⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5370,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u32 Z1209 32),Z6398,(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u105 Z2230 105),Z3432⟩,⟨⟨Z365,Z5669,Z365,Z365⟩,⟨(R u32 Z1531 32),(R Z6720 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u48 Z2461 48),Z3762⟩,⟨⟨Z660,Z5859,Z660,Z660⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7049 u74 74),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2754,Z4910⟩,⟨⟨Z972,Z6136,Z972,Z972⟩,⟨Z1974,Z7312,Z1974,Z1974⟩,Z3018,Z5185⟩⟩,⟨⟨⟨Z184,Z5410,Z184,Z184⟩,⟨Z1255,(R Z6498 u89 89),Z1255,Z1255⟩,(R u112 Z2286 112),Z3501⟩,⟨⟨Z471,Z5704,Z471,Z471⟩,⟨(R u32 Z1576 32),(R Z6768 u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2481 112),Z3859⟩,⟨⟨(R Z720 u74 74),Z5954,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1828,(R Z7172 u123 123),Z1828,Z1828⟩,Z2807,Z5058⟩,⟨⟨Z1019,(R Z6194 u74 74),Z1019,Z1019⟩,⟨Z2013,(R Z7516 u89 89),Z2013,Z2013⟩,(R Z3155 u117 117),Z5242⟩⟩,⟨⟨⟨Z289,Z5524,Z289,Z289⟩,⟨(R (R Z1409 u89 89) u123 123),Z6556,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,(R u48 Z2352 48),Z3572⟩,⟨⟨Z547,Z5749,Z547,Z547⟩,⟨(R u32 Z1632 32),(R Z6835 u89 89),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u122 (R u113 Z2557 113) 122),Z3881⟩,⟨⟨Z771,Z6026,Z771,Z771⟩,⟨Z1869,(R Z7207 u74 74),Z1869,Z1869⟩,Z2841,Z5083⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z6270,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2047 48),(R Z7555 u123 123),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z3260 u123 123),Z5267⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z5318,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1168,Z6346,Z1168,Z1168⟩,⟨(R Z2162 u58 58),(R Z7696 u89 89),(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3384⟩,⟨⟨Z344,Z5597,Z344,Z344⟩,⟨Z1472,(R Z6668 u123 123),Z1472,Z1472⟩,(R u112 Z2428 112),Z3675⟩,⟨⟨Z618,Z5815,Z618,Z618⟩,⟨Z1712,(R Z6982 u89 89),Z1712,Z1712⟩,Z2672,Z4843⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z6100,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1955,(R Z7256 u74 74),Z1955,Z1955⟩,(R u122 Z2992 122),Z5145⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5376,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u32 Z1218 32),Z6416,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2255 48),Z3437⟩,⟨⟨Z378,Z5679,Z378,Z378⟩,⟨(R u32 Z1535 32),(R Z6737 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2467 48),Z3810⟩,⟨⟨(R Z668 u69 69),Z5866,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1799,(R Z7093 u123 123),Z1799,Z1799⟩,Z2776,Z4929⟩,⟨⟨(R Z985 u81 81),Z6152,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1989,Z7376,Z1989,Z1989⟩,(R Z3103 u123 123),Z5192⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5414,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z1333 u58 58),(R Z6512 u89 89),(R Z1333 u58 58),(R Z1333 u58 58)⟩,(R u105 Z2326 105),Z3509⟩,⟨⟨Z512,Z5712,Z512,Z512⟩,⟨(R u96 Z1599 96),Z6796,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2485 112),Z3863⟩,⟨⟨Z736,(R Z5964 u74 74),Z736,Z736⟩,⟨Z1846,(R Z7178 u74 74),Z1846,Z1846⟩,Z2820,Z5062⟩,⟨⟨Z1025,(R Z6216 u74 74),Z1025,Z1025⟩,⟨Z2018,Z7522,Z2018,Z2018⟩,(R Z3179 u58 58),Z5252⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5543,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1420 32),Z6568,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2363 48),Z3614⟩,⟨⟨Z554,Z5753,Z554,Z554⟩,⟨(R u32 Z1642 32),(R Z6861 u123 123),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u113 Z2605 113),Z3885⟩,⟨⟨Z775,Z6040,Z775,Z775⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z7217 u74 74),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z2866,Z5100⟩,⟨⟨(R Z1116 u21 21),Z6278,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u112 Z2061 112),(R Z7578 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u48 (R u32 Z3274 32) 48),Z5284⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z5353,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1180,(R Z6358 u89 89),Z1180,Z1180⟩,⟨(R u122 (R u105 Z2168 105) 122),(R Z7704 u89 89),(R u122 (R u105 Z2168 105) 122),(R u122 (R u105 Z2168 105) 122)⟩,Z3393⟩,⟨⟨(R Z349 u69 69),Z5652,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1501 85),(R Z6684 u123 123),(R u85 Z1501 85),(R u85 Z1501 85)⟩,(R u112 Z2433 112),Z3708⟩,⟨⟨Z634,Z5827,Z634,Z634⟩,⟨(R Z1759 u97 97),(R Z7036 u123 123),(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2676,Z4863⟩,⟨⟨Z941,Z6112,Z941,Z941⟩,⟨Z1962,(R Z7266 u74 74),Z1962,Z1962⟩,(R u122 (R Z2996 u121 121) 122),Z5156⟩⟩,⟨⟨⟨Z158,Z5389,Z158,Z158⟩,⟨(R u96 Z1232 96),Z6430,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2269 112),Z3454⟩,⟨⟨Z386,Z5686,Z386,Z386⟩,⟨(R u96 Z1556 96),(R Z6754 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2473 112),Z3827⟩,⟨⟨Z677,Z5870,Z677,Z677⟩,⟨Z1809,(R Z7119 u89 89),Z1809,Z1809⟩,(R Z2781 u117 117),Z4996⟩,⟨⟨Z992,Z6166,Z992,Z992⟩,⟨Z1993,(R Z7490 u89 89),Z1993,Z1993⟩,Z3109,Z5211⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5453,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1374,(R Z6520 u89 89),Z1374,Z1374⟩,(R u105 Z2338 105),Z3528⟩,⟨⟨Z531,Z5727,Z531,Z531⟩,⟨(R u96 Z1603 96),(R Z6807 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u113 Z2549 113),Z3873⟩,⟨⟨Z740,Z5992,Z740,Z740⟩,⟨Z1854,(R (R Z7186 u74 74) u123 123),Z1854,Z1854⟩,Z2830,Z5066⟩,⟨⟨Z1036,Z6236,Z1036,Z1036⟩,⟨Z2024,Z7531,Z2024,Z2024⟩,(R Z3184 u58 58),Z5258⟩⟩,⟨⟨⟨Z300,Z5558,Z300,Z300⟩,⟨(R u32 Z1431 32),Z6586,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2385 112),Z3618⟩,⟨⟨Z561,Z5767,Z561,Z561⟩,⟨(R u96 Z1647 96),(R Z6903 u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R Z2626 u123 123),Z4757⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6050,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R Z7238 u74 74) u89 89),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,Z2890,Z5116⟩,⟨⟨(R u85 Z1124 85),Z6290,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u112 Z2070 112),(R (R Z7586 u89 89) u123 123),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u112 (R u96 Z3300 96) 112),Z5289⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5362,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1188 85),Z6370,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2208,(R Z7746 u123 123),Z2208,Z2208⟩,Z3399⟩,⟨⟨Z354,Z5661,Z354,Z354⟩,⟨(R u32 Z1520 32),Z6698,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2437 112),Z3758⟩,⟨⟨Z651,Z5837,Z651,Z651⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z7043 u74 74),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,Z2734,Z4882⟩,⟨⟨Z967,(R Z6128 u89 89),Z967,Z967⟩,⟨Z1970,(R (R Z7285 u74 74) u123 123),Z1970,Z1970⟩,(R u57 Z3003 57),Z5173⟩⟩,⟨⟨⟨Z173,Z5396,Z173,Z173⟩,⟨(R u96 Z1241 96),(R Z6444 u123 123),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2279 112),Z3465⟩,⟨⟨(R u65 Z443 65),Z5697,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1560 96),(R Z6759 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2477 112),Z3831⟩,⟨⟨Z689,Z5883,Z689,Z689⟩,⟨(R Z1817 u97 97),(R Z7127 u89 89),(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2787,Z5030⟩,⟨⟨Z1014,(R Z6182 u74 74),Z1014,Z1014⟩,⟨Z1999,Z7500,Z1999,Z1999⟩,Z3141,Z5224⟩⟩,⟨⟨⟨Z262,Z5479,Z262,Z262⟩,⟨Z1385,Z6538,Z1385,Z1385⟩,Z2345,Z3536⟩,⟨⟨Z541,Z5745,Z541,Z541⟩,⟨(R u96 Z1608 96),(R Z6829 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u122 (R u113 Z2553 113) 122),Z3877⟩,⟨⟨Z747,Z6014,Z747,Z747⟩,⟨Z1859,(R Z7202 u74 74),Z1859,Z1859⟩,(R Z2834 u117 117),Z5070⟩,⟨⟨Z1040,(R Z6252 u89 89),Z1040,Z1040⟩,⟨(R u48 Z2038 48),Z7541,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3222,Z5263⟩⟩,⟨⟨⟨Z320,Z5564,Z320,Z320⟩,⟨(R u96 Z1445 96),Z6600,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2403 48),Z3645⟩,⟨⟨Z567,Z5785,Z567,Z567⟩,⟨(R u96 Z1651 96),(R Z6909 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2647,Z4769⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6062,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1930,(R (R Z7243 u74 74) u89 89),Z1930,Z1930⟩,(R u57 (R u49 Z2908 49) 57),Z5133⟩,⟨⟨(R u85 Z1128 85),(R Z6308 u89 89),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u105 Z2113 105),Z7608,(R u105 Z2113 105),(R u105 Z2113 105)⟩,Z3320,Z5303⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),Z5308,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,⟨Z1147,Z6332,Z1147,Z1147⟩,⟨(R (R u105 (R Z2134 u97 97) 105) u121 121),(R Z7692 u89 89),(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R u105 (R Z2134 u97 97) 105) u121 121)⟩,Z3337⟩,⟨⟨Z334,Z5583,Z334,Z334⟩,⟨(R u96 Z1457 96),Z6628,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2409 48),Z3668⟩,⟨⟨(R Z614 u74 74),Z5812,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1656 96),Z6951,(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2664,Z4778⟩,⟨⟨Z920,(R Z6094 u123 123),Z920,Z920⟩,⟨Z1950,(R Z7249 u74 74),Z1950,Z1950⟩,(R u122 Z2989 122),Z5141⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5371,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u32 Z1210 32),Z6400,(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R Z2240 u123 123),Z3433⟩,⟨⟨Z366,Z5671,Z366,Z366⟩,⟨(R u32 Z1532 32),(R Z6729 u123 123),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2462 48),Z3763⟩,⟨⟨Z663,Z5862,Z663,Z663⟩,⟨Z1796,(R Z7084 u89 89),Z1796,Z1796⟩,(R (R Z2757 u50 50) u53 53),Z4915⟩,⟨⟨Z980,Z6140,Z980,Z980⟩,⟨Z1975,(R Z7343 u89 89),Z1975,Z1975⟩,(R Z3075 u58 58),Z5186⟩⟩,⟨⟨⟨Z185,Z5411,Z185,Z185⟩,⟨(R (R Z1275 u9 9) u17 17),(R Z6500 u89 89),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,(R u112 Z2287 112),Z3503⟩,⟨⟨Z472,Z5705,Z472,Z472⟩,⟨(R u32 Z1578 32),(R Z6782 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2482 112),Z3860⟩,⟨⟨Z721,Z5956,Z721,Z721⟩,⟨Z1834,(R Z7174 u74 74),Z1834,Z1834⟩,(R (R Z2810 u51 51) u53 53),Z5059⟩,⟨⟨Z1021,(R Z6198 u74 74),Z1021,Z1021⟩,⟨Z2014,(R Z7518 u89 89),Z2014,Z2014⟩,(R (R Z3156 u117 117) u121 121),Z5249⟩⟩,⟨⟨⟨Z293,Z5526,Z293,Z293⟩,⟨(R (R Z1410 u89 89) u123 123),(R Z6562 u123 123),(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,(R u48 Z2360 48),Z3579⟩,⟨⟨Z548,Z5750,Z548,Z548⟩,⟨(R u32 Z1633 32),(R (R Z6837 u89 89) u123 123),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u113 Z2558 113),Z3882⟩,⟨⟨Z772,Z6030,Z772,Z772⟩,⟨Z1870,(R Z7209 u74 74),Z1870,Z1870⟩,Z2862,Z5087⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z6272,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2048 48),(R Z7562 u123 123),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3261,Z5272⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z5330,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1173,Z6348,Z1173,Z1173⟩,⟨(R u105 Z2164 105),(R Z7697 u89 89),(R u105 Z2164 105),(R u105 Z2164 105)⟩,Z3385⟩,⟨⟨Z345,Z5603,Z345,Z345⟩,⟨Z1482,Z6670,Z1482,Z1482⟩,(R u112 Z2429 112),Z3677⟩,⟨⟨Z621,Z5816,Z621,Z621⟩,⟨Z1749,(R (R Z6990 u89 89) u123 123),Z1749,Z1749⟩,Z2673,Z4846⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R Z6102 u74 74),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1956,(R Z7257 u74 74),Z1956,Z1956⟩,(R u122 (R Z2993 u121 121) 122),Z5146⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5377,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u32 Z1219 32),Z6420,(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2259 48),Z3439⟩,⟨⟨Z379,Z5681,Z379,Z379⟩,⟨(R u96 Z1546 96),(R Z6750 u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2468 48),Z3821⟩,⟨⟨(R Z670 u69 69),Z5867,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1800,(R Z7096 u89 89),Z1800,Z1800⟩,Z2777,Z4931⟩,⟨⟨(R Z986 u81 81),Z6156,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1990,(R Z7400 u89 89),Z1990,Z1990⟩,Z3105,Z5196⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5415,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u122 Z1348 122),(R Z6514 u89 89),(R u122 Z1348 122),(R u122 Z1348 122)⟩,(R u105 Z2327 105),Z3510⟩,⟨⟨Z518,Z5713,Z518,Z518⟩,⟨(R u96 Z1600 96),Z6798,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2487 112),Z3864⟩,⟨⟨Z737,Z5968,Z737,Z737⟩,⟨Z1847,(R Z7179 u74 74),Z1847,Z1847⟩,Z2821,Z5063⟩,⟨⟨Z1027,(R Z6220 u74 74),Z1027,Z1027⟩,⟨Z2019,Z7523,Z2019,Z2019⟩,(R Z3180 u58 58),Z5253⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5547,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1425 32),Z6570,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2364 48),Z3615⟩,⟨⟨Z556,Z5760,Z556,Z556⟩,⟨(R u96 Z1644 96),Z6862,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u113 Z2613 113),Z3886⟩,⟨⟨Z777,Z6044,Z777,Z777⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z7221 u74 74),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z2867,Z5101⟩,⟨⟨(R Z1119 u21 21),Z6280,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u112 Z2064 112),(R Z7579 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u48 (R u32 Z3280 32) 48),Z5286⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z5357,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R u85 Z1185 85),(R Z6360 u89 89),(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u122 (R u105 Z2170 105) 122),(R Z7708 u89 89),(R u122 (R u105 Z2170 105) 122),(R u122 (R u105 Z2170 105) 122)⟩,Z3394⟩,⟨⟨(R Z350 u69 69),Z5657,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1507 85),Z6686,(R u85 Z1507 85),(R u85 Z1507 85)⟩,(R u112 Z2434 112),Z3710⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5832,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z7037 u74 74),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,Z2678,Z4865⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6114,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1963,(R Z7268 u74 74),Z1963,Z1963⟩,(R u122 (R Z2997 u121 121) 122),Z5160⟩⟩,⟨⟨⟨Z159,Z5391,Z159,Z159⟩,⟨(R u96 Z1235 96),Z6432,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 Z2273 112),Z3456⟩,⟨⟨Z403,Z5692,Z403,Z403⟩,⟨(R u96 Z1557 96),(R Z6755 u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2474 112),Z3828⟩,⟨⟨Z678,Z5871,Z678,Z678⟩,⟨(R Z1813 u97 97),(R Z7120 u89 89),(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R Z2782 u117 117),Z5001⟩,⟨⟨Z993,Z6168,Z993,Z993⟩,⟨Z1994,Z7491,Z1994,Z1994⟩,Z3115,Z5213⟩⟩,⟨⟨⟨Z247,Z5459,Z247,Z247⟩,⟨Z1375,(R (R Z6528 u89 89) u123 123),Z1375,Z1375⟩,(R u105 Z2339 105),Z3531⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5733,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1604 96),Z6808,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u122 (R u113 Z2550 113) 122),Z3874⟩,⟨⟨Z742,Z5996,Z742,Z742⟩,⟨Z1856,(R Z7188 u74 74),Z1856,Z1856⟩,Z2831,Z5067⟩,⟨⟨Z1037,Z6240,Z1037,Z1037⟩,⟨Z2025,Z7535,Z2025,Z2025⟩,(R u122 Z3189 122),Z5259⟩⟩,⟨⟨⟨Z308,Z5560,Z308,Z308⟩,⟨(R u32 Z1432 32),Z6588,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2388 112),Z3619⟩,⟨⟨Z562,Z5775,Z562,Z562⟩,⟨(R u96 Z1648 96),(R (R Z6906 u74 74) u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2628,Z4763⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6052,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R Z7239 u74 74) u89 89),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,Z2891,Z5122⟩,⟨⟨(R u85 Z1125 85),Z6292,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u112 Z2071 112),(R Z7587 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u112 (R u96 Z3306 96) 112),Z5291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z5363,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1190 85),Z6380,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2209,(R Z7768 u123 123),Z2209,Z2209⟩,Z3427⟩,⟨⟨Z356,Z5662,Z356,Z356⟩,⟨(R u32 Z1521 32),Z6700,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u48 Z2456 48),Z3759⟩,⟨⟨Z654,Z5849,Z654,Z654⟩,⟨Z1765,(R Z7044 u74 74),Z1765,Z1765⟩,Z2748,Z4900⟩,⟨⟨Z968,Z6130,Z968,Z968⟩,⟨Z1971,(R (R Z7292 u74 74) u123 123),Z1971,Z1971⟩,Z3005,Z5178⟩⟩,⟨⟨⟨Z174,Z5404,Z174,Z174⟩,⟨(R u96 Z1242 96),Z6448,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2280 112),Z3488⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z5700,(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,⟨(R u32 Z1573 32),(R Z6760 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2478 112),Z3832⟩,⟨⟨Z694,(R Z5887 u74 74),Z694,Z694⟩,⟨Z1818,(R Z7135 u123 123),Z1818,Z1818⟩,Z2795,Z5053⟩,⟨⟨Z1015,(R Z6184 u74 74),Z1015,Z1015⟩,⟨Z2002,(R Z7512 u89 89),Z2002,Z2002⟩,(R (R Z3152 u117 117) u121 121),Z5227⟩⟩,⟨⟨⟨Z263,Z5480,Z263,Z263⟩,⟨Z1394,Z6548,Z1394,Z1394⟩,(R u48 Z2349 48),Z3555⟩,⟨⟨Z542,Z5746,Z542,Z542⟩,⟨(R u32 Z1627 32),(R Z6831 u89 89),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u113 Z2554 113),Z3878⟩,⟨⟨Z748,Z6016,Z748,Z748⟩,⟨Z1860,(R (R Z7204 u74 74) u89 89),Z1860,Z1860⟩,(R Z2835 u117 117),Z5071⟩,⟨⟨Z1041,Z6258,Z1041,Z1041⟩,⟨(R u48 Z2039 48),Z7542,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3228,Z5264⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5565,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1446 96),Z6614,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2404 48),Z3649⟩,⟨⟨Z588,Z5787,Z588,Z588⟩,⟨(R u96 Z1652 96),(R (R Z6915 u74 74) u123 123),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2648,Z4772⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6064,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1931,(R (R Z7244 u74 74) u89 89),Z1931,Z1931⟩,(R u57 (R u49 Z2911 49) 57),Z5137⟩,⟨⟨(R u85 Z1129 85),Z6310,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u105 Z2116 105),(R Z7610 u123 123),(R u105 Z2116 105),(R u105 Z2116 105)⟩,Z3328,Z5304⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z5309,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1148,(R Z6342 u123 123),Z1148,Z1148⟩,⟨(R (R u105 (R Z2135 u97 97) 105) u121 121),(R Z7693 u89 89),(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R u105 (R Z2135 u97 97) 105) u121 121)⟩,Z3339⟩,⟨⟨Z336,Z5585,Z336,Z336⟩,⟨(R u96 Z1458 96),Z6656,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2410 48),Z3670⟩,⟨⟨Z616,Z5813,Z616,Z616⟩,⟨(R u96 Z1657 96),(R Z6957 u123 123),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2670,Z4779⟩,⟨⟨Z922,(R Z6096 u123 123),Z922,Z922⟩,⟨Z1951,(R Z7253 u74 74),Z1951,Z1951⟩,(R u122 Z2990 122),Z5143⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5372,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1215 32),(R Z6408 u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2248 48),Z3434⟩,⟨⟨Z374,Z5676,Z374,Z374⟩,⟨(R u32 Z1533 32),(R Z6731 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2465 48),Z3764⟩,⟨⟨(R Z665 u69 69),Z5864,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1797,Z7085,Z1797,Z1797⟩,Z2774,Z4916⟩,⟨⟨Z981,Z6146,Z981,Z981⟩,⟨Z1976,(R Z7345 u89 89),Z1976,Z1976⟩,Z3077,Z5189⟩⟩,⟨⟨⟨Z186,Z5412,Z186,Z186⟩,⟨Z1307,(R Z6504 u89 89),Z1307,Z1307⟩,Z2295,Z3505⟩,⟨⟨Z475,Z5706,Z475,Z475⟩,⟨(R u32 Z1580 32),Z6793,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2483 112),Z3861⟩,⟨⟨(R Z723 u74 74),Z5960,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1844,(R Z7175 u74 74),Z1844,Z1844⟩,Z2818,Z5060⟩,⟨⟨Z1023,(R Z6202 u74 74),Z1023,Z1023⟩,⟨Z2015,(R (R Z7520 u89 89) u123 123),Z2015,Z2015⟩,(R (R Z3157 u117 117) u121 121),Z5250⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5529,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1411 u123 123),(R Z6564 u123 123),(R Z1411 u123 123),(R Z1411 u123 123)⟩,(R u48 Z2361 48),Z3589⟩,⟨⟨Z550,Z5751,Z550,Z550⟩,⟨(R u32 Z1636 32),(R Z6838 u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u113 Z2602 113),Z3883⟩,⟨⟨Z773,(R Z6034 u74 74),Z773,Z773⟩,⟨Z1871,(R (R Z7213 u74 74) u123 123),Z1871,Z1871⟩,Z2864,Z5091⟩,⟨⟨Z1095,Z6274,Z1095,Z1095⟩,⟨(R u48 Z2050 48),Z7563,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3262 u123 123),Z5274⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z5336,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R u85 Z1175 85),Z6350,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u122 (R u105 Z2165 105) 122),(R Z7701 u89 89),(R u122 (R u105 Z2165 105) 122),(R u122 (R u105 Z2165 105) 122)⟩,Z3388⟩,⟨⟨(R Z347 u69 69),Z5624,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1485,Z6672,Z1485,Z1485⟩,(R u112 Z2431 112),Z3680⟩,⟨⟨Z622,Z5824,Z622,Z622⟩,⟨Z1750,(R Z6991 u89 89),Z1750,Z1750⟩,Z2674,Z4848⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R Z6104 u74 74),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1957,(R Z7261 u74 74),Z1957,Z1957⟩,(R u122 (R Z2994 u121 121) 122),Z5147⟩⟩,⟨⟨⟨Z141,Z5381,Z141,Z141⟩,⟨(R u32 Z1221 32),Z6426,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2260 48),Z3443⟩,⟨⟨Z380,Z5683,Z380,Z380⟩,⟨(R u96 Z1547 96),(R Z6751 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u48 Z2471 48),Z3823⟩,⟨⟨Z671,Z5868,Z671,Z671⟩,⟨Z1801,Z7099,Z1801,Z1801⟩,Z2778,Z4932⟩,⟨⟨(R Z988 u81 81),(R Z6162 u123 123),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1991,Z7401,Z1991,Z1991⟩,(R u57 Z3106 57),Z5197⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5416,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u122 Z1351 122),(R Z6516 u89 89),(R u122 Z1351 122),(R u122 Z1351 122)⟩,(R u105 Z2332 105),Z3512⟩,⟨⟨Z519,Z5720,Z519,Z519⟩,⟨(R u96 Z1601 96),Z6802,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u113 Z2506 113),Z3866⟩,⟨⟨Z738,(R Z5986 u89 89),Z738,Z738⟩,⟨Z1848,(R Z7180 u74 74),Z1848,Z1848⟩,Z2822,Z5064⟩,⟨⟨Z1029,(R (R Z6226 u74 74) u123 123),Z1029,Z1029⟩,⟨Z2022,(R Z7529 u123 123),Z2022,Z2022⟩,(R Z3181 u58 58),Z5255⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5548,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1426 32),Z6572,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2375 112),Z3616⟩,⟨⟨Z559,Z5764,Z559,Z559⟩,⟨(R u96 Z1645 96),(R Z6883 u123 123),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2614 113),Z4745⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6046,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1899,(R (R Z7225 u74 74) u123 123),Z1899,Z1899⟩,Z2887,Z5104⟩,⟨⟨Z1121,(R Z6286 u123 123),Z1121,Z1121⟩,⟨(R u112 Z2065 112),(R Z7580 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u48 (R u32 Z3283 32) 48),Z5287⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z5359,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u85 Z1186 85),Z6362,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u122 Z2176 122),(R (R Z7710 u89 89) u123 123),(R u122 Z2176 122),(R u122 Z2176 122)⟩,Z3395⟩,⟨⟨(R Z352 u69 69),Z5658,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1512 85),Z6688,(R u85 Z1512 85),(R u85 Z1512 85)⟩,(R u112 Z2435 112),Z3715⟩,⟨⟨Z647,Z5834,Z647,Z647⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z7039 u74 74),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,Z2679,Z4875⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6118,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1968,(R (R Z7270 u74 74) u123 123),Z1968,Z1968⟩,(R u122 Z2998 122),Z5164⟩⟩,⟨⟨⟨Z160,Z5393,Z160,Z160⟩,⟨(R u96 Z1236 96),Z6434,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2274 112),Z3460⟩,⟨⟨Z404,Z5694,Z404,Z404⟩,⟨(R u96 Z1558 96),(R Z6756 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2475 112),Z3829⟩,⟨⟨Z679,Z5872,Z679,Z679⟩,⟨(R Z1814 u97 97),(R Z7124 u89 89),(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R Z2784 u117 117),Z5007⟩,⟨⟨Z999,(R Z6172 u74 74),Z999,Z999⟩,⟨Z1996,Z7493,Z1996,Z1996⟩,(R u57 Z3118 57),Z5217⟩⟩,⟨⟨⟨(R u2 Z258 2),Z5477,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨Z1376,(R Z6532 u89 89),Z1376,Z1376⟩,(R u105 Z2340 105),Z3533⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5743,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1606 96),(R Z6816 u123 123),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u113 Z2551 113),Z3875⟩,⟨⟨Z743,Z6008,Z743,Z743⟩,⟨Z1857,(R (R Z7191 u74 74) u89 89),Z1857,Z1857⟩,Z2832,Z5068⟩,⟨⟨Z1038,Z6244,Z1038,Z1038⟩,⟨Z2027,(R Z7537 u123 123),Z2027,Z2027⟩,(R u122 Z3202 122),Z5260⟩⟩,⟨⟨⟨Z309,Z5562,Z309,Z309⟩,⟨(R u96 Z1440 96),(R Z6594 u123 123),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2389 112),Z3620⟩,⟨⟨Z564,Z5776,Z564,Z564⟩,⟨(R u96 Z1649 96),(R Z6907 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2645,Z4767⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6058 u89 89),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z7240 u74 74) u89 89),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,Z2892,Z5127⟩,⟨⟨(R u85 Z1126 85),Z6300,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u112 Z2074 112),(R Z7595 u123 123),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u112 (R u96 Z3309 96) 112),Z5293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z5368,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1193,Z6384,Z1193,Z1193⟩,⟨(R u105 Z2217 105),Z7804,(R u105 Z2217 105),(R u105 Z2217 105)⟩,Z3428⟩,⟨⟨Z357,Z5664,Z357,Z357⟩,⟨(R u32 Z1522 32),(R Z6710 u123 123),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2457 48),Z3760⟩,⟨⟨Z656,Z5852,Z656,Z656⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7045 u74 74),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2749,Z4903⟩,⟨⟨Z969,Z6132,Z969,Z969⟩,⟨Z1972,(R Z7309 u89 89),Z1972,Z1972⟩,Z3006,Z5183⟩⟩,⟨⟨⟨Z175,Z5405,Z175,Z175⟩,⟨(R u96 Z1244 96),(R Z6494 u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2281 112),Z3498⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z5701,(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,⟨(R u32 Z1574 32),(R (R Z6762 u74 74) u123 123),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2479 112),Z3854⟩,⟨⟨Z695,Z5934,Z695,Z695⟩,⟨Z1821,(R Z7150 u123 123),Z1821,Z1821⟩,Z2796,Z5056⟩,⟨⟨Z1017,(R (R Z6190 u74 74) u89 89),Z1017,Z1017⟩,⟨Z2004,(R Z7513 u89 89),Z2004,Z2004⟩,(R (R Z3153 u117 117) u121 121),Z5230⟩⟩,⟨⟨⟨Z267,Z5505,Z267,Z267⟩,⟨(R Z1407 u89 89),Z6550,(R Z1407 u89 89),(R Z1407 u89 89)⟩,(R u48 Z2350 48),Z3564⟩,⟨⟨Z544,Z5747,Z544,Z544⟩,⟨(R u32 Z1628 32),(R Z6833 u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u113 Z2555 113),Z3879⟩,⟨⟨Z749,(R Z6022 u123 123),Z749,Z749⟩,⟨Z1865,(R Z7205 u74 74),Z1865,Z1865⟩,(R Z2837 u117 117),Z5072⟩,⟨⟨(R u85 Z1070 85),Z6260,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u48 Z2044 48),(R Z7544 u123 123),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3234,Z5265⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5574,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1450 96),Z6616,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2405 48),Z3651⟩,⟨⟨Z590,Z5788,Z590,Z590⟩,⟨(R u96 Z1653 96),(R Z6916 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R Z2651 u50 50) u51 51),Z4773⟩,⟨⟨Z883,Z6066,Z883,Z883⟩,⟨Z1934,(R (R (R Z7246 u74 74) u89 89) u123 123),Z1934,Z1934⟩,(R u122 Z2984 122),Z5138⟩,⟨⟨(R u85 Z1130 85),Z6316,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u105 Z2122 105),(R Z7632 u123 123),(R u105 Z2122 105),(R u105 Z2122 105)⟩,Z3331,Z5305⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z5312,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1167,(R Z6344 u123 123),Z1167,Z1167⟩,⟨(R (R Z2159 u41 41) u58 58),(R (R Z7695 u89 89) u123 123),(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,Z3341⟩,⟨⟨Z343,Z5586,Z343,Z343⟩,⟨Z1466,Z6660,Z1466,Z1466⟩,(R u48 Z2411 48),Z3672⟩,⟨⟨(R Z617 u74 74),Z5814,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1658 96),Z6970,(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2671,Z4780⟩,⟨⟨Z927,Z6098,Z927,Z927⟩,⟨Z1953,(R (R Z7255 u74 74) u123 123),Z1953,Z1953⟩,(R u122 Z2991 122),Z5144⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5374,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u32 Z1216 32),Z6414,(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u48 Z2254 48),Z3436⟩,⟨⟨Z377,Z5677,Z377,Z377⟩,⟨(R u32 Z1534 32),Z6734,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2466 48),Z3793⟩,⟨⟨(R Z666 u69 69),Z5865,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1798,Z7087,Z1798,Z1798⟩,Z2775,Z4926⟩,⟨⟨(R Z983 u81 81),Z6148,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1977,Z7373,Z1977,Z1977⟩,(R Z3078 u58 58),Z5191⟩⟩,⟨⟨⟨Z187,Z5413,Z187,Z187⟩,⟨Z1315,(R Z6510 u89 89),Z1315,Z1315⟩,Z2315,Z3506⟩,⟨⟨(R u2 Z477 2),Z5707,(R u2 Z477 2),(R u2 Z477 2)⟩,⟨(R u32 Z1582 32),(R Z6795 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2484 112),Z3862⟩,⟨⟨Z735,(R Z5962 u74 74),Z735,Z735⟩,⟨Z1845,(R (R Z7177 u74 74) u89 89),Z1845,Z1845⟩,Z2819,Z5061⟩,⟨⟨Z1024,(R Z6212 u74 74),Z1024,Z1024⟩,⟨Z2016,(R Z7521 u89 89),Z2016,Z2016⟩,Z3158,Z5251⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5537,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z1412 u89 89) u123 123),Z6566,(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,(R u48 Z2362 48),Z3613⟩,⟨⟨Z551,Z5752,Z551,Z551⟩,⟨(R u32 Z1638 32),(R Z6846 u123 123),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u113 Z2604 113),Z3884⟩,⟨⟨Z774,(R Z6036 u74 74),Z774,Z774⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z7216 u74 74) u89 89),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z2865,Z5097⟩,⟨⟨Z1114,Z6276,Z1114,Z1114⟩,⟨(R u112 Z2058 112),(R Z7566 u123 123),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3264,Z5280⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z5337,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u85 Z1177 85),Z6352,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u105 Z2167 105),(R (R Z7703 u89 89) u123 123),(R u105 Z2167 105),(R u105 Z2167 105)⟩,Z3392⟩,⟨⟨(R Z348 u69 69),Z5649,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R Z1491 u21 21),Z6676,(R Z1491 u21 21),(R Z1491 u21 21)⟩,(R u112 Z2432 112),Z3684⟩,⟨⟨Z628,Z5825,Z628,Z628⟩,⟨Z1752,(R Z6999 u123 123),Z1752,Z1752⟩,Z2675,Z4854⟩,⟨⟨Z936,Z6108,Z936,Z936⟩,⟨Z1960,(R (R Z7263 u74 74) u123 123),Z1960,Z1960⟩,(R u122 (R Z2995 u121 121) 122),Z5152⟩⟩,⟨⟨⟨(R u2 Z152 2),Z5388,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R u96 Z1229 96),Z6428,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2261 48),Z3452⟩,⟨⟨Z385,Z5684,Z385,Z385⟩,⟨(R u96 Z1548 96),(R (R Z6753 u74 74) u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2472 112),Z3824⟩,⟨⟨Z676,Z5869,Z676,Z676⟩,⟨Z1808,(R Z7105 u123 123),Z1808,Z1808⟩,Z2780,Z4994⟩,⟨⟨Z989,(R Z6164 u123 123),Z989,Z989⟩,⟨Z1992,(R Z7409 u123 123),Z1992,Z1992⟩,Z3108,Z5203⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5417,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z6518 u89 89),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,(R u105 Z2333 105),Z3527⟩,⟨⟨Z522,Z5724,Z522,Z522⟩,⟨(R u96 Z1602 96),(R Z6804 u123 123),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),Z3868⟩,⟨⟨Z739,(R Z5988 u89 89),Z739,Z739⟩,⟨Z1853,(R Z7182 u74 74),Z1853,Z1853⟩,Z2823,Z5065⟩,⟨⟨Z1031,(R Z6230 u74 74),Z1031,Z1031⟩,⟨Z2023,Z7530,Z2023,Z2023⟩,Z3182,Z5257⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5551,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1430 32),Z6580,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2376 112),Z3617⟩,⟨⟨Z560,Z5765,Z560,Z560⟩,⟨(R u96 Z1646 96),(R Z6884 u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u113 Z2617 113),Z4751⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6048,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z7226 u74 74),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,Z2888,Z5110⟩,⟨⟨(R u85 Z1122 85),(R Z6288 u123 123),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u112 Z2067 112),(R Z7584 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u48 (R u32 Z3284 32) 48),Z5288⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z5360,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u85 Z1187 85),Z6366,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2189,(R Z7711 u89 89),Z2189,Z2189⟩,Z3397⟩,⟨⟨Z353,Z5660,Z353,Z353⟩,⟨(R Z1515 u89 89),(R Z6696 u123 123),(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u112 Z2436 112),Z3756⟩,⟨⟨Z650,Z5836,Z650,Z650⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z7042 u74 74) u89 89),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,Z2680,Z4880⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6120,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1969,(R (R Z7281 u74 74) u123 123),Z1969,Z1969⟩,(R u57 Z3000 57),Z5167⟩⟩,⟨⟨⟨Z161,Z5394,Z161,Z161⟩,⟨(R u96 Z1238 96),Z6436,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2275 112),Z3462⟩,⟨⟨Z405,Z5695,Z405,Z405⟩,⟨(R u96 Z1559 96),(R Z6758 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2476 112),Z3830⟩,⟨⟨Z680,Z5879,Z680,Z680⟩,⟨(R Z1815 u97 97),(R (R Z7126 u89 89) u123 123),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R Z2785 u117 117),Z5028⟩,⟨⟨Z1005,(R Z6178 u74 74),Z1005,Z1005⟩,⟨Z1997,(R Z7499 u123 123),Z1997,Z1997⟩,Z3121,Z5221⟩⟩,⟨⟨⟨Z261,Z5478,Z261,Z261⟩,⟨Z1380,Z6536,Z1380,Z1380⟩,Z2341,Z3534⟩,⟨⟨Z539,Z5744,Z539,Z539⟩,⟨(R u96 Z1607 96),Z6817,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u113 Z2552 113),Z3876⟩,⟨⟨Z746,Z6012,Z746,Z746⟩,⟨Z1858,(R (R Z7200 u74 74) u123 123),Z1858,Z1858⟩,Z2833,Z5069⟩,⟨⟨Z1039,(R Z6250 u89 89),Z1039,Z1039⟩,⟨Z2028,Z7540,Z2028,Z2028⟩,Z3208,Z5261⟩⟩,⟨⟨⟨Z310,Z5563,Z310,Z310⟩,⟨(R u96 Z1444 96),(R Z6596 u123 123),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2402 48),Z3644⟩,⟨⟨Z565,Z5784,Z565,Z565⟩,⟨(R u96 Z1650 96),(R Z6908 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2646,Z4768⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6060 u89 89),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1924,(R (R Z7242 u74 74) u89 89),Z1924,Z1924⟩,(R u57 (R u49 Z2904 49) 57),Z5132⟩,⟨⟨(R u85 Z1127 85),(R Z6306 u89 89),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u105 Z2110 105),(R Z7603 u123 123),(R u105 Z2110 105),(R u105 Z2110 105)⟩,(R u112 (R u96 Z3310 96) 112),Z5298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z5369,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1199,(R Z6396 u123 123),Z1199,Z1199⟩,⟨(R u105 Z2226 105),(R Z7817 u123 123),(R u105 Z2226 105),(R u105 Z2226 105)⟩,Z3430⟩,⟨⟨Z359,Z5668,Z359,Z359⟩,⟨(R u32 Z1523 32),(R Z6712 u123 123),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2458 48),Z3761⟩,⟨⟨Z657,Z5857,Z657,Z657⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7047 u74 74),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2750,Z4904⟩,⟨⟨Z971,Z6134,Z971,Z971⟩,⟨Z1973,Z7310,Z1973,Z1973⟩,Z3009,Z5184⟩⟩,⟨⟨⟨Z177,Z5409,Z177,Z177⟩,⟨(R u96 Z1245 96),(R Z6496 u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2285 112),Z3500⟩,⟨⟨(R u2 Z470 2),Z5702,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u32 Z1575 32),Z6765,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2480 112),Z3858⟩,⟨⟨Z697,Z5951,Z697,Z697⟩,⟨Z1822,Z7151,Z1822,Z1822⟩,Z2797,Z5057⟩,⟨⟨Z1018,(R (R Z6192 u74 74) u89 89),Z1018,Z1018⟩,⟨Z2007,(R Z7514 u89 89),Z2007,Z2007⟩,(R Z3154 u121 121),Z5236⟩⟩,⟨⟨⟨Z287,Z5508,Z287,Z287⟩,⟨(R (R Z1408 u89 89) u123 123),Z6552,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,(R u48 Z2351 48),Z3566⟩,⟨⟨Z545,Z5748,Z545,Z545⟩,⟨(R u32 Z1629 32),(R Z6834 u89 89),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u122 (R u113 Z2556 113) 122),Z3880⟩,⟨⟨Z761,(R Z6024 u123 123),Z761,Z761⟩,⟨Z1866,(R Z7206 u74 74),Z1866,Z1866⟩,(R Z2839 u117 117),Z5077⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z6264,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2045 48),Z7545,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3235,Z5266⟩⟩,⟨⟨⟨Z332,Z5576,Z332,Z332⟩,⟨(R u96 Z1452 96),(R Z6622 u123 123),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2407 48),Z3656⟩,⟨⟨Z591,Z5810,Z591,Z591⟩,⟨(R u96 Z1654 96),(R Z6948 u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2659,Z4774⟩,⟨⟨Z894,Z6080,Z894,Z894⟩,⟨Z1946,(R (R Z7247 u74 74) u89 89),Z1946,Z1946⟩,(R u122 Z2985 122),Z5139⟩,⟨⟨(R u85 Z1131 85),Z6320,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),(R Z7689 u89 89),(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,Z3333,Z5306⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22560 ok22560)
