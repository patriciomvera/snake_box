import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s18338 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 74771756908552) (lf 1204357) (lf 1204357)) (node (lf 65424633258023) (lf 945840589646413850) (lf 65424633258023) (lf 65424633258023)) (lf 14832853197) (lf 7895891089861657165840)) (node (node (lf 113261375783055) (lf 7231817308207136849932) (lf 113261375783055) (lf 113261375783055)) (node (lf 17114325175) (lf 4966400038) (lf 17114325175) (lf 17114325175)) (lf 62129856700463) (lf 7822257240352062128152)) (node (node (lf 102815008792731) (lf 78070292037646) (lf 102815008792731) (lf 102815008792731)) (node (lf 7969930299079227113608) (lf 115454224449586) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1056889) (lf 9372063014101892137072)) (node (node (lf 101716168319113) (lf 1126015363751493652) (lf 101716168319113) (lf 101716168319113)) (lf 121510330785989) (lf 3162439) (lf 891802890870751265))) (node (node (node (lf 84122371432581) (lf 738665110645800968) (lf 84122371432581) (lf 84122371432581)) (node (lf 8120639541) (lf 1125984577425850394) (lf 8120639541) (lf 8120639541)) (lf 14967070879) (lf 9297870661063897497616)) (node (node (lf 14161207443) (lf 882782497342308364) (lf 14161207443) (lf 14161207443)) (node (lf 1548465) (lf 1098987168514752550) (lf 1548465) (lf 1548465)) (lf 2056403) (lf 8043618171436002656284)) (node (node (lf 121508719730843) (lf 84667361607700) (lf 121508719730843) (lf 121508719730843)) (node (lf 52232104534087) (lf 1108000964973576266) (lf 52232104534087) (lf 52232104534087)) (lf 3326217) (lf 88520081883148)) (node (node (lf 11611185293) (lf 82466190966806) (lf 11611185293) (lf 11611185293)) (lf 135804250415303) (lf 3277139) (lf 10804936746))) (node (node (node (lf 221199) (lf 1071931485487251464) (lf 221199) (lf 221199)) (node (lf 32439015923739) (lf 90164919877668) (lf 32439015923739) (lf 32439015923739)) (lf 1827033) (lf 6420178589958019465240)) (node (node (lf 1252047977422454807) (lf 9076680866765797359628) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 117111747322053) (lf 107757106135082) (lf 117111747322053) (lf 117111747322053)) (lf 1684412239320891446) (lf 7527055295275178770462)) (node (node (lf 8191210140627843104910) (lf 134148203528212) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1071978771065200782) (lf 3408153) (lf 90168610816020)) (node (node (lf 3288670225) (lf 882787994900512790) (lf 3288670225) (lf 3288670225)) (lf 8120901717) (lf 3285391) (lf 10805133362))) (node (node (node (lf 112711552868493) (lf 9076437672385918910476) (lf 112711552868493) (lf 112711552868493)) (node (lf 12685107357) (lf 891802891139465252) (lf 12685107357) (lf 12685107357)) (lf 565285) (lf 7527046284777389129752)) (node (node (lf 1253401) (lf 9002686725987477143566) (lf 1253401) (lf 1253401)) (node (lf 1646665) (lf 1108000964973576234) (lf 1646665) (lf 1646665)) (lf 68727731871803) (lf 9371765743541136310324)) (node (node (lf 810742502202318980) (lf 137447141163028) (lf 810742502202318980) (lf 810742502202318980)) (lf 1728595) (lf 3522857) (lf 88520752971798)) (node (node (lf 33538661834773) (lf 738675004639838234) (lf 33538661834773) (lf 33538661834773)) (lf 104576584825608357357961242) (lf 3219847) (lf 141303619682378)))) (node (node (node (node (lf 13221568645) (lf 675614713715015688) (lf 13221568645) (lf 13221568645)) (node (lf 135802102669463) (lf 891797393312727066) (lf 135802102669463) (lf 135802102669463)) (lf 16980353237) (lf 7379400270195359711248)) (node (node (lf 26939175854089) (lf 9224065668171392303116) (lf 26939175854089) (lf 26939175854089)) (node (lf 516129) (lf 135247849406502) (lf 516129) (lf 516129)) (lf 139654084813006) (lf 6346391615862070296604)) (node (node (lf 102815008776339) (lf 891790796511559694) (lf 102815008776339) (lf 102815008776339)) (node (lf 1486237360290627659) (lf 1108019656671526962) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 2105593) (lf 74771757015048)) (node (node (lf 828759099802157192) (lf 6051225692985136201750) (lf 828759099802157192) (lf 828759099802157192)) (lf 990910679573217476) (lf 3293511) (lf 945846087204503585))) (node (node (node (lf 110511187370117) (lf 74771757056008) (lf 110511187370117) (lf 110511187370117)) (node (lf 12416639145) (lf 90162772361252) (lf 12416639145) (lf 12416639145)) (lf 17114587343) (lf 6346382606463792283672)) (node (node (lf 46731190542357) (lf 1071933684510441484) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515681) (lf 134148203823142) (lf 1515681) (lf 1515681)) (lf 68727597867093) (lf 7379454321087469649950)) (node (node (lf 8117414157133615939724) (lf 90162772344852) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 61029271330887) (lf 1126034055449444426) (lf 61029271330887) (lf 61029271330887)) (lf 3457297) (lf 1071933684510367756)) (node (node (lf 25841409253391) (lf 945838390623125526) (lf 25841409253391) (lf 25841409253391)) (lf 135804116164807) (lf 3424597) (lf 108856349114401))) (node (node (node (lf 614427) (lf 9224254817156718952456) (lf 614427) (lf 614427)) (node (lf 94905178124558541550665754) (lf 1107975676205809700) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1810649) (lf 7526983234382605828120)) (node (node (lf 100615582834835) (lf 945832893065281548) (lf 100615582834835) (lf 100615582834835)) (node (lf 116561655931012) (lf 1126007667169984554) (lf 116561655931012) (lf 116561655931012)) (lf 17114783927) (lf 7600869293167915466782)) (node (node (lf 270365) (lf 108856349114388) (lf 270365) (lf 270365)) (lf 5436465169) (lf 3473695) (lf 4966326292)) (node (node (lf 11879702673) (lf 891795194558070806) (lf 11879702673) (lf 11879702673)) (lf 14564384981) (lf 3506545) (lf 107762944655428))) (node (node (node (lf 918820095555379332) (lf 882782497342128140) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16980091053) (lf 1071946878650236964) (lf 16980091053) (lf 16980091053)) (lf 16107765928) (lf 8043555118842196099096)) (node (node (lf 84628054252200188107210760) (lf 738668409180684302) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 48933166964745) (lf 1126034055449444394) (lf 48933166964745) (lf 48933166964745)) (lf 114852675792889672658288700) (lf 9371846809433940754486)) (node (node (lf 98967590576260) (lf 1126007667169984532) (lf 98967590576260) (lf 98967590576260)) (lf 185823505596499) (lf 3195187) (lf 88521021145114)) (node (node (lf 93091568025198314593222676) (lf 7748371185964799000602) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 122610245066907) (lf 3416479) (lf 5239505895649074839560)))) (node (node (node (node (lf 1122313) (lf 693629112224530440) (lf 1122313) (lf 1122313)) (node (lf 1107989974287310998) (lf 882790194326568986) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 6376087631) (lf 6420178585559972954128)) (node (node (lf 97316511015053) (lf 7231862344203410636812) (lf 97316511015053) (lf 97316511015053)) (node (lf 401441) (lf 4966465574) (lf 401441) (lf 401441)) (lf 13577380161132323012656) (lf 7600770212876601507868)) (node (node (lf 981886983818403986) (lf 1107963581578166286) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 14832738501) (lf 1071964470836281412) (lf 14832738501) (lf 14832738501)) (lf 3350935) (lf 1157507577001721868)) (node (node (lf 3959808043) (lf 738672804811276310) (lf 3959808043) (lf 3959808043)) (lf 1098999269854716100) (lf 3490121) (lf 2818883617))) (node (node (node (lf 756688309946753156) (lf 882780298319052808) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 12416622745) (lf 945846087204519972) (lf 12416622745) (lf 12416622745)) (lf 778273) (lf 7526974227183351070744)) (node (node (lf 10182981059645553180693) (lf 882782497342373900) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 2105505) (lf 107756703334442) (lf 2105505) (lf 2105505)) (lf 7852433461) (lf 9297915704756752678942)) (node (node (lf 86441664369572614550765582) (lf 1098968476816801812) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 131405666967751) (lf 3277077) (lf 141296773971982)) (node (node (lf 61026049777679) (lf 882787994900447254) (lf 61026049777679) (lf 61026049777679)) (lf 122609976533143) (lf 3490139) (lf 10805133354))) (node (node (node (lf 1946296333) (lf 1098953083654324232) (lf 1946296333) (lf 1946296333)) (node (lf 137451705696443) (lf 945846087204618276) (lf 137451705696443) (lf 137451705696443)) (lf 1777873) (lf 8043492068447412797464)) (node (node (lf 118209782161559) (lf 1125976880844455948) (lf 118209782161559) (lf 118209782161559)) (node (lf 179225630408775) (lf 1107994367903711274) (lf 179225630408775) (lf 179225630408775)) (lf 113643749955258445950812216) (lf 7822257243650597011486)) (node (node (lf 1319069) (lf 134148203560980) (lf 1319069) (lf 1319069)) (lf 14027448525) (lf 3162407) (lf 137447141023764)) (node (node (lf 11879653521) (lf 1071939182068842518) (lf 11879653521) (lf 11879653521)) (lf 16711885013) (lf 3277175) (lf 1126007667169984545))) (node (node (node (lf 3154370575) (lf 675616912738271244) (lf 3154370575) (lf 3154370575)) (node (lf 4228243487) (lf 8781596025174830497828) (lf 4228243487) (lf 4228243487)) (lf 16174915757) (lf 7527055291976643887128)) (node (node (lf 972878685320454294) (lf 882783596853936142) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 119310502125765) (lf 1098986069003108402) (lf 119310502125765) (lf 119310502125765)) (lf 2089087) (lf 9372062982216054931510)) (node (node (lf 1384489) (lf 115454224449556) (lf 1384489) (lf 1384489)) (lf 1744981) (lf 3326259) (lf 141297579540506)) (node (node (lf 1098981675520925860) (lf 882790193923670042) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 1126021967399051418) (lf 3383707) (lf 9224002615577585745928)))) (node (node (node (node (lf 1188989885655154697) (lf 9002704737087451774984) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 3825655861) (lf 945840589646675994) (lf 3825655861) (lf 3825655861)) (lf 8523603999) (lf 7526983229984559317008)) (node (node (lf 7674638256168252850316) (lf 76970780311564) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1564849) (lf 107757106135078) (lf 1564849) (lf 1564849)) (lf 2056437) (lf 9150296715071022415900)) (node (node (lf 51129237020685) (lf 1098960780235292692) (lf 51129237020685) (lf 51129237020685)) (node (lf 990906280989720716) (lf 1098987168514785350) (lf 990906280989720716) (lf 990906280989720716)) (lf 3547567) (lf 141296639754252)) (node (node (lf 97318390243469) (lf 738672807227195414) (lf 97318390243469) (lf 97318390243469)) (lf 65426781003799) (lf 3539279) (lf 10805133350))) (node (node (node (lf 122893) (lf 1098953083654062088) (lf 122893) (lf 122893)) (node (lf 16711622809) (lf 1125990074983694372) (lf 16711622809) (lf 16711622809)) (lf 729121) (lf 8855139800492854706200)) (node (node (lf 30238650343447) (lf 1107962482066341900) (lf 30238650343447) (lf 30238650343447)) (node (lf 5167980613) (lf 134148203626538) (lf 5167980613) (lf 5167980613)) (lf 2023543) (lf 7895981169550786134046)) (node (node (lf 122606218076303) (lf 3355754516) (lf 122606218076303) (lf 122606218076303)) (lf 131405532684431) (lf 3227927) (lf 141296774234126)) (node (node (lf 1450033) (lf 1071939182068580374) (lf 1450033) (lf 1450033)) (lf 9076770979996205891734) (lf 3473761) (lf 141303216980010))) (node (node (node (lf 95117487743109) (lf 9002956938666584981512) (lf 95117487743109) (lf 95117487743109)) (node (lf 4094074909) (lf 882795691884707876) (lf 4094074909) (lf 4094074909)) (lf 1712289) (lf 9371657641756916432920)) (node (node (lf 963857191877664914) (lf 945833992576466958) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 117661570236615) (lf 134148203823146) (lf 117661570236615) (lf 117661570236615)) (lf 16712114393) (lf 9372026945722454507560)) (node (node (lf 29140078370853) (lf 4966465556) (lf 29140078370853) (lf 29140078370853)) (lf 14027432137) (lf 3309863) (lf 141297310842902)) (node (node (lf 168229171789875) (lf 9002956946363166375958) (lf 168229171789875) (lf 168229171789875)) (lf 1794139) (lf 3449251) (lf 115454224449569))) (node (node (node (lf 113810124972175) (lf 9076473701182937939980) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819325087) (lf 9224443983734231646244) (lf 12819325087) (lf 12819325087)) (lf 138554572898476) (lf 9371765728147973521432)) (node (node (lf 2080612379) (lf 1098956382188945422) (lf 2080612379) (lf 2080612379)) (node (lf 14564270279) (lf 1071965570347876402) (lf 14564270279) (lf 14564270279)) (lf 9445881521099733975230) (lf 9372026963314640552008)) (node (node (lf 31338833174537) (lf 137447141359636) (lf 31338833174537) (lf 31338833174537)) (lf 64327135043605) (lf 3375425) (lf 90168610865188)) (node (node (lf 1098981675520925860) (lf 84665751126042) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 8389369941) (lf 6420151563962208682000) (lf 7231763262812585050120))))) (node (node (node (node (node (lf 1196164) (lf 945830694041583624) (lf 1196164) (lf 1196164)) (node (lf 65424633258007) (lf 1098962979258712090) (lf 65424633258007) (lf 65424633258007)) (lf 16980353243) (lf 8043465042451602014224)) (node (node (lf 113261375897743) (lf 693631313395269644) (lf 113261375897743) (lf 113261375897743)) (node (lf 17114325167) (lf 115454224187430) (lf 17114325167) (lf 17114325167)) (lf 69826438094895) (lf 7896044216647034552344)) (node (node (lf 120407194837147) (lf 1071934784022134798) (lf 120407194837147) (lf 120407194837147)) (node (lf 50033081294923) (lf 134148203823154) (lf 50033081294923) (lf 50033081294923)) (lf 1056881) (lf 9372081028500401651824)) (node (node (lf 12416524453) (lf 1099009158747635732) (lf 12416524453) (lf 12416524453)) (lf 134704470319301) (lf 3211591) (lf 1157533966891794468))) (node (node (node (lf 92918464454789) (lf 7748371176069194350600) (lf 92918464454789) (lf 92918464454789)) (node (lf 8120639529) (lf 9002956948562189631514) (lf 8120639529) (lf 8120639529)) (lf 14967038159) (lf 9371765723749927010320)) (node (node (lf 14161240211) (lf 891789696731267084) (lf 14161240211) (lf 14161240211)) (node (lf 1548449) (lf 1107994367903711270) (lf 1548449) (lf 1548449)) (lf 137455464251602) (lf 9372026939125384740892)) (node (node (lf 846764701413228684) (lf 1098962979258581012) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 61028197556295) (lf 1126015363751493706) (lf 61028197556295) (lf 61028197556295)) (lf 3391755) (lf 76974471593996)) (node (node (lf 846773498580074636) (lf 82466727837718) (lf 846773498580074636) (lf 846773498580074636)) (lf 119311441649815) (lf 3293523) (lf 107756703268897))) (node (node (node (lf 352271) (lf 1098953083654127624) (lf 352271) (lf 352271)) (node (lf 67623924949035) (lf 945846087204552740) (lf 67623924949035) (lf 67623924949035)) (lf 1827025) (lf 6641539518842936737816)) (node (node (lf 1252047979033067543) (lf 9224254819355742208012) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 116561924391109) (lf 945863679390810154) (lf 116561924391109) (lf 116561924391109)) (lf 1684415537855774774) (lf 7822203200455068467230)) (node (node (lf 8191210140627843072142) (lf 135247849373716) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1071978770998018190) (lf 3391773) (lf 2818842644)) (node (node (lf 7583703081) (lf 82468338548758) (lf 7583703081) (lf 7583703081)) (lf 5973385241) (lf 3408241) (lf 141303619682354))) (node (node (node (lf 95118293049477) (lf 76968364245004) (lf 95118293049477) (lf 95118293049477)) (node (lf 12685058221) (lf 7748524313849688014884) (lf 12685058221) (lf 12685058221)) (lf 16174882985) (lf 7600833261072361553944)) (node (node (lf 13745439023113) (lf 693632412906897422) (lf 13745439023113) (lf 13745439023113)) (node (lf 48933166964805) (lf 1126015363751493674) (lf 48933166964805) (lf 48933166964805)) (lf 69827243499579) (lf 8043618184630142189620)) (node (node (lf 98967590600869) (lf 107757106135060) (lf 98967590600869) (lf 98967590600869)) (lf 50033618231379) (lf 3195179) (lf 1157555956185153558)) (node (node (lf 29140480991253) (lf 7231862351899992031258) (lf 29140480991253) (lf 29140480991253)) (lf 104576584825608357357895706) (lf 3244411) (lf 1098993765584617505)))) (node (node (node (node (lf 11074117765) (lf 7231799291609604079624) (lf 11074117765) (lf 11074117765)) (node (lf 135802505322647) (lf 84667361804314) (lf 135802505322647) (lf 135802505322647)) (lf 14832803997) (lf 7600761199080276983824)) (node (node (lf 44531361882121) (lf 738667307253137420) (lf 44531361882121) (lf 44531361882121)) (node (lf 499745) (lf 137447141097510) (lf 499745) (lf 499745)) (lf 139654084812974) (lf 6420178592157042720796)) (node (node (lf 837756402579759250) (lf 9224263827654508593166) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1679437) (lf 1126034055449444402) (lf 1679437) (lf 1679437)) (lf 2105585) (lf 141296371580936)) (node (node (lf 32438747504683) (lf 693636808537489430) (lf 32438747504683) (lf 32438747504683)) (lf 1098999269854716114) (lf 3342663) (lf 1071946878649925665))) (node (node (node (lf 92919001391241) (lf 1107960283042988040) (lf 92919001391241) (lf 92919001391241)) (node (lf 12416639129) (lf 90163309232164) (lf 12416639129) (lf 12416639129)) (lf 14966972575) (lf 6420169582758764707864)) (node (node (lf 46732801155093) (lf 1098955282677317644) (lf 46732801155093) (lf 46732801155093)) (node (lf 2105529) (lf 135247849668646) (lf 2105529) (lf 2105529)) (lf 68727597867061) (lf 7600815249972386922526)) (node (node (lf 990895282853224588) (lf 882795691481792532) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 52232104501263) (lf 1126035154961088586) (lf 52232104501263) (lf 52232104501263)) (lf 3178773) (lf 1157507577135939598)) (node (node (lf 61026049810471) (lf 1098960780235423766) (lf 61026049810471) (lf 61026049810471)) (lf 118211661586583) (lf 3539285) (lf 108862456250410))) (node (node (node (lf 614443) (lf 891787497976676360) (lf 614443) (lf 614443)) (node (lf 94905178124558541550600218) (lf 1125990074983727140) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1810641) (lf 7600770210677578252312)) (node (node (lf 118207768879251) (lf 1071933684510703628) (lf 118207768879251) (lf 118207768879251)) (node (lf 116561924366468) (lf 108856617779242) (lf 116561924366468) (lf 116561924366468)) (lf 16577650871) (lf 7896017198347805163550)) (node (node (lf 270361) (lf 4966400020) (lf 270361) (lf 270361)) (lf 7583965257) (lf 3490079) (lf 10805133332)) (node (node (lf 16174686383) (lf 9002902903167637831702) (lf 16174686383) (lf 16174686383)) (lf 14564384969) (lf 3539313) (lf 141300398112836))) (node (node (node (lf 918828891648401540) (lf 76970780164108) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16980091037) (lf 1098968476817113124) (lf 16980091037) (lf 16980091037)) (lf 16644636840) (lf 9150359763266782461976)) (node (node (lf 84628054252200188107194376) (lf 78068144455694) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12101460473106039095304) (lf 107757106135090) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 14020102025499227422780) (lf 9371900852629469298742)) (node (node (lf 161631296618535) (lf 108856617779220) (lf 161631296618535) (lf 161631296618535)) (lf 120410953392339) (lf 3227955) (lf 141297579278362)) (node (node (lf 134702591025317) (lf 9002749782979330211866) (lf 134702591025317) (lf 134702591025317)) (lf 138003407855771) (lf 3441021) (lf 630578717441228808)))) (node (node (node (node (lf 40133852274697) (lf 693629112761401352) (lf 40133852274697) (lf 40133852274697)) (node (lf 135252279746710) (lf 891797393581326362) (lf 135252279746710) (lf 135252279746710)) (lf 6376087583) (lf 6641539514444890226704)) (node (node (lf 97316511015049) (lf 738667309669056524) (lf 97316511015049) (lf 97316511015049)) (node (lf 96718788214909369626001440) (lf 115454224252966) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1657395039200477232) (lf 7822131141761518780444)) (node (node (lf 981886983952621714) (lf 82466190835732) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 121509793800333) (lf 1098986069003157572) (lf 121509793800333) (lf 121509793800333)) (lf 3416479) (lf 738667307118895116)) (node (node (lf 1342104577880981547) (lf 738672805079711766) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 1761367) (lf 3195211) (lf 10804871206))) (node (node (node (lf 900803498022609028) (lf 891787497708011528) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16711622837) (lf 1071946878649942052) (lf 16711622837) (lf 16711622837)) (lf 761937) (lf 7600761203478323494936)) (node (node (lf 1243039680132481045) (lf 76970780409868) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 9445588753034933305504) (lf 108856349179946) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 16712114389) (lf 7379472335485979164702)) (node (node (lf 87421577519247) (lf 1107975676205760532) (lf 87421577519247) (lf 87421577519247)) (lf 114912858267791) (lf 3293461) (lf 882783596853862414)) (node (node (lf 104465417232526) (lf 891795194289405974) (lf 104465417232526) (lf 104465417232526)) (lf 135804116066455) (lf 3178845) (lf 17247584298))) (node (node (node (lf 24740957921293) (lf 1107960283043282952) (lf 24740957921293) (lf 24740957921293)) (node (lf 137451571470490) (lf 1098968476816916516) (lf 137451571470490) (lf 137451571470490)) (lf 2105561) (lf 8855148807692109463576)) (node (node (lf 100615985488019) (lf 9224470992137856385036) (lf 100615985488019) (lf 100615985488019)) (node (lf 179226167279687) (lf 1126008766681628714) (lf 179226167279687) (lf 179226167279687)) (lf 13872528070710259286072) (lf 9297996769550045495326)) (node (node (lf 1319065) (lf 135247849406484) (lf 1319065) (lf 1319065)) (lf 14027448521) (lf 3211559) (lf 141297310810134)) (node (node (lf 16174686353) (lf 1098960780235718678) (lf 16174686353) (lf 16174686353)) (lf 14564368537) (lf 3309943) (lf 108856617779233))) (node (node (node (lf 5301854223) (lf 7231799293808627335180) (lf 5301854223) (lf 5301854223)) (node (lf 8523341855) (lf 9002956954059747770404) (lf 8523341855) (lf 8523341855)) (lf 16913400012) (lf 7822203197156533583896)) (node (node (lf 7969822190145161576584) (lf 891790796242894862) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 13490512069) (lf 1107993268392067122) (lf 13490512069) (lf 13490512069)) (lf 69827243729007) (lf 9372080996614564446262)) (node (node (lf 26940786663461) (lf 130849266286612) (lf 26940786663461) (lf 26940786663461)) (lf 64327135158341) (lf 3391797) (lf 141298250334244)) (node (node (lf 134153036562613) (lf 84667361706010) (lf 134153036562613) (lf 134153036562613)) (lf 1126020867820241050) (lf 5756068777307456864272) (lf 6051171642093026263048)))) (node (node (node (node (lf 1188989886728896521) (lf 9224065665972369047560) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 8120639543) (lf 1071941381092098074) (lf 8120639543) (lf 8120639543)) (lf 14967070935) (lf 7822131135164449013776)) (node (node (lf 7674638256168252850312) (lf 1098955282677284876) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1564833) (lf 945863679390810150) (lf 1564833) (lf 1564833)) (lf 2007251) (lf 9297870667660967264284)) (node (node (lf 85837127663781805736280084) (lf 738675003700232212) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1695823) (lf 1107994367903744070) (lf 1695823) (lf 1695823)) (lf 3178761) (lf 882782497342234636)) (node (node (lf 11879686309) (lf 7748371183765775745046) (lf 11879686309) (lf 11879686309)) (lf 65427317907479) (lf 3162451) (lf 17247584294))) (node (node (node (lf 221197) (lf 1107960283043020808) (lf 221197) (lf 221197)) (node (lf 1531963) (lf 90163309264932) (lf 1531963) (lf 1531963)) (lf 663585) (lf 9371648634557661675544)) (node (node (lf 47830836387863) (lf 7305793435686459179020) (lf 47830836387863) (lf 47830836387863)) (node (lf 5704851525) (lf 135247849472042) (lf 5704851525) (lf 5704851525)) (lf 66528440148023) (lf 8043555122140730982430)) (node (node (lf 7010483411371519295630) (lf 107756703236116) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1071978771065200838) (lf 3277079) (lf 1071934784021995534)) (node (node (lf 3288719401) (lf 1098960780235456534) (lf 3288719401) (lf 3288719401)) (lf 9076798001593970114710) (lf 3514795) (lf 134148203560993))) (node (node (node (lf 112709673787525) (lf 639588115450806284) (lf 112709673787525) (lf 112709673787525)) (node (lf 8389107765) (lf 7748515306650433257508) (lf 8389107765) (lf 8389107765)) (lf 9445732885817342951584) (lf 6862945483724127797272)) (node (node (lf 963870386017198226) (lf 675618012249899022) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 13826064583) (lf 135247849668650) (lf 13826064583) (lf 13826064583)) (lf 9445854497302812229816) (lf 9372026947921477763116)) (node (node (lf 3557105701) (lf 130849266090004) (lf 3557105701) (lf 3557105701)) (lf 14027432081) (lf 3326247) (lf 882787994900373526)) (node (node (lf 168229171806259) (lf 9224470997635414523926) (lf 168229171806259) (lf 168229171806259)) (lf 67626072694859) (lf 3506553) (lf 115459526115402))) (node (node (node (lf 113811198713999) (lf 6051225687487578062860) (lf 113811198713999) (lf 113811198713999)) (node (lf 17114325179) (lf 3355787302) (lf 17114325179) (lf 17114325179)) (lf 1957999) (lf 7379535382582227583000)) (node (node (lf 50029859676187) (lf 1107963581577904142) (lf 50029859676187) (lf 50029859676187)) (node (lf 119310502125705) (lf 1098987168514752562) (lf 119310502125705) (lf 119310502125705)) (lf 2105473) (lf 9372026969911710318676)) (node (node (lf 10920724719606218145800) (lf 1071972167417741332) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 102762974726248130400632852) (lf 3408193) (lf 141298250367012)) (node (node (lf 1499191) (lf 882790193923702810) (lf 1499191) (lf 1499191)) (lf 8389369885) (lf 6862873421732043227152) (lf 639585918843469832))))) (node (node (node (node (node (lf 9463472261) (lf 1125974681820758024) (lf 9463472261) (lf 9463472261)) (node (lf 34638307581975) (lf 1107970178647670810) (lf 34638307581975) (lf 34638307581975)) (lf 14832853149) (lf 9297843639466133225488)) (node (node (lf 1187857) (lf 8781343810401557757964) (lf 1187857) (lf 1187857)) (node (lf 17114325151) (lf 130849266024486) (lf 17114325151) (lf 17114325151)) (lf 1648386740299874350) (lf 9372026936926361485336)) (node (node (lf 102814874558611) (lf 882783597256802318) (lf 102814874558611) (lf 102814874558611)) (node (lf 5302231115) (lf 135247849668658) (lf 5302231115) (lf 5302231115)) (lf 2105599) (lf 1157502079175065608)) (node (node (lf 11342749833) (lf 1126030756914511892) (lf 11342749833) (lf 11342749833)) (lf 134704738771141) (lf 3227975) (lf 90170758610980))) (node (node (node (lf 110510650499205) (lf 74769609572360) (lf 110510650499205) (lf 110510650499205)) (node (lf 8120639513) (lf 9076897047244492931098) (lf 8120639513) (lf 8120639513)) (lf 17114587351) (lf 9372026932528314974224)) (node (node (lf 115459056910483) (lf 76970780344332) (lf 115459056910483) (lf 115459056910483)) (node (lf 2105533) (lf 1126008766681628710) (lf 2105533) (lf 2105533)) (lf 2007157) (lf 6420223629252828135454)) (node (node (lf 990879889489084556) (lf 1125984577425457172) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 43435743043599) (lf 1099009158747635786) (lf 43435743043599) (lf 43435743043599)) (lf 3244301) (lf 141296640016396)) (node (node (lf 1433647) (lf 882787994900414486) (lf 1433647) (lf 1433647)) (lf 135804250415255) (lf 3342675) (lf 107762944606250))) (node (node (node (lf 614415) (lf 882780298721918984) (lf 614415) (lf 614415)) (node (lf 67623924949019) (lf 1071946878649974820) (lf 67623924949019) (lf 67623924949019)) (lf 2105567) (lf 6862900447727854010392)) (node (node (lf 1252047979033116695) (lf 891789696999931916) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 954875284611965060) (lf 1098986069003108394) (lf 954875284611965060) (lf 954875284611965060)) (lf 17114800375) (lf 6862999530218191224862)) (node (node (lf 1318945) (lf 3355787284) (lf 1318945) (lf 1318945)) (lf 5436465225) (lf 3359007) (lf 10804871188)) (node (node (lf 11879702701) (lf 1098960780235522070) (lf 11879702701) (lf 11879702701)) (lf 8120901705) (lf 3441009) (lf 891820483057057825))) (node (node (node (lf 112711552966797) (lf 76968632680460) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685058205) (lf 9224263839749136498724) (lf 12685058205) (lf 12685058205)) (lf 16644964552) (lf 7822194189957278826520)) (node (node (lf 31337759301653) (lf 738668407033200654) (lf 31337759301653) (lf 31337759301653)) (node (lf 40136939708425) (lf 1099009158747635754) (lf 40136939708425) (lf 40136939708425)) (lf 1702429936701104186) (lf 9372026952319524274228)) (node (node (lf 94569275629700) (lf 945863679390810132) (lf 94569275629700) (lf 94569275629700)) (lf 185823237144659) (lf 3244331) (lf 1157559254720086038)) (node (node (lf 64324987412517) (lf 7305649328194964455450) (lf 64324987412517) (lf 64324987412517)) (lf 121510733439131) (lf 3375485) (lf 1126015363751493665)))) (node (node (node (node (lf 13221601413) (lf 7305586267904576503816) (lf 13221601413) (lf 13221601413)) (node (lf 104465954168982) (lf 1098962979258777626) (lf 104465954168982) (lf 104465954168982)) (lf 14832738461) (lf 6198817656675055681552)) (node (node (lf 82209907429036952849072140) (lf 738667307521572876) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 466993) (lf 107756703334438) (lf 466993) (lf 466993)) (lf 131957436039342) (lf 7379409283991684235292)) (node (node (lf 981871590655615122) (lf 945833992576909326) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12249052440094493458500) (lf 891820483325509700) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 3219847) (lf 1157540562082611208)) (node (node (lf 3154485291) (lf 693636810953408534) (lf 3154485291) (lf 3154485291)) (lf 1098997070630109380) (lf 3375433) (lf 1098968476816801825))) (node (node (node (lf 110511187435657) (lf 1125974681820905480) (lf 110511187435657) (lf 110511187435657)) (node (lf 16711622839) (lf 891802890870767652) (lf 16711622839) (lf 16711622839)) (lf 17114587295) (lf 6862891440528599253016)) (node (node (lf 1243022086335823893) (lf 1107962482066276364) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 1450145) (lf 137447141359654) (lf 1450145) (lf 1450145)) (lf 66528305913909) (lf 7895963155152276619294)) (node (node (lf 1302559) (lf 90164919828500) (lf 1302559) (lf 1302559)) (lf 61028197523471) (lf 3195157) (lf 78068144414734)) (node (node (lf 61026049810447) (lf 1107967979624382486) (lf 61026049810447) (lf 61026049810447)) (lf 135804116164759) (lf 3359067) (lf 141300532297770))) (node (node (node (lf 9814001136677396004876) (lf 9224263824355973709832) (lf 9814001136677396004876) (lf 9814001136677396004876)) (node (lf 138001528610971) (lf 882795691481907236) (lf 138001528610971) (lf 138001528610971)) (lf 2105565) (lf 7822131139562495524888)) (node (node (lf 100615985504407) (lf 1098955282677579788) (lf 100615985504407) (lf 100615985504407)) (node (lf 1630279) (lf 945864778902454314) (lf 1630279) (lf 1630279)) (lf 140204310192311) (lf 7379535385880762466334)) (node (node (lf 270353) (lf 115454224187412) (lf 270353) (lf 270353)) (lf 5436416017) (lf 3522847) (lf 115454224113684)) (node (node (lf 11879686313) (lf 9076689879462610255894) (lf 11879686313) (lf 11879686313)) (lf 16711885015) (lf 3211639) (lf 945863679390810145))) (node (node (node (lf 918828892453707908) (lf 945832893064839180) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4228341791) (lf 1107975676206071844) (lf 4228341791) (lf 4228341791)) (lf 136355549610152) (lf 6862972505321892069400)) (node (node (lf 828750302635278472) (lf 78070291939342) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12101460473106039078920) (lf 945863679390810162) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 14020102025498824769596) (lf 9371909859828724056118)) (node (node (lf 161631833489447) (lf 945864778902454292) (lf 161631833489447) (lf 161631833489447)) (lf 118211795902611) (lf 3277107) (lf 891797393312587802)) (node (node (lf 134702859460773) (lf 9076536759274302636058) (lf 134702859460773) (lf 134702859460773)) (lf 1126021967399051474) (lf 3473789) (lf 630578719588712456)))) (node (node (node (node (lf 40134926082057) (lf 7305604282303086018568) (lf 40134926082057) (lf 40134926082057)) (node (lf 1107989974287310998) (lf 9002902905366661087258) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 6376054815) (lf 6862900443329807499280)) (node (node (lf 114908697059465) (lf 76968632827916) (lf 114908697059465) (lf 114908697059465)) (node (lf 1564861) (lf 134148203626534) (lf 1564861) (lf 1564861)) (lf 1974511) (lf 7895918118056491204636)) (node (node (lf 1286173) (lf 891795194289242132) (lf 1286173) (lf 1286173)) (node (lf 13758931085) (lf 1107993268392116292) (lf 13758931085) (lf 13758931085)) (lf 3449251) (lf 76968632786956)) (node (node (lf 1417261) (lf 7231862349700968775702) (lf 1417261) (lf 1417261)) (lf 65426781003847) (lf 3244363) (lf 17247322150))) (node (node (node (lf 900812294115631236) (lf 74771757088776) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12416524441) (lf 1098968476816818212) (lf 12416524441) (lf 12416524441)) (lf 1056861) (lf 7895909108658213191704)) (node (node (lf 1243039680132513813) (lf 1071933684510507020) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1613893) (lf 4966465578) (lf 1613893) (lf 1613893)) (lf 16980549813) (lf 7527046288075924013086)) (node (node (lf 122606218076311) (lf 1125990074983677972) (lf 122606218076311) (lf 122606218076311)) (lf 131406606491847) (lf 3162391) (lf 891790796242821134)) (node (node (lf 130854635831471) (lf 82468338483222) (lf 130854635831471) (lf 130854635831471)) (lf 9076798002144061571270) (lf 3318163) (lf 115454224187425))) (node (node (node (lf 9887797121271134814221) (lf 1125974681821200392) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 137451705688218) (lf 1107975676205875236) (lf 137451705688218) (lf 137451705688218)) (lf 1777825) (lf 9150296712871999160344)) (node (node (lf 118209782210711) (lf 78068144308238) (lf 118209782210711) (lf 118209782210711)) (node (lf 179226167328839) (lf 115454224449578) (lf 179226167328839) (lf 179226167328839)) (lf 13872528070710125068344) (lf 9372026940224896368670)) (node (node (lf 1319057) (lf 137447141097492) (lf 1319057) (lf 1319057)) (lf 16174948559) (lf 3227943) (lf 82466190925846)) (node (node (lf 32439284441139) (lf 1107967979624677398) (lf 32439284441139) (lf 32439284441139)) (lf 14564270233) (lf 3408249) (lf 141300532330566))) (node (node (node (lf 5301985295) (lf 7305586270103599759372) (lf 5301985295) (lf 5301985295)) (node (lf 12819325111) (lf 9076743930354720194596) (lf 12819325111) (lf 12819325111)) (lf 16913399980) (lf 6862999526919656341528)) (node (node (lf 972878685320454280) (lf 78070291972110) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 110514274869385) (lf 1126007667169984562) (lf 110514274869385) (lf 110514274869385)) (lf 69827243728991) (lf 7822320309438543102010)) (node (node (lf 22542605918217) (lf 134148203823124) (lf 22542605918217) (lf 22542605918217)) (lf 46734814781461) (lf 3359035) (lf 90162772344865)) (node (node (lf 134152768102564) (lf 1098962979258679322) (lf 134152768102564) (lf 134152768102564)) (lf 1126021967331868826) (lf 5829855753602429288464) (lf 639585916695986184)))) (node (node (node (node (lf 1188989886728962057) (lf 738665108229881864) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 3825639465) (lf 1098962979258974234) (lf 3825639465) (lf 3825639465)) (lf 14967070927) (lf 7895918111459421437968)) (node (node (lf 7674638256168252833928) (lf 1125976880844161036) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 2105535) (lf 108856617779238) (lf 2105535) (lf 2105535)) (lf 2056439) (lf 9371657643955939688476)) (node (node (lf 85837127663781805736280076) (lf 84665214124052) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 44535523139655) (lf 1071972167417741386) (lf 44535523139655) (lf 44535523139655)) (lf 3211529) (lf 891789696731193356)) (node (node (lf 103915460010125) (lf 9002749780780306956310) (lf 103915460010125) (lf 103915460010125)) (lf 65426780905495) (lf 3195219) (lf 141303619682342))) (node (node (node (lf 352269) (lf 1125974681820938248) (lf 352269) (lf 352269)) (node (lf 34638576115755) (lf 882795691481841700) (lf 34638576115755) (lf 34638576115755)) (lf 106390194915959185433296928) (lf 6198817661073102192664)) (node (node (lf 47832447000599) (lf 882782497745174540) (lf 47832447000599) (lf 47832447000599)) (node (lf 5704884293) (lf 137447141163050) (lf 5704884293) (lf 5704884293)) (lf 1684415537923154006) (lf 6641611579735509680158)) (node (node (lf 8191075032088930599054) (lf 4966367252) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 999913480378695822) (lf 3293463) (lf 1071945231530573838)) (node (node (lf 3288719377) (lf 1107967979624415254) (lf 3288719377) (lf 3288719377)) (lf 8120901719) (lf 3539297) (lf 141303619682346))) (node (node (node (lf 95118293082253) (lf 639588115719241740) (lf 95118293082253) (lf 95118293082253)) (node (lf 8389107741) (lf 9002893903664964468772) (lf 8389107741) (lf 8389107741)) (lf 958533) (lf 6641602569237720039448)) (node (node (lf 963870386419859607) (lf 7231799294908138962958) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 14362935495) (lf 137447141359658) (lf 14362935495) (lf 14362935495)) (lf 2056315) (lf 9372026949020989390894)) (node (node (lf 1315079681447624741) (lf 134148203626516) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 14027399313) (lf 3424553) (lf 1157533965952270358)) (node (node (lf 1482805) (lf 738675003834531866) (lf 1482805) (lf 1482805)) (lf 67626072694811) (lf 3539321) (lf 141303216980042))) (node (node (node (lf 95668115996815) (lf 693631311247785996) (lf 95668115996815) (lf 95668115996815)) (node (lf 12819292335) (lf 107756703268902) (lf 12819292335) (lf 12819292335)) (lf 69826572574799) (lf 7527109335172172431384)) (node (node (lf 6107389979) (lf 1125977980355821582) (lf 6107389979) (lf 6107389979)) (node (lf 13490512009) (lf 1107994367903711282) (lf 13490512009) (lf 13490512009)) (lf 1056895) (lf 9372026971011221946454)) (node (node (lf 10920724719606218129416) (lf 1098993765584617492) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 102762974726248130400518164) (lf 3506497) (lf 90163309215777)) (node (node (lf 31339772698647) (lf 891797393312661530) (lf 31339772698647) (lf 31339772698647)) (lf 105181121517887267174711324) (lf 7600743184681767469072) (lf 693629111150739464))))) (node (node (node (node (node (lf 11074084997) (lf 675614713446580232) (lf 11074084997) (lf 11074084997)) (node (lf 65424633159703) (lf 1125984577425588250) (lf 65424633159703) (lf 65424633159703)) (lf 14832804045) (lf 5829873768000938803216)) (node (node (lf 26939175854093) (lf 9002704739286475030540) (lf 26939175854093) (lf 26939175854093)) (node (lf 516145) (lf 134148203560998) (lf 516145) (lf 516145)) (lf 132507191861423) (lf 6198817663272125448220)) (node (node (lf 120407060603027) (lf 7748515294555805351950) (lf 120407060603027) (lf 120407060603027)) (node (lf 6107553867) (lf 1099009158747635762) (lf 6107553867) (lf 6107553867)) (lf 2105597) (lf 74769609531400)) (node (node (lf 12416524425) (lf 1108019656671526932) (lf 12416524425) (lf 12416524425)) (lf 134705007206597) (lf 3260743) (lf 141298250629156))) (node (node (node (lf 92919001325701) (lf 74770146443272) (lf 92919001325701) (lf 92919001325701)) (node (lf 12416639157) (lf 9224470999834437779482) (lf 12416639157) (lf 12416639157)) (lf 14967038111) (lf 5829873772398985314328)) (node (node (lf 29139004497941) (lf 945832893065019404) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515697) (lf 115454224449574) (lf 1515697) (lf 1515697)) (lf 8389599349) (lf 6862945487022662680606)) (node (node (lf 990895282853224602) (lf 90162503909396) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 61028197556239) (lf 1108019656671526986) (lf 61028197556239) (lf 61028197556239)) (lf 3408145) (lf 1157540562351046668)) (node (node (lf 61026184060967) (lf 82468338450454) (lf 61026184060967) (lf 61026184060967)) (lf 122609976631495) (lf 3391829) (lf 141300398063658))) (node (node (node (lf 352283) (lf 8781532959386884407304) (lf 352283) (lf 352283)) (node (lf 67623924883483) (lf 1098968476816850980) (lf 67623924883483) (lf 67623924883483)) (lf 1826977) (lf 7379409281792660979736)) (node (node (lf 87421443301523) (lf 9224263826554996965388) (lf 87421443301523) (lf 87421443301523)) (node (lf 112163609419908) (lf 1107993268392067114) (lf 112163609419908) (lf 112163609419908)) (lf 17114783959) (lf 7379508364282998194206)) (node (node (lf 270367) (lf 107756703268884) (lf 270367) (lf 270367)) (lf 7583965263) (lf 3408159) (lf 107756703195156)) (node (node (lf 11879702697) (lf 882787995303313430) (lf 11879702697) (lf 11879702697)) (lf 8120901657) (lf 3482023) (lf 1157533969039278148))) (node (node (node (lf 774704907479523460) (lf 76969169551372) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12684992669) (lf 945846087204814884) (lf 12684992669) (lf 12684992669)) (lf 16644964520) (lf 7895981166252251250712)) (node (node (lf 84628054252200188107210772) (lf 738668407570071566) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 44535120453641) (lf 1108019656671526954) (lf 44535120453641) (lf 44535120453641)) (lf 16980599003) (lf 9371783759039157452854)) (node (node (lf 98967322140804) (lf 1098986069003108372) (lf 98967322140804) (lf 98967322140804)) (lf 185823505580115) (lf 3162419) (lf 84665214181402)) (node (node (lf 64324987412501) (lf 738675006250450970) (lf 64324987412501) (lf 64324987412501)) (lf 138003542139035) (lf 3391869) (lf 1157562559563251828)))) (node (node (node (node (lf 13221798021) (lf 693629111956094984) (lf 13221798021) (lf 13221798021)) (node (lf 135252682408119) (lf 1125984577425653786) (lf 135252682408119) (lf 135252682408119)) (lf 16980353181) (lf 6346391609265000529936)) (node (node (lf 79724190736521) (lf 738667308058443788) (lf 79724190736521) (lf 79724190736521)) (node (lf 466977) (lf 108856349179942) (lf 466977) (lf 466977)) (lf 1144046262788145326) (lf 7526983236581629083676)) (node (node (lf 981886983952629915) (lf 1098956382189207566) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 114912724033677) (lf 945863679390859332) (lf 114912724033677) (lf 114912724033677)) (lf 3285391) (lf 639588115115261964)) (node (node (lf 3959791659) (lf 9002704744784033169430) (lf 3959791659) (lf 3959791659)) (lf 1098999269653364932) (lf 3457353) (lf 1125990074983677985))) (node (node (node (lf 110512261243017) (lf 74770146476040) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416622761) (lf 90164919844900) (lf 12416622761) (lf 12416622761)) (lf 778329) (lf 7379400274593406222360)) (node (node (lf 1243039678521868309) (lf 1125976880844193804) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 2105521) (lf 1108000964973576230) (lf 2105521) (lf 2105521)) (lf 68727329169461) (lf 8043537107742221467678)) (node (node (lf 86441664369572614550798350) (lf 945846087204503572) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 100949364644900102929465358) (lf 3227925) (lf 88520215838734)) (node (node (lf 34637770711055) (lf 82466727870486) (lf 34637770711055) (lf 34637770711055)) (lf 135804653068487) (lf 3391835) (lf 4966400033))) (node (node (node (lf 1155085) (lf 945830694042025992) (lf 1155085) (lf 1155085)) (node (lf 104466222637210) (lf 90164919943204) (lf 104466222637210) (lf 104466222637210)) (lf 1810593) (lf 7895918115857467949080)) (node (node (lf 118208171548823) (lf 1107962482066538508) (lf 118208171548823) (lf 118208171548823)) (node (lf 47834058006599) (lf 1098987168514752554) (lf 47834058006599) (lf 47834058006599)) (lf 2039929) (lf 7527109338470707314718)) (node (node (lf 1319071) (lf 130849266024468) (lf 1319071) (lf 1319071)) (lf 7583965201) (lf 3178789) (lf 134148203487252)) (node (node (lf 11879686289) (lf 945838390623420438) (lf 11879686289) (lf 11879686289)) (lf 14564384921) (lf 3252619) (lf 1098986069003108385))) (node (node (node (lf 1171471) (lf 1125976880844013580) (lf 1171471) (lf 1171471)) (node (lf 4228309023) (lf 1125990074983989284) (lf 4228309023) (lf 4228309023)) (lf 16980517069) (lf 7379481339386699038744)) (node (node (lf 972865490711134344) (lf 78068681359374) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 114912455614661) (lf 1071964470836232242) (lf 114912455614661) (lf 114912455614661)) (lf 9445872513900345000124) (lf 9372026953419035902006)) (node (node (lf 161631833538599) (lf 1126008766681628692) (lf 161631833538599) (lf 161631833538599)) (lf 981902380739747986) (lf 3309875) (lf 88521021407258)) (node (node (lf 103366442524836) (lf 84665214222362) (lf 103366442524836) (lf 103366442524836)) (lf 999920078253867162) (lf 3506557) (lf 8781280757807751200776)))) (node (node (node (node (lf 1188972293469110281) (lf 693629114372014088) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 135252682399894) (lf 9224263834251578359834) (lf 135252682399894) (lf 135252682399894)) (lf 6375989279) (lf 7379409277394614468624)) (node (node (lf 97316510998665) (lf 76969169698828) (lf 97316510998665) (lf 97316510998665)) (node (lf 1564857) (lf 137447141163046) (lf 1564857) (lf 1564857)) (lf 2023669) (lf 8855148809891132719132)) (node (node (lf 15944730714125) (lf 82468338319380) (lf 15944730714125) (lf 15944730714125)) (node (lf 14832738445) (lf 1126007667170033732) (lf 14832738445) (lf 14832738445)) (lf 3482023) (lf 88520081621004)) (node (node (lf 24741897609229) (lf 7305649325995941199894) (lf 24741897609229) (lf 24741897609229)) (lf 47834326425623) (lf 3457357) (lf 141300398063654))) (node (node (node (lf 900812294652502148) (lf 945830694041763848) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16711622825) (lf 1107975676205776932) (lf 16711622825) (lf 16711622825)) (lf 761889) (lf 8043483061248158040088)) (node (node (lf 1237015) (lf 1098955282677383180) (lf 1237015) (lf 1237015)) (node (lf 46734412161093) (lf 115454224252970) (lf 46734412161093) (lf 46734412161093)) (lf 1135043461982617780) (lf 7822194193255813709854)) (node (node (lf 105014032031887) (lf 2818883604) (lf 105014032031887) (lf 105014032031887)) (lf 122609439662223) (lf 3211543) (lf 88520216100878)) (node (node (lf 1071961176731410574) (lf 945838390623158294) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 9076798002144061571222) (lf 3408225) (lf 115459526115370))) (node (node (node (lf 86321394720901) (lf 8781596009781667708936) (lf 86321394720901) (lf 86321394720901)) (node (lf 4094124085) (lf 1125990074983792676) (lf 4094124085) (lf 4094124085)) (lf 2105553) (lf 9297870665461944008728)) (node (node (lf 819742003801809042) (lf 78070291791886) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 118211393167559) (lf 130849266286634) (lf 118211393167559) (lf 118211393167559)) (lf 16712130805) (lf 9371765736944066543656)) (node (node (lf 1351717) (lf 107756703334420) (lf 1351717) (lf 1351717)) (lf 14027448465) (lf 3260711) (lf 88520752709654)) (node (node (lf 168228903354419) (lf 1125982378402594838) (lf 168228903354419) (lf 168228903354419)) (lf 16711884953) (lf 3424633) (lf 1157555959406379078))) (node (node (node (lf 96217938927759) (lf 675616914885754892) (lf 96217938927759) (lf 96217938927759)) (node (lf 12819325103) (lf 9224317882944665042980) (lf 12819325103) (lf 12819325103)) (lf 16107798700) (lf 7822230218754297856024)) (node (node (lf 1269787) (lf 945833992576647182) (lf 1269787) (lf 1269787)) (node (lf 14027399367) (lf 108856617779250) (lf 14027399367) (lf 14027399367)) (lf 9445881521099734106334) (lf 8043735281518988918842)) (node (node (lf 26940786663433) (lf 135247849668628) (lf 26940786663433) (lf 26940786663433)) (lf 64327135158293) (lf 3350935) (lf 90170758348836)) (node (node (lf 134153036538020) (lf 1107970178647638042) (lf 134153036538020) (lf 134153036538020)) (lf 6241869909) (lf 6346364587667236257808) (lf 639585917232857096)))) (node (node (node (node (lf 9740205152083657228297) (lf 738665108498317320) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 3825639449) (lf 1107970178647932954) (lf 3825639449) (lf 3825639449)) (lf 17114587355) (lf 8043492064049366286352)) (node (node (lf 10403111059) (lf 76969169731596) (lf 10403111059) (lf 10403111059)) (node (lf 1548473) (lf 945864778902454310) (lf 1548473) (lf 1548473)) (lf 2023635) (lf 9371765730346996776988)) (node (node (lf 103914386186381) (lf 891797393312530452) (lf 103914386186381) (lf 103914386186381)) (node (lf 61028331806791) (lf 1098993765584617546) (lf 61028331806791) (lf 61028331806791)) (lf 3260681) (lf 76970780270604)) (node (node (lf 12684992677) (lf 9076536757075279380502) (lf 12684992677) (lf 12684992677)) (lf 119311441748167) (lf 3227987) (lf 3355787297))) (node (node (node (lf 614413) (lf 74771757154312) (lf 614413) (lf 614413)) (node (lf 67624193450035) (lf 891802890870800420) (lf 67624193450035) (lf 67624193450035)) (lf 1827037) (lf 6346391613663047041048)) (node (node (lf 1252030385236410391) (lf 7748515293456293724172) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1459212463857270853) (lf 891820483057057834) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1684415537923153974) (lf 7379481342685233922078)) (node (node (lf 8191210140627843104918) (lf 115454224154644) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1071971074416623758) (lf 3326231) (lf 90162369667092)) (node (node (lf 7583703087) (lf 1125982378402332694) (lf 7583703087) (lf 7583703087)) (lf 5973385289) (lf 3244399) (lf 135247849406497))) (node (node (node (lf 112710479126669) (lf 639588117866725388) (lf 112710479126669) (lf 112710479126669)) (node (lf 12685107381) (lf 9076680879959936892964) (lf 12685107381) (lf 12685107381)) (lf 958501) (lf 7379472332187444281368)) (node (node (lf 963870386419851410) (lf 675618014397382670) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 14362984647) (lf 1098993765584617514) (lf 14362984647) (lf 14362984647)) (lf 69827377979451) (lf 7896026217641687826484)) (node (node (lf 99517413531813) (lf 135247849472020) (lf 99517413531813) (lf 99517413531813)) (lf 16174948497) (lf 3506473) (lf 82468338409494)) (node (node (lf 33538661834789) (lf 738675004102967322) (lf 33538661834789) (lf 33538661834789)) (lf 104576584825608357357961290) (lf 3187075) (lf 134148203823137))) (node (node (node (lf 113260302041231) (lf 693631311784656908) (lf 113260302041231) (lf 113260302041231)) (node (lf 12819292319) (lf 108856349114406) (lf 12819292319) (lf 12819292319)) (lf 69826572574767) (lf 7600896311467144855576)) (node (node (lf 87421711769747) (lf 882783596854001678) (lf 87421711769747) (lf 87421711769747)) (node (lf 13490495625) (lf 1126008766681628722) (lf 13490495625) (lf 13490495625)) (lf 1056893) (lf 9372026973210245202010)) (node (node (lf 11879653541) (lf 1108000964973576212) (lf 11879653541) (lf 11879653541)) (lf 119311307530437) (lf 3178821) (lf 882795691481792545)) (node (node (lf 30239992635415) (lf 84667361738778) (lf 30239992635415) (lf 30239992635415)) (lf 14832853205) (lf 7822104113566684741648) (lf 74769609424904))))))
set_option maxRecDepth 524288 in
private def p18338 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x226282850b053a111404380b7056204fc36a8453017602e437e81c306d6132c1db4087810e144c2f385070a0a142c381825d07f6142438084fb05560a941a784ed0dca12940f940878a0a142c0a480bd0a121c0427d845708a6113415882af0a8217540438685078e089407480e7002202a404e86fb0c4a004c37c828d05822e12043c45305620aac07880bd0a0a1424285845705620abc0438625013a00ac016846c810f1414284850b0e02022437e80870446033c36c40878a0a142c04386e501121bf4282850b09f617542848701077a114c15882ab054a03d4079800703f2129426a40f385561414284850b0e020ef427d82a5000612ec0f984a509a1033e15882ab08a603d428285090a161c041de85b70a0e1c0c1fd814909f600bc01386f9069a10f420a86d5018e000a044c5050a1615ec283870304ba0524284870109f6033c06580d10daa070c10d826f05261414285850908a60ac415580f5011203cc312802b08d903ce285850503821b6401380028113142c282802d005e18940e086d8810f15ec2a385410a0e1414285870304ba052405e85090e0213ec22b82b1055e088436e86850b1e10bc1de83c50dfa1be42eb80cf01a21b540e1826f052604c403780990c4a0224285850508a60aac14381c1010e1b64098802f0daa033c07940898a0a142c28487010b1e0f1437c83bd0dfa10bc2a086dd0d0a08842bd85470a0e1c0c12e8149017a13ec38880cf01a21b540e1826f052604c40e080890db200bc382458f8a0a142c28487010442141c38184ab0b1d12ee28285090a161c0406580c90dfa12ec0e146dd844205241e380a701cd170e04f80028a5307bc2e140bd8de602f43788002817b141428586ef0d0a0aac15286dd0a5202f40f945298a16141437280bd0a0e141428587030a121c042558528817b142c2828453088a0aac14e8497093608541db80bc8de7142c28482af0556002c002818908cd1b7637987530a1614143ac875d0e561dac36e87630672123a3b5c7530eb21d7439585050a160abc14e81b50ecb0ce4244475d8a161414157829d00de06a40d986dc8de71bcc14e82af036a06943a9875d0a1614145b0831b09111bce3a985050a161b742458762817b1bf405e81c28ddf175c37786f1813e1daa377c00308a60ac4155800501e9175e15882ab08a603c21a7c4ab069d14a63e1879d05560a743b2820d0bad145e28b85288a8b17c42a245cd8bc21732376c3650dd72d1c0eb46e98aae1b862b681d68daf06140b3469f87b62d22311c50b0a1211b22ebc1ff0385170e284850708a6113425b849b0711163e27d85d509a9150e2a185e90a8115862e3858e894f002c00144338a3215821c5c15f03f10db6230817c851b135425283908387141428486f10a16141c229844d08e6070c14683c1078a1bac37482c107110d3e12d84ec851b070c285850708e611d4282844d05620a941a7828d0d3e0194095428d8a0a1424378850b0dde141c37984fb08a60ac415583fb04ba13b40f885e7051a088c11285130dae19e42e180f5092600bc1a586e8869f141428486f10a0e1bcc229844d094a12a41c541f184ba0fec26a84ed0baa17a42f341c38a16141c23984750a0a142437886ef0de613ec22682b1054a07c436b82230386129c1b684d50baa175c28985150bce17142498433069e13b4311825d00c22e1a1b6c5050a121bc422982b105560ef41e083c5078e1bb437586e90cf20db459c44a78a0e141428486f1094e1bca0f8c50b0a0e11d428285090de21bcc15582a5053a126c25081f10dc212ac3f38b889717070c2494b8984a21b9a3f3c7e70f7a090c3e14b8782561a7a5a4c24316912e16285850708e52e0e099810c96cb006c2a8c5510a37177c28d455b8ab62d941694b8187560b7a5bfc0a300052df61ed8366820b0414001412782a2049a5bdc15104c209d41594b798582101c18c4b7786a6116c178833c968b090c0ed4537968a14da5bac5150bad2dce0a8840d00ca04a22d3c5e90b4d2dc62f085368ae717a42b94b6f83d20a4c2b985e90af5195632b84ab0ca91e560a980f308a60aca0f8c15f04c607c2076c15301d904ee0a7813a8f271e4c3ca82b2849f09d41274b5796ae14da079c15301e5154e5ab855296b30e5c5ac82d28aeb17c42ba45e38bd2150a29dc5cf0bc5143e29d850f0aae05b25b6c5570e63170429d41b1835606c43984b6b96be0b422c4c5b50b112da62a785508a2314442ad4b678ab60b545b2c5110b151436286816e96c70eac06f4b3f84022cfc5aa4b618a161424232846705c205c4168816b16bf16242da855896bb160c16a4b5b85aa2d661b485838b062d5e2f0859c8b2b173c2ca4b558402076a1c5c38b0dd515fe2bf859a8a57177c2954b5384020e545a44b5183b22d1c1b34b4f8b6a168a2d0c5c10b412d361798464969705c40b64b4986d2076c5a3c5a30b6a15ba5a2c5e10ad12d0e0068002968305b4286c5530a1a15a40ed4b3f82de2ccc2b44b3d83ae15a4286855302d91f8622f87e08a9f177c2a7456d8b8215b23b8c08f01011dae3b8876b00921eca3b8c04700961dc22c9cb370b2515fe2ef857e9677142c28484649673000c01480f4966f17842c145658b9e159259ac563166717842a94b3186460b523b1c76303561d62597c1ab02dd2cb61a581c30921) (ReplayFast.packedGroup 6 0xc6c15584610ee62d843c142ab8f8e2d843cb42a58636070a146c50b0a0a12220d8c1710b8106b6009850b0a0a0abc14e81b50eca06ca0c4c30b05850206012809c80af042c02b807c80270204009808b0f4e012c3e54081856a141c285847308ae113418c84750342062404087e10f0d062615a850b0a0e11d42398457089a0c640d082ab054a14a2009c0130d0a1f7402587b88103012c3bd845f0f79004e0408013031206b40d5803f0e3106b615782ab054a0a740d84189835a004c0c48287855e0aac152829d16c206c60258792835b006c00941898646006a040c5090a16119c23284570d0a111419d8081030a1dc417f818903620c9c14641898a161424232846701020bfc0c282868103142c283845708a60abc155830103120c540d084788037012c3d640138a12142c233817108ca0b8422b8685088a0cec15782a50faa1ecc35186d503461b6400981ad0e721dc4040870b010a006c16884ef0b151b6615286a3055e1b540d187d508ae1a14222833b0f360c9e284850b08ce0abc1558b6103121dc419346d58a16141c23a46a38f661424285846708ca141c22b8453030a0c0436a8479062a1a8a36ac1a10d4700f439246858a1614142454625801e0b1a311c02f046a03d22f8c08300fe17a60e4809c8bcf133c26045e18186038401b45df88520cea2ecc3cf01e9175e10181da8a8706542a145d184c6071415945cf8402075a2e3c3d301e117060ee81668b7f0d3c2ab45bd91fe0b943fb45bb8732081c06245b9872a0b4a2dbc00b030a0bf42a541eb830607ac0b345b587260d922d9c39305b916c600280028af70bfc2bd45af86620bba17bc33105ee0b6a10bc39b0591084e10b8297042516b61208b548ac30bcc163446d87060b2a0c3c18708d90ff6176856107f916a600680090fdd168e00682c68b2f00041654591966e2cc22c7c1c903690bbe17782da8afb0bcc16d457b80120b2227dc20702dd04c627d81308af30bcc16e4577801a0b2416383c9080e116a2b8c3cd08d915761b2855b85c215361b882c88a97023c01a454382e2059229fc2c705960b841b8853d85a614ce2c183648157075c05583648a630d6c04d4525881e09ac05e431386260b2a291c31b05bd14861bb81e70dd9147600782ca8a33003c0b445038016170a25ec4f109790c9e23d83268a0308a410644d58a021352269c50109a504760a4811c811b053404644938a06124a075c14b01d513a627f84e889db13fc27644eb89fe13aa28ac5bb0b61144e2dd859089f716ec2a544f98aee15c227bc5770a7d13be2bb852089b716d429e44d18b6a14ca265c5c70b2d01362f4804c897717a42d744ab8be216b2248c5c10a6112162e785248907178428e42938bbe0a4a21ec5bd08790ff62dc843c869716dc21e42938b660ff2098c57d05250136291804c825f051c097412b869604aa074c15101d1018e031813081f7055407d40cf82aa033a12dc00f059102ee12d80ba813b055404e409b82aa026a04cc155013104960a8812482470544091412982a204a20a1c14f028504fe0a7813e82a7140c59640f582a603d2077c15301dd03c60a980f088db142426d413d829e04f20a0c14f0281115628284f8885f141427b44158a0e13ba05cc15301710fee1338b7287f317642ae43f18af20a4a1e3c13300fd0ef619c82de8687023c035433f8686110c19f439b85c20b4a108c0a104210c9e19383230e710e2e0d281f086f70f741b3436b873a0b521a7c5c10ba10c9e193834f0fad0c9e193832d0fa90d3e19287dc869b2dac0b742b18b9e16fa146c28d0f050a1e1438772851b11843e3428788c21e5a12ec09f0266037a112c09f0266044a111c39706d1086e2da85a306d107e6279848483e304cc04141c396ce05ba009c4830902004a098c267017904ae2818b8a823711542248265025503ee0e7809881e72cd40c940e9800a0492073c5030921033e1ae8098817b054409540b981a208ac05c40bb89fe0fe425784ec81730f3c07840a98ab605b2045c2f3167502260508002810f002417a82c680a714642a640138a16141422682b1054a02f4009812b0d45004e5c285050a12142c38082af053a0a941558087016e02243ca868508ae0ac405e809d0c4a141c381808b015212a425586fb0dca2de437c862300261c14029838b0db502a628285090a161c04157829d054a0aac04380b701121e543428225078e141c38184fb03e1022e22b80bd0a0a14242858701055e0a7415282ab010e02dc04487950d0a08941e382b1013a1894283870304ba0fec0a484fb08a61114252849b09da179c28985b70baa134425c83b70dfa0e641cd87270e1a022c21e40898a0e141428587030a121c0427d80bb0d0a0f1c1128089094a07c2044c5070a0a142c38183fb04ba004405486fb011202ec34285090e020f1c11280b9014e1b9415582a503e502e60a480ce8113021c05b850b0a0a114c22282b105560a7407b813f0daa03ec04486fe8153021c05b85070a0a142c381825d07f6142438084fb08a6113422282b105560a7425483c101ce03dc09f86d501f61bfc1f883ef09ba0d8427485eb0a2a16a41bd80a90171039e28285090a161c042838703010e02dc12e83fb08a60ac415580b90782052411280a9019f03ac2a1811a8177021c05b85d68113022405cc0f10d09)) (q (ReplayFast.packedGroup 6 0x11745014bad88ba28724edca210096281a3e1c7c3139e012c4db47c3975e127424b89db0f862eb427c8bc113a6079c0ec824317392f060258bbe8f8711743e149db88ba276a5dfc45d13752ef6025898e97772ed404f8bb993e62ede02589ee976b2ec44d34bb388ba26aa5d8c04b13412ebe07b80a4975b16941ec845d07b6274a5d5c0491279154e2a9816c975313e42e74ba789f601c42dd4aaf83fe080c5574ba580962cb25d1c94d014624723e1c7c31231136617c84d908c92e864b9833911ad06c62ce85a5166613e40b681b10b9d2e7e4f6809f133d2e764da809f13fd2e6e0ee870a97330e643c185d6972f012c02288ea90b7011401f885a972b277c04f8992972705b40d881d69723061417e8b8d0ef51d7610087368b6f2c8456a849d008600f4591890d1192090c1de85b703b60e4c427856901c61d725c7c76305fa2dca5c6c23908d52e2e103816c9713280404f89b6970f012c02288f696e72dcc01949e384ce048a4cec9e313392e160f381d6970709840914b7b884a0eda5bcc049008e2ad25bbc049008e2b6219bc337066609525b9c3cf04690ebe1d78b6b866a0b7a441c03d11052d8601e88b287432d3c2e942fb87420bec16e4b5d848a2b4a5a4c1ab0a192cee101873696730be41d082dc966b270c04f8a0a965b26bc04f89f893132cb405180a113112cb64f4809f1335278e04f89ea932b265404f89e293b3266404f89e6931f244c04f891c8fb71f6c050898e925f2c740518a1a8fef299c05189e68fdf1fbc05180a113191fbe50c809f139d1f9e0a4814b01591f86051892e8fbb248404f89168fb7276404f8a228faf271404f8a0c8fab1e542c185d08f8f14ac2b340cf8062033c01b45ef86ea1f1a28ac5150bdd1f2e1bb85d08f9310cc2e547c786e625423e1c09f12451ef610080a88f73038405947b385ca0b423d6c17707e108d60478001006608d401a47a7887e112c19d47a581da00c23cec1c904a51e6e1cb82d48f2f0e5c5ae85d08f2b0e5c1694787872a0b52076c0ed01e20f5401a478580ce01ac20681268a630eac16e406d80ce14c4036477b80020bf401b426384ca098c3bd82a104ca098c04d80668f072d1c1b2477b80da0d6c033477785ca0b4a3b9c261024d0e4621f844107211dbe11580f08cef03bc33b476b873e0be416e45dd84e6014c2ee476986ca2d5c06143a385f20e8c16e476583ca173a3b1c2fd05b91d765b880c2871f0ecc16e438d871e11241c647598b060b423a9c1e50e1709141ee8b5089030d443a941bf837e12021ddc22907751a1600285c280670014019450184fa14021f7c2670e150a1614283ee88b70a14342445786be116a11cc23908ad188e1ea862280c7102c0314235846a03c21abc3570131119e24a84668ea70d4c16343f580020b221f9c3f5087e0fca3a5c39d05a5100e20184148e8b07140d945a7801606840b244818902039a2a0c27d036503ae075837d0b4e150239cc49509151cde27984c2821f053c0a8810f0df11cbe0c281648e57135c232472789ae119a299c53305a91c960d2807c8d1b05240a681470c0e00b434647218296051c1cb80c08e3308c41e980f48e2f040c388c40502511c3624c84548e1701942a14387839e02721c2c385070e0952379c2dd06a60b7a282c269038a068a227c009058910b60008b8287df10b422a4313801a0c4a1ecc37506cd01a61ec844f088e14141b083ef083205440aa86f3001a0c54034470385e611a2379c155029e054437980670002002c085823b0e16012c3e087850f921c0c3a5470b8f4a1ddc3d087030e891bce0d086f28e0b0e4c5ad470383c60dd45a8470185c205c423546ff82aa053c03f46fd8dfa012c022872e8dfb1ec402187368de71bf402586fe8a0b053c0a882a305361be4379804b0a0a1eda379c14f02a20a8c14d87db0a0b028c14e850488331bcc20c46ff8f9211843c246fd8f4a11843bb46fb83c6076237cc6f90f62011c3b746f98092012c3b4425185460a6c12846f3809600f439044198e2e00fc3d84273883209cc09746f189ae11aa377c31b00fd01ee1ab807a8dcb002c0d081688dbb0b9414346db8266089404f86d982161b5620280bc8d470bf416d43bb844e059a1dcc3bb08820ee2342c42d0285067621f844b0681066e0cf819b04a506660cc819d04a517461cb83648b830f2c1db45a38462058a03dc1c900f602622bbc28108a9150e20680bc8a5305a411781648303001c0c081668a17101c12a450982ca098c0b3450787b60da200ec0e30039109e13f80d5084e050a282c251021513be06282d509ee162a246c08f000a06b40348267024d0f5e1eb823901e9116e0e9809c88af0f5c0784453800a02f2226c3150b45111624a83eb050612221f5c49509190c5e18b8343892a11da009c0130ba10c9e00985768603004c5bd42b380262dda12ac01308b5094e00982b283ef094c14a825483eb07dc14f81f4855f150c0c942ab865e04bc0298598853b028c1f5810c8067023c019428d801e0592143c39d040e02a20d6c0050685022e09681a50105016e02d809c8037014c21e401380260694157829d035a022c0da828d06360aac143801a8557004c15781ad01160a740da828d063606943cd8b610fa906b600981a50a16142422b8453055e0a742338465035a0c040da8185051a) (ReplayFast.packedGroup 6 0x81c27d8737098606942f7895a89ff1d4c3ed856f129e090c0ed81ff1781139627e84ff09c9253e3a9870b129e263a4a9c1ff1725253e4a2845d072e1f6c2e9855912a2125c4a9820309862cec49b816f09e2253c0d287388fb716245a787950576174227bc4f70a222e9a3a9c75309b2012c4b5475389b22522385c0470e16012456e470b96f2011c2308753126e0dd438581dd007622543728a288ea7011c2308aad07ba09145a987530fb60dd438581dd0076125c52486e511591f6e024894a8ea7011c3a9845d148e25441ba870b00762f523a9c7db0ea625423b4c0f706c21da2556c4d9126a136401d837508c2011c5598a3f1736228a49ac047129124ce0c285a689b30d8426c483d873220f23b4c0b70149136608b84d90ed124be212842e89b3045c02584d9128a0dd4230845d14762ae40658499105e2af407183db07b2166c29580b3007e0774372889e907b081c1d0476989b2118422e8a911606125c5828399040e293c065883f12b20dd407187688fdf2d5c1b245ef89e21ce2291c3db07b1136608b84d9156a011c08b8b3509b3045c1bdc04917490c5e29181f8822f045c26c8bcf06f60c5c08b84d90bde2abc0f086f7914e1a7e01f8ad489b3117426c837b022e17bc05b80a501ee012c4978b1f178e126459144d98bde02dc22e8117062e012c0218b1f121a125419c83bd09b22dec24445ef822e17bc5e7837b062e045c2f78ae104022e2422e8adf09322b8c1228b550ad22ccc01d816d178a229a2f7c047022e012c3f7437b822e09ce541804b154d078637285a7037707740b88b3c8263275404f8a1e822f1a7c1ba86f7022e0c5c1bd80b7014a03dc07284610bdd03960ff839906ca16742d28b711666173427c85bb018613ec0b684c30b9e175c0a3826d01ca01c40dd84fd04e6078409845ef926a29221bdc46106f516b64de809f14090dee49985ef08ba01241bd856f0b5a2d54122883c86f70dd45a7837b126124ce5248047173d20f65258499148d1bde08b8317107a1a7c499837508c228dc10183990a420d9451a85a5093213e437b8a38943723940228a40926b012c536493388c228a2498ca6f093229aa34fc83d022e0c5c230893312520e64101892d0d3e24d424c845d126120f608b883d08c225ce02388e380922902428c991013e277241ec4610bdf27640258b9487632d2c0b34117822e0c5c00083b103fe17bc1ba81b1107a032c4298adb01c600f442888ce907b000408b83b10bde0dd40d881ff062e012c41e80e3007e22b4428cbd10dc906c61cc81b106c917be08b83b1062e17bc4bb845d129625d424c897904862f1c0218b3f12e62e843fbc1a507d517be1d88117062e00043fb839903620da41b2804b07b617bc24c8954836307fc0d847f78096254a1d0c3db0e6e0e841b443b1822e0c5c1d88aab04060e64540893d06ea14841b28aa90b4a126427c8aad0def090c2eb46a181c6030a1d8cbaf06ea0c5c08b83b104060e641b285a509f2075c0ee86e50a6f012c01f88948763012c54441178fee117429b8375062e045c1d8804715b62b6424c8add048a0dec5a38b5487632e74350809f143e287410084991442010c5a488e30762286a350c9d513a6080424c89d70086090c5a488df167e27440d2833907d5045e1ba8157056a269c54085531552027c12083a309322ab41f981f717960f7437b81170712102c35047f780921fda41ec0cb10751fde22e8537062e16dc3e187f7013e012c5018499140e00fc1ed887d07b21b942d281dd17511fde100845d009626ec24c89bf07b600fc1ec88710b3a169c5998b4a8f8719dc04f877b8096281233bc04b137916de5d8809f176d154e4f9809f134d14de29b87dd008e252a29bc04917790ec624a83b081972e443b1818501961dea1d8c339077a111424483b10e190c5e3e180b7014a03dc18b85530a6e11843fb4553862e1f0c5e484b90a6e12745918ad5154e07fc5e385b7163914de18b804b092e2f321c6c53703ad0c5e18b838d08c2125c1d7c45d14d50e3623087c3016e0c5c0258045007e0e34472888d171e207a1c6cb3917920dd43e182b5092e0e340fa83af03ce291a1d7c0b70022038c33b4317893a1f0c5e48317075e02dc24b8b9108ba21421d7c0b7009600fc5c8882503fe20f43f583db0aa6169a18bc49d17920dd43e180b7056a00440718bd7062e2ce424b80ef071a2f74000803d075e068437285290cca07cc0c7825f0d010ebe4658899178e234218bc497075e2ce426382f70dfa095418b8bdb17bb117456c4bdb80862f6601e885e862f068418b4bd78f862f24071804b007e125c1ba8bd5016613442b781d708ba07fc5434bd583ba079c37288aa97a307745e84bd38f8e075a2a9c3d902e2154a5e8c1d70f8e02ca5e7c46114852f3622e8ade979728bc556889917372e6c3724bc9892e11744a8804b12e9131e19c83bd092a131c2444bc783fe2d225e2c1710b4d2f0e025894e978324f45d7c04b126d2d261218b48975b25e402589548f8711843e1475386e61d4a3edc1e306ea1c2a3e1c7c3013e2eb424b8baf08ba1f6a5d7c04908ba2c7a500c04b14012eb63e1849d092e0ad41c6809f07e62eb45d78bc106ea1c2c0ee81e70076012446686e514d52f061ee8245009225d41b981f70ded2ebe024845d16512eb604f8bad0096))) (q (q (ReplayFast.packedGroup 6 0xdc41ba87a300120b2417082f50f2a1ea22a6c54d0ba11da62e887950ab61e8a3a9c03f0e29143e0fd879f0ed21d4c3c187550e86078c3ba800702ce1e440b8850f017d1e0e3a9879f01421d0c0f180e50ee91d4e3cf81fb0ea51da63cf81fb03ba1d4e3a1814b02922f4c05646558296051c32a86428e43099405e470b807e1eba36bc14b029205340a386270042181a138c271025d17be0d5816a8bbb0e543de45d7801e059a2eac3b9076e0f2c16d421d84ae08722ddc40d0251087610e83f08b6f074c04c441b83ae15a459b874a839709f40e58252882b038c0594115822a042a204c49508ee11cc134840908290ffe1ff83c908360952285c0db01be0f4c2158254868f0b2416383c90a15015e0008056837f0d1c0df454b800a152a0bcc17902ee2dba0ddc169037605922c1c04909ff011c54044d9826222920f0c45d16ed04c60ff81e081cb001c00140a7830a001c0b3401b8036029c072813108ba12643eb41318b060dd4098845d08c213fc26c80e5014e006c00087c30b760abc2db45bb893226722c1c13101ca029c5de413189fe136407280a70fba04c41ba8553072a0d942d284f900020abc2e781e313b1136626c80a701ca15922b9c49508c9039602380e509ab012455a43c5809226621e0c45f15710aee22f89ca81cb011c1e082bb01ca0dd400d8001093a0f14157804915010f160248ada8783011c26c82e380922b2a15dc01b08c2117426e8049126107a615d85b881cb2eac07281e908c2006c000804712520abc1b9849912a107562c3858b0ada14442e781d516a907a600d849903d2006a15cc58305a507a624e845d130d039626c8934814f07a41ba80e50036029c3ea82e508c21174149803f09320ae2149c499160507a605381e88443012c4a241e9928a012c4ac40a781ca0e5c3b484ff08ba07a41ba87970faa1744171859d0b4a2d3c149846116e2173427c82211556012c05342218406130c26081d7018a088403985dd09a907a6072839708ba13fc2dd84610fb6250c2b785d30406175c26081d70442095c0f485730baa13541e283c10fa916ee072800103fe11843ed85590ade05bc4a981db032224a2072c4d901ca2bdc0d8c04b1565039600d84d908ba039424c8aa081cb118427f875306ea1da400d84d90002039458d804b036113fe24e801a8363137c0d88a3e89bf1274568401b8e16006c26f84ff013e276a27fc9bf009613fa157c395055e0d942ce85a5166613e40ea85ce89ff275c04f8a2089bf006c27f896106ea136457f846114ae11743ed87970faa156418d82e5157a2a5c021803d09bd13fe27f85ef06ea1f5417282e1052602dc00d800108c216ea2f7c01b1759178626082e1099e11aa2ddca39105a06145c6803689ff006c26c846114ca2b4c55281ff03c200f4463401b8e16006c27f8b2d00962cd2079c1ab01e50ec60a485ba83ab07740ea83b08b77052c05745658bc216ea27fc01b09fe0dd438585ef04861c842b2809f08c2117436b804b143a1e0c24b82af143d1b5e4ec86d713ba0f6c5a945658e4217bc121801b09fe0dd4385845d0fe6012c4e984970aca0abc4ea4783800227d424b89f7072a0d942ce85a5166e13e43bb81d903ba059c0c2880e8daf267424b89ec8acb00044d58497135a0e541b2859d0b4a2cdc27c877703b21b5c40342af872a1e0c5aa40f381e607740ec85690ad62ccc2b282af02d503ce0b3816902e20654079816a8fe71174230899d092e2e7c1ca83650b4a13e45aa88508e4317bc00d870b09b2178602585e08bdf006c27f870b000217bc230845d173a2e541ed83d90b3a169459b84f90e42027c5018497140a27bc1ca87770b9e1b5c4084721800226ec24b89bd13420e543bb85cf10121b5e0ee86d68bdf006c38584d90b7517864e4809f142516ee4fe809f136513de0c2883e89eb012c57b429386ea17442d284f90b3a2ccc5b88b37072e00040ff82d302de05b406181d7018a1e5c17082e5034a01d40b880e103ba078c096831b006e059c04187f2847f2b2c01f88a2817f051c0a580be803713fc1ba801b08c208fc1498043007a012c27a87d505ca293c4138933112d13d62e8859d166e2ccc1cb82d30f2e0b9418d845d149e137e15c849709be06940d583eb108222d43b8890289bf13ec0b58bc511710ae65298843126622da149c01b14f608fc27f83750ba2167459b8b3316e216941cb846100360004169879705c20b9418d845d1572125c149882f1576061410385e08527295427b85bb09f6022c473423f803613fc1ba84d9047e2bf41cc83650b3a2ccc2e68a8f040e13ec39b84c3034a17bc57c423f89b2117424b8afa803713fc1ba870b0002118422e8939072e17443ed87970faa16742cd856f0ba60d1415c82e305ca2dc4390801b014e090c01e81db03b207fc0ee882b092e226c3728a34814f256c4ae8a888037080c5cc84c303ae030c062823f09fa13d427184df014e01cc09782930035257624b8a8692b70c6c2b78559000207fc0b6816f03ae03140b881a500ea077409681670106239249cc45d09fe0dd426c893914fe090c5cc8aa3092e2a8249cc45d09fe0dd438584d901ca24e40258b19129f125c58d4939959e125c568482b946e1b5c41544ff8e16253c27f804b0fb913fe22e8753072e1f6c2ac85d309fe257424b895f1272) (ReplayFast.packedGroup 6 0xa60ca8027000e0592013c14702960084035850f012603b431f802f004e098413582650c8a195c321818b0c82046c31e81590e7e00a408f877c8237170c28040278a1e01ac01081470296024c076863f005e0414287806b0042051c0a5809301da18fc017814d0bea0514322818b0c82009c11382290c8618f40ac810716fe044c3c4801b017a150c361840b059503b613381a2805f051c0a5814d0bea008c31e80250c8e0024000814500221b0c076812104c2099432281130c86062c0ac8641005e01ec329864b06be046c32683ff0c9e0b64094c2cf0f01046e0a68147029617d415b81290c9103b60a58147029a17d4012864708a6150c0764093829a051c0a580210bea143c15081cf039218fc320818b0c8a024c004802508a61b0c2a1864701db102c32482b70c99024e082806a805f0a44147812b0f9205f2013c27d0f3900860498525004e00ac01080ed0236059c017411b84560f4c3ed40f1813216dc1ad8478805f00bc013802d0042024c03582c9017208ac07880bd052a099c0838211023604a61ad831881e302e41158449081a101409080f101920dbc08d81cf0345046e0a386b90d661ad435d87470d6d03b6013802b0042024c115806b04ca1c8408d844b01e203b40f7412583a611e2076c14502ca201c0cd82750db500be013802b004208ac0ca802f04ca05940f7402f832a009c016802b0042024c05c806b0a1e051c0b0812504c203b436386cb0d8a062c35e807b0d920b640174125804e024c11580bd089204a2076c19502c2051c13080ed0d621b4c0ac873f0efa079c121878d09321e3a076c261032a05840a380ed0d4e056401e871281db06540b080f7086e0a2c144818b005213ac2f28575049203b40ac873f023f1e3c0f384990f1903b60a386a90d4a1ab403d82d90d5600be167871d032e1e02014c19502c2051c12184e10efa056408386ae804f024c05c822b00d6143c0a681470c3a00a4308802f0242099c130826b04ca183c30a861301da0f4c07885c30012001c01383890c1a12840ac878f04861df2076c147029a184c31080f7086e0a2c30d84af01da041c30f84e1017614542744107820e000a076c147029a184c310861b095e002400380270d8618340ac873f0f1a0dd424d8788817710dc21884e106c60f82017c27d028a02f42a181cb04a6103c0e284788053024c05c822b0a1e05340a3811f017a112407880c901da185c014802f017503b605e840b0a860b8422780ec823f099c130860f03161852076c147029a187405e86d50816186c1b7874c817708ac3c180ec812701ac11580b9012602ec002850f029a051c08f85c3020a03b430a85010316184208fc06b045602e404980bb023e0514047802d012e017c180825304fa051c28786bf049e001411581250d820f4c34280f0824b0dc415b82c500861cca05dc005029a051c30786b9005a017c3428b7f00061acc35a81070b8e1aec35b82c50e8d024e0358005017208ac0a6814700ca017430c861d0d0a03c41ea83d30c2e0b145bf861b056e1d6c3e6839705ba1f12035c14d028e01ac04980bb024a0014047860f04ce1dca092c093017608ac0a681470246049413384490c1e04a607880210f0502ee049814b029a051c2fa863f00ba278a049c06b032a024c1328127024610340d6409380d6052c0a681470126001404785f500fa000c11580c90a0203b2049c12508161124049822b029a051c05c837901e2032405d861b0c3a000c00480290e9a185a05dc0210005024e035850f029605340a385f50c86024c5c186450316190413e807b02520494205840d0c9a19240a3814b04d6195c05d85e50bda12ac2658125028e052c13586570c9610ec21b8431080a194418184e10e920f7c1ba830c8253051c0a5864b029a17d40a285bb0e2204a412986490ca2102c207822d060612dc32a87de8d7f1b340c586be8d871c6c0cb877e8d831b440c586c2849f1b040c586ce80d7093c035802104561e1414a88088f0b08ac00180c904191dce115880884230dbc24f821080d7093c0a6814700d602e409181250c3a098413582650816101430a86210c26186c1bc861f095e0d8c27087e509321f8a035c14d028e01ac30c840d000a203c307850f0f0a1dcc14a82a10c2a062c0d9861080d70014407830b00d5203e127822b04ce048c0028809824e11243edc78301e1093e0a5814d028e17d4127826700ba201c2258128849f05340a3814b0bea143c31f824f0c8a062c3ed8640900f017407d47f3831619022ddc05f0b751f6e0e485408f9f103c23c47bd887e0492081c27f02061084202813f01d21f0a3a7c4b706de0dcc2ff4181844e06022dbc35f0b6d1d360a68147081a101430c861f0e8f0adc1b187cc86f302e411581250892101407880c906dd0dce1b987cd0e9a0de43f1437386e61d1c1bb87ce86e70dcc1ba874e8f070324001450f8a1e1ed43c187550f7a0dc43ed874306ea1e8c3eec00900051f6e0a58149029a051c000801b013e034c06487a30c4e17d4165840d00be04923e1c0d300051ef63de81fb0f3e1e443ed8742839b099c12981cd0f851f6e3ed8775076214b42688b330ade2e4a3edc1e317a60ec23ebc101049f098412747c3839e00c23c1c50f0f6a07ec3c187428f7b002400387a308c21dd23c1c0bf0a6a1cc429585870762)) (q (ReplayFast.packedGroup 6 0x2e600781650c4a11c42344099827217c204bc13304ba025606c8093845603d2034c2f50a6100b60a781510df201a4086800102aa0544016841880f7001c39740678aba16e2016c02d00cd01de170825a80df05d45b2816c80d705d40b5406385e60e3a016c06300d601bc1548155029e054415182ad053601a437c804b005a04343c987ab053a027c3d087b700fa01fc3ab81ff072e0694152406f80d605540a787250f3201bc3b087b100ee158c599816f03fe1f0203bc19500d2043c11d819280df053c0a880690df2027c086406b80c6111c22c833d05361d141f5844708b2018c19d86ff0df9018e031806b00de1bf40aa814f067201fa037c155029e0ab414d81b500fa1cf2035c2ad053611ec0da8155029e01f437e406380de1bf2017c2ff089900b6128810e8053108c1db402784fe036c09e4023869612ec1f14021804608ac010827f00d5008601180210dae009c00180c904fa08ac10640278042008c36b80270972000c0648212804f00bc2f5814702920084008850f0046009c36b868d029a181c04a802b0d0e00a434b822b087610e421b828f0516000c06485c70d2600b417682b70d1e08e434c846f0d3612a4276402d8192144c2ed802c805f008401186d70006032401784b9042500be5ba8149028e10e4147802d89a608e434c40298292051c345843b08720a44147802902f605f40d580e70b92144c23082ec8053157c1fc85130b8a0bac0df8153059a1a4423d847f0bbe1a72013c0230042143c21d8291029205340a38011004e00a4303868d005616dc3438697005a1a441ab807b039e1a2c344802f07f21714249402f85220a3c0bd817d0352065c387402d829a051c0a48607087610e4016869d050200bc0df81530d1611ec0e481b6805f0a0411585c90a260bac167869501a2133410a402d887610e4148828f08fa039c2e485cb0a2610cc1b682ec804f008c013802d04fe03342158142805b0524010814700460534303802b012e00b434680270a1e004401785410d1606a40d5873b00bb1254234402f8292051c343843b08720a44147817b0abe0fe428985c505d60b3419f8149028e1a1c23d8153092a1a5a013c02f0292051c0108023004e02e434a402f87260b7c01180210292051c014868d0d220b3c39a80430a1d00a6011802784fe033402e814280470084287814b029205340a386270be609fc01384270c6a008c014814308b604ec2218421085618dc319802f00c618a4030863106061d7c03b82df0fa501de1cb8b7f0fb1018e0a580210292051c313802704fe00a409d850f0046116c0a18443085600bc0a685f3012e018c0d9862a80c7008c0a58149028e189c0c5862d0212000a017c149029618cc31d814d0be616dc04c80fb0c7207440e4862908fa123c394819702ca1e2a014c021004e05240a581470c4e1f0c011c149029605342f98005004600942db8468804f05240a58021029a17cc0a386270a1e01e4319802701a6035409980030c6a009431782d9059e011c3b640278292052c01080270c5205342f981470c4e01dc315818d0a1d009e0a4814b029a00842f9808f004e0a7c08240278292052c01081470c4e09fc1064021804209fc017802701a603fc07640278006008413f802704ca051411382530052074c0e7802f08a6150c3e740298a1e00843eb827f04ca051411382530126052c0a68029039a00c40e380ba80530994113800703dd009e017802104fe033c0788027024604cc106402781e2033c049802104fe0984135820d01aa04cc013810300060024074840b06de041a013c063012600bc010850f00ee01e40018009000e008c07480250816103416c8027020600a2013c14b004e046c33640f180c6024c017850f0296053408082a104c209ac2a080f1017504060108427019e018c049802f04fe051438b810104a6000c00484530a86102c207836f024a041e0a5814d0c0617ec30085ff0c0a0d8c1b984e109321f92067c063012600bc010850f02960534153829f045a08a438b8107084e033c00484530896102c20780990e9d041e08381018202048a083c717020e01dc03c8003029600240038453004a150c205840f096e047c361811b0cf619f415b8680823f19a432e86630cd6197c3308665060612b415b8b128237052c361818b0ce219bc15b8672820f052c0a685f7031e17ea05dc5f90bee062c2fd4063812600bc010827f028a099c08281cd028a008413f802f0126099c08287170296053412981cf0c0610dc145806308a6048c2ff840f01ee0404302820d0bf6138427580d50bca180425580ba820b0a9c0c081a28127008413f809281db1ef409f402f804209fc0178093845601ae066820c80bb0334220876e805f0014010827f005e023c018800301a603fc09f842b0a021dc2017c021000a00bc07f8002805f001413f87c3027500a60a586690cc6199c330865f06060b3c3e940278296062c33d865b0cea1a0c33f8159025100860a58021028e05342fa802700ba18fc04b808f00d6001428781050c8a062c2a08640804f05340a3814b004217d40358145004e001c1dd80290c7e099c0e7825306020a043228659005e059c0838b7f0ca2138c05e854303e6102c28e84990c9a1f443f283750ea100be0c280268053009c003814702960084035850f00520414322811b0fe5) (ReplayFast.packedGroup 6 0x10541d880c30182086412c820501f204bc2a385450bc6013408e85ef086a1eb20a4c92d0292256208cc0010b3a2cdc3ca82e105920dc41748397007a00ec08c8929128a05262d284f90b3a2ccc0008952823300f42ce859b0a562dc424180e3015e105406180c100a204640ee8205002e04bc0b880530bae06fa05dc8ed00020b1c2cd852b0b3a120c008807f017624f40cd8a2e828f0d6c226809c826b108c21284888257117c58c412788be2aa207eca6101f7012c51f40eb94d2012c52240e982e204f206ec043156903460258aaa819b19dc4ea40c788be2c9a009c277002502f6025885c8173020c03f81c902a102c61f480cc815b2ecc4d2409b830a0bfc05c4079840205b2014c2f3005101be230888e80cb110422483ec80b7284402589fa804b009402d4061879604aa02fc3a70702033202ac3c301d500b61a9835d00fd00a616e802d05b5008616e802905b5007e010857b0042007c3da8381001201540018715014611343b382c1008212343964055803e1ed401d800301461d9a010c0210e0d00d60aa822504c202f2010c14b0292053401083710e8602bc296848300320b8422681cc80431ebc01082cb001a1d4a010c03f062a1c5200fc14b00421d5400f814701a21ea406087310b0e14d4295851b0a7212140e287a3029205343ca82e1006a0024007800d0e861c1c3ba87150fce074c00b81590312015201ac14b00421d5400f814701a21ea40608b710b3a1cc42c381c50ed100ae3ca82e10a9900860e287a30f221e7c010814b02920534004800f0e861c1c3ba817503c6005c10a80ac8043000c04f820c803f1d0c0a58791003e1c1c015877502ea053400b851f092208443f3401f80561dd400f80d10f520e5c3aa8393038a1e8c0a58149004200243a18211015a1344295856f0b361e7c0ec82c906e20d9c07e876704ba07ba015c01f01a21ea41cb8755072607143d1814b02920534007825b0c4a0dc402f874300f60fbc01a85d700c20b3c304802b0c5d018601083ef080e052c0a4814d028e01842f986070c16031c1a880e880c300841f7814b029200ac030835b01ba18cc03c80fa806b0654185814b029205340ee815f016200d42978061090a015438a405f803e07143d1825b0c4a101c06887a90f220e5c3aa839302960534383806f00ca0a3428c81dd0e32037404d82650e861c840938227061e017c09a82cf04ba0cf42fe409b829605240a685f30c5e0d6c0e882cf013601e43194065838a1e8c12d8625080e003c06887a9072e1d541c9814b029205340a380bb00ca17cc3038609059e182c240842b07a60332032c3fb00ca097438a80390e5901be0e287a3001e03443d483950f7e0e5c3aa81fb041608243cf81bb01aa1c542e1803b0ecd007e3c882e1003e07ec010806f0e0d007e0e287a305fe007a108c1e30f3d01be0e287a3029a01bc3ba821102e208a2108c14b029a08440b6401f85c21e4400f8707038a1e8c0b881750eea08a62eb81dd0e86089e0a5814d0fce006410ac4830a59007e38382e101a21ea40a5814d003e146c2c082d10f5e03443d483970eaa0e4c192872d04ba01243b340d1838a1e8c179879101a21d5410a8707038a1e8c0a5814d028e089c12d877502ea005c28f87310b660302113c0d10eaa16cc0e94129866a04a20e9c3710296051c0e94215838a021c3d141d38fde0302068c1d3013e1d9c0e287a30076034438a42118aa2007a106c76700921eba0f7c72d008a1eba0e9c1c50f462d0c0e6c70b0e29072e0ba813c838b052c0a681cd0e0e1d0c1ba81cb0a5a14ac241859b03a607143d441d38e0e052c0a6801905c216d416e41cd839a1ea43a18375039614ac2cd81cf0f7e117424b87ba839f0e541b241cd8e86072c295859b0e860dd41b283930ec5072e1ba83b0838f1fdc0b741c585ca00620dfc7790eea10f20dbc13304ba035c1d280f4836b05fc0b241b388ba23820d6c04b008e220a043c0090ec615ec04386a30792101c2118481019906a617983a905b9068e0eb87c70829066e007851902ca07740b88415003a01de1b880768287044c08682610a8504460868143022106661b5839d0b0e0d3c59d4197883a0d020c9c28308a905f61c082c302fa147416b831305960024250849f0f4e064c24384730a0a11da0c9c44b05ae10fc3d3833d0326115c04e848b053211520c9c07d050a1ce20c5c1750303080409e417d8b2e0dba0bdcb4d0e0608dc2b8857882cf107c1f6416181ea0334115842301bd050e13c814282ab10b42e140bb86b602ea0a9c4e70805054612f82770191053e24a8488828b081c1ce80c28247048c529413f8266035a09ec1e3167904ee22f8ae682570f342b9412986620332092c3150595009e01381408247117452641219246078c506411f92ea078c581411b85fa0e3a087ca4708ba28f2084c2a1054e07ca049c0d901be0f4c049410782660362082c04b007a2262081c1ff020305bc5b680c4815715a42ce80aa80cf0e5400085690ade2cdc5a7806681a30004179857d0af2108c068402d88460b1c1a8802c81a30b1c18780d081ff117456040f188c22b0a076c2e50fa900b6016834681d300b428540e7805a0cda06dc02d07090356016819881a700b40cd4013805a004a068c02d064d033e01682b2819b00b412a40c9805a094a05dc061070d)))) (q (q (q (ReplayFast.packedGroup 6 0x127c500425588be280a0c3c1e303ad016e5dc805b0ef6022202dc18700b609e4141828b01120a3c12a828902e20a440ad828d05fe15ec259846a851b204c1468b470b9d0a460ba828985120e5412882910a0d0a265048181123d09565078a1704020e54144881b0af60dc412a8924851f021c179828f052a204c3fe81e30b9e15bc5a785b30a0d0a561ed82f302ea11342bc839306d20a462ce803f166601e443f428f8512206a146c815072a141a145c08908be0a160258a02850709e402d828b01120a0c22f8819005e0a12145c08909362802144c175141e0604492428388be05d44918181141909ae22f8a26830f09ac0c3849908be28920c3c05b04d60224141849905120a2a02ec05d030e15ca145c45f142a0e54128828485130bcc226845f050b00fc44342838942126422f8a2284d7016c13589ec84ef173413b426b811212844f489e1040212644f5826b13ca0e54290891a84d70bcc226828280b709ac02d41c589e60712141c03f10f50a060d281710e72119c27884cf097d09ae044846104d509de2f3827681cf039c16e427f84021bb213cc08904d7012c4ef41b58e7206d41f542678b3614ac20a4261872e094600683150a7d07360e68736835b0c441614089835a022408c825084b30e5c0ff80a883ab0e5c0ff86ec8113279c13384970112075404d81ac8113287c4f98a0b040202244f381d5035a15ec043837114260e54490825583c61bb20eac089143e27cc0d68255141601dc12c8a1280ef003c0ea807684b3096c0d64077801e0abc03b85b884ab27cc40b8a1f04d6279a129c01b000506b6508846113ce022400d89ff094e06b2044ca19093e27cc50f8261142602244c68a0b04aa094c1018007014e06140ee827903ae0b842b4803716e203840a240899432095412980070111094e4f9825504a6003c40b8a0b143e0984509820104fe26341ce80bb0ad2254c2ac84db04b109fe12a8253001e09fa129c253142109fe0448a1884ab09544f342798406106a13bcb3716660b4c380816c84d709ac490426f81c60512135c1750302282a073c0e705b5099e22f8a1c84c309544f382531422096e007802884a7286422e825284b31a84490425588be2864129c49b143909460d689fe849f15cc0a784cf097909261d580a106dd091e1218b40847308040ff89d4846f1184578422d807e252a114c04b1225089e22e8b08844b012c5584219807a26f2089c6d90225039e1cf80e6842f10a4217421596ce05b2108c0431369083602583c08413117c5064027804e03620dac429036908160f8858f078d02561d580a1012907f607a80ef045602845b14095812a037a058c0a303de0d6416082f101620dba0f7c401080e0dba004c00916fd07460e88ab316ba27f20e8c1ef03a2091c57f41ef9412090c50b41d386de126c1c841a383fe068a0e8c24504822b4a088c40d022107362e981c989b61a820e2c1ab034d070657a84f315dd02062e181f100fe072404041bf8afa0e8c07341bd86ce15fc15f41b986d22d5c35041b5899215da0d3c20709f616fc26140c9836a03220cdc1ed01910656179814682f311844b3417782de0c6c1c541678726097203ac0e101ad01ce1cb80c480e301c4080807509dd01c6038858b00e60b52038c51100e205ba0afc2850216044c202816682b30e5429e415189b602ae05580c2829b0bc41cf82dc829725f405189228293030c5b6816e812f027c04b409988860262012c3590049041e04f8106828f0ce416d411d82ea05e208cc44d062a06842d3846308ed0306000802881772cdc05d82d2809b117c5bb40158b3a0e5c5b88015025a031406080e3009a046401e894503fe24da08cc86303fe219a026c01b0b3a0e5c5b88015025a0314060811901c6013449d4119872e2cdc16980f985c2113200bc01b128e012c4b14015872e167459b839b002e167459b83971666004400d808d05a602ec0ff82d5002a0c6c2de808300fe06940b5817102ea11a452685a708ad02be0238ac0811b006c0468a98803b00744f8408d803601460258a7c809b07fc4ab401d808e29f200bc59d166e1e6c1cb859d16e2120c18d804d007e012c0248045063a0c8400b893701c6030c060826f025e151c2a485450bc6145c02882e1003a00640e0808c80a3038c2cd852b00020b241638371015e10541d8821904b2047421a83f100a201fc4754051837200440a340178b3a2cdc00082d305c202ec16481ff03fa08141b889450b3614ac2ce8b3316e2120c07180af082a0ec40608259025e151c2a285e3023a10d41f8817702d606f400b404d809a0e5c2cd852b0b3a2dc459b800100a20b4c17082e705920dc405d8205002a046407180af0182105c07c82aa802b2ccc5b8807300ea030400a816a823316741cb8b3705a602ec0ff895881772ccc5b880c3002a05b2028c397127a16745b8848301c6030c060841700e6014419782e706920062028c26f0b3614ac2ce8b3700021664029812f01f202bc1b88216809b0c6c2ce8b37072e166c295800116620cb4194831f0f2a0b8416483710176013449e841503c62a42026c59d166605d42f7816b034a069c04188d50b3614ac2ce8b710906038c05780c1002e03e4028808d009a149a05dc0010b3a2cdc3ca82e105920dc41cb8b310b3614ac5998b71017604640a480e3015e) (ReplayFast.packedGroup 6 0x15e441289370726073210dca8b13de07dc10bc2450dcd0846497821705bd081e22e8a7c83fb012c54c41ad8096039e023808880bf02ac179857901ce017c0d641ef977e26c20e9c04b16c106ce0258aea82f7074c558414d91a600fc59441119582036601f88a08163012c01e88ce808311742308a46804f02c40888027093e2442013c1110162240425c814d004e237c101811101620104007849b11da03640dd414d822202c4482849b05650446088814d004e02c4108414d816205ec021814c835f11744e9414d89362f72088c0b100820444021814c83531174581414d956a00e426c4111816207ba020c0410162086c4744041836606a40a682f3035e14c4088804083df010c54041e588ba2aa2020c04100b506ce0d981e5016223a20f2c1b301620aa20d9c1b30162054a0d9c0b100860a9a0cec893007223a20cbc49b053d05ee0218ac082c323a40a9c043148105060f38a3480d3249c0f28940804f009c034412387561d8a06cc56108e205ea058c04b01b2011446d819701620284001800f024504a610081ba8247011406c84a10936048c0d988dc804f0eac5b5802681b32e5c02280b1059e04c405e406980d202841d586f31702009c0a6819d0856058406c412397020e8c05083ab092a04a40f78343081211cc1348153049103d611b8122812b081c27d82811715009e5c0853101420eac034814d012a009c0fe814101e902f601f804501790a86022804b11e10a5e0058b7e81cb117454a40cb81960392149c2971311017e1bf805e84d70124135401f82ae007a148c497160905860b080ee8163012c3b580b1035206bc2bc82f30afa0bdc094805f0359074e22e8ab8816302c4067c04511c902c60228290812b0eac034814d0162025421580ce832f0eac3798b810af202840cb81d3068105f624a817a819f033c1f2817c835f15e42be83a706820d5424d817a822316bc05182f30af215f41d3805f02520b0c1f2811082ab08041ce8070823f0c5422682cb05c20dc40ac40ab86660bba040c587166e1cc4055407586e21ee2033c1fb00e900b601680808047161c0ad86e0803f047c0338155003e008c0d7804900b6028c04f804b00922e8c4db81ff027a05c40ba883705fe152c10ac03f114d06be0118293023e019c0aa804b054207fc1cb81af02ea056c10a82d8854301244c781e3059212742d6402380ce012c0aa8067055a0124011805a8527055415580c10542016c04f811f00ce007c02589b305260b5c0b882ff007e152c45142ab82aa0a8402d80a3023e019c156804b05550ab60aa806700360ad2155cacd022e2b0a150c04900cd08360258ab68257028c151411f80ce126410640c780962afa033c06709320554156805b01460aaa033c49900ce12740634067854212640aa82c7018204ac03382c90eca047a150c49905410c0e0b58b6902b90bd601e88bc85b3117c16c42d7936620cc0ba829383fe05b42ab856d09be1d9416b41df83fe04f20aac1df02aa012c22f8b43093206fe01e88cc82ab0a4c0ef87dd08be0b640ba849912a204f4100849d15cd050e5a182f3026606fc1f3814302aa102c161429385260bd2180c04b16010a4e22f804b05250bd60ef8b4305e32ad4175c03f113d0206099808085cf012c4a342db809620c2162c3b304b90afe0ad816c83bf077c23082b58096117c24c8ac4823722ec439811b1181077e23081de855b011c22f849915b10a8e024805a851b011c56a428b807a2322144c049015d037602380dc84970c8c16285ee843b118414441df89320a7a0b9c00d0051037601d88a48047028c078401f8046007c16d80dd02e6077c025890d0437126c15141df894223da0b9c1730096077c1ca803d04a2217a0b9c8f502e608041ca81af02ea056c3fa821585161bb20d7c16d042a1564183821a8047008c00f81af0096077e24e8910835f008c00f82db01ba06bc043804b04021fec0ba813d11ad06be011801f00962422011c0dd05b6007c0118173893a23ea011c8d5040204f40ba88f3010e1fd200fc043055a037416d82b5003e01142508ad4803f007c02282be803f13741ca8045003e16245a780390b721e1c14681cf06d20d14195800d077e0fdc391871f0045007e10084dd0ab215bc2e9807902de173c5aa84c302e606bc0ef84fd0496007c10e42b580860ad210ec57504390ad602280dd05b60ad415fc49d15b50ad615a82bf0aae15b42e781e312950afe03c8175057d0b6e16d82e700960aa2173c29105b7010c230804515810b6624c883885af126456740dd85ae037211bc45f046d0b5e02282cf809623ba06ec0dd12010b2603385ce858f117c2308b12858b2d7c3d942c188be274a15fcacb106a021c56042b788c22c3a156c04100920ab2159c45d121d0ab602388f48557117c58f42a988c22412153c46115810a962308b0c8547117c48742a188be2c0a14fc45f1625093e1a7824e853b118455f429b8726041a14bc01b1329070e0ff839703850a56103839d0429050614b814085231184478428f8b122d3c146c1cf0ab616e2145c3710af50a2622f8ac4850702845a14125801a049213cc03f110109ae01f804b10f9095624a847484132cdc3d941f586360b84127405b84f20a0c02d849d092e022412a81f706c20fcc13583db03ea0824121845f02421b8a141c05b0112)) (q (ReplayFast.packedGroup 6 0x645258a3b1326290419181991492078451e40198202286c08080db00ce127c5208a490092016c09685c31476292c51e8019103d04b62d8802680330c8c17287b3007e16042c28587111a146c158856d03f2069400c41018096019c08089990942293c5378bc7145d04ae24d8192820304e40338a2f149e06ac08084a114dd0406023805b0486143459f81fb14da0eb412e406780ce29140258a6900cf019c0cb407d80962962033c07d01b6019c4c9839702562902033c07d00ce012c5278043007a26641cb8a2f11d2224c0d581ff0202023c0e1812d0ddd01f60cb807d01b607140b3412b947a0c8c22e8b5b148e0f6c0954167947a24a41ba816703df29240f0c4970081059e1ca8166838b012c03e416786ca16442ce407d948201f40d64085872614f203ec067007a1a14449406780ce29140258a6900cf036c0338a3d103e290c03e83230f66117452385870b4216142ca808502571264525408587b62df415e830880fb2904033c04b035a036c52c8a671042010c474807d1332019c076407d81b6296441082e514ce021441082e500f902161c9839504ba29b451781fb041606ac1a6831b040901f616985870b420d94033c3751259015e0fd8166803304cc03e8057010a08ec00c806703b5036e07580db025628ea0c4c04b149d04ae0258a4f01b7062452080db02560624520803f168622320c4c04b01b606245bf81ac81b7036c0cbc1971485036e06d8a41145207840e2899283c30c8c1cb81ff0f36020449441c5948201244ef85c31482003401341a99686046a0cbc04b14cd036e02580db0312170c0734189801a046a09cc04311d1036e4cc839704a2046a06cc1ff0f2a0e5c04040d1873a0712055c5e9078d008601080d901822d0c0f740218156080400f80d9010600840ba8079027a156401f8b4f018215e45a183930a0e21ba010c0830156011410080d9003e008401f80c10af200a45a183930fe21fa41d081950b5102ae06c8029001a15e42be842306360e4c17980d1010604e41ed850708be167c01f885b0b2a226c055830901b6062209cc029001a00fc44e40d181b2117c014800d09320342078c03f0096219206cc46103fa03c410080d902ea04f417340f188c2014206cc02105b502b601f804b0fd5020e0048083009602b2066c49712fd02b600480ad02e60852056c00901e1027609a80ac80df032c066805f149e017c0668461010e2baa02fc0870196033404e805b00de027c02f801b0ec60bf401f804511622dcc47f405f819a017a037c0cd007e16c403788b080bf002402f8aec819b032c0438021001203640668a59022e16c408dc03d112503362308021019a2c5424b82c681b30084520846100422b02066c02112c6078c066801f162e08042e785690ec60bf42e683930e6e130458884cf0ae5033601080ef15310086043804b0196008400481170b621184013c03f111900860658027032e06a4010813901b212e416680cd007e230c434811b0ec60f6c0f181ff07261bac1b441398b621a1417d82fd046a0a8206cc2fb00121d8c17e83b3008a00fc4838139117d008606c81970d0a00243b182fd0d4600842118451079a0f3c2328033092a0d02013c1a9019612743b183930012009c00f8a5f0402126452e8521125506a60048051022e16c40018007007e11844454197813a032c02d4139846a16c203fc009078e0b7c03f81390ba90276043809c824712640c9409d8246011c024809c82471184144409d81962902041c04b1485017e2308a50804f2a6c00f8a5a8013009c04180090111009e091802680130024050805f013a003c00140af83522baa04ec083093602ba02fc05f0936020c04e819388ba1184535409d8106065c52c40838106048c24d802708ba0124142408380120eac2bc8123004e002405082a3094e064a013c0270012127c1d581330b86041c12e822b041e0a6413e8275010601f402b83330139048e0918009893e0022057c1e1015d07f60258ac683ef02c456d81ef809600fc45641e5807e22aa06ec26b01ba02220e6c5370383226401e8a80834f036445e803d1581036602580d88327012413c414f809620820a0c04b133103be2308a2e81cb0ebc52c40d1807e226a066c891007e2962004c0cd0012017c579849b044d033600480cd00be270422e849b1389033601384a101a2033400484a100be0394077814108ba126c581414180960392077c1c115ea2bbc0d584fb034e15541c982b1062d039602f8009156a2de401f89f9113e126c14b80f481a30ce41de83a70159033602f8009151a126c0724009804e00241de83a706721284056c3eb0326053a004c0ad019a02b400480d115b6017c563803f08c222b40988a48815b02b4077849b00be012c0d789c681df02b424d805f03dd02b600480ad01a3126c02f84a10096034422e8b29178e2c92068cb17178e2c42056c0090402084c056805f09420844250849b0ed60504068845d15ca2ba441c895101de13cc071867881a3126c068414189362b1422f8a3d052e0442056c201094208440fb80ad15ae2b7404484f3042d03460658040815b0124135813100b5002600480d115110026004849b00be02b2004c0090936017c0fe804b03c9017e02f802680d301a40f181408013080c1098a8509422a2c279849b150e084410d82070012) (ReplayFast.packedGroup 6 0x45c001409b8172001c55c80390136117455840b98096001c01c8b030136117457540a78016059204ec0350892025a041c03d117d004e1bb82670f95001e01c80cb01ba00e404d8039000e050c04e80390106228445288a708ba006c4558013008a2172041c207013a00e40038083030a029c28481f3046200dc17085c3000602e455f8947158603644d840b988ba006c56f40838026044400d869e8027001c0c2807b014e07ac28480d3026e044c126801304f602e439c80830f4e1c84086409d813a026c01c409d8072032c04e8288810b021412e409d807a01e404e8039000e02f40a180a703ba001c0c285090096232c0a4816101ba081c07983750476075436d8876817b00e424c8132813b00f404e8039000e02f40238b7f111102f601c8007048603cc02380bd16fe221205ec49b02650276144803d017a012c4688039014e07740258007048603cc0ec8569166e05240a288cf013a232a0a2c1e9055d027604e8133800e0614053850903e608cc233409d830a08da04cc80d0b86205201cc039045a066401cc09d00720262071c9190b86248a04ec09d05e2074c04ec0e300720374088800f16fe0272049c0931225038e099803d0096003c0b180dd10d623142e1887704d6038c26d8145093e07da099c039051103c61eb85730c46119a04cc09904b6044204cc25b051100b60048339028e0ef401680990b81027606e81330b8603c401f88a3114e0274438413983fe04e20b1c00f009600f40d688c510d623242e1887702bf07fc1cb808104d209aa0a1c00301460372099cad501ba2b2c4a585c3136a02760ff8397039209aa049c5c3123900e604980390456117424c803f15b1024e11a8038805b04cc0a38339005901e601e80bc8073024c01c8079028602f404e819d0486010c025885f1196011c0d58bc70112143459f887703f60b14467409d8086012c42f83bd067211744668497092a027205ec04b118901e601e8039812600e445188af113e21940048117114e0dd4452804916fa117443e859d0b4a079459984f9017a125c456828b040201e45aa81dd02de05c411d81a502c6057c0cf87390db622a441e8870807309d40498039001200fc5654039812600e2107cacd12922b4c2918aca807300fc01c80dd15aa2b2c56e894b06ea083c56d829707260e6416e89b505f2025a14bc20106ca167459985cd00f21cdc2608171040a2b5a107c45d092e0792049c093041e0a5c22e804b0936233214bc20f0126117424d88aa841f00f4107809284eb00fc55a420f88ba00fc24d8ad88127024c14b801b0291024e049820f046b117401e804b09322332107c6f70126083c116c29f0fd5083e107822b88ba1264455420f845a117417283750469024e0498149052d024e04981d3052d024e06e82970126066601e804b0fd9024e172816106ea117429e803d033a056412180430096024c24b88cc81270e4c0cc88610266025c083825d012608ac1ea820f04ea1bd214bc2970ded05de59b8b3302ee1eca14bc1f106ea0a5c3f582e508ba0564455849711590a5e0f88375052e0a7414fc03f10690a7625282e5046b056401f8234853321c401f89b4852f11740f2428b913e173c45640d1938a0344584428980960bd20dfc04b037d0a160ff8b408503094c58a427d8a0601244fd416581aa0592103c207007103264fe85c3136501de56a807715b502a606980c88047008c054427986460b442c98308807302f401c88f484d715642b789528217027c08542078086081a010c1570041045e004811684d32d3c0154249933600244cb41938326296211bc4d708cd08d656d8227892e2b6210dc00d062a102416541f58b9a07d210bc49715c10856487804b11f107960f28ad88423117c0248b02840701244ba415382a6080c4724153808a054a103c04b17b100e601c88a4840b133c2334203809623a2013c04b004d042e099810a83fb017c52241f980be29a20f8c0f11295078602582ea838b012c14e41c380be29c20dcc05f14f106a6144805a833b012c4684199872a0e5c43c4193809628f2041c7a70105059e01f88ae82c3012c01e886a829f1a840f1838c8293012c145408f80960ada002c08f000a1e92018c08f000a00c20a1c04b116504e61cb81b882370e742f0874a80bf11ec02f40cf8096046a02fc16100de017c09c80ce80bf050c0a4805e828704e40b08029001a067209cc05f028604e415181488287059c02f8143029e28f424c8040829f012c0a4c12314b1050e0a1814f103d050e0b08143033229020a1c16100be1274060857902860e4c025892d145e08e44cc80e3035605220b3c189147504e60b0813903320584025813882c3006407e405f80be25cc02d4083883a0fb202fc01902c2020c02f80fa81070584067816702c2064c0d4808303860f6c0258929145228f41ec859d0b9a01040e28993107a125c52441c58746125c04b8a4907261d720e1c04b1495033e02580ce8353012c51d419382ce05840c98199807e05cc4464193809605820b3c161003203ea0b0c161003229845208a4f14de28bc037824303562f1c4cc83a30a1a025c10083b314d902ae05581f08273290406081a8825b0dc4170875916f9019e0248988803300640338101814603ac47189de81d7011c051805a81b7011c4c4401981d6019c25080db0202))) (q (q (ReplayFast.packedGroup 6 0x28b403080d080d3007c08880f50222127400980d700d101de05c8a6280d3007c53081f900c312640be4013893a12840888013003e1264030806901a624b45358a6d06ee079c1ca827e80d3004c088801f01ae0186166805d80ee28ea009c013093202d2009c45f0222128424e82cd1456054c51880e70932018402e80b500d2249c078881d0026041c4c84111800e043e08c81cc821b012c53f410b809629ea056c1ff004e072c0564109839a074c175810580da2ad207fc8af007e2b7207ac06d147503ce00f80ef88be02d2076c45d016b015c0258a868137012c02bc011145e049c04d8a9900ae2a0204dc0ef0023070408c8a9908ba2aa40088aa70036129a008c1c101362a6400480111539013e02781cc80af04145a180c100ad026e1c1812480af2a74006844d062a0494170846d06e22a9c3ea84ff0aa500462308a2f08ba2aa454080b5039a06b4005801116fe2a9a008c057026e2a4408c8a99003600442d88828802324f41ba801b002203b44d386e50342077404d81fb04161bb41ca8aaa81cf006451640df8546299a06bc04b015d00c6118822f00610356120824515b9034e5538007003e299a04dc0d701be026c2ec40d180be28ca02ec57b05fe15cc1e8805c8197001c0ff8153057e075a05acb971502010c4764041800e02d45248041093e290a020c007016a29240578a4b0082006424b821b004d01061ed801902a628f40208049092a016c395872705c22d644c980bd0726188c08340bd8572141a05ac007017a28f4020849b016a290a05ec007016a290c05e839d13260a0c01340bd800e02d452180071252080413b8569170a126c52340b5840202bc0038a4b07b60e541b482770b3902be003801f015e1284521849d149208041ca84991252148452340af89ba02f400f800703fa007c0038499021e001c00f80ae80430bcc05a80cb092e021c068844d01a60084036816681a72154595818b00da2b72068c0cb092e0bcc05a80d1004225e2068c06d12a9032e179844d029a0bcc22f80b5800e02d40a38152817b001c51f801f15a501b60368461036601dc0b981d28173054c0048a71032a296a05ac007037102be0ca815280ef01dc230806c81530e540e781590a6607d42ce4077836613d402380770152001c02d809f015d01de03b8300815302a40d940af8096074c13089c281532d0c0e94061892a018409a83b48113001c02d4085873a2e2c14382950aae0b8418d824e80f7001c0a040778936001c07a849f00da007c0e9828308be086c5858b0701a22bea036c007031100e602582c6801f21244058847178e20c2003c00f0072256400380bd0016046405c8962800f003c01c895912d6252c003800b02321b942d381a10a52258c0ee8171030a200417280ff12e2006c59e82590bba010c02381fb122e25dc46b81b7011100e6069806d001e00e4005811901720b9a036c06d0932021400780d3034201ec2d38171023202a403b82e71786029c025894d0ffe0f6c08582e5057a09e2054c1a100da1b9425a8254810b003c01c80d302620212053c04b12910216065822880ef25bc4b48955130a092c40240398442003e00780770072002c08c8085014e00e40d0800b0251029e01c800f00ee0464005800900da125c1408b20810b0024057800280ef00e408c800b001e01dc09880b9009609f44d8407780720464005800f00ee094c11240778012083201cc00f00de00e2007c06d017a002c00781a100ee2bdc094894e80ef02f42d381a10232003c00580a7025203fc0c280b5015201dc58a8b2110a6010c02381bb06ea0b94488808903f6021205ac0bd001606840538129001e02a409889d48153125c03640a7817a169c08c800f15d6029c0548b01072a0dd429e82e509ed02a608c8aeb0b4e05c40c2883f0dba032c4e140a7801e0a440364077801e02f40058ad515b601dc15783751581015e00581eb01aa029c0b4817f0335003e036849900ae003c025804511e5015e00780f3017a002c03681eb00ae003c07381090dca07b405481dd00962b3455f83db06ea006c1078b510b3608ec0e8852b026e045405a41098196012c09889b281e7012c569400f817a24cc02b80bd01fe03cc007804b0232042402288fc82132e1c02288f106ea042a007c0bd00ae03fc079800b0096003c172810906ea036429e8393021626fc0d081bb03f6012412e8a0682170b941ed8b7d037a167418282088213002c03681a10252085a007c0ff017a015c025800b02122b8c564800f009226fc2e18a06821303fc05e805701e6012c00580e715860f6c02489fb0272170c4d840f3801601b40258837023220c41ba82af092e20ea02bc1b1017a24cc07980ff00962af44178ab700920dd402280ed13f22df447789af0b3a2cdc0bb80570eed03fe24d806c81e70894073c119017b001c05e80d3800e078205ec1d31569003e007815e8137060c2d1406d80da026c56c80bd01fd026e04d800b00da02f437285a701a604c411781f304ca097c073818504c5039e073845d137601240858a0281cf26c4024810b13f5034e05e806d02f502be575801b160101b604d800b009602f437285a70342042411781f304ca02bc0c2806c815f1b942d3822f03e6097c13280af0262034c0238089021606ba069c9c70216039a065c0a1094d02f608c809a8173) (ReplayFast.packedGroup 6 0x141c00a8537005e2092000c001002e00a40078060803300141b08011016e01440524017800a003c04640138136003e00e800f002e0012007c013002207fc002800f072e00642ac8b3302a10066003800f003600640088005002607fc1cb808105aa0c6c0e3401b8026001400880d903fe0e5c04082d5068a0d8405b80a500620efc03880f70036061c01985690ade0bb45b88b33169e1634039816f06d215142098270801f0074009801103fe001c002801b016e009c00f81870ade00cc020806f007611ec0074041800a007400d8b0d000a006c063403b969e001400d806f109221144238507008a0e4c1de87f88067004c00881ff0395009e002801b032500760098005004e004401980d9000200a40ff803b030e078c09e856f02e205d4268801d1096012c419403b800e00040148013000a009c008803301b203f2019c027000a004400981ff000e006c0198397006209641698b590b0e0fdc398856d017e01cc06181d703b609b410f84b102b6095c02a8741023900ce0008029014e25aa013c2e100220fd41b88031000200a400981ff000e009c4b58a61030e078c2b781a309a2212c074801c804f0fd41b88031000200a401380a68063004c00881ff000a0e5c2e887970b3a169418d8b71166613e4062816f0116032a013c04b07ea0dc400080290022001c0028013006200cc0ea81e3004d00ce00980af00020fd41b88029000e28fc009801103fe00140c3856f169e00fc5be88c68063004c0578371000e00c451f8013002207fc002818703c615bc02281a309a22d3c0598b7d01c22134019890a80630dc40028013002207540f18092802700140088001002602e4003806d1476007c0148abd15660e5c082810901f202f2009c00500360d84558806d00d10016018803b00da0014004805d0026251201dc03b00ea00c40038005001228fc0208a40807700ec002846108be013424d82028077001422f8461009a00ea03ac031000a001c0754067893620e201dc49b029500de24d8950806300142c180a31771004e230803a800b00dc002803100ce004c08b8a63000e2a7a009c01301a62a7a009c0070025019e00880b7014a24fc00387e0806300140008461009a2594014896c800b00dc03b8011016e02940288031130200144bd8bc712990016018807700ea004405b80a50fc207fc22f897d059a033424b808512e205541ce83b9042605c40ba815b007e236436f8803000a21b2018c031002202dc052807500ee07fc02881c314ee019c0ed856916661734009845d14e6025424b8a748027004c52d407780ea24fc518803188c200c203ac00704e5016e003809a8027013403a801103fe016c0038a73170a15a459981c3016e02940b7816d034a05c4009873908ce13142514075802207fc003804d00b6126453b806703b615a42e68b33166e01d4411808714c605b40b882ff02361bc453a4075809a001c02f8077002207fc0ed856916e2001c24b826f14e9019e1218a4280b7001c080404d8062028c0ab805b0936013201dc0310146055c24d821100b500c60188037952601b455b403184e600c4587804b158500c600881ff027a05d40b881e303ae117c2b4856f00622ccc2e684d100220074427885710b2012c04a8216806300440ff813d02ea05c40f181d70dd215bc59784d1106e007600082ff0af601d401b4011803a004404f80a1006200ec00380de8063004404f815700b6012400e8011013e02840ab828d00b5007600080310052006c008809f003a001c0d4401d8022006c04f801c806300c401dc09900ad00c603d806709aa019c0188093003e01ec00d80991582252c56e80d503c60f7401d8b51114a0dc40924099809201ea049c0071482010451d407b8022027c0448bba80cf004404f81ac806300c4023856480630b8c2b2401180ce01ec00389a500f6001c00d803100f6001c024801080f7019c03d89c7009626c203dc46100ce0f14149406780ce024c03380c1009626ca033c11100ce006404c807b01ae27444eb8057136a06ac121850d08be039c11c40d78222019c00c8099009626e44df832308be26ec24d89b705320494096844c8133035c04c806701e6006206bc0130232037204cc01309360292049c0010052272203dc0931345019e0888bb500f6019c049c06d135d01ee03d899280cf019c5da8093000200a405280f70002272448a80d70132062c22f89cd092e272a06bc02f007e21d2049c3610012126c15d824880cf2ed4033809301b6267c24e80d681b7264c000811f01b5035e24b821a8127024c06b837b1385024e00089170092012c04940d781ae03b40d689b481db078c05189cf0592117c4ea80e7892e274a06bc1e3003e019c024804b00b6028c4db82c90436125c4de406780ce21dc025887080cf019c01f89a680cf019c24b80d7007e266206bc03f0581019e033803f1385019e10c80d700ce117c01f89d30936273a033c0671331035e1008001072a0a3c2ac85d302da13040b882048063262c05189a8800b00c400240d381822a6a068c49b01dd02e6085805680a302e4028405d800e017205cc007003e02e40098a4d000e007c06b8a588173001c091801f000e012c0578a3a80d32a4c00d8a8c80a301a402b801300a101a624c80ec80c3043402b4013802601a424c80ee802701a4009849d0222)) (q (ReplayFast.packedGroup 5 0x5d402385690ace2ccc2a7806b0bde06940c6815d092e006c001801903c6117c0008120805f006c0028247003100b60078027800611844224021804e000c2308020804f000c00d8461004e078c001846102e6258a013c01b0032000c002824303b215a42b38b330a9e008c0b58025831a0572011c173000600640ba88448043007c58b80190042007e00c801f0005006e00c806d000900660188003800a016c001800f019e0012001c00300b60012001c0050136000c00481968007002c52c800b03f200140018011019d000e00580190006005c002882105ca01b40a980f1125a0dd406c853d05362662001c00b02a60064001806f028e0ce4072849700fe00b4048802500b20d0a00cc089008e0012005c04b0009001e01182d2800b000c00c8005000e054c02f8a45092a002c00b845d077a0ce42638a47026a1224222870c8017001c002805f148a006c494801906ea02a40f740078016001c0278894803700240028a43000e2a0a00cc005003229f40038a3c8033001400c801b021e28a200dc017000a024a00cc005004e001c00d8018804f001412d8a288037001402f401980322912002c00508c200cc0d34005802600cc018801f01fe00cc0848031000a006c41a818b03ee117c113401b82ae00cc0848031000a037401b801f006a00fc1ed80ad004e21c4031802f0036005c18d8704806f00cc103403580121bdc019c031001e08742308011106205d424b8ac7128e060455840318136118453e800f039900be0048013001e02ac225844307da00d200dc009012e019404e4017803600bc0308031001a005c01989490092004c064883302ea077c5594017805e005c07d4031802e00c451f8033809600ba018c1c5005f005c530800f054900a61ca8589169e16e416a81cf06d20efc1a2841107ee0ff200cc153067215f451e4017800e016c53f40098012005c003801900b629f200cc00708ba00a200bc0190012005c03e804b02550066004802f08c20062017c009093600e2014c49b01690026009849b001200a401780ee80530024007849f006200a40fb804b007a00140c587ec80630344004401b80f208fa004c009003601840038031002d006e00d8007012600c600780ce8037043c00d8056805f01b41e04029893e00a422f80668053126c09d818b08be00da013c8650fd6062c456401d8022004c0d3401b8096005a000c45f003e085448c898301e206d4000401988be126c5624017801228a40498a3e802b00444614001800204fa009c0010fb9004600085b0801f00045a1400582c207c2001c003000300640078013151600440028001072e004c00b800f00ae) (q (ReplayFast.packedGroup 4 0x2d542b5853b09ca15bc100802f02ea002c00e804b109e1c240118029002d000600280010016012c0078b1480170014000801d0162006c0028019007a012c100800c800f001400f8007009625e2003c003000a007c000804b08c2002c0038b2a8017001400f803d00260052003c0050036000c00c801f0316012c42a4001800a002400f800100962c8c0028009007a002c0008007001e21b2003c01b0032000c0028243000e05d40f186fb0ad2159c599854f004a01aa005c00300120014000808e800f001400480070002012c42740078026000c002800900221184041800180160004008800308c2001401e8013117900060008006801b007c00180190fda23440ba802e800f000c002845f092e06fa000c01b000a0064001800b0042005c230800d000e00b40ba802703c600040ec8191031e0c0a013c01f001e25a2003c003000a006c00c845f08c2010c02381ff072e001c0138175029e02ec17482850b3a064411e85d10446040c1fb837d082604bc02985aa804f000c00f846104a22122006c01b000a000c00c800b0042005c121803103fe0a145a281750ad215bc0138b37169e00340154031800a006c001824308be011c00086fb0062003424b80e28063001400d800304861bec24b800308be05e2000c019000a000c0058043005a) (ReplayFast.packedGroup 0 0x308c2000c002801b0012006400382430002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18338 : (runProg 6 (evenMask 217) (s18338,get4 s18338 0) p18338).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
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
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h67 h74 h83 h85 h89 h101 h115 h116 h118 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s18338 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6756 u74 74) u101 101),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1375,(R Z7427 u85 85),Z1375,Z1375⟩,(R u112 Z2376 112),Z4745⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z6936,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1605 96),(R (R (R Z7570 u83 83) u85 85) u101 101),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2797,Z5005⟩,⟨⟨Z647,(R (R Z7120 u89 89) u101 101),Z647,Z647⟩,⟨Z1866,(R (R Z7705 u89 89) u101 101),Z1866,Z1866⟩,(R u48 (R u32 Z3283 32) 48),Z5870⟩,⟨⟨Z1029,(R Z7277 u74 74),Z1029,Z1029⟩,Z2167,Z3642,Z6365⟩⟩,⟨⟨⟨Z178,(R Z6798 u101 101),Z178,Z178⟩,⟨(R u32 Z1426 32),(R Z7467 u101 101),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2431 112),Z4782⟩,⟨⟨(R u65 Z447 65),(R Z6972 u85 85),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1649 96),(R Z7602 u83 83),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u121 (R u113 Z2936 113) 121),Z5143⟩,⟨⟨Z707,(R (R Z7194 u74 74) u101 101),Z707,Z707⟩,⟨Z1988,(R Z7801 u101 101),Z1988,Z1988⟩,Z3359,(R Z6070 u101 101)⟩,⟨⟨(R u118 Z1140 118),(R (R Z7320 u83 83) u85 85),(R u118 Z1140 118),(R u118 Z1140 118)⟩,Z2223,Z3703,(R (R Z6450 u85 85) u89 89)⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),(R Z6835 u89 89),(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨Z1483,(R (R Z7504 u85 85) u101 101),Z1483,Z1483⟩,(R u112 Z2473 112),Z4923⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z6999,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1749,(R (R Z7644 u85 85) u101 101),Z1749,Z1749⟩,(R (R Z3023 u51 51) u57 57),Z5226⟩,⟨⟨Z774,(R (R Z7224 u74 74) u83 83),Z774,Z774⟩,(R Z2027 u101 101),Z3433,(R Z6179 u74 74)⟩,⟨⟨(R u32 Z1218 32),(R Z7343 u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2254 48),Z3823,(R (R Z6502 u89 89) u101 101)⟩⟩,⟨⟨⟨Z289,Z6899,Z289,Z289⟩,⟨(R u96 Z1548 96),(R Z7531 u101 101),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u50 (R u49 Z2532 49) 50),Z4957⟩,⟨⟨Z565,Z7065,Z565,Z565⟩,⟨Z1818,(R Z7671 u85 85),Z1818,Z1818⟩,Z3115,Z5597⟩,⟨⟨(R Z930 u81 81),(R (R Z7247 u74 74) u89 89),(R Z930 u81 81),(R Z930 u81 81)⟩,Z2083,Z3515,(R Z6262 u101 101)⟩,⟨⟨Z1313,(R Z7400 u89 89),Z1313,Z1313⟩,Z2318,Z3868,(R Z6620 u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z6767 u85 85),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1396,(R Z7435 u89 89),Z1396,Z1396⟩,(R u112 Z2386 112),Z4758⟩,⟨⟨Z359,Z6945,Z359,Z359⟩,⟨(R u32 Z1630 32),(R (R Z7576 u83 83) u85 85),(R u32 Z1630 32),(R u32 Z1630 32)⟩,(R (R Z2834 u115 115) u117 117),Z5058⟩,⟨⟨Z656,(R Z7137 u101 101),Z656,Z656⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z7730 u89 89),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,(R u112 (R u96 Z3309 96) 112),(R Z5997 u101 101)⟩,⟨⟨(R Z1036 u83 83),Z7293,(R Z1036 u83 83),(R Z1036 u83 83)⟩,(R Z2184 u74 74),Z3649,Z6373⟩⟩,⟨⟨⟨Z182,(R (R Z6810 u83 83) u101 101),Z182,Z182⟩,⟨(R u96 Z1444 96),(R (R Z7489 u83 83) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2435 112),Z4906⟩,⟨⟨Z472,(R Z6978 u85 85),Z472,Z472⟩,⟨(R u96 Z1653 96),(R (R Z7609 u83 83) u101 101),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2958,Z5198⟩,⟨⟨Z721,(R (R Z7203 u74 74) u85 85),Z721,Z721⟩,⟨Z1994,(R Z7816 u101 101),Z1994,Z1994⟩,Z3395,Z6085⟩,⟨⟨Z1160,(R Z7325 u83 83),Z1160,Z1160⟩,Z2229,Z3710,(R Z6457 u85 85)⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z6847,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨Z1489,(R Z7510 u85 85),Z1489,Z1489⟩,(R u112 Z2477 112),Z4928⟩,⟨⟨Z541,(R Z7009 u101 101),Z541,Z541⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z7651 u85 85),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,(R u121 Z3038 121),Z5239⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7229 u74 74) u85 85),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u48 Z2039 48),Z3464,(R (R Z6201 u74 74) u101 101)⟩,⟨⟨(R u96 Z1235 96),(R Z7362 u101 101),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 Z2269 112),Z3831,(R Z6538 u101 101)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z6907 u74 74),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1560 96),(R Z7542 u101 101),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z4961⟩,⟨⟨Z590,(R Z7087 u101 101),Z590,Z590⟩,⟨Z1827,(R Z7686 u85 85),Z1827,Z1827⟩,Z3181,Z5671⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R Z7256 u74 74),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3555,(R Z6302 u85 85)⟩,⟨⟨Z1333,Z7404,Z1333,Z1333⟩,Z2334,Z3875,Z6713⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z6781 u85 85),Z141,Z141⟩,⟨(R Z1409 u89 89),(R Z7445 u101 101),(R Z1409 u89 89),(R Z1409 u89 89)⟩,(R u48 Z2403 48),Z4770⟩,⟨⟨Z382,Z6949,Z382,Z382⟩,⟨(R u32 Z1639 32),(R (R (R Z7580 u83 83) u89 89) u101 101),(R u32 Z1639 32),(R u32 Z1639 32)⟩,(R Z2865 u52 52),Z5065⟩,⟨⟨(R Z669 u69 69),(R Z7150 u101 101),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u118 Z1967 118),(R Z7744 u101 101),(R u118 Z1967 118),(R u118 Z1967 118)⟩,Z3328,Z6040⟩,⟨⟨(R u5 Z1056 5),(R Z7307 u83 83),(R u5 Z1056 5),(R u5 Z1056 5)⟩,(R Z2188 u74 74),Z3658,(R (R Z6401 u83 83) u85 85)⟩⟩,⟨⟨⟨(R Z188 u67 67),(R Z6819 u85 85),(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1451 96),(R Z7494 u83 83),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2460 48),Z4912⟩,⟨⟨(R Z482 u9 9),(R Z6982 u89 89),(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R u96 Z1657 96),(R (R Z7633 u85 85) u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u50 Z2966 50),Z5206⟩,⟨⟨Z749,(R Z7212 u74 74),Z749,Z749⟩,Z2009,Z3417,(R Z6124 u85 85)⟩,⟨⟨Z1167,(R Z7333 u85 85),Z1167,Z1167⟩,Z2233,Z3739,(R (R Z6462 u85 85) u101 101)⟩⟩,⟨⟨⟨(R u5 Z249 5),(R Z6860 u101 101),(R u5 Z249 5),(R u5 Z249 5)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z7515 u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u112 Z2481 112),Z4932⟩,⟨⟨Z548,(R Z7015 u101 101),Z548,Z548⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7658 u85 85),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z3075,Z5261⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z7235 u74 74) u85 85),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u112 Z2058 112),Z3498,(R Z6229 u74 74)⟩,⟨⟨(R u96 Z1244 96),(R Z7373 u101 101),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2280 112),Z3855,Z6565⟩⟩,⟨⟨⟨(R u5 Z314 5),(R Z6920 u85 85),(R u5 Z314 5),(R u5 Z314 5)⟩,⟨(R u32 Z1580 32),Z7548,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u118 Z2776 118),Z4970⟩,⟨⟨(R Z614 u74 74),(R Z7108 u85 85),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1846,(R Z7694 u89 89),Z1846,Z1846⟩,Z3211,Z5706⟩,⟨⟨Z989,(R (R Z7265 u74 74) u101 101),Z989,Z989⟩,Z2136,Z3561,(R Z6320 u101 101)⟩,⟨⟨(R Z1355 u89 89),(R Z7413 u83 83),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R Z2345 u101 101),Z3881,Z6730⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z6790,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u32 Z1414 32),(R Z7461 u101 101),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 Z2411 48),Z4775⟩,⟨⟨Z403,(R (R Z6963 u83 83) u101 101),Z403,Z403⟩,⟨(R u96 Z1645 96),(R (R Z7589 u83 83) u101 101),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u121 (R u113 Z2924 113) 121),Z5070⟩,⟨⟨Z689,(R Z7185 u74 74),Z689,Z689⟩,⟨(R Z1972 u101 101),(R Z7773 u101 101),(R Z1972 u101 101),(R Z1972 u101 101)⟩,Z3339,(R Z6056 u85 85)⟩,⟨⟨Z1133,(R Z7312 u101 101),Z1133,Z1133⟩,Z2205,Z3688,(R (R Z6418 u83 83) u101 101)⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),(R Z6826 u85 85),(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R u96 Z1458 96),(R Z7500 u83 83),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2467 48),Z4917⟩,⟨⟨Z518,(R Z6990 u89 89),Z518,Z518⟩,⟨(R u50 Z1724 50),(R (R Z7640 u85 85) u89 89),(R u50 Z1724 50),(R u50 Z1724 50)⟩,Z2999,Z5216⟩,⟨⟨Z765,(R (R (R Z7216 u74 74) u83 83) u89 89),Z765,Z765⟩,Z2022,Z3425,(R Z6140 u101 101)⟩,⟨⟨Z1201,(R Z7339 u85 85),Z1201,Z1201⟩,Z2239,Z3761,(R Z6480 u85 85)⟩⟩,⟨⟨⟨Z285,Z6866,Z285,Z285⟩,⟨(R u32 Z1531 32),(R Z7523 u101 101),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2485 112),Z4936⟩,⟨⟨(R Z560 u67 67),(R Z7046 u74 74),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z7664 u85 85) u101 101),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R u116 Z3092 116),Z5414⟩,⟨⟨Z894,(R (R (R Z7240 u74 74) u89 89) u101 101),Z894,Z894⟩,(R u112 Z2067 112),Z3505,(R Z6248 u85 85)⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z7380,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,Z2295,Z3861,(R Z6601 u101 101)⟩⟩,⟨⟨⟨Z335,Z6930,Z335,Z335⟩,⟨(R u96 Z1601 96),Z7563,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u118 (R Z2786 u114 114) 118),Z5001⟩,⟨⟨(R u5 Z620 5),(R Z7115 u85 85),(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u116 Z1852 116),(R Z7701 u89 89),(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z3260,Z5785⟩,⟨⟨Z997,(R (R Z7271 u74 74) u101 101),Z997,Z997⟩,Z2156,Z3614,(R Z6355 u85 85)⟩,⟨⟨(R Z1359 u74 74),(R (R Z7423 u85 85) u89 89),(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u48 Z2360 48),Z4737,Z6738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R Z6757 u74 74),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨Z1376,(R Z7431 u85 85),Z1376,Z1376⟩,(R u112 Z2377 112),Z4746⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R Z6938 u101 101),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1607 96),(R (R Z7571 u83 83) u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2807,Z5006⟩,⟨⟨Z648,(R Z7124 u89 89),Z648,Z648⟩,⟨Z1873,(R (R Z7709 u89 89) u101 101),Z1873,Z1873⟩,(R u48 (R u32 Z3284 32) 48),Z5871⟩,⟨⟨(R u116 Z1030 116),(R Z7287 u74 74),(R u116 Z1030 116),(R u116 Z1030 116)⟩,Z2170,Z3644,Z6368⟩⟩,⟨⟨⟨Z179,Z6799,Z179,Z179⟩,⟨(R u32 Z1431 32),Z7471,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2432 112),Z4848⟩,⟨⟨(R u65 Z450 65),(R Z6973 u85 85),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1650 96),(R Z7603 u83 83),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u121 (R Z2942 u89 89) 121),Z5189⟩,⟨⟨(R Z718 u74 74),(R Z7199 u74 74),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1989,(R Z7802 u101 101),Z1989,Z1989⟩,Z3363,(R Z6071 u101 101)⟩,⟨⟨(R Z1142 u85 85),(R (R Z7321 u83 83) u89 89),(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2224,Z3704,(R Z6453 u85 85)⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),(R Z6836 u89 89),(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨Z1484,(R Z7505 u85 85),Z1484,Z1484⟩,(R u112 Z2474 112),Z4924⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z7000,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z7645 u85 85),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,(R (R Z3025 u51 51) u57 57),Z5228⟩,⟨⟨Z775,(R (R Z7225 u74 74) u83 83),Z775,Z775⟩,(R Z2029 u101 101),Z3452,(R (R Z6185 u74 74) u85 85)⟩,⟨⟨(R u32 Z1219 32),(R (R Z7345 u89 89) u101 101),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2255 48),Z3827,(R Z6524 u89 89)⟩⟩,⟨⟨⟨Z290,(R (R Z6904 u74 74) u83 83),Z290,Z290⟩,⟨(R u96 Z1556 96),Z7532,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u116 Z2673 116),Z4958⟩,⟨⟨Z567,(R Z7074 u101 101),Z567,Z567⟩,⟨Z1820,(R Z7672 u85 85),Z1820,Z1820⟩,Z3121,Z5603⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R (R Z7249 u74 74) u101 101),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,Z2084,Z3519,Z6280⟩,⟨⟨Z1315,Z7401,Z1315,Z1315⟩,Z2319,Z3869,Z6641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z6769,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1405,(R (R Z7436 u89 89) u101 101),Z1405,Z1405⟩,(R u112 Z2387 112),Z4760⟩,⟨⟨Z366,(R Z6946 u83 83),Z366,Z366⟩,⟨(R u32 Z1634 32),(R (R Z7577 u83 83) u85 85),(R u32 Z1634 32),(R u32 Z1634 32)⟩,(R (R Z2835 u115 115) u117 117),Z5059⟩,⟨⟨(R Z665 u69 69),Z7144,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1924,(R Z7731 u89 89),Z1924,Z1924⟩,(R u112 (R u96 Z3310 96) 112),(R Z6000 u101 101)⟩,⟨⟨Z1044,(R Z7294 u83 83),Z1044,Z1044⟩,(R Z2185 u74 74),Z3651,Z6385⟩⟩,⟨⟨⟨Z184,(R Z6816 u83 83),Z184,Z184⟩,⟨(R u96 Z1445 96),(R (R Z7490 u83 83) u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2436 112),Z4907⟩,⟨⟨Z475,(R Z6979 u85 85),Z475,Z475⟩,⟨(R u96 Z1654 96),(R (R Z7610 u83 83) u101 101),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2959,Z5200⟩,⟨⟨(R Z723 u74 74),(R Z7205 u74 74),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1995,(R Z7817 u101 101),Z1995,Z1995⟩,Z3412,Z6108⟩,⟨⟨Z1161,(R Z7329 u83 83),Z1161,Z1161⟩,Z2230,Z3715,(R Z6458 u85 85)⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),(R Z6848 u101 101),(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨Z1490,(R Z7511 u85 85),Z1490,Z1490⟩,(R u112 Z2478 112),Z4929⟩,⟨⟨Z542,(R Z7012 u101 101),Z542,Z542⟩,⟨(R (R Z1763 u97 97) u114 114),(R (R Z7652 u85 85) u101 101),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,(R u121 Z3041 121),Z5241⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z7230 u74 74) u85 85) u101 101),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u48 Z2047 48),Z3465,(R (R Z6202 u74 74) u101 101)⟩,⟨⟨(R u96 Z1236 96),Z7367,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2273 112),Z3832,(R Z6540 u101 101)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z6909 u74 74) u101 101),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1561 96),(R Z7543 u101 101),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z4963⟩,⟨⟨Z591,(R (R Z7095 u83 83) u85 85),Z591,Z591⟩,⟨(R Z1843 u52 52),(R (R Z7689 u89 89) u101 101),(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R Z3182 u54 54),Z5692⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z7257 u74 74) u101 101),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,Z2110,Z3557,(R Z6304 u85 85)⟩,⟨⟨Z1348,Z7408,Z1348,Z1348⟩,Z2340,Z3876,(R Z6719 u85 85)⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z6782 u89 89),Z159,Z159⟩,⟨(R (R Z1410 u83 83) u89 89),(R Z7453 u101 101),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,(R u48 Z2405 48),Z4771⟩,⟨⟨Z385,(R Z6951 u101 101),Z385,Z385⟩,⟨(R u32 Z1642 32),(R (R Z7581 u83 83) u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R Z2866 u52 52) u54 54),Z5066⟩,⟨⟨(R Z670 u69 69),(R (R Z7176 u74 74) u85 85),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1968,(R Z7745 u101 101),Z1968,Z1968⟩,Z3331,Z6045⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R Z7308 u85 85),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,Z2189,Z3663,(R (R Z6402 u83 83) u85 85)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z6820 u85 85),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1452 96),(R Z7497 u83 83),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2462 48),Z4913⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R (R Z6984 u89 89) u101 101),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1658 96),(R (R Z7634 u85 85) u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u121 Z2975 121),Z5212⟩,⟨⟨Z761,(R Z7213 u74 74),Z761,Z761⟩,Z2010,Z3418,Z6129⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z7334 u85 85),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,Z2235,Z3742,(R (R Z6464 u85 85) u101 101)⟩⟩,⟨⟨⟨Z261,(R Z6861 u101 101),Z261,Z261⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z7519 u89 89),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R u112 Z2482 112),Z4933⟩,⟨⟨Z550,Z7035,Z550,Z550⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7659 u85 85),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R Z3077 u52 52),Z5266⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z7236 u74 74) u85 85),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u112 Z2061 112),Z3500,(R Z6244 u83 83)⟩,⟨⟨(R u96 Z1247 96),(R Z7374 u101 101),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 Z2281 112),Z3856,(R Z6569 u101 101)⟩⟩,⟨⟨⟨(R u5 Z315 5),Z6922,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨(R u32 Z1582 32),Z7549,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u118 (R (R Z2781 u114 114) u117 117) 118),Z4972⟩,⟨⟨Z616,(R Z7109 u85 85),Z616,Z616⟩,⟨(R u116 Z1847 116),(R Z7695 u89 89),(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z3222,Z5707⟩,⟨⟨Z990,(R (R Z7268 u74 74) u101 101),Z990,Z990⟩,Z2144,Z3564,(R Z6352 u83 83)⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R (R Z7415 u83 83) u101 101),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R Z2346 u101 101),Z4733,Z6734⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z6792,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1420 32),(R Z7464 u101 101),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2428 112),Z4777⟩,⟨⟨Z404,(R Z6968 u83 83),Z404,Z404⟩,⟨(R u96 Z1646 96),(R Z7590 u83 83),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u121 (R u113 Z2927 113) 121),Z5071⟩,⟨⟨Z694,(R Z7188 u74 74),Z694,Z694⟩,⟨Z1977,(R Z7774 u101 101),Z1977,Z1977⟩,Z3351,Z6061⟩,⟨⟨(R u118 Z1134 118),Z7313,(R u118 Z1134 118),(R u118 Z1134 118)⟩,Z2208,Z3697,(R (R Z6420 u83 83) u101 101)⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),(R Z6827 u85 85),(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨Z1466,(R (R Z7501 u85 85) u89 89),Z1466,Z1466⟩,(R u48 Z2469 48),Z4920⟩,⟨⟨Z519,Z6992,Z519,Z519⟩,⟨(R u50 Z1726 50),(R (R Z7641 u85 85) u89 89),(R u50 Z1726 50),(R u50 Z1726 50)⟩,Z3009,Z5217⟩,⟨⟨Z771,(R (R Z7217 u74 74) u83 83),Z771,Z771⟩,(R Z2024 u101 101),Z3427,Z6153⟩,⟨⟨(R u32 Z1206 32),(R Z7340 u85 85),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2241,Z3763,(R Z6481 u85 85)⟩⟩,⟨⟨⟨Z286,(R Z6888 u83 83),Z286,Z286⟩,⟨(R u32 Z1532 32),Z7524,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2487 112),Z4941⟩,⟨⟨(R Z562 u67 67),(R Z7056 u85 85),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z7665 u85 85) u101 101),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,Z3101,Z5505⟩,⟨⟨(R u50 Z898 50),(R (R Z7244 u74 74) u89 89),(R u50 Z898 50),(R u50 Z898 50)⟩,(R u112 Z2071 112),Z3506,Z6253⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z7396,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,Z2312,Z3863,(R Z6602 u101 101)⟩⟩,⟨⟨⟨Z336,Z6932,Z336,Z336⟩,⟨(R u96 Z1602 96),(R (R (R Z7567 u83 83) u85 85) u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2787,Z5002⟩,⟨⟨Z622,(R Z7116 u85 85),Z622,Z622⟩,⟨Z1853,(R Z7702 u89 89),Z1853,Z1853⟩,Z3264,Z5849⟩,⟨⟨(R Z1014 u52 52),(R Z7274 u74 74),(R Z1014 u52 52),(R Z1014 u52 52)⟩,Z2159,Z3615,(R Z6356 u85 85)⟩,⟨⟨Z1360,(R Z7424 u85 85),Z1360,Z1360⟩,(R u48 Z2364 48),Z4740,(R Z6740 u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),(R Z6763 u74 74),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1377,(R Z7432 u85 85),Z1377,Z1377⟩,(R u112 Z2378 112),Z4749⟩,⟨⟨Z353,Z6942,Z353,Z353⟩,⟨(R u96 Z1608 96),(R (R Z7574 u83 83) u85 85),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R (R Z2813 u51 51) u53 53),Z5053⟩,⟨⟨Z650,(R Z7129 u101 101),Z650,Z650⟩,⟨(R u5 Z1875 5),(R (R Z7710 u89 89) u101 101),(R u5 Z1875 5),(R u5 Z1875 5)⟩,(R u112 (R u96 Z3300 96) 112),Z5956⟩,⟨⟨(R u116 Z1031 116),(R Z7289 u74 74),(R u116 Z1031 116),(R u116 Z1031 116)⟩,Z2176,Z3645,(R Z6370 u101 101)⟩⟩,⟨⟨⟨Z180,(R (R Z6806 u83 83) u85 85),Z180,Z180⟩,⟨(R u32 Z1432 32),Z7486,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2433 112),Z4900⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R Z6974 u85 85) u101 101),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1651 96),(R Z7604 u83 83),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2946,Z5194⟩,⟨⟨(R Z719 u74 74),(R Z7201 u74 74),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1990,(R Z7812 u101 101),Z1990,Z1990⟩,Z3375,(R Z6072 u101 101)⟩,⟨⟨Z1148,(R Z7322 u83 83),Z1148,Z1148⟩,Z2225,Z3706,(R Z6454 u85 85)⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),(R Z6840 u101 101),(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨Z1485,(R Z7508 u85 85),Z1485,Z1485⟩,(R u112 Z2475 112),Z4926⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z7001 u101 101),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1760 u97 97),(R Z7649 u85 85),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u121 Z3026 121),Z5236⟩,⟨⟨Z777,(R (R (R Z7227 u74 74) u85 85) u89 89),Z777,Z777⟩,(R u48 Z2035 48),Z3460,(R (R Z6186 u74 74) u85 85)⟩,⟨⟨(R u96 Z1229 96),(R Z7350 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2259 48),Z3828,Z6533⟩⟩,⟨⟨⟨Z293,(R (R Z6905 u74 74) u85 85),Z293,Z293⟩,⟨(R u96 Z1557 96),Z7538,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z4959⟩,⟨⟨Z568,(R Z7083 u85 85),Z568,Z568⟩,⟨Z1822,(R Z7682 u85 85),Z1822,Z1822⟩,(R (R Z3127 u53 53) u57 57),Z5649⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R Z7250 u74 74),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3521,Z6284⟩,⟨⟨Z1316,Z7402,Z1316,Z1316⟩,Z2328,Z3873,Z6649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z6770,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z7441 u89 89),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,(R u112 Z2389 112),Z4768⟩,⟨⟨Z377,(R Z6947 u85 85),Z377,Z377⟩,⟨(R u32 Z1636 32),(R (R Z7578 u83 83) u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R (R Z2836 u115 115) u117 117),Z5063⟩,⟨⟨(R Z666 u69 69),(R Z7145 u101 101),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1945 u54 54),(R Z7733 u101 101),(R Z1945 u54 54),(R Z1945 u54 54)⟩,Z3320,Z6004⟩,⟨⟨(R u5 Z1045 5),(R Z7299 u101 101),(R u5 Z1045 5),(R u5 Z1045 5)⟩,(R Z2186 u74 74),Z3652,Z6389⟩⟩,⟨⟨⟨Z185,(R Z6817 u83 83),Z185,Z185⟩,⟨(R u96 Z1446 96),(R Z7492 u83 83),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2437 112),Z4910⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R Z6980 u85 85),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1655 96),(R (R Z7611 u83 83) u101 101),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2962,Z5202⟩,⟨⟨Z724,(R (R Z7207 u74 74) u101 101),Z724,Z724⟩,Z1996,Z3413,(R Z6121 u85 85)⟩,⟨⟨Z1164,(R Z7330 u83 83),Z1164,Z1164⟩,Z2231,Z3733,(R Z6460 u85 85)⟩⟩,⟨⟨⟨(R u5 Z218 5),Z6855,(R u5 Z218 5),(R u5 Z218 5)⟩,⟨Z1508,(R Z7512 u89 89),Z1508,Z1508⟩,(R u112 Z2479 112),Z4930⟩,⟨⟨Z544,(R Z7013 u101 101),Z544,Z544⟩,⟨Z1765,(R Z7653 u85 85),Z1765,Z1765⟩,Z3044,Z5258⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7231 u74 74) u85 85),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u48 Z2048 48),Z3467,(R Z6205 u74 74)⟩,⟨⟨(R u96 Z1238 96),Z7368,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2274 112),Z3852,Z6541⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z6910 u74 74),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1575 32),(R Z7544 u101 101),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u116 (R Z2680 u114 114) 116),Z4968⟩,⟨⟨(R Z612 u74 74),(R (R Z7099 u83 83) u101 101),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1844 u52 52),(R Z7690 u89 89),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R Z3184 u54 54),Z5697⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z7258 u74 74),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,Z2113,Z3559,Z6313⟩,⟨⟨Z1351,Z7409,Z1351,Z1351⟩,(R Z2342 u101 101),Z3877,(R Z6723 u101 101)⟩⟩⟩,⟨⟨⟨⟨Z161,Z6784,Z161,Z161⟩,⟨(R Z1411 u83 83),Z7458,(R Z1411 u83 83),(R Z1411 u83 83)⟩,(R u48 Z2408 48),Z4773⟩,⟨⟨Z386,(R (R Z6959 u83 83) u85 85),Z386,Z386⟩,⟨(R u96 Z1643 96),(R (R Z7585 u83 83) u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u118 (R u116 Z2867 116) 118),Z5067⟩,⟨⟨Z671,(R Z7179 u74 74),Z671,Z671⟩,⟨(R u118 Z1969 118),(R Z7746 u101 101),(R u118 Z1969 118),(R u118 Z1969 118)⟩,Z3333,(R Z6053 u85 85)⟩,⟨⟨Z1095,Z7310,Z1095,Z1095⟩,Z2203,Z3665,(R (R Z6404 u83 83) u85 85)⟩⟩,⟨⟨⟨(R Z190 u67 67),(R (R Z6821 u85 85) u101 101),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1456 96),(R Z7498 u83 83),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2463 48),Z4915⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z6988 u89 89),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1712,(R (R (R Z7635 u85 85) u89 89) u101 101),Z1712,Z1712⟩,(R u121 Z2979 121),Z5213⟩,⟨⟨Z763,(R Z7214 u74 74),Z763,Z763⟩,Z2020,Z3422,Z6133⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R (R Z7335 u85 85) u101 101),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,Z2236,Z3756,(R Z6465 u85 85)⟩⟩,⟨⟨⟨(R Z273 u2 2),(R Z6862 u101 101),(R Z273 u2 2),(R Z273 u2 2)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7520 u89 89),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R u112 Z2483 112),Z4934⟩,⟨⟨Z557,(R (R Z7041 u74 74) u85 85),Z557,Z557⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7660 u85 85) u101 101),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R Z3078 u52 52),Z5309⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7237 u74 74) u85 85),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u112 Z2064 112),Z3501,(R Z6245 u85 85)⟩,⟨⟨Z1255,(R Z7375 u101 101),Z1255,Z1255⟩,(R u112 Z2286 112),Z3859,(R Z6572 u101 101)⟩⟩,⟨⟨⟨(R u5 Z316 5),Z6923,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨(R u96 Z1599 96),Z7550,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u118 (R (R Z2782 u114 114) u117 117) 118),Z4980⟩,⟨⟨(R Z617 u74 74),(R (R Z7110 u85 85) u101 101),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1848,(R Z7696 u89 89),Z1848,Z1848⟩,Z3223,Z5710⟩,⟨⟨Z992,(R (R Z7269 u74 74) u101 101),Z992,Z992⟩,Z2145,Z3589,(R Z6353 u85 85)⟩,⟨⟨(R (R Z1357 u74 74) u89 89),(R Z7420 u83 83),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,(R Z2347 u101 101),Z4734,(R Z6736 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z6793 u83 83),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1424 32),(R Z7465 u101 101),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 Z2429 112),Z4778⟩,⟨⟨Z405,(R Z6970 u83 83),Z405,Z405⟩,⟨(R u96 Z1647 96),(R (R Z7597 u83 83) u101 101),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u121 (R u113 Z2930 113) 121),Z5072⟩,⟨⟨Z695,(R (R Z7190 u74 74) u85 85),Z695,Z695⟩,⟨Z1978,(R Z7799 u101 101),Z1978,Z1978⟩,Z3352,Z6065⟩,⟨⟨Z1138,Z7317,Z1138,Z1138⟩,Z2209,Z3699,(R Z6440 u83 83)⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),(R Z6828 u85 85),(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨Z1477,(R Z7502 u85 85),Z1477,Z1477⟩,(R u48 Z2471 48),Z4921⟩,⟨⟨Z522,(R Z6993 u101 101),Z522,Z522⟩,⟨(R u50 Z1729 50),(R (R Z7642 u85 85) u89 89),(R u50 Z1729 50),(R u50 Z1729 50)⟩,(R (R Z3020 u51 51) u57 57),Z5222⟩,⟨⟨Z772,(R (R (R Z7219 u74 74) u83 83) u101 101),Z772,Z772⟩,(R Z2025 u101 101),Z3428,Z6154⟩,⟨⟨(R u32 Z1209 32),(R Z7341 u85 85),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u48 Z2248 48),Z3764,(R Z6484 u85 85)⟩⟩,⟨⟨⟨Z287,(R Z6889 u85 85),Z287,Z287⟩,⟨(R u32 Z1535 32),Z7528,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u50 (R u49 Z2530 49) 50),Z4953⟩,⟨⟨(R Z563 u67 67),Z7058,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z7666 u85 85) u101 101),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,Z3105,Z5583⟩,⟨⟨(R (R Z904 u2 2) u17 17),(R (R Z7245 u74 74) u89 89),(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,(R u112 Z2074 112),Z3510,Z6260⟩,⟨⟨Z1307,(R Z7398 u83 83),Z1307,Z1307⟩,Z2314,Z3864,(R Z6616 u101 101)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z6934 u85 85),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1603 96),(R (R Z7568 u83 83) u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2795,Z5003⟩,⟨⟨(R u5 Z638 5),(R Z7117 u85 85),(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u116 Z1854 116),(R Z7703 u89 89),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u48 (R u32 Z3274 32) 48),Z5859⟩,⟨⟨(R Z1015 u52 52),(R Z7275 u74 74),(R Z1015 u52 52),(R Z1015 u52 52)⟩,Z2162,Z3618,(R Z6357 u89 89)⟩,⟨⟨Z1368,(R Z7425 u85 85),Z1368,Z1368⟩,Z2373,Z4743,(R Z6749 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z64 65),(R Z6766 u83 83),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1380,(R Z7433 u85 85),Z1380,Z1380⟩,(R u112 Z2385 112),Z4751⟩,⟨⟨Z356,Z6943,Z356,Z356⟩,⟨(R u32 Z1629 32),(R (R Z7575 u83 83) u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2823,Z5057⟩,⟨⟨Z651,Z7130,Z651,Z651⟩,⟨(R u5 Z1886 5),(R Z7727 u89 89),(R u5 Z1886 5),(R u5 Z1886 5)⟩,(R u112 (R u96 Z3306 96) 112),(R Z5981 u85 85)⟩,⟨⟨(R u116 Z1035 116),(R Z7290 u74 74),(R u116 Z1035 116),(R u116 Z1035 116)⟩,Z2179,Z3647,(R Z6372 u101 101)⟩⟩,⟨⟨⟨Z181,(R (R Z6807 u83 83) u89 89),Z181,Z181⟩,⟨(R u96 Z1440 96),Z7487,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2434 112),Z4904⟩,⟨⟨Z471,(R Z6975 u85 85),Z471,Z471⟩,⟨(R u96 Z1652 96),(R (R Z7605 u83 83) u101 101),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u50 Z2957 50),Z5197⟩,⟨⟨(R Z720 u74 74),(R (R Z7202 u74 74) u83 83),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1993,(R Z7815 u101 101),Z1993,Z1993⟩,Z3393,Z6076⟩,⟨⟨Z1155,(R (R Z7324 u83 83) u101 101),Z1155,Z1155⟩,Z2226,Z3708,(R Z6456 u85 85)⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z6844,(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,⟨Z1486,(R Z7509 u85 85),Z1486,Z1486⟩,(R u112 Z2476 112),Z4927⟩,⟨⟨Z539,Z7008,Z539,Z539⟩,⟨(R (R Z1761 u97 97) u114 114),(R Z7650 u85 85),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,(R u121 Z3037 121),Z5237⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7228 u74 74) u85 85),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u48 Z2038 48),Z3462,(R Z6193 u74 74)⟩,⟨⟨(R u96 Z1232 96),(R Z7354 u101 101),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2261 48),Z3830,Z6536⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z6906 u74 74) u89 89),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1559 96),(R Z7539 u101 101),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z4960⟩,⟨⟨Z588,(R Z7084 u89 89),Z588,Z588⟩,⟨Z1825,(R Z7685 u85 85),Z1825,Z1825⟩,(R u121 Z3137 121),Z5662⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R Z7254 u74 74),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3553,(R Z6301 u85 85)⟩,⟨⟨Z1317,(R Z7403 u101 101),Z1317,Z1317⟩,Z2331,Z3874,Z6708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R Z6780 u83 83),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z7443 u89 89),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u112 Z2390 112),Z4769⟩,⟨⟨Z380,(R Z6948 u89 89),Z380,Z380⟩,⟨(R u32 Z1637 32),(R (R Z7579 u83 83) u89 89),(R u32 Z1637 32),(R u32 Z1637 32)⟩,(R Z2838 u115 115),Z5064⟩,⟨⟨(R Z668 u69 69),(R Z7149 u101 101),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1963,(R Z7741 u101 101),Z1963,Z1963⟩,Z3324,Z6029⟩,⟨⟨(R u5 Z1050 5),Z7304,(R u5 Z1050 5),(R u5 Z1050 5)⟩,(R Z2187 u74 74),Z3656,Z6397⟩⟩,⟨⟨⟨Z187,(R (R Z6818 u85 85) u89 89),Z187,Z187⟩,⟨(R u96 Z1450 96),(R (R Z7493 u83 83) u101 101),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2457 48),Z4911⟩,⟨⟨(R (R Z481 u2 2) u9 9),(R Z6981 u85 85),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1656 96),(R Z7616 u83 83),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2965,Z5203⟩,⟨⟨Z748,(R Z7208 u74 74),Z748,Z748⟩,Z2001,Z3415,(R Z6122 u85 85)⟩,⟨⟨Z1165,(R (R Z7332 u85 85) u89 89),Z1165,Z1165⟩,Z2232,Z3735,(R (R Z6461 u85 85) u101 101)⟩⟩,⟨⟨⟨Z247,(R Z6856 u101 101),Z247,Z247⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z7514 u89 89) u101 101),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u112 Z2480 112),Z4931⟩,⟨⟨Z545,(R Z7014 u101 101),Z545,Z545⟩,⟨Z1770,(R Z7657 u85 85),Z1770,Z1770⟩,Z3052,Z5259⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z7234 u74 74) u85 85),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u48 Z2050 48),Z3488,(R Z6221 u74 74)⟩,⟨⟨(R u96 Z1241 96),(R Z7370 u101 101),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2275 112),Z3854,Z6557⟩⟩,⟨⟨⟨Z300,(R Z6916 u74 74),Z300,Z300⟩,⟨(R u32 Z1578 32),(R Z7545 u101 101),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u118 Z2774 118),Z4969⟩,⟨⟨(R Z613 u74 74),(R (R Z7107 u85 85) u89 89),(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1845,(R Z7693 u89 89),Z1845,Z1845⟩,Z3207,Z5704⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z7264 u74 74),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R Z2131 u97 97),Z3560,(R Z6318 u101 101)⟩,⟨⟨(R (R Z1354 u74 74) u89 89),(R (R Z7411 u83 83) u85 85),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,(R Z2343 u101 101),Z3878,Z6727⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),(R Z6785 u101 101),(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R (R Z1412 u83 83) u89 89),Z7460,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,(R u48 Z2410 48),Z4774⟩,⟨⟨Z391,(R (R Z6960 u83 83) u89 89),Z391,Z391⟩,⟨(R u96 Z1644 96),(R (R Z7587 u83 83) u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u121 (R u113 Z2921 113) 121),Z5069⟩,⟨⟨Z676,(R (R Z7180 u74 74) u101 101),Z676,Z676⟩,⟨(R u118 Z1970 118),(R Z7747 u101 101),(R u118 Z1970 118),(R u118 Z1970 118)⟩,Z3335,(R Z6054 u85 85)⟩,⟨⟨Z1101,Z7311,Z1101,Z1101⟩,Z2204,Z3675,(R Z6412 u83 83)⟩⟩,⟨⟨⟨(R Z191 u67 67),(R Z6822 u85 85),(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1457 96),(R Z7499 u83 83),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2464 48),Z4916⟩,⟨⟨Z512,(R Z6989 u89 89),Z512,Z512⟩,⟨Z1723,(R (R Z7636 u85 85) u89 89),Z1723,Z1723⟩,(R Z2998 u114 114),Z5215⟩,⟨⟨Z764,(R (R (R Z7215 u74 74) u83 83) u85 85),Z764,Z764⟩,Z2021,Z3424,(R Z6138 u101 101)⟩,⟨⟨(R Z1198 u85 85),(R Z7336 u85 85),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2238,Z3759,(R Z6466 u85 85)⟩⟩,⟨⟨⟨Z284,Z6865,Z284,Z284⟩,⟨(R u32 Z1520 32),(R Z7521 u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2484 112),Z4935⟩,⟨⟨(R Z559 u67 67),(R (R Z7045 u74 74) u101 101),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1796,(R (R Z7663 u85 85) u101 101),Z1796,Z1796⟩,(R u116 Z3080 116),Z5362⟩,⟨⟨Z883,(R (R Z7238 u74 74) u89 89),Z883,Z883⟩,(R u112 Z2065 112),Z3503,(R Z6246 u85 85)⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z7376 u101 101),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u112 Z2287 112),Z3860,Z6588⟩⟩,⟨⟨⟨Z334,(R Z6924 u101 101),Z334,Z334⟩,⟨(R u96 Z1600 96),Z7551,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u118 (R (R Z2783 u114 114) u117 117) 118),Z4984⟩,⟨⟨Z618,(R Z7111 u85 85),Z618,Z618⟩,⟨(R u116 Z1850 116),(R (R Z7697 u89 89) u101 101),(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z3258,Z5733⟩,⟨⟨Z995,(R (R Z7270 u74 74) u101 101),Z995,Z995⟩,Z2146,Z3613,(R Z6354 u85 85)⟩,⟨⟨(R (R Z1358 u74 74) u89 89),(R Z7421 u83 83),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,(R u48 Z2349 48),Z4736,(R Z6737 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R Z166 u3 3),(R Z6794 u85 85),(R Z166 u3 3),(R Z166 u3 3)⟩,⟨(R u32 Z1425 32),(R Z7466 u101 101),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2430 112),Z4779⟩,⟨⟨(R u65 Z443 65),(R (R Z6971 u85 85) u89 89),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1648 96),(R Z7598 u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u121 (R u113 Z2933 113) 121),Z5137⟩,⟨⟨Z705,(R Z7193 u74 74),Z705,Z705⟩,⟨Z1983,(R Z7800 u101 101),Z1983,Z1983⟩,Z3355,(R Z6069 u101 101)⟩,⟨⟨(R u118 Z1139 118),Z7318,(R u118 Z1139 118),(R u118 Z1139 118)⟩,Z2217,Z3701,(R (R Z6449 u85 85) u89 89)⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),(R (R Z6831 u89 89) u101 101),(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨Z1479,(R Z7503 u85 85),Z1479,Z1479⟩,(R u112 Z2472 112),Z4922⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z6994,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z7643 u85 85),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,(R (R Z3021 u51 51) u57 57),Z5225⟩,⟨⟨Z773,(R (R Z7220 u74 74) u83 83),Z773,Z773⟩,(R Z2026 u101 101),Z3430,(R Z6177 u74 74)⟩,⟨⟨(R u32 Z1210 32),(R Z7342 u85 85),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2253 48),Z3821,(R Z6485 u85 85)⟩⟩,⟨⟨⟨Z288,(R Z6893 u101 101),Z288,Z288⟩,⟨(R u96 Z1546 96),Z7529,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u50 (R u49 Z2531 49) 50),Z4956⟩,⟨⟨(R Z564 u67 67),(R Z7060 u101 101),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7670 u85 85),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,Z3109,Z5592⟩,⟨⟨Z920,(R (R Z7246 u74 74) u89 89),Z920,Z920⟩,(R u112 Z2076 112),Z3514,(R Z6261 u101 101)⟩,⟨⟨Z1312,(R Z7399 u85 85),Z1312,Z1312⟩,Z2316,Z3866,(R Z6617 u101 101)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z6935 u89 89),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1604 96),(R (R Z7569 u83 83) u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2796,Z5004⟩,⟨⟨Z645,(R Z7118 u89 89),Z645,Z645⟩,⟨(R u116 Z1860 116),(R Z7704 u89 89),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u48 (R u32 Z3280 32) 48),Z5865⟩,⟨⟨(R u116 Z1028 116),(R Z7276 u74 74),(R u116 Z1028 116),(R u116 Z1028 116)⟩,Z2164,Z3632,Z6361⟩,⟨⟨Z1374,(R (R Z7426 u85 85) u101 101),Z1374,Z1374⟩,(R u112 Z2375 112),Z4744,(R (R Z6752 u74 74) u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18338 ok18338)
