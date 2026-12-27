import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s27004 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080962877555081268) (lf 57349) (lf 57349)) (node (lf 4228243471) (lf 725157614727577612) (lf 4228243471) (lf 4228243471)) (node (lf 16174948497) (lf 9076536752677232869390) (lf 16174948497) (lf 16174948497)) (node (lf 16846348511) (lf 1071967769371443274) (lf 16846348511) (lf 16846348511))) (node (node (lf 112710479093899) (lf 7600842263873569800208) (lf 112710479093899) (lf 112710479093899)) (node (lf 12752191671) (lf 130852689133618) (lf 12752191671) (lf 12752191671)) (node (lf 14564368537) (lf 1071938082556919828) (lf 14564368537) (lf 14564368537)) (lf 3490077)) (node (node (lf 99516339658901) (lf 6862945485923151052828) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243487) (lf 7748371176069194350600) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 9002920925262728740900) (lf 1990887) (lf 1990887)) (lf 3244399)) (node (node (lf 1351717) (lf 8855274911780210950174) (lf 1351717) (lf 1351717)) (node (lf 120410416455883) (lf 7453151215494289850380) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007157) (lf 108858631045170) (lf 2007157) (lf 2007157)) (lf 1134996726496591896))) (node (node (node (lf 1105927) (lf 954865386523361338) (lf 1105927) (lf 1105927)) (node (lf 3288702993) (lf 725160913396727822) (lf 3288702993) (lf 3288702993)) (node (lf 12544200349672429731860) (lf 1107963581577969678) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3162371) (lf 130849266565224) (lf 3162371) (lf 3162371))) (node (node (lf 43433863667727) (lf 6862900447727854010392) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639145) (lf 1098989370558283850) (lf 12416639145) (lf 12416639145)) (node (lf 138003676356819) (lf 9224263830953043476500) (lf 138003676356819) (lf 138003676356819)) (lf 3506477)) (node (node (lf 1252047977422454790) (lf 7896044218846057807900) (lf 1252047977422454790) (lf 1252047977422454790)) (node (lf 1564849) (lf 891787497708077064) (lf 1564849) (lf 1564849)) (node (lf 8121032745) (lf 1125990074984267812) (lf 8121032745) (lf 8121032745)) (lf 3449251)) (node (node (lf 30239724216359) (lf 9298140884738121613342) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 9002749775282748817420) (lf 1695823) (lf 1695823)) (node (lf 1684412239320891446) (lf 1108000964973576242) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 900809546275553310))) (node (node (node (lf 13745036271621) (lf 981897979403911246) (lf 13745036271621) (lf 13745036271621)) (node (lf 168229171789875) (lf 81372517908500) (lf 168229171789875) (lf 168229171789875)) (node (lf 5839151175) (lf 945833994321805326) (lf 5839151175) (lf 5839151175)) (lf 3178761)) (node (node (lf 82209907429036952849072140) (lf 8043537104443686584344) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1007675) (lf 7748263089678137262088) (lf 1007675) (lf 1007675)) (node (lf 1826911) (lf 9224480003735157653524) (lf 1826911) (lf 1826911)) (lf 3211591)) (node (node (lf 155037179559964) (lf 7379454321087469649950) (lf 155037179559964) (lf 155037179559964)) (node (lf 47834057990151) (lf 7748542312855034740744) (lf 47834057990151) (lf 47834057990151)) (node (lf 68726792233005) (lf 108858631045158) (lf 68726792233005) (lf 68726792233005)) (lf 734170311808974864)) (node (node (lf 101716168319113) (lf 8043618184630142189620) (lf 101716168319113) (lf 101716168319113)) (node (lf 113813078204559) (lf 1071933684510507020) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905775325369) (lf 7748542346939895201862) (lf 136905775325369) (lf 136905775325369)) (lf 963862690173468712))) (node (node (node (lf 900812294652502150) (lf 6862891436130552741904) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 134702322458773) (lf 1098968479837356068) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553951430) (lf 738671705299648532) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3211543)) (node (node (lf 15944596496389) (lf 8043744270026546003992) (lf 15944596496389) (lf 15944596496389)) (node (lf 8389107757) (lf 6051198663690790535176) (lf 8389107757) (lf 8389107757)) (node (lf 1826975) (lf 1071946878650040356) (lf 1826975) (lf 1826975)) (lf 3227987)) (node (node (lf 516127) (lf 7600842271570151194654) (lf 516127) (lf 516127)) (node (lf 57729259986953) (lf 1107960283043528712) (lf 57729259986953) (lf 57729259986953)) (node (lf 8855513644349823500462) (lf 1126015363751493670) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 734172511369134104)) (node (node (lf 7315234829) (lf 10805583910) (lf 7315234829) (lf 7315234829)) (node (lf 5436465225) (lf 7305577264003856629774) (lf 5436465225) (lf 5436465225)) (node (lf 16846315739) (lf 1071965570348187718) (lf 16846315739) (lf 16846315739)) (lf 837765199141748782)))) (node (node (node (node (lf 1335431) (lf 900819991971561526) (lf 1335431) (lf 1335431)) (node (lf 91277957943850287122137102) (lf 738678858970333196) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 185823237144659) (lf 909805195020779534) (lf 185823237144659) (lf 185823237144659)) (node (lf 16846151871) (lf 9003083075740035301450) (lf 16846151871) (lf 16846151871))) (node (node (lf 112711552966797) (lf 8043618164838932889616) (lf 112711552966797) (lf 112711552966797)) (node (lf 135252682408119) (lf 909835987185123398) (lf 135252682408119) (lf 135252682408119)) (node (lf 1794139) (lf 891794094777843732) (lf 1794139) (lf 1794139)) (lf 3309863)) (node (node (lf 810733705035423890) (lf 9297933718055750565916) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12819292335) (lf 9002749773083725561864) (lf 12819292335) (lf 12819292335)) (node (lf 1990819) (lf 945846088949710884) (lf 1990819) (lf 1990819)) (lf 3441009)) (node (node (lf 29139809902597) (lf 7822320294045380313118) (lf 29139809902597) (lf 29139809902597)) (node (lf 981897982156300426) (lf 8781316788803793485836) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 139104664576213) (lf 1107994367903711282) (lf 139104664576213) (lf 139104664576213)) (lf 783715955829489692))) (node (node (node (lf 4764803079) (lf 1116994973108994106) (lf 4764803079) (lf 4764803079)) (node (lf 11879702701) (lf 909815644944941070) (lf 11879702701) (lf 11879702701)) (node (lf 134704738771155) (lf 891790798793261070) (lf 134704738771155) (lf 134704738771155)) (node (lf 3260675) (lf 1099009158747635816) (lf 3260675) (lf 3260675))) (node (node (lf 113810124972175) (lf 7822131139562495524888) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416622745) (lf 130852689133672) (lf 12416622745) (lf 12416622745)) (node (lf 137453853434066) (lf 8781559987581718446100) (lf 137453853434066) (lf 137453853434066)) (lf 3277107)) (node (node (lf 1677893641) (lf 9297996768450533867548) (lf 1677893641) (lf 1677893641)) (node (lf 1548449) (lf 74774038855688) (lf 1548449) (lf 1548449)) (node (lf 66527500509225) (lf 9076897052742051069988) (lf 66527500509225) (lf 66527500509225)) (lf 3219847)) (node (node (lf 1324083581899038726) (lf 7379535391378320605224) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 61028197556239) (lf 891789696731234316) (lf 61028197556239) (lf 61028197556239)) (node (lf 16577880279) (lf 134148204068914) (lf 16577880279) (lf 16577880279)) (lf 1080953531370700830))) (node (node (node (lf 40133852209157) (lf 981902377450422358) (lf 40133852209157) (lf 40133852209157)) (node (lf 33538661834789) (lf 88520618999828) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311441748167) (lf 78072574181390) (lf 119311441748167) (lf 119311441748167)) (lf 3293453)) (node (node (lf 97316511015053) (lf 7600842268271616311320) (lf 97316511015053) (lf 97316511015053)) (node (lf 137451705696443) (lf 9076428662987640897544) (lf 137451705696443) (lf 137451705696443)) (node (lf 6376054863) (lf 945846087204519972) (lf 6376054863) (lf 6376054863)) (lf 3342663)) (node (node (lf 1946329101) (lf 7895963155152276619294) (lf 1946329101) (lf 1946329101)) (node (lf 1468220762757849094) (lf 9002920909869565952008) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1648379043718479918) (lf 1107994367903711270) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 774708755769425936)) (node (node (lf 101166412497032) (lf 9150422830154240180278) (lf 101166412497032) (lf 101166412497032)) (node (lf 131406606491847) (lf 891789699281633292) (lf 131406606491847) (lf 131406606491847)) (node (lf 136905708208312) (lf 9002920943954426413126) (lf 136905708208312) (lf 136905708208312)) (lf 1134999476013858856))) (node (node (node (lf 13624270987) (lf 6420178585559972954128) (lf 13624270987) (lf 13624270987)) (node (lf 1098979476296204436) (lf 111061479538726) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 5973401625) (lf 7748371182666264117268) (lf 5973401625) (lf 5973401625)) (lf 3408153)) (node (node (lf 46730922074117) (lf 6641539521041959993372) (lf 46730922074117) (lf 46730922074117)) (node (lf 12685107357) (lf 7453151213295266594824) (lf 12685107357) (lf 12685107357)) (node (lf 1056863) (lf 7453376408669798318116) (lf 1056863) (lf 1056863)) (lf 3391829)) (node (node (lf 122058542678175) (lf 7600869293167915466782) (lf 122058542678175) (lf 122058542678175)) (node (lf 13490512009) (lf 5460875833932270125068) (lf 13490512009) (lf 13490512009)) (node (lf 111225898279995991730552880) (lf 135247849914406) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 783715955561054232)) (node (node (lf 103915460010125) (lf 725160912994074632) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436448785) (lf 8781316789903305113614) (lf 5436448785) (lf 5436448785)) (node (lf 9298289549712696230074) (lf 9224471024023693590598) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 963865988708352046)))) (node (node (node (node (lf 89070240874630) (lf 963870386754863158) (lf 89070240874630) (lf 89070240874630)) (node (lf 1071961176731410574) (lf 891801246301208588) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 120410819158163) (lf 1098956382188912654) (lf 120410819158163) (lf 120410819158163)) (node (lf 16040845503) (lf 115455969525842) (lf 16040845503) (lf 16040845503))) (node (node (lf 918828892453707914) (lf 6862891440528599253016) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3825655833) (lf 1071965573770756166) (lf 3825655833) (lf 3825655833)) (node (lf 6376087635) (lf 81371108622356) (lf 6376087635) (lf 6376087635)) (lf 3522857)) (node (node (lf 954862087519273109) (lf 8043591149838238384156) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1564847) (lf 891787497707978760) (lf 1564847) (lf 1564847)) (node (lf 860197) (lf 90167202086948) (lf 860197) (lf 860197)) (lf 3539313)) (node (node (lf 3557138469) (lf 9298059819944828796958) (lf 3557138469) (lf 3557138469)) (node (lf 1679437) (lf 738667307253137420) (lf 1679437) (lf 1679437)) (node (lf 139104933028021) (lf 111057922768946) (lf 139104933028021) (lf 139104933028021)) (lf 954852741669879836))) (node (node (node (lf 319495) (lf 1080973872671359048) (lf 319495) (lf 319495)) (node (lf 11879686289) (lf 1071945231530573838) (lf 11879686289) (lf 11879686289)) (node (lf 16443449557) (lf 7748542316153569624078) (lf 16443449557) (lf 16443449557)) (node (lf 3326211) (lf 1126034055449444456) (lf 3326211) (lf 3326211))) (node (node (lf 7600842263877932630150) (lf 9150296712871999160344) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16711622809) (lf 1108019659557224564) (lf 16711622809) (lf 16711622809)) (node (lf 8389369947) (lf 9224317874148572020756) (lf 8389369947) (lf 8389369947)) (lf 3424565)) (node (node (lf 972878685320454292) (lf 8855419025868775440412) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 855787295642878112) (lf 1125974681821003784) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 8389533805) (lf 115454224252966) (lf 8389533805) (lf 8389533805)) (lf 3342715)) (node (node (lf 22542605918217) (lf 8043618180232095678508) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912858300615) (lf 1098955282677284876) (lf 114912858300615) (lf 114912858300615)) (node (lf 9150697582724241866934) (lf 134148204101682) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 783718705078321192))) (node (node (node (lf 40134926082057) (lf 1117024659922944112) (lf 40134926082057) (lf 40134926082057)) (node (lf 64324987297813) (lf 1107974028952256532) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804653068499) (lf 1125977980356329486) (lf 135804653068499) (lf 135804653068499)) (lf 3375377)) (node (node (lf 114910844559497) (lf 6863008534118911098904) (lf 114910844559497) (lf 114910844559497)) (node (lf 4094124085) (lf 639585916427550728) (lf 4094124085) (lf 4094124085)) (node (lf 14967070927) (lf 1098968476816818212) (lf 14967070927) (lf 14967070927)) (lf 3260747)) (node (node (lf 85837127663781805736230924) (lf 6420241643651337650206) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127008023060679) (lf 945830695786921992) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175194287) (lf 111057922768934) (lf 16175194287) (lf 16175194287)) (lf 837759150552727568)) (node (node (lf 163831125229612) (lf 8043699252721969889338) (lf 163831125229612) (lf 163831125229612)) (node (lf 8781650092566125297862) (lf 1071933684510949388) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 207816020156474) (lf 945864780647383110) (lf 207816020156474) (lf 207816020156474)) (lf 837764099630121004))) (node (node (node (lf 24740957921293) (lf 7526983229984559317008) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825655847) (lf 10805411878) (lf 3825655847) (lf 3825655847)) (node (lf 5973286937) (lf 9002749779680795328532) (lf 5973286937) (lf 5973286937)) (lf 3195163)) (node (node (lf 46732801187861) (lf 7526983236581629083676) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992669) (lf 8781316786604770230280) (lf 12684992669) (lf 12684992669)) (node (lf 1827033) (lf 8781541981979301953572) (lf 1827033) (lf 1827033)) (lf 3375457)) (node (node (lf 270365) (lf 7600878300367170224158) (lf 270365) (lf 270365)) (node (lf 14564270217) (lf 639588119879991308) (lf 14564270217) (lf 14564270217)) (node (lf 132507124760752) (lf 135247849947174) (lf 132507124760752) (lf 132507124760752)) (lf 900809545872900120)) (node (node (lf 103365905588364) (lf 88519813251080) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027448521) (lf 738668407570071566) (lf 14027448521) (lf 14027448521)) (node (lf 114852675792889672658288700) (lf 8781596046065551425610) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 1135002774548742190)))) (node (node (node (node (lf 1409392645) (lf 1135007172595253302) (lf 1409392645) (lf 1409392645)) (node (lf 3288719405) (lf 88520082161676) (lf 3288719405) (lf 3288719405)) (node (lf 1089990970819895442) (lf 78072305303566) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 135255903944894) (lf 1071972167417954386) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 25840603766799) (lf 6346391613663047041048) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825541145) (lf 945866983227408458) (lf 3825541145) (lf 3825541145)) (node (lf 6107586635) (lf 7453376399873705295892) (lf 6107586635) (lf 6107586635)) (lf 3309867)) (node (node (lf 5838921753) (lf 8043600157037493141532) (lf 5838921753) (lf 5838921753)) (node (lf 1056831) (lf 1071931485487153160) (lf 1056831) (lf 1056831)) (node (lf 16577847527) (lf 1125990074984235044) (lf 16577847527) (lf 16577847527)) (lf 3309943)) (node (node (lf 810742502202319010) (lf 8043735266125826129950) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 114912724082829) (lf 7748371178268217606156) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135043461982863540) (lf 1126010965704917042) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 783715955963707422))) (node (node (node (lf 13355786375) (lf 1080976071694614604) (lf 13355786375) (lf 13355786375)) (node (lf 16174686353) (lf 738678859507204116) (lf 16174686353) (lf 16174686353)) (node (lf 1761367) (lf 9002920913168100835342) (lf 1761367) (lf 1761367)) (node (lf 3482023) (lf 9076897093423981297774) (lf 3482023) (lf 3482023))) (node (node (lf 1187857) (lf 6862945483724127797272) (lf 1187857) (lf 1187857)) (node (lf 8254906427) (lf 630578717172793352) (lf 8254906427) (lf 8254906427)) (node (lf 6241820701) (lf 1125981278891212820) (lf 6241820701) (lf 6241820701)) (lf 3473729)) (node (node (lf 6107160605) (lf 6420223629252828135454) (lf 6107160605) (lf 6107160605)) (node (lf 1736904) (lf 891787500258377736) (lf 1736904) (lf 1736904)) (node (lf 68727060930605) (lf 134148203626534) (lf 68727060930605) (lf 68727060930605)) (lf 3473789)) (node (node (lf 57727112224777) (lf 9150404811357684154414) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912858267791) (lf 909804095509250060) (lf 114912858267791) (lf 114912858267791)) (node (lf 113643749955258445145505848) (lf 1108016358136594482) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 900812295390167080))) (node (node (node (lf 110512261243017) (lf 6715299469142098378768) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716973625493) (lf 90170758856740) (lf 101716973625493) (lf 101716973625493)) (node (lf 999917878962176198) (lf 1125977980356362254) (lf 999917878962176198) (lf 999917878962176198)) (lf 3490065)) (node (node (lf 7674638256168252833928) (lf 7600896311467144855576) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094074925) (lf 639585920856735752) (lf 4094074925) (lf 4094074925)) (node (lf 1827031) (lf 909817289648783396) (lf 1827031) (lf 1827031)) (lf 3490125)) (node (node (lf 103364831715468) (lf 7895981169550786134046) (lf 103364831715468) (lf 103364831715468)) (node (lf 1035941177416278150) (lf 9224317867551502254088) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16040911055) (lf 115455969345574) (lf 16040911055) (lf 16040911055)) (lf 963859940119330832)) (node (node (lf 19998916654) (lf 9150566947541339553850) (lf 19998916654) (lf 19998916654)) (node (lf 8781650092566125265038) (lf 1107962482066817036) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980599003) (lf 1071965570348154950) (lf 16980599003) (lf 16980599003)) (lf 1080958479508570156))) (node (node (node (lf 42334217805837) (lf 6420223621556246741008) (lf 42334217805837) (lf 42334217805837)) (node (lf 7986405427) (lf 108862456250418) (lf 7986405427) (lf 7986405427)) (node (lf 16711885015) (lf 891794094777745428) (lf 16711885015) (lf 16711885015)) (lf 3326235)) (node (node (lf 117108257235091) (lf 8043492070646436053020) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228341815) (lf 738665108229881864) (lf 4228341815) (lf 4228341815)) (node (lf 1777825) (lf 7748542328248197529636) (lf 1777825) (lf 1777825)) (lf 3490145)) (node (node (lf 1319069) (lf 7600896314765679738910) (lf 1319069) (lf 1319069)) (node (lf 1486237360290627659) (lf 6051198665889813790732) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16443662547) (lf 1126030756914511910) (lf 16443662547) (lf 16443662547)) (lf 963859940656201752)) (node (node (lf 3288719399) (lf 74773770280968) (lf 3288719399) (lf 3288719399)) (node (lf 16174948557) (lf 738668411193950222) (lf 16174948557) (lf 16174948557)) (node (lf 139105000128700) (lf 1071967769371410506) (lf 139105000128700) (lf 139105000128700)) (lf 918833290969448500))))) (node (node (node (node (node (lf 17314136068) (lf 1116991674574110772) (lf 17314136068) (lf 17314136068)) (node (lf 7449600047) (lf 725160913262510092) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 9224110705267177717774) (lf 1728595) (lf 1728595)) (node (lf 16846348479) (lf 1098989367538319434) (lf 16846348479) (lf 16846348479))) (node (node (lf 95118293082253) (lf 6863008529720864587792) (lf 95118293082253) (lf 95118293082253)) (node (lf 135252682408119) (lf 134151224066098) (lf 135252682408119) (lf 135252682408119)) (node (lf 16711885001) (lf 1098959680723795988) (lf 16711885001) (lf 16711885001)) (lf 3211559)) (node (node (lf 117108525703317) (lf 8043537106642709839900) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819325111) (lf 738665112659066888) (lf 12819325111) (lf 12819325111)) (node (lf 1892515) (lf 9076707901557701165092) (lf 1892515) (lf 1892515)) (lf 3285391)) (node (node (lf 29140078370853) (lf 9150422816960100646942) (lf 29140078370853) (lf 29140078370853)) (node (lf 129207314784459) (lf 7748299120674179547148) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727597867061) (lf 108858899480626) (lf 68727597867061) (lf 68727597867061)) (lf 734173611149213724))) (node (node (node (lf 1006706695) (lf 963872585778118714) (lf 1006706695) (lf 1006706695)) (node (lf 3288670225) (lf 88520215805966) (lf 3288670225) (lf 3288670225)) (node (lf 12544308438262509879316) (lf 7453376396575170412558) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3195139) (lf 134148204101736) (lf 3195139) (lf 3195139))) (node (node (lf 9961593097067841052678) (lf 7379409281792660979736) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 12416639129) (lf 1107996569813041226) (lf 12416639129) (lf 12416639129)) (node (lf 138003676356811) (lf 7748542319452104507412) (lf 138003676356811) (lf 138003676356811)) (lf 3506479)) (node (node (lf 1252047979033067526) (lf 8043618171436002656284) (lf 1252047979033067526) (lf 1252047979033067526)) (node (lf 1564833) (lf 909801896485994504) (lf 1564833) (lf 1564833)) (node (lf 66528037642313) (lf 9003083054849314373668) (lf 66528037642313) (lf 66528037642313)) (lf 3506553)) (node (node (lf 30239321546759) (lf 7600842277067709333544) (lf 30239321546759) (lf 30239321546759)) (node (lf 61028197556295) (lf 9076536751577721241612) (lf 61028197556295) (lf 61028197556295)) (node (lf 205616661053494) (lf 1126015363751493682) (lf 205616661053494) (lf 205616661053494)) (lf 918823944785068062))) (node (node (node (lf 22541129293829) (lf 1080977171206242382) (lf 22541129293829) (lf 22541129293829)) (node (lf 168229171806259) (lf 891801246838079508) (lf 168229171806259) (lf 168229171806259)) (node (lf 7986667603) (lf 8781596013080202592270) (lf 7986667603) (lf 7986667603)) (lf 3211529)) (node (node (lf 82209907429036952849072136) (lf 9297915701458217795608) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12752224443) (lf 630578721601978376) (lf 12752224443) (lf 12752224443)) (node (lf 6376087639) (lf 90163309232164) (lf 6376087639) (lf 6376087639)) (lf 3227975)) (node (node (lf 155037179789340) (lf 7527028273677414498334) (lf 155037179789340) (lf 155037179789340)) (node (lf 1468220762757857351) (lf 909801898499457032) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1957999) (lf 108858899480614) (lf 1957999) (lf 1957999)) (lf 734172510832263184)) (node (node (lf 828759099802157192) (lf 7822257256844736544822) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 131406606491851) (lf 1107962482066341900) (lf 131406606491851) (lf 131406606491851)) (node (lf 136905641107641) (lf 909835983359918150) (lf 136905641107641) (lf 136905641107641)) (lf 981877088682983464))) (node (node (node (lf 900812294652559497) (lf 7600761199080276983824) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 846777897163456660) (lf 1107975679092113444) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1777753) (lf 738671706104954900) (lf 1777753) (lf 1777753)) (lf 3277079)) (node (node (lf 29139004497941) (lf 6198817663272125448220) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107741) (lf 666607514191822856) (lf 8389107741) (lf 8389107741)) (node (lf 778333) (lf 1098968476816916516) (lf 778333) (lf 778333)) (lf 3277139)) (node (node (lf 778271) (lf 8043564129339985739806) (lf 778271) (lf 778271)) (node (lf 99135754527527676485877768) (lf 1125974681821446152) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1974385) (lf 7248609318) (lf 1974385) (lf 1974385)) (lf 734173610880778264)) (node (node (lf 59926403915789) (lf 137449759055994) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965263) (lf 7453151216593801478158) (lf 7583965263) (lf 7583965263)) (node (lf 16846250203) (lf 1098987168515063878) (lf 16846250203) (lf 16846250203)) (lf 900815593925050414)))) (node (node (node (node (lf 1204363) (lf 918834390481076278) (lf 1204363) (lf 1204363)) (node (lf 104465417232526) (lf 88520081588236) (lf 104465417232526) (lf 104465417232526)) (node (lf 185823505580115) (lf 78072305205262) (lf 185823505580115) (lf 185823505580115)) (node (lf 16577847519) (lf 9076870052035007725642) (lf 16577847519) (lf 16577847519))) (node (node (lf 774704907479523466) (lf 8043744265628499492880) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16510337207) (lf 945864784204152902) (lf 16510337207) (lf 16510337207)) (node (lf 6241869907) (lf 909808493555761172) (lf 6241869907) (lf 6241869907)) (lf 3326247)) (node (node (lf 954848893111279762) (lf 6862972507520915324956) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12819292319) (lf 9076536749378697986056) (lf 12819292319) (lf 12819292319)) (node (lf 133056612319394) (lf 8781596025174830497828) (lf 133056612319394) (lf 133056612319394)) (lf 3457393)) (node (node (lf 3557105701) (lf 7896107270340352737310) (lf 3557105701) (lf 3557105701)) (node (lf 1053955576194228362) (lf 9002677717688710758412) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 139104664576181) (lf 1126008766681628722) (lf 139104664576181) (lf 139104664576181)) (lf 819744752848519196))) (node (node (node (lf 122887) (lf 927851485340483656) (lf 122887) (lf 122887)) (node (lf 11879702697) (lf 945844441963970574) (lf 11879702697) (lf 11879702697)) (node (lf 119311307530389) (lf 8781541969884674048014) (lf 119311307530389) (lf 119311307530389)) (node (lf 3285391) (lf 1108016358136594536) (lf 3285391) (lf 3285391))) (node (node (lf 113810124955783) (lf 7895918115857467949080) (lf 113810124955783) (lf 113810124955783)) (node (lf 16711622837) (lf 135250735710316) (lf 16711622837) (lf 16711622837)) (node (lf 137453853434058) (lf 9002920916466635718676) (lf 137453853434058) (lf 137453853434058)) (lf 3309875)) (node (node (lf 84628054252200188107194376) (lf 8043699236229295472668) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1515697) (lf 1071931485487251464) (lf 1515697) (lf 1515697)) (node (lf 16846282987) (lf 9224471005331995918372) (lf 16846282987) (lf 16846282987)) (lf 3244411)) (node (node (lf 1324087979945549830) (lf 8043618178033072422952) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 61028197523471) (lf 76972793577484) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577781975) (lf 135247849914418) (lf 16577781975) (lf 16577781975)) (lf 1116982328389730334))) (node (node (node (lf 22541666230281) (lf 1080981569252753494) (lf 22541666230281) (lf 22541666230281)) (node (lf 29140480991253) (lf 88520619032596) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415315) (lf 1071934784022577166) (lf 135804250415315) (lf 135804250415315)) (lf 3211535)) (node (node (lf 114908697059469) (lf 8043564126041450856472) (lf 114908697059469) (lf 114908697059469)) (node (lf 16778756283) (lf 9224002615577585745928) (lf 16778756283) (lf 16778756283)) (node (lf 6376054815) (lf 90166933110820) (lf 6376054815) (lf 6376054815)) (lf 3424585)) (node (node (lf 4093878293) (lf 8043537107742221467678) (lf 4093878293) (lf 4093878293)) (node (lf 118211393167559) (lf 9076707886164538376200) (lf 118211393167559) (lf 118211393167559)) (node (lf 201218077605934) (lf 1126008766681628710) (lf 201218077605934) (lf 201218077605934)) (lf 783715955024183312)) (node (node (lf 101166882300040) (lf 7896107283534492270646) (lf 101166882300040) (lf 101166882300040)) (node (lf 122609439662223) (lf 945832894541742092) (lf 122609439662223) (lf 122609439662223)) (node (lf 136905573990584) (lf 9076707920249398837318) (lf 136905573990584) (lf 136905573990584)) (lf 783720904101576748))) (node (node (node (lf 1155085) (lf 6715326490739862650896) (lf 1155085) (lf 1155085)) (node (lf 1098981675319459988) (lf 115459526115366) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8120901717) (lf 738671709728833556) (lf 8120901717) (lf 8120901717)) (lf 3424537)) (node (node (lf 46732801155093) (lf 6715326497336932417564) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685058221) (lf 7748299118475156291592) (lf 12685058221) (lf 12685058221)) (node (lf 778273) (lf 7748524313849688014884) (lf 778273) (lf 778273)) (lf 3424597)) (node (node (lf 999903581619609742) (lf 7896017198347805163550) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 114912455614601) (lf 6051171644292049518604) (lf 114912455614601) (lf 114912455614601)) (node (lf 111225898279994892218925104) (lf 137447141605414) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 810737553325326360)) (node (node (lf 846773498580074636) (lf 738678858701897736) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436416017) (lf 9002677718788222386190) (lf 5436416017) (lf 5436416017)) (node (lf 2072701) (lf 9224480031222948347974) (lf 2072701) (lf 2072701)) (lf 981880387217866798)))) (node (node (node (node (lf 872488965) (lf 981884785264377910) (lf 872488965) (lf 872488965)) (node (lf 1071961176731410574) (lf 945844441829752844) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1089990970954121427) (lf 891790796242960398) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 137455464202462) (lf 1071972167417921618) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 918828892453732493) (lf 7895909108658213191704) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8120639543) (lf 1098987171535028294) (lf 8120639543) (lf 8120639543)) (node (lf 6376087627) (lf 1071938082557018132) (lf 6376087627) (lf 6376087627)) (lf 3195179)) (node (node (lf 2080579591) (lf 8855247889082935050268) (lf 2080579591) (lf 2080579591)) (node (lf 1564831) (lf 945830694041731080) (lf 1564831) (lf 1564831)) (node (lf 958573) (lf 1071946878650482724) (lf 958573) (lf 958573)) (lf 3211639)) (node (node (lf 3020201989) (lf 8043699237328807100446) (lf 3020201989) (lf 3020201989)) (node (lf 59928551710733) (lf 738667308058443788) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905641074869) (lf 1071967769371164722) (lf 136905641074869) (lf 136905641074869)) (lf 963859940924637212))) (node (node (node (lf 581639) (lf 1117002669690388552) (lf 581639) (lf 581639)) (node (lf 16174686381) (lf 1098966829294845966) (lf 16174686381) (lf 16174686381)) (node (lf 14564368533) (lf 909805197034340366) (lf 14564368533) (lf 14564368533)) (node (lf 3350935) (lf 1126035154961088616) (lf 3350935) (lf 3350935))) (node (node (lf 7600842271574581174410) (lf 9297870665461944008728) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1531963) (lf 5239505895649074839560) (lf 1531963) (lf 1531963)) (node (lf 6241869853) (lf 81371109064724) (lf 6241869853) (lf 6241869853)) (lf 3350935)) (node (node (lf 972878685320454280) (lf 9150566931048665137180) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 14295867593) (lf 7453376393276635529224) (lf 14295867593) (lf 14295867593)) (node (lf 7584194637) (lf 6979731494) (lf 7584194637) (lf 7584194637)) (lf 3391869)) (node (node (lf 57727112241189) (lf 8855401020266358947884) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405666967755) (lf 1107962482066243596) (lf 131405666967755) (lf 131405666967755)) (node (lf 2039929) (lf 135247849947186) (lf 2039929) (lf 2039929)) (lf 810740302842593320))) (node (node (node (lf 79791760605869319544422404) (lf 1135039058432458864) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 93089501971846011145191444) (lf 90170758316068) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804116164807) (lf 1071934784022609934) (lf 135804116164807) (lf 135804116164807)) (lf 3408145)) (node (node (lf 7674566190327676371080) (lf 7379517368183718068248) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4094124077) (lf 639585917232857096) (lf 4094124077) (lf 4094124077)) (node (lf 1827035) (lf 1107975676205776932) (lf 1827035) (lf 1827035)) (lf 3293515)) (node (node (lf 103914386137229) (lf 6862963501421172195358) (lf 103914386137229) (lf 103914386137229)) (node (lf 118210990497927) (lf 8781596009781667708936) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943823) (lf 1071967769371164710) (lf 16040943823) (lf 16040943823)) (lf 900809545336029200)) (node (node (lf 163831125229612) (lf 8043735281518988918842) (lf 163831125229612) (lf 163831125229612)) (node (lf 8191291231262545068174) (lf 1098955282677825548) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1702428837122097210) (lf 9076743949046417866822) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 918828892922937388))) (node (node (node (lf 42333143965709) (lf 7600770206279531741200) (lf 42333143965709) (lf 42333143965709)) (node (lf 7986421815) (lf 130852689133606) (lf 7986421815) (lf 7986421815)) (node (lf 8120901657) (lf 9076536755975767752724) (lf 8120901657) (lf 8120901657)) (lf 3244315)) (node (node (lf 46732801122309) (lf 7600770212876601507868) (lf 46732801122309) (lf 46732801122309)) (node (lf 16980091053) (lf 9002677715489687502856) (lf 16980091053) (lf 16980091053)) (node (lf 1827025) (lf 9002902910864219226148) (lf 1827025) (lf 1827025)) (lf 3408225)) (node (node (lf 270361) (lf 7896026205547059920926) (lf 270361) (lf 270361)) (node (lf 972891882211819656) (lf 639588120148426764) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16174940336) (lf 137447141638182) (lf 16174940336) (lf 16174940336)) (lf 918823944382414872)) (node (node (lf 103365704188044) (lf 891801246032773128) (lf 103365704188044) (lf 103365704188044)) (node (lf 16174948559) (lf 7305649321597894688782) (lf 16174948559) (lf 16174948559)) (node (lf 114852675792889672121417788) (lf 9002956974950468698186) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 819754099167117364)))) (node (node (node (node (lf 2483134469) (lf 900822190994817082) (lf 2483134469) (lf 2483134469)) (node (lf 3288719401) (lf 1071945231396356108) (lf 3288719401) (lf 3288719401)) (node (lf 1089990970954113170) (lf 78072573739022) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 1056893) (lf 1098993765584830546) (lf 1056893) (lf 1056893))) (node (node (lf 43432789811215) (lf 6420178589958019465240) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639529) (lf 111061479784522) (lf 8120639529) (lf 8120639529)) (node (lf 8255135827) (lf 7748524305053594992660) (lf 8255135827) (lf 8255135827)) (lf 3326251)) (node (node (lf 3691241479) (lf 7379535384781250838556) (lf 3691241479) (lf 3691241479)) (node (lf 96718788214909369626001440) (lf 1098953083654029320) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16040911047) (lf 1071946878650515492) (lf 16040911047) (lf 16040911047)) (lf 3375481)) (node (node (lf 94569275629730) (lf 8043744273325080887326) (lf 94569275629730) (lf 94569275629730)) (node (lf 13758980237) (lf 738667311682322444) (lf 13758980237) (lf 13758980237)) (node (lf 1117027414004367540) (lf 115455700910130) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 810737553727979550))) (node (node (node (lf 13355835527) (lf 1117004868713644108) (lf 13355835527) (lf 13355835527)) (node (lf 32439284441139) (lf 738671711406555156) (lf 32439284441139) (lf 32439284441139)) (node (lf 5973401683) (lf 9076707889463073259534) (lf 5973401683) (lf 5973401683)) (node (lf 3514795) (lf 9224480053213180903534) (lf 3514795) (lf 3514795))) (node (node (lf 9346855575561) (lf 7379454317788934766616) (lf 9346855575561) (lf 9346855575561)) (node (lf 483379) (lf 630578717978099720) (lf 483379) (lf 483379)) (node (lf 8389369933) (lf 1098959680724369428) (lf 8389369933) (lf 8389369933)) (lf 3506497)) (node (node (lf 6107389981) (lf 6641584558137745408030) (lf 6107389981) (lf 6107389981)) (node (lf 1736908) (lf 8781541966586139164680) (lf 1736908) (lf 1736908)) (node (lf 62129722466349) (lf 135247849472038) (lf 62129722466349) (lf 62129722466349)) (lf 3506557)) (node (node (lf 89464347826477860678582280) (lf 8043618181331607306286) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 131405666967695) (lf 945832893065084940) (lf 131405666967695) (lf 131405666967695)) (node (lf 113643749955257345633878072) (lf 1126030756914511922) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 918826693899681832))) (node (node (node (lf 756688309946753158) (lf 7895891089861657165840) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 134702591025317) (lf 90167201529889) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108007568621101266) (lf 9003083042754686468110) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3522833)) (node (node (lf 14161191059) (lf 8043618169236979400728) (lf 14161191059) (lf 14161191059)) (node (lf 4094074909) (lf 8781289765007005958152) (lf 4094074909) (lf 4094074909)) (node (lf 14967038111) (lf 945846087204618276) (lf 14967038111) (lf 14967038111)) (lf 3359055)) (node (node (lf 846764701413179532) (lf 8043555122140730982430) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1035945575462789254) (lf 74774039298056) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16040911023) (lf 1071972167417741350) (lf 16040911023) (lf 16040911023)) (lf 981874338628845584)) (node (node (lf 1417261) (lf 9298140900131284402234) (lf 1417261) (lf 1417261)) (node (lf 8781650092016033906830) (lf 6051198666989325418510) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980598971) (lf 1098987168515031110) (lf 16980598971) (lf 16980598971)) (lf 1135001675037114412))) (node (node (node (lf 9887797121270329483268) (lf 6715371526736136437776) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 4228309031) (lf 111061479538738) (lf 4228309031) (lf 4228309031)) (node (lf 14564384921) (lf 945837291111497748) (lf 14564384921) (lf 14564384921)) (lf 3391773)) (node (node (lf 99516339626131) (lf 8855148809891132719132) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228341807) (lf 738665109035188232) (lf 4228341807) (lf 4228341807)) (node (lf 1712289) (lf 909817291662245924) (lf 1712289) (lf 1712289)) (lf 3514795)) (node (node (lf 1319065) (lf 7822257243650597011486) (lf 1319065) (lf 1319065)) (node (lf 181424653697099) (lf 666609713215078412) (lf 181424653697099) (lf 181424653697099)) (node (lf 16846348531) (lf 1108019656671526950) (lf 16846348531) (lf 16846348531)) (lf 981874339165716504)) (node (node (lf 3288719375) (lf 88519813693448) (lf 3288719375) (lf 3288719375)) (node (lf 14027432081) (lf 738668411462385678) (lf 14027432081) (lf 14027432081)) (node (lf 16980590780) (lf 1098989367538286666) (lf 16980590780) (lf 16980590780)) (lf 927840490224205876))))) (node (node (node (node (node (lf 1138823) (lf 1135006073083625524) (lf 1138823) (lf 1138823)) (node (lf 7449468943) (lf 666609719321985036) (lf 7449468943) (lf 7449468943)) (node (lf 1522266157846528083) (lf 78068681326606) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16846282975) (lf 1107996566927278154) (lf 16846282975) (lf 16846282975))) (node (node (lf 112710479126669) (lf 7379517363785671557136) (lf 112710479126669) (lf 112710479126669)) (node (lf 135252682408119) (lf 134149076582450) (lf 135252682408119) (lf 135252682408119)) (node (lf 14564270233) (lf 1107966880112754708) (lf 14564270233) (lf 14564270233)) (lf 3227943)) (node (node (lf 117110136316053) (lf 6862963500321660567580) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819325087) (lf 738665112927502344) (lf 12819325087) (lf 12819325087)) (node (lf 1990891) (lf 9224281854147646013476) (lf 1990891) (lf 1990891)) (lf 3309935)) (node (node (lf 24741763391493) (lf 9297996769550045495326) (lf 24741763391493) (lf 24741763391493)) (node (lf 129207314800843) (lf 666609717644263436) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528305913909) (lf 1071965570347876402) (lf 66528305913909) (lf 66528305913909)) (lf 756694358065217564))) (node (node (node (lf 73735) (lf 981886984287633466) (lf 73735) (lf 73735)) (node (lf 7583703081) (lf 88520215904270) (lf 7583703081) (lf 7583703081)) (node (lf 12544308438262711230484) (lf 7748524301755060109326) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 3219847) (lf 135247849947240) (lf 3219847) (lf 3219847))) (node (node (lf 9961593105863934074886) (lf 7526983234382605828120) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 16711622839) (lf 1071972170840522834) (lf 16711622839) (lf 16711622839)) (node (lf 138003407855819) (lf 909808495569223700) (lf 138003407855819) (lf 138003407855819)) (lf 3195187)) (node (node (lf 1252047979033116678) (lf 8855274910680699322396) (lf 1252047979033116678) (lf 1252047979033116678)) (node (lf 1548473) (lf 945830694041829384) (lf 1548473) (lf 1548473)) (node (lf 66528037642281) (lf 9076870031144286797860) (lf 66528037642281) (lf 66528037642281)) (lf 3539321)) (node (node (lf 10846928735012546469894) (lf 7379517376979811090472) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 43435743043599) (lf 9224110704167666089996) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712130775) (lf 7248609330) (lf 16712130775) (lf 16712130775)) (lf 927831144039825438))) (node (node (node (lf 40133315338245) (lf 1117005968225271886) (lf 40133315338245) (lf 40133315338245)) (node (lf 1482805) (lf 909815645347594260) (lf 1482805) (lf 1482805)) (node (lf 7986733143) (lf 9076743918260092289038) (lf 7986733143) (lf 7986733143)) (lf 3178765)) (node (node (lf 82209907429036952849055752) (lf 8855211858086892765208) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 137451705696443) (lf 8781280757807751200776) (lf 137451705696443) (lf 137451705696443)) (node (lf 6376087631) (lf 891802890870767652) (lf 6376087631) (lf 6376087631)) (lf 3260743)) (node (node (lf 155037179789342) (lf 7600815249972386922526) (lf 155037179789342) (lf 155037179789342)) (node (lf 1468216364308684806) (lf 909801898767892488) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 62129856700463) (lf 1071965570347876390) (lf 62129856700463) (lf 62129856700463)) (lf 734173610343907344)) (node (node (lf 101166882300068) (lf 8043618185729653817398) (lf 101166882300068) (lf 101166882300068)) (node (lf 122609439694991) (lf 1125976880844259340) (lf 122609439694991) (lf 122609439694991)) (node (lf 136905708437720) (lf 909835983628353606) (lf 136905708437720) (lf 136905708437720)) (lf 1080956280485314600))) (node (node (node (lf 9597722763) (lf 8043483056850111528976) (lf 9597722763) (lf 9597722763)) (node (lf 1098981675520925860) (lf 10804936742) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973401673) (lf 7305649324896429572116) (lf 5973401673) (lf 5973401673)) (lf 3293463)) (node (node (lf 46731190542357) (lf 6346391615862070296604) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685107381) (lf 666607514997129224) (lf 12685107381) (lf 12685107381)) (node (lf 778329) (lf 1107975676205875236) (lf 778329) (lf 778329)) (lf 3293523)) (node (node (lf 104464343359630) (lf 6715425577628246376478) (lf 104464343359630) (lf 104464343359630)) (node (lf 14027399367) (lf 9003083039456151584776) (lf 14027399367) (lf 14027399367)) (node (lf 62129856946281) (lf 130849266532390) (lf 62129856946281) (lf 62129856946281)) (lf 756694357796782104)) (node (node (lf 90673421238059478307602444) (lf 725156514947497992) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436465169) (lf 666610817155891214) (lf 5436465169) (lf 5436465169)) (node (lf 16846250171) (lf 1126008766681940038) (lf 16846250171) (lf 16846250171)) (lf 918829992434565166)))) (node (node (node (node (lf 1335435) (lf 927841589735833654) (lf 1335435) (lf 1335435)) (node (lf 130854635831471) (lf 88520081686540) (lf 130854635831471) (lf 130854635831471)) (node (lf 185823505596499) (lf 78072573640718) (lf 185823505596499) (lf 185823505596499)) (node (lf 16577847487) (lf 9076897073632771997770) (lf 16577847487) (lf 16577847487))) (node (node (lf 918820095555379338) (lf 5829873772398985314328) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1515577) (lf 108862456528966) (lf 1515577) (lf 1515577)) (node (lf 6241869899) (lf 945837291111596052) (lf 6241869899) (lf 6241869899)) (lf 3424553)) (node (node (lf 954862087250813074) (lf 7600842270470639566876) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1564855) (lf 9224110701968642834440) (lf 1564855) (lf 1564855)) (node (lf 893033) (lf 9076743930354720194596) (lf 893033) (lf 893033)) (lf 3482023)) (node (node (lf 2751766533) (lf 8043681222930297585694) (lf 2751766533) (lf 2751766533)) (node (lf 1053962173263995018) (lf 9076464693983683182604) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 134706483601589) (lf 945866977925742642) (lf 134706483601589) (lf 134706483601589)) (lf 837759151358033948))) (node (node (node (lf 2617368583) (lf 963880282359513160) (lf 2617368583) (lf 2617368583)) (node (lf 11879702673) (lf 88520216346638) (lf 11879702673) (lf 11879702673)) (node (lf 16443416787) (lf 9076689875064563744782) (lf 16443416787) (lf 16443416787)) (node (lf 3293443) (lf 1126030756914511976) (lf 3293443) (lf 3293443))) (node (node (lf 6420178585566483398790) (lf 8043492068447412797464) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12416524441) (lf 137449758998636) (lf 12416524441) (lf 12416524441)) (node (lf 137453652033738) (lf 9076707892761608142868) (lf 137453652033738) (lf 137453652033738)) (lf 3326259)) (node (node (lf 828750302635262088) (lf 8043735265026314502172) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1515681) (lf 1098953083654127624) (lf 1515681) (lf 1515681)) (node (lf 16040943819) (lf 9224480012531250675748) (lf 16040943819) (lf 16040943819)) (lf 3277179)) (node (node (lf 1324087980348203014) (lf 9298059825442386935848) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 100949364644900102929465358) (lf 76973062012940) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577781943) (lf 137447141605426) (lf 16577781943) (lf 16577781943)) (lf 1134996726899245086))) (node (node (node (lf 40133852274697) (lf 1117010366271782998) (lf 40133852274697) (lf 40133852274697)) (node (lf 64324987412517) (lf 1071945231933227028) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804250415303) (lf 1098956382189453326) (lf 135804250415303) (lf 135804250415303)) (lf 3244303)) (node (node (lf 114908697059465) (lf 6715425574329711493144) (lf 114908697059465) (lf 114908697059465)) (node (lf 16778772667) (lf 5460875831733246869512) (lf 16778772667) (lf 16778772667)) (node (lf 6375989279) (lf 90167201546276) (lf 6375989279) (lf 6375989279)) (lf 3195211)) (node (node (lf 4093878285) (lf 9150341752166807830558) (lf 4093878285) (lf 4093878285)) (node (lf 127007486189767) (lf 9224281838754483224584) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175194343) (lf 945866977925742630) (lf 16175194343) (lf 16175194343)) (lf 810737552788455440)) (node (node (lf 828759099802157192) (lf 7896134305132256542774) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 131405532684431) (lf 8781596011980690964492) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056315) (lf 9224281872839343685702) (lf 2056315) (lf 2056315)) (lf 810742501865848876))) (node (node (node (lf 15944059559941) (lf 6862900443329807499280) (lf 15944059559941) (lf 15944059559941)) (node (lf 9002857885867424645268) (lf 6979633185) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973385241) (lf 738671709997269012) (lf 5973385241) (lf 5973385241)) (lf 3473689)) (node (node (lf 29139004465157) (lf 6862900449926877265948) (lf 29139004465157) (lf 29139004465157)) (node (lf 12685058205) (lf 666607518621007880) (lf 12685058205) (lf 12685058205)) (node (lf 1056861) (lf 891802893152731172) (lf 1056861) (lf 1056861)) (lf 3539285)) (node (node (lf 1318945) (lf 8043591150937750011934) (lf 1318945) (lf 1318945)) (node (lf 119310502125705) (lf 639588115450806284) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507191877809) (lf 130849266565158) (lf 132507191877809) (lf 132507191877809)) (lf 819744752580083736)) (node (node (lf 103365905588388) (lf 74769341095944) (lf 103365905588388) (lf 103365905588388)) (node (lf 7583965201) (lf 9076464695083194810382) (lf 7583965201) (lf 7583965201)) (node (lf 68727732084845) (lf 945866979402203210) (lf 68727732084845) (lf 68727732084845)) (lf 1080959579020197934)))) (node (node (node (node (lf 1409359877) (lf 1080963977066709046) (lf 1409359877) (lf 1409359877)) (node (lf 130854635823246) (lf 88520082128908) (lf 130854635823246) (lf 130854635823246)) (node (lf 981902380739747986) (lf 909805195020877838) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 137455464071358) (lf 1098993765584797778) (lf 137455464071358) (lf 137455464071358))) (node (node (lf 1171471) (lf 8043483061248158040088) (lf 1171471) (lf 1171471)) (node (lf 3825639449) (lf 1107994370789785670) (lf 3825639449) (lf 3825639449)) (node (lf 8255168603) (lf 1098959680723894292) (lf 8255168603) (lf 8255168603)) (lf 3244331)) (node (node (lf 3691241497) (lf 6863008536317934354460) (lf 3691241497) (lf 3691241497)) (node (lf 516153) (lf 74773770321928) (lf 516153) (lf 516153)) (node (lf 892965) (lf 1098968476817358884) (lf 892965) (lf 892965)) (lf 3252619)) (node (node (lf 3557072901) (lf 7896134291938117009438) (lf 3557072901) (lf 3557072901)) (node (lf 12249124504285802504204) (lf 7305649320498383061004) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 139104664330421) (lf 1098989367538040882) (lf 139104664330421) (lf 139104664330421)) (lf 756694358199435294))) (node (node (node (lf 4765048839) (lf 927853684363739212) (lf 4765048839) (lf 4765048839)) (node (lf 11879653521) (lf 1107974028549603342) (lf 11879653521) (lf 11879653521)) (node (lf 16443416725) (lf 909805197302775822) (lf 16443416725) (lf 16443416725)) (node (lf 3416479) (lf 1108016358136594540) (lf 3416479) (lf 3416479))) (node (node (lf 7600842271574581174406) (lf 6420223625954293252120) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 4094124083) (lf 5460866824533992112136) (lf 4094124083) (lf 4094124083)) (node (lf 6241820749) (lf 1071938082557460500) (lf 6241820749) (lf 6241820749)) (lf 3408193)) (node (node (lf 7969822190145161560200) (lf 9298140883638609985564) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 14228750536) (lf 7748524298456525225992) (lf 14228750536) (lf 14228750536)) (node (lf 7584194605) (lf 7248166950) (lf 7584194605) (lf 7584194605)) (lf 3416479)) (node (node (lf 57727112241161) (lf 7600878309163263246382) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912858300559) (lf 1125976880844161036) (lf 114912858300559) (lf 114912858300559)) (node (lf 66528440393833) (lf 137447141638194) (lf 66528440393833) (lf 66528440393833)) (lf 819747502097350696))) (node (node (node (lf 110512261111943) (lf 1135043456478969976) (lf 110512261111943) (lf 110512261111943)) (node (lf 93091568025198314593337364) (lf 90170758414372) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653068487) (lf 1098956382189486094) (lf 135804653068487) (lf 135804653068487)) (lf 3440913)) (node (node (lf 7674638256168252850316) (lf 7600878297068635340824) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094124061) (lf 7305550239107557474312) (lf 4094124061) (lf 4094124061)) (node (lf 14967070879) (lf 1125990074983694372) (lf 14967070879) (lf 14967070879)) (lf 3342667)) (node (node (lf 87971467526284) (lf 7379472335485979164702) (lf 87971467526284) (lf 87971467526284)) (node (lf 1035945575865450695) (lf 9002956938666584981512) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16040943791) (lf 1126010965704917030) (lf 16040943791) (lf 16040943791)) (lf 918823943845543952)) (node (node (lf 19998818348) (lf 8043744288718243676218) (lf 19998818348) (lf 19998818348)) (node (lf 8781587041621250719886) (lf 1107962482066784268) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 207815952777274) (lf 9224317901636362715206) (lf 207815952777274) (lf 207815952777274)) (lf 927836092177694764))) (node (node (node (lf 42334217707533) (lf 7895918111459421437968) (lf 42334217707533) (lf 42334217707533)) (node (lf 3691405351) (lf 135250735710246) (lf 3691405351) (lf 3691405351)) (node (lf 14564384981) (lf 9224110708565712601108) (lf 14564384981) (lf 14564384981)) (lf 3277083)) (node (node (lf 10182981059645553156100) (lf 7822131141761518780444) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16980091037) (lf 9076464691784659927048) (lf 16980091037) (lf 16980091037)) (node (lf 1826977) (lf 9076689887159191650340) (lf 1826977) (lf 1826977)) (lf 3440993)) (node (node (lf 270353) (lf 8043600158137004769310) (lf 270353) (lf 270353)) (node (lf 1663051) (lf 8781289767206029213708) (lf 1663051) (lf 1663051)) (node (lf 16577896691) (lf 1099009158747635750) (lf 16577896691) (lf 16577896691)) (lf 927831143637172248)) (node (node (lf 846773498580074636) (lf 909815644542287880) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448465) (lf 7453223274187839537166) (lf 14027448465) (lf 14027448465)) (node (lf 114852675792886373586534460) (lf 9076743951245441122378) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 837768497676632116)))) (node (node (node (node (lf 2483200005) (lf 918836589504331834) (lf 2483200005) (lf 2483200005)) (node (lf 3288719377) (lf 1098966829160628236) (lf 3288719377) (lf 3288719377)) (node (lf 1744981) (lf 1071934784022134798) (lf 1744981) (lf 1744981)) (node (lf 1056889) (lf 1108000964973789266) (lf 1056889) (lf 1056889))) (node (node (lf 43433863553039) (lf 6641539518842936737816) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639513) (lf 111061479817290) (lf 8120639513) (lf 8120639513)) (node (lf 8255135819) (lf 891794097059708948) (lf 8255135819) (lf 8255135819)) (lf 3391789)) (node (node (lf 5838921759) (lf 7600896313666168111132) (lf 5838921759) (lf 5838921759)) (node (lf 1564861) (lf 1107960283042988040) (lf 1564861) (lf 1564861)) (node (lf 16577781959) (lf 1098968476817391652) (lf 16577781959) (lf 16577781959)) (lf 3408249)) (node (node (lf 98967322140834) (lf 8855419026968287068190) (lf 98967322140834) (lf 98967322140834)) (node (lf 14027432077) (lf 738667311950757900) (lf 14027432077) (lf 14027432077)) (node (lf 1135041812513849524) (lf 115455969345586) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 819744752982736926))) (node (node (node (lf 1122313) (lf 1135019267223158860) (lf 1122313) (lf 1122313)) (node (lf 1378133375436881971) (lf 88520618459156) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 6376054867) (lf 9224281842053018107918) (lf 6376054867) (lf 6376054867)) (lf 3522821)) (node (node (lf 26939175854089) (lf 7600815246673852039192) (lf 26939175854089) (lf 26939175854089)) (node (lf 8254873651) (lf 7305541231908302716936) (lf 8254873651) (lf 8254873651)) (node (lf 6241755165) (lf 1125981278891245588) (lf 6241755165) (lf 6241755165)) (lf 3522881)) (node (node (lf 6107389983) (lf 6715371534432717832222) (lf 6107389983) (lf 6107389983)) (node (lf 1630279) (lf 9002902895471056437256) (lf 1630279) (lf 1630279)) (node (lf 8389500973) (lf 137447141163046) (lf 8389500973) (lf 8389500973)) (lf 3539325)) (node (node (lf 89464347826477860678565896) (lf 9298239972726016966702) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 122609439695047) (lf 76972793675788) (lf 122609439695047) (lf 122609439695047)) (node (lf 136905775554777) (lf 1108019656671526962) (lf 136905775554777) (lf 136905775554777)) (lf 927833893154439208))) (node (node (node (lf 900803498022609030) (lf 5829873768000938803216) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 103915996881045) (lf 90170758889508) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108004270019068102) (lf 9076897040647423164430) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3178773)) (node (node (lf 14094074003) (lf 7896134288639582126104) (lf 14094074003) (lf 14094074003)) (node (lf 8389107765) (lf 9002650693891923230728) (lf 8389107765) (lf 8389107765)) (node (lf 1827023) (lf 90166933209124) (lf 1827023) (lf 1827023)) (lf 3539279)) (node (node (lf 1302559) (lf 6715398556030482104350) (lf 1302559) (lf 1302559)) (node (lf 1035945575865442438) (lf 1071931485487693832) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407143362735) (lf 1098993765584617510) (lf 131407143362735) (lf 131407143362735)) (lf 1080953530431176720)) (node (node (lf 3020201997) (lf 88520216551438) (lf 3020201997) (lf 3020201997)) (node (lf 1712209) (lf 666610812726706190) (lf 1712209) (lf 1712209)) (node (lf 139105067229371) (lf 1107994367903989830) (lf 139105067229371) (lf 139105067229371)) (lf 810743601377476654))) (node (node (node (lf 9887797121271134789636) (lf 7600815242275805528080) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 7986470967) (lf 115459526115378) (lf 7986470967) (lf 7986470967)) (node (lf 14564368585) (lf 81370840088596) (lf 14564368585) (lf 14564368585)) (lf 3440925)) (node (node (lf 117108525670547) (lf 9150296715071022415900) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228341791) (lf 7305649318299359805448) (lf 4228341791) (lf 4228341791)) (node (lf 122060287901856) (lf 909817291930681380) (lf 122060287901856) (lf 122060287901856)) (lf 3539297)) (node (node (lf 1319057) (lf 7896044219945569435678) (lf 1319057) (lf 1319057)) (node (lf 181425459003467) (lf 666609714020384780) (lf 181425459003467) (lf 181425459003467)) (node (lf 16577880275) (lf 909835981346619442) (lf 16577880275) (lf 16577880275)) (lf 1080953530968047640)) (node (node (lf 3154436111) (lf 1098966828892192776) (lf 3154436111) (lf 3154436111)) (node (lf 16174948553) (lf 8781388847497343172622) (lf 16174948553) (lf 16174948553)) (node (lf 16980541628) (lf 1107996566927245386) (lf 16980541628) (lf 16980541628)) (lf 963869287243235380))))) (node (node (node (node (node (lf 1204359) (lf 837769597188259894) (lf 1204359) (lf 1204359)) (node (lf 61026049777679) (lf 738667307118895116) (lf 61026049777679) (lf 61026049777679)) (node (lf 1522266157846528083) (lf 891790796242862094) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16846282943) (lf 1126010965705195594) (lf 16846282943) (lf 16846282943))) (node (node (lf 112711552868493) (lf 7896026197850478526480) (lf 112711552868493) (lf 112711552868493)) (node (lf 16510288055) (lf 135250735710258) (lf 16510288055) (lf 16510288055)) (node (lf 16711884953) (lf 1125981278890672148) (lf 16711884953) (lf 16711884953)) (lf 3260711)) (node (node (lf 117110136348821) (lf 8043555121041219354652) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564859) (lf 8781388844198808289288) (lf 1564859) (lf 1564859)) (node (lf 1925283) (lf 945846088681275428) (lf 1925283) (lf 1925283)) (lf 3342703)) (node (node (lf 3020234789) (lf 7527172388865490616350) (lf 3020234789) (lf 3020234789)) (node (lf 1053962173398221003) (lf 666609717912698892) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 68727329169461) (lf 1098987168514752562) (lf 68727329169461) (lf 68727329169461)) (lf 774708756574732316))) (node (node (node (lf 2617319431) (lf 1080966176089964602) (lf 2617319431) (lf 2617319431)) (node (lf 7583703057) (lf 891801246435426318) (lf 7583703057) (lf 7583703057)) (node (lf 14564368595) (lf 891790798524825614) (lf 14564368595) (lf 14564368595)) (node (lf 3227907) (lf 137447141638248) (lf 3227907) (lf 3227907))) (node (node (lf 9961593105864873598982) (lf 7600770210677578252312) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12416622761) (lf 1108000967859552338) (lf 12416622761) (lf 12416622761)) (node (lf 122060489244874) (lf 909808495837659156) (lf 122060489244874) (lf 122060489244874)) (lf 3227955)) (node (node (lf 1253401) (lf 9150422815860589019164) (lf 1253401) (lf 1253401)) (node (lf 1548465) (lf 74773770420232) (lf 1548465) (lf 1548465)) (node (lf 62129453998121) (lf 9224443983734231646244) (lf 62129453998121) (lf 62129453998121)) (lf 3187075)) (node (node (lf 1324087980348211239) (lf 7896026211044618059816) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 52232104534031) (lf 76969169698828) (lf 52232104534031) (lf 52232104534031)) (node (lf 16712130743) (lf 130849266532402) (lf 16712130743) (lf 16712130743)) (lf 963859941058854942))) (node (node (node (lf 22541666164741) (lf 963886879429279828) (lf 22541666164741) (lf 22541666164741)) (node (lf 64325255864371) (lf 945844442366623764) (lf 64325255864371) (lf 64325255864371)) (node (lf 7986667591) (lf 9224317870850037137422) (lf 7986667591) (lf 7986667591)) (lf 3244301)) (node (node (lf 79724190736521) (lf 6862972505321892069400) (lf 79724190736521) (lf 79724190736521)) (node (lf 137451705696443) (lf 9002641686692668473352) (lf 137451705696443) (lf 137451705696443)) (node (lf 6376087583) (lf 909817289648685092) (lf 6376087583) (lf 6376087583)) (lf 3293511)) (node (node (lf 1286173) (lf 7822176178857304195102) (lf 1286173) (lf 1286173)) (node (lf 1468220762355195910) (lf 8781559980984648679432) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 201218144985134) (lf 1098987168514752550) (lf 201218144985134) (lf 201218144985134)) (lf 756694357259911184)) (node (node (lf 96768365985928) (lf 8855274924974350483510) (lf 96768365985928) (lf 96768365985928)) (node (lf 131405532717199) (lf 891789699013197836) (lf 131405532717199) (lf 131405532717199)) (node (lf 1121531563521802424) (lf 8781560015069509140550) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1116985077504344104))) (node (node (node (lf 13624254603) (lf 6346391609265000529936) (lf 13624254603) (lf 13624254603)) (node (lf 1098981675520925844) (lf 108862456250406) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 8120901719) (lf 7453223277486374420500) (lf 8120901719) (lf 8120901719)) (lf 3326231)) (node (node (lf 29138736029701) (lf 6420178592157042720796) (lf 29138736029701) (lf 29138736029701)) (node (lf 12685107373) (lf 7305577260705321746440) (lf 12685107373) (lf 12685107373)) (node (lf 778321) (lf 1125990074983792676) (lf 778321) (lf 778321)) (lf 3342675)) (node (node (lf 122056529404046) (lf 7379508364282998194206) (lf 122056529404046) (lf 122056529404046)) (node (lf 14564270279) (lf 9076870015751124008968) (lf 14564270279) (lf 14564270279)) (node (lf 111225898279995991998988336) (lf 134148204068902) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 774708756306296856)) (node (node (lf 97318390243469) (lf 725157614459142152) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583965261) (lf 666610817424326670) (lf 7583965261) (lf 7583965261)) (node (lf 16846119099) (lf 9076870049835984470086) (lf 16846119099) (lf 16846119099)) (lf 927837191689322542)))) (node (node (node (node (lf 1335443) (lf 954863187500105782) (lf 1335443) (lf 1335443)) (node (lf 130853696299150) (lf 76974471397388) (lf 130853696299150) (lf 130853696299150)) (node (lf 120410953392339) (lf 1071934784022036494) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577716415) (lf 9224480033421971603530) (lf 16577716415) (lf 16577716415))) (node (node (lf 918828891648401546) (lf 6715317487938654404632) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3825655861) (lf 108862456561734) (lf 3825655861) (lf 3825655861)) (node (lf 8255152219) (lf 81370840186900) (lf 8255152219) (lf 8255152219)) (lf 3457321)) (node (node (lf 954862087519248530) (lf 6862999529118679597084) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12819226783) (lf 74770146443272) (lf 12819226783) (lf 12819226783)) (node (lf 958569) (lf 9224317882944665042980) (lf 958569) (lf 958569)) (lf 3506545)) (node (node (lf 29140078338053) (lf 9150485867354883948574) (lf 29140078338053) (lf 29140078338053)) (node (lf 1053962173398212746) (lf 9224038646573628030988) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 139104933028053) (lf 111057654333490) (lf 139104933028053) (lf 139104933028053)) (lf 918823944650850332))) (node (node (node (lf 4764852231) (lf 981894680869027912) (lf 4764852231) (lf 4764852231)) (node (lf 11879686313) (lf 88520216379406) (lf 11879686313) (lf 11879686313)) (node (lf 14295916693) (lf 9224263827654508593166) (lf 14295916693) (lf 14295916693)) (node (lf 3318163) (lf 1108019656671527016) (lf 3318163) (lf 3318163))) (node (node (lf 7600770206283894702214) (lf 8855148807692109463576) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16711622825) (lf 1108016361022341230) (lf 16711622825) (lf 16711622825)) (node (lf 6241869909) (lf 945837292588253204) (lf 6241869909) (lf 6241869909)) (lf 3391797)) (node (node (lf 972865490711117960) (lf 8043744272225569259548) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1450145) (lf 1107960283043086344) (lf 1450145) (lf 1450145)) (node (lf 16846250187) (lf 108856349179942) (lf 16846250187) (lf 16846250187)) (lf 3309947)) (node (node (lf 1384489) (lf 8855256905078282829868) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929432590) (lf 1071933684510408716) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577650871) (lf 130849266565170) (lf 16577650871) (lf 16577650871)) (lf 774711505823563816))) (node (node (node (lf 40134926016521) (lf 1135024764781297750) (lf 40134926016521) (lf 40134926016521)) (node (lf 64324987412501) (lf 1098966829697499156) (lf 64324987412501) (lf 64324987412501)) (node (lf 122609976631495) (lf 1107963581578412046) (lf 122609976631495) (lf 122609976631495)) (lf 3293455)) (node (node (lf 114908697043081) (lf 7896017195049270280216) (lf 114908697043081) (lf 114908697043081)) (node (lf 1548349) (lf 6051171642093026263048) (lf 1548349) (lf 1548349)) (node (lf 14967070935) (lf 1071946878649942052) (lf 14967070935) (lf 14967070935)) (lf 3244363)) (node (node (lf 6241361933) (lf 9297915704756752678942) (lf 6241361933) (lf 6241361933)) (node (lf 113812943986823) (lf 945830695518486536) (lf 113812943986823) (lf 113812943986823)) (node (lf 16175194319) (lf 111057654333478) (lf 16175194319) (lf 16175194319)) (lf 819744752043212816)) (node (node (lf 3959808045) (lf 9150548930943806783542) (lf 3959808045) (lf 3959808045)) (node (lf 131406606491791) (lf 76973062553612) (lf 131406606491791) (lf 131406606491791)) (node (lf 68727731871803) (lf 945864780378947654) (lf 68727731871803) (lf 68727731871803)) (lf 819749701120606252))) (node (node (node (lf 42332338626565) (lf 7379409277394614468624) (lf 42332338626565) (lf 42332338626565)) (node (lf 1499191) (lf 10805379110) (lf 1499191) (lf 1499191)) (node (lf 8120901705) (lf 8781388850795878055956) (lf 8120901705) (lf 8120901705)) (lf 3490073)) (node (node (lf 46731190509573) (lf 7379409283991684235292) (lf 46731190509573) (lf 46731190509573)) (node (lf 16980091061) (lf 666607518889443336) (lf 16980091061) (lf 16980091061)) (node (lf 106390194915959185433296928) (lf 891802893421166628) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3318163)) (node (node (lf 270367) (lf 6863008537417445982238) (lf 270367) (lf 270367)) (node (lf 14027399305) (lf 639588116256112652) (lf 14027399305) (lf 14027399305)) (node (lf 16175186128) (lf 134148204101670) (lf 16175186128) (lf 16175186128)) (lf 837759151089598488)) (node (node (lf 96768634421388) (lf 88519813152776) (lf 96768634421388) (lf 96768634421388)) (node (lf 14027448525) (lf 738668406764765198) (lf 14027448525) (lf 14027448525)) (node (lf 68727732084797) (lf 945866979670638666) (lf 68727732084797) (lf 68727732084797)) (lf 1116988376039227438)))) (node (node (node (node (lf 2483101701) (lf 1116992774085738550) (lf 2483101701) (lf 2483101701)) (node (lf 1450033) (lf 76973061971980) (lf 1450033) (lf 1450033)) (node (lf 1089988771796639890) (lf 945833992576712718) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 137454927200446) (lf 1108000964973756498) (lf 137454927200446) (lf 137454927200446))) (node (node (lf 25839664226311) (lf 6198817661073102192664) (lf 25839664226311) (lf 25839664226311)) (node (lf 8120639541) (lf 1126008769299300422) (lf 8120639541) (lf 8120639541)) (node (lf 67626072694859) (lf 1107966880112853012) (lf 67626072694859) (lf 67626072694859)) (lf 3260715)) (node (node (lf 5838725145) (lf 7896026204447548293148) (lf 5838725145) (lf 5838725145)) (node (lf 516145) (lf 74774038757384) (lf 516145) (lf 516145)) (node (lf 958501) (lf 1107975676206317604) (lf 958501) (lf 958501)) (lf 3277175)) (node (node (lf 99517413531813) (lf 8043708244528061857822) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027432139) (lf 7453223273088327909388) (lf 14027432139) (lf 14027432139)) (node (lf 1135043461982863572) (lf 1107996566926999602) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 774708756708950046))) (node (node (node (lf 9597689991) (lf 963882481382768716) (lf 9597689991) (lf 9597689991)) (node (lf 16174686377) (lf 738671705165406228) (lf 16174686377) (lf 16174686377)) (node (lf 1098997070630109332) (lf 8781559984283183562766) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3449251) (lf 1126034055449444460) (lf 3449251) (lf 3449251))) (node (node (lf 7600842271574514024582) (lf 6715371531134182948888) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8254890043) (lf 6051162634893771505672) (lf 8254890043) (lf 8254890043)) (node (lf 8389369941) (lf 1107966880113295380) (lf 8389369941) (lf 8389369941)) (lf 3440961)) (node (node (lf 3959676957) (lf 6346436652957855711262) (lf 3959676957) (lf 3959676957)) (node (lf 1671368) (lf 891787499989942280) (lf 1671368) (lf 1671368)) (node (lf 68727060930637) (lf 130849266090022) (lf 68727060930637) (lf 68727060930637)) (lf 3441021)) (node (node (lf 26940786647049) (lf 8855256906177794457646) (lf 26940786647049) (lf 26940786647049)) (node (lf 131405666967751) (lf 891789696731332620) (lf 131405666967751) (lf 131405666967751)) (node (lf 113643749955258445950812216) (lf 1099009158747635762) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 837761900606865448))) (node (node (node (lf 92919001391241) (lf 5829855753602429288464) (lf 92919001391241) (lf 92919001391241)) (node (lf 93091568025198314593222676) (lf 90168610930724) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076798002144061571270) (lf 1107963581578444814) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3457297)) (node (node (lf 7674638256168252850312) (lf 7896026202248525037592) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8389107771) (lf 7453124191697502322696) (lf 8389107771) (lf 8389107771)) (node (lf 14967038159) (lf 891802890870865956) (lf 14967038159) (lf 14967038159)) (lf 3457357)) (node (node (lf 103364831715476) (lf 7527046288075924013086) (lf 103364831715476) (lf 103364831715476)) (node (lf 963883583378350214) (lf 9076743914961557405704) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 131407411798191) (lf 115455700910118) (lf 131407411798191) (lf 131407411798191)) (lf 927831143100301328)) (node (node (lf 19998916652) (lf 8855419042361449857082) (lf 19998916652) (lf 19998916652)) (node (lf 8781650092566125297806) (lf 1071933684510982156) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980599019) (lf 108858899759174) (lf 16980599019) (lf 16980599019)) (lf 963864889196724268))) (node (node (node (lf 42333143932933) (lf 8043492064049366286352) (lf 42333143932933) (lf 42333143932933)) (node (lf 65424633258023) (lf 137449758998566) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564384969) (lf 81367216209940) (lf 14564384969) (lf 14564384969)) (lf 3293467)) (node (node (lf 99516071190675) (lf 7895918118056491204636) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564735) (lf 9224038644374604775432) (lf 1564735) (lf 1564735)) (node (lf 1777873) (lf 9224263839749136498724) (lf 1777873) (lf 1777873)) (lf 3473761)) (node (node (lf 1319071) (lf 7379535385880762466334) (lf 1319071) (lf 1319071)) (node (lf 50033081294923) (lf 9002650696090946486284) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846332147) (lf 1108016358136594470) (lf 16846332147) (lf 16846332147)) (lf 954852741401444376)) (node (node (lf 1433647) (lf 945844441561317384) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 7748371179367729233934) (lf 14027432137) (lf 14027432137)) (node (lf 139105067245757) (lf 111057923014730) (lf 139105067245757) (lf 139105067245757)) (lf 900818892459933748)))) (node (node (node (node (lf 9592469058911473827845) (lf 927843788759089210) (lf 9592469058911473827845) (lf 9592469058911473827845)) (node (lf 7583703087) (lf 1107974028415385612) (lf 7583703087) (lf 7583703087)) (node (lf 64327135158293) (lf 1098956382189010958) (lf 64327135158293) (lf 64327135158293)) (node (lf 1056881) (lf 9003083080138081812562) (lf 1056881) (lf 1056881))) (node (node (lf 25840603750407) (lf 6715326495137909162008) (lf 25840603750407) (lf 25840603750407)) (node (lf 12416639157) (lf 1071967772794011722) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066955) (lf 9002902902068126203924) (lf 122610245066955) (lf 122610245066955)) (lf 3457325)) (node (node (lf 1252030385236410374) (lf 7822257242551085383708) (lf 1252030385236410374) (lf 1252030385236410374)) (node (lf 1564857) (lf 1125974681820905480) (lf 1564857) (lf 1564857)) (node (lf 8121098345) (lf 1107975676206350372) (lf 8121098345) (lf 8121098345)) (lf 3424633)) (node (node (lf 98967590576290) (lf 9150566932148176764958) (lf 98967590576290) (lf 98967590576290)) (node (lf 114362968260748) (lf 8781388846397831544844) (lf 114362968260748) (lf 114362968260748)) (node (lf 2023543) (lf 1071972167417741362) (lf 2023543) (lf 2023543)) (lf 837759151492251678))) (node (node (node (lf 13745036271623) (lf 963883580894396494) (lf 13745036271623) (lf 13745036271623)) (node (lf 168228903354419) (lf 88520618557460) (lf 168228903354419) (lf 168228903354419)) (node (lf 65426781003847) (lf 945833994053369870) (lf 65426781003847) (lf 65426781003847)) (lf 3547567)) (node (node (lf 44531361898505) (lf 7895963151853741735960) (lf 44531361898505) (lf 44531361898505)) (node (lf 8254873651) (lf 7453115184498247565320) (lf 8254873651) (lf 8254873651)) (node (lf 8389369885) (lf 9076870022348193775636) (lf 8389369885) (lf 8389369885)) (lf 3547567)) (node (node (lf 155035032076316) (lf 6862945487022662680606) (lf 155035032076316) (lf 155035032076316)) (node (lf 47834058006599) (lf 9076689871766028861448) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315497005) (lf 945864778902454310) (lf 7315497005) (lf 7315497005)) (lf 3383707)) (node (node (lf 97318121808009) (lf 7896026217641687826484) (lf 97318121808009) (lf 97318121808009)) (node (lf 131405532717255) (lf 76973062111244) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905775554745) (lf 1126034055449444402) (lf 136905775554745) (lf 136905775554745)) (lf 954855490918711336))) (node (node (node (lf 900812294115631238) (lf 6420169578360718196752) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 134702859460773) (lf 1071946882073083940) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108007568621101254) (lf 9224470993237368012814) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3277077)) (node (node (lf 1220629) (lf 8043708241229526974488) (lf 1220629) (lf 1220629)) (node (lf 4094009373) (lf 9076437670186895654920) (lf 4094009373) (lf 4094009373)) (node (lf 14966972575) (lf 90167201644580) (lf 14966972575) (lf 14966972575)) (lf 3195219)) (node (node (lf 253967) (lf 7379481342685233922078) (lf 253967) (lf 253967)) (node (lf 1646665) (lf 1098953083654569992) (lf 1646665) (lf 1646665)) (node (lf 16040714415) (lf 1108000964973576230) (lf 16040714415) (lf 16040714415)) (lf 1116982327450206224)) (node (node (lf 7315234853) (lf 88520619204628) (lf 7315234853) (lf 7315234853)) (node (lf 5436465229) (lf 666610813532012558) (lf 5436465229) (lf 5436465229)) (node (lf 139105067032763) (lf 1126008766681907270) (lf 139105067032763) (lf 139105067032763)) (lf 819750800632234030))) (node (node (node (lf 95118293049483) (lf 6715398548333900709904) (lf 95118293049483) (lf 95118293049483)) (node (lf 7986405415) (lf 10805379122) (lf 7986405415) (lf 7986405415)) (node (lf 16711885013) (lf 81371108524052) (lf 16711885013) (lf 16711885013)) (lf 3473693)) (node (node (lf 117110136283283) (lf 9297870667660967264284) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228309023) (lf 7453223270889304653832) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 8781559996377811468324) (lf 1925351) (lf 1925351)) (lf 3211631)) (node (node (lf 1351843) (lf 8043618172535514284062) (lf 1351843) (lf 1351843)) (node (lf 181425459019851) (lf 7305577262904345001996) (lf 181425459019851) (lf 181425459019851)) (node (lf 16846315731) (lf 945864778902454322) (lf 16846315731) (lf 16846315731)) (lf 1116982327987077144)) (node (node (lf 7449468967) (lf 1107974028146950152) (lf 7449468967) (lf 7449468967)) (node (lf 14027399313) (lf 9002749776382260445198) (lf 14027399313) (lf 14027399313)) (node (lf 16846348527) (lf 1126010965705162826) (lf 16846348527) (lf 16846348527)) (lf 981883685752750132))))))
set_option maxRecDepth 524288 in
private def p27004 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6940a3815f008a010402180bd02ea02e404a80150026005c01e8ef5063a237c18288971146163418185dd033e099c77985750aee15e409d8cb086070c7463182630576227418188a08bbb065c44e83031dee2282181c2db063a0bdc16583030bba227c459828f1ccd0c16182813b11953bd60a38ef911be225c451858d1dd63bb46318c750af60a146398279113d3bae099822f1dea07a415d8c628b1b042c084858d1dd20ccc0494ee9832e0bac13248df9dc2231e24088c69173051c0af8041008602f40ba8095002a004c00b88b911be0c7c1928ef9058623047718897054e0a84084889d113e08ec6314ee385aa0a3415482ad054624ec49e8ec584760be4762825291bf22e40d28015002e318445c814702be011402080430172025401e8ee30126022c03388df063a3c040a38ee109023ba408748df828e3be47758ef9028e3b842408485021e237c09d88c305ca25da771c0951dc60c7419083231dfa3c0608581091dff10d41324efd9dc213c42428167039a2502771cef91352225c11781cc935305ec7708481090a043c4a082eb045e0cc2099cef911860b9c09948b9834a051c0af80450082010c04a8015002600f445c8ee3063e0c9477c82c3118226a477b4ee3828e02e40458067012605fc0af8175012a3b8c7778eed063a0c8477982d50276232c451819f04ce16041fb83330ae622a445784b90c3e3bee0a8867d0d0218dc31d86eb0e7610942f8846b116616444584ef386423bbc0af83050396225a776cef71dd93bbe0bd812c9ddb3be40bf8eef065204b445082e5033d3b8e0a3815f012a3b8c779813b1dda232c77588df820a3b8423d841709e21214253898c91970c8c04a8167061e13c426a84df1dc2232c04e88de9ddb3bb477cc17702c93bce771825d02be025446183051ddb3b8c7748eeb82160ccc4514ee9820a236677088c7890a0ce2182c323012a059c182830f09e2137c77088d9013a231a461c2c31dda0594099c8a1026625da45cc1a502be01040218095002a07a446188b9063e0cb416181651dee230649f82ad114122e646181e703d2057c0208043012a00f477981971dd23bac096889702ce0c1426a88b902762302779c17f1de6067277bc2bb18ed3bd615d8a3f06613bce0f38ef1807a072a777c2c31dda059409688a09ddb05dc0bd88a0935b28f419848c3828e230c4d4c17f04b20424156819c9187051c01e809500860104022815f03d226a416a8175002a004c7718261032e17f4461861b097e0544340863b0e7617cc28985f09187230c09989ac9dd70cc4774c17702f6225a76fcd910a2636524d4cedf13520c7c196825902ca0424156893e9dbf0b0c76f831f1dc6065c4a08133112d26a67718197117204cc4d44ee382123b8c087495f92be04cc44d4d2b9a56144c6904cb18002330465884430242103474fce9f0cc13b9e38186969dcb34042898cfc9dc712047704e6586f639940eb413382f612140994ee182f604ca76fc177060a0592397c5ed0e5d1a0e74f86829dbb1b3c370472f828a174c33b86ef0e5d3b6e76986c29db3146c2854ed7814e3b563428ed38e2a193221ec52f071d10ee21e843b09dd3b4628c850a9d9f1b0431286cd06f53b36229841a8e7f036c39f4ecb8a36344a733c61b097e0c6c0a886b50e6a19ea520c61f0ad2283e18d870b0e1a1ae239fc42f083118ae0a286750c561b441bf472b8e2a1caa36dc73f0db513b6732837c84f7019c1cd808c834b069402181fd000209c652b81d4834b010c020815f03fa069413d827104ea051c05e8175002a004c00b81db05be13b40a8867b0cfe18d431c86b50d3e0c6c0f28a0f0a2602e400a8017011600345204a859d82295e73386929483295c5428a411d8f09840cf44ed82be0104000804303fa069413a827104f60b7c00b8015002605d405e81db028e02e427684b3097a0c6c35a86350d3a07940d486830c4a1b341be85130a1a3b1c5de4ec98a3a16c2763c08b0016019c66c8c8b1b2a098421a810e9d8b1abc35886350c6e1ad433e831b09da05420d2c001034a047c761c6870cc71c0c33146c78dde1b1a760c1fd03b13afe00c8e97000639b433946338c661a6a75ec6991d77000c317c62f0c593ae61bf8e6503b13ade72c83449d6b18cc3454eb38d160d24758c6330d91192e394864a9cff39fc0d64eaf883a0cea756c3451d570d7c19b4ea99d420d22753c44706913a961a48ea3881a3a863608e9f8e521b7a367c7150d9d3a7613b82429d370e6c19d4e998292006403e465d8e4e197274bc14902853a5613a82429d2709dc21f8e889d231bbc3724e8f8e061b8a746c03503553a2e0ff81d49d1310341218e878dca1bbc3554e85805a081c0d64e838e521a9207ac149003203d2740c1ab1cff1a0c31286a5048539f60d68e7b9c861a9273cc031035539d606d8e749cef093412046458e4e191273ac42f021d39ce38186a89ce30df4737c0030d9e39b638a86269cd7031c01b8e6980ca02c2733ce43035139860328e609ccb1a64731c6ef0da5398601d80109cbf0e8c72ec37f1cb70d2472cce4d0d99395e03280c70161395613f80310359394e03280370021394603280109c9f1a640ec4e4d8e521b02725c7150d2939260ff8e411c8f06b4722c6931c871ca43414e4183fe076271fc34706be0ce271ec0350359) (q (ReplayFast.packedGroup 6 0x441a78373073613c41e942f7807a01040228043112e223417680170026041c175889905a6230a175c2eb01120cea129c03d002e00540ba80bf017a010c020804502be03dc07f8165112e1d8c446825305ee0c0e0bc815684a7057c020803d002e00540ba80bf017a010c02280f701fe059444b8763111a094c17bc32705e2067c0e642e78976150412ec1e5072a1a8437d86d884a705d405e804102be03dc01e8017002a02fc021804501fe059444681791146225c05c8331045e08ac4af809d114e13740ac817907e2227427e846308ee120c23e88ab1162043445482970016036c2c28133011e12bc4568381094d0806394866082cb00f400b801502ea02fc05e8043008201140af80f701fe02540bb816502ce0c3c26f8201116a027445e420186423bc20d2cd0f09323412096c2d1051e08ec18d81a504a503fe04a817b025a3b8423184f109021214243847b02ce25044c58989131e23bc30e810112ce161414b80ff026612d425b898713220bd4198815905ee02244aa82d904ae0c6c0d2c6af0e6a1ad2099c61d084a1ba431a86f30e3a13bc22285b681ff08bc115895512be0b6412b86af0c6a1ad4100831a81ef057c0208043017a05d404a80150026005c07b85cd01fe0a3418f83251df204cc44b82a70542227444f8ec5058e2302099c325063e0ab477182c7127d03fe07b85cd034a057c0228041008602f405f8175012a00540098017007a0c1446f8897060603fc5bc813305820b2c450419989061722099c763026619f40cf413385ce066207fc8a3002a004c00b803d02660c840e6825d06420c742e68147032e226407f8587021509762e681470b0e0442099c013002e00f40998eeb05ca097445082bf172504ce0a38013002e00f4084811101b610740998b9317320afc24d840b028a108e37087150ce504ce2c682c102650c0e01e804102be01140098015017e010c07b88df034a0c0c05c817502be0c1446f88971146108c1608ef288470c8418e8423087607322c3c321063a10d477d85f905c622ca21dc147032e022c44c800b05be3bec0854423828e108a181c03d00820c1402288a30086225c2e681470172025400a80170606161c2ca867d087516562ca867d85ca06622cac5cd028e19f40858e9b01b6165233ec147066610bc04680670b2b0b2425688a1027622b22c3c8a3112e051c0cb80930116002c776833302150c0e02080451146010c44b85cd0172005400b803d0606108c21d8327039910ee51c8331045e08dc44c88af18da17ec780442382120444005833301190c0e3b185cd033e07a416481998582228207bc1a502be01140208043017e05d404a80150026005c01e830301ee0c7c192832b1df210ec0cc889711460a9c44e82db028e3bfc5bd4199801e0cac19282a9055a108c0cc8b908877051c21d8897054e04245bd443b865a0cac192814705520ab415887951282253449d8485025e043c2118199086a2e842c185fd129d108e0ce81ea81ef0c0c0d2815f008a010402180bd017e05d400a8013002e00f4182843b063a0c8465880f7112e228c2c38899143a0b7c07f859511520cec25c81510cfa19fc31b86390dd61a7c0f28f030b02108c782c40301b9165618e859504cd03fe16f80ff115212e40a8867f0c721a7c0f281cd04c20cec781c3f70bfa15cc4578f018a7222ca77fc1111df70ccc21a88a5097a054433f86390dae0e542fe88b30a6e22bc77bc3fd0ae532c601e8017002600540ba80bf017a010c0208045034a0c0c182843b063a051c0af88df0ec6228c77b889919620b7c77f8a0504ce16042ca88a909723bea2cac8990666165445288b30a822e1a77fc1470ec632c40858eff1132098416f8333114a12f40a8867f0c721a7c0f285411ccd3bde01e8041060a005c009801502ea02fc02180450606069421d858786420c740f8443b82be025421d80f7112e161c7758327143a0b9445082bb1dee2df250ec1cd0b1b003c0cf458781ee228c0a382eb113a0b6c2c682f31166186c25f81510d0218ec39d85f10b02161c2c188a9116211f42e5458d85d62274117833109f2280c08884350bfa28742e588b30b0622c207bc17b01ed10ee0a3843b0ec6225c2c68cb116f63bde77582e504ba3bdc4504eeb9dd6230a77bc2bb17253bae15d8ba6996304240cf8b7885d708bc17581970bbb2824198458d8b1a04245be82bb0265163611782eb032e07aa21dc1471dc217742318481090a121c23d8955131626244c782df097218740a8867b0cfa18d431b86f30dd610ec210430382be01140208043017a05d404a80150026005c01e83030b1a32c2762c2db1d8932c605c8147001602340458175012a0c14775832301ee225c451831d196203742018efd032e3bdc44e4efd86420c740f64ef785b60ccc45484b902a219f431b86eb084616042c38e678bfa22ca658c321028e399a07bc12d1dc232c407b848505b6259a775c14702660b54658889711463bac1178e679cce3bd60cb81cc9ccf0ccc0884cb182f604b477080f701f2121424389671312263c14b84b90b0a26a60a882570cfa232e39086b0917315ec28545dd82f626a40964305812a05dc18281648607057c0208043017a05d404a80150026005c181858d851a0c7c1928ef90586230416a8ee3112e0a9c150889d1d8a227a181c8b90a12) (ReplayFast.packedGroup 6 0x1b5a33ac7030ce9197e381865e8c8f1c5432346438e52190a277c6fd09dd1bc637b84ee8d771bd427746b98de613ba31ec6f109dd0c6e35d831a8c431ae418d401f8c7a007a001c621000518c631880028c47188c00140c382ea030a182c4d1060923060be88c08e6b05ec39a471f82ea1c7a459c2a71dd103660be80d881a705f406940d782fa035a06ac17d01a905560bc815482b305e40ac416982ee05a209ac17b026904be0bd812e826305ec098419b82fe066a0cfc17f033d05ae0bb816a8e4305ec459408985e20222346c7210d191af61218ee703ad03f618d84ef01fa1af2316c62d0d2a1b9628886a98a2a37da34ac3db19f518b631686951b4a144466f46958a2a143466e462d8d2a3bcc3168e831c2118b6288827708860aec12186ab0d521bbc381862d0dca1a5c20481d7083a064c0018035004e0ce46eb836916b53c0618d86bf0d793bce7798d089dff090c0ec8ee79dce1aa277dc50f1a393bce221849904ee0aec74446958a1a1a52778c51b079a1c2601d835c8da70194063808e8d2b09dc28a8d070d2a3bac0f08b9b0da61bbc34486ab0e12073c74e46d389321b4a384c1ad1c7a069c010802d004e33b40d78bf91606031c38446958d2a1c543538eed85763a72775c2bb03ad1b4e37286d31dc70df42058eaf87223aba762c0c7015d3ac6288850d19993a0e2888e6d8a1a34221edc5110a1a33f21eac37f1dba103210ac3db09e60f52107c20f0642085231dc0350c75399e2be850a9cbb15fc2854cb1805e3972314c62900052a1672686a49473126c205464f8dde193a313c627000528761cd838a8b6b16d42d04a0f82be25824d4c1b503551c5e38187168e5b1c0c39649919c9a1a4a4c4c9890691263e737837e8c6f00c431b498b835a18be001862f0d11262636187018e2a1c042a54987825222ea4b3c44108191a6e34d85d50d661cc24afc3490d83000c36087290c451116394844492ab140c00846ff8e521bfa4a7c139136125361cf8336928f0e4c0f084ed89da075a4a1c06503e124fe04d809d12c519360af802b014e000c736864c927705c4072829902550886026822100e21baa2c4c5890a1524de2a4837b1cc61c12484c4d908ad237e72281d2860b0fbc18248c387ee13f22b4c61f0ad123061ff80d482b705e40ad48bd846207c245ac2e30be522ce1518734916313cc1cf48af88ee135c454c3f109f922960ba8073097a054244fc17105be01c40a84899849a0944644473780ce0e2239ac47b02611cce02b80ac8c7718ec0d54727853606f237dc70f0cb31bec32c471f844e0fb4060471d86d20cda340c6fb0d011c4e2ba850a8e170da4030456b8a4a0a6c507856a8e130da402f468f8e1a1a3a37cc087067519ae390866a8d6f1adc18d46eb82e604ac062866b0e421952337c6fb0cdd1a8606d84168caf160c35046398c72195a374c7290e251a2e2048e87047d095634582548dc706ac36cc6871ce608fa365c4970cfd06760bf819c820f041c2cb465b886a0cea31fc63f0cb51ad60b889a88d6318e438546af8d961c8438446918c7e1a42350c2dd0be91a7e38e869d8e6a1cca345c6b10e421cda33fc2bd1d1119f6206867b80061b8c38186288ce7146c1ae46719c961b82320c7270c81198675583468c771a2c75883468c6f09d473f4635892e102a312c4dd09f90b8617082d705a62422170c90505c224a22fcc31b0b7202fc35b40bd817a05422cac4750671163617483028b0f059c253458586560c7c10544b7813a026c44d446b8aee142a222c6c1068d10ee0fe8a84825b0fc4268812d09fa0e0423e833a869f28e4198430587020f4a17bc8a701322322175c4f106e509f635a831a84a715942a4412d87e204b427e4167882a105c2bf84aa82cb120419c415782fe070a099c17702cd04b61b383d2824309d464240ff857a090a07ec63f0df903de7418660817f18dc38f40bd89de19ec39a86f281031cd434e407f808a010402180bd017e05d404a815f01ee020418f8325065a3be40b2888d02ae05d405f80bd00860104022815f01ee020404a831f1df2059444b82af1162000400b8015054e2274150889f0c3a03f409f86710c4a19840908467064a0a3403f80ff0b02160c73340fd85f204b203fc175017e02f40218041008a057c07b8081012a0c7c77c8165112e0abc45882a7113a228c446832d064a0a3400a803d00020b641688899027e022433888a502b2189403f86610242119c07e88a90b0a12d409940fd8ec60cac18f809508fa03f4008820b04a6226a0b2c32d064a0a3400a8017007a000415482ad05460ac44718941127a24ec4a68485025e040c4a3858508d603fc16c82d1126e04fc04486711286189425a86610266048207fc61d04ae1abc31a86b50e3a0c6c13e85b68103057c020803d002e00540ba80bf017a010c02280f701fe059444b80810642072a044c17901120562173c7350dd1097631d86f909dd094e04e88a707e20d3c1b9408182be010401e8017002a05d405f80bd0086011407b80ff02ca22340bc825305da02040ab40fb85c20b9a040c15f008200f400b8013002a05d405f80bd0086011407b80ff02ca223412982ed02f2228c44b8763012a03ec08388a905d622641988237045622bc4af809d114e0bdc12e88a50102056212ec4b50a760972040c3f10102))) (q (q (ReplayFast.packedGroup 6 0x3c660128f189edb15fc216833906ce0d942508f6d08253e860bf850a9f3b09e41214f2d83b63cb238bc53f051605fc295857f0a16146c2cf85130a1a3e747d08716828318a433a81409f430a2c0bf852b0afe142c28d859f0a2614347ce8f650a1a144c2bf859f1f3e1c5e6ed80350e2e36a27cfc42d1f233e4419c4f9d82fe14ac2bf850b0a36359c21683391eca3e460ce859b055e06627b2c57f085a096c19c8f65033217642cb46f982d202da29fc53f0df23e427cdc51b06b11be67cd853f0df20a2c7ce81af0a1a38547838dcf006a06a434286871c9639cc0ea81db033e09147c58d9a9f3b0a2c7cd853f0df2066c0ed81d50d26143470a8e431e0e373c6cd82771c793e6e29f850d1aad284e50983309f333af40ea4e69835e39a27cbc0271d753e2e13b823e8a7f1be429f8f8a834f09dc0d386850d0e392c73981d51d0608fa29fc53f03aa3e5679886989bb7144c2868dda9f2714346c04f2987f215ca790c369039539a60ce819b048a076c11f8ee703a9395e2408130995f09140ce471784ee3bb415d86a50d7a390c0ed8f2d03551c0e38b86868df33c843818f911e421c0c0fb828b02fe14ac2868e151b9e11ac6ab81fd187e1564223827f0df22f2c0f08caf03ae1a4c37485a2995f0aec6cd46f982fe395c7348b4f1e5232bc21a86f91d8d3cde13f81aa8e5300bc39447038e0607f40fb850d1f26110c7ca8f3706be0cdc1c88f029e6f3e3c79b86c49f2b3c0c1ea839107260e8419d8337178e11f47348e5701960dca7c9cc270cc310fc330462d888609fc3164f8f887e3d1278fc0271e3d3c867908f8f1f2314347094f8f85163c1c70ac5130a1a38527c6c2a703953c8679087029f13110c13f8f289e433e247908f8b88863c0a790c3910e3a0cec20e85130a1a38a45ae84350932009c65a8f2108153e261458f070a1a3e0478e4f878a2614346264f859dee08dc119819a9f07096c0ce4f819e623dfe34c86ab1e153df60ff8cca9eb33d6436a428b8a1a14541458ccb03fe33747bdc27f1ef30aec77f4937926e14cc29f854903aa18cc3834f7783ee07627b8ce730c513dbe2bf8419082e11242504f4d876e3d52394c3a50e5110160eb83c99dce0902145c51507923d34145857f0a1a33b42028f711ede12247bac37d07220cea7b7cf6b1ede1b127b9ce731dd93dc63688f6f9ce63bb466e4f6b882610e419c835f1e8910162868513085a3452145c50d0a2a1014683428785160c7c14347298e520d121e4c5150792001c0048f6b0afe144c2868ecb0a1614ac6918f6f1e2b10b419c43c99ed6144c2868ecb1a2615fc295850b001e3dbc1ac835b06720edc1e48449085a3c527b7c57f06ce0d9468a8a59085a128420c4f6d889e13f27b5c4050a1a341a7b4c57f01b610bc3508419066a11241b284a09ecf122421c8f609ecb104c26c833908ee117a250c4a109f93d8e216833a9ec315fc20d4b9383c22e4a76ecedd08153d7e295846a87ab12641ea4f5d8c9e1a6278bc67b081118b60188124880b18b47a684051e2d3d6e2868cec926f0dec49b86d50a6a3d6631981d49eaf0da419c4405888607fc2028f029eab0d941ac4405872214fc29981d50d261a6437f8e91080a15227a9c20503a93d3628a8f4c9ea33ac46654f4f87de0cda7a6c50d19953d2e1d183429e930e840ae80b69e8f07f401681ac9c8f391c0ea4f45806a0d1a7a1c51319a13d0619c8f3f88ea13f279ec4790b8d3cee126823e8c5b150c31687029e1f0d7c20e83388b43168429481aa8cc300d478786609e73006475d466189321bbc1be86df072239343304f379d1e1bba316c375080618b279ac48906f93cce0fe81d4880b0ddc19d841d08093cc67488e631e5f12647714f2d835e066a72dc02f074a396c1bd4f2b866e0cec1af841d068e3a842044f298252005401281230cc618a2793c49906fd3c960118eba9e473aec355823e9e431b9c78fc0150c613c762898da89e3708fc07584089e33005475d4f178a1a14546894f1594c213f2789c37f08720e841ae4f1189320d641ad83a108720f52787cedd0ddd3c0e24c8ee98dde3b741be441f883e093c34540bb804602ec00986270c8e01ea6b7c2bb0d791c0e35f87031dd235b46668f0309321bbc36f86e11c9a1b3c1be850f072235bc78383371a860d7c786c033068d3c2e15d8ea69e131ba42d04f078a56146c07b4f039ada14ac21f8d430a3603dc779c50f1add3ba628687039a66358c6b286bf19961c0c24c82bb0dde1b8472586cf03ae14fc1be4ea783ae0904741c1db127709140cf48b5950a0d1a394c37b0e2b0d7c386c391066d111622286228ad700bc2b547038a5610fc6a0851b01ee1bf62898d668dbb1b741d740f782fe11aa074c00101e603a411f80f702451bde1b4803900b91bd624c82bb06fe090c379c6ad0da91bbe24c840c8d7f14542888d628ad70e941a44171844a15aa05ec171017908861f582208d6b0b6c35a44b780663a9a17bc4b705ed1ace236893a8caf186c45a45bb8c3a195a2dcc61d0b7516de30e85b882a305c40a841758c3a16da062c175018903060ba80c0825705cc09545f18c3617c22fac61b0be917ce30d85f28acf187c2b3401f8d7e007a318c6b30c611ab635986ac8cf31acc33c46678d66199a33bc6ef0ced199637786648c931bbc32446d78e1a) (ReplayFast.packedGroup 6 0x132c14882ff0ae6275c11383ed01f90ae62e683290bf605dc0bd82b9062a123c09c8fc2891f05dc0bc88ed062f045448a42b982ee05e418b42b7865217342fd817702f20adc15c8317827a04ec2e788fe8573173427a83230c2a167c30b817d02f2225415c848f062e04e443083ed07ca24942a7891c891f0c54239829d065217342fd85ed0c361254247817d02da05e427d832f04ba1c8c2b981750bde03f418c813910c2089c492431982fa05dc436822713010ae619485cd0bf617b418a84f50646185c2a186150b3e0c6415c489582ee05e44c18139124d17b60bb81791fb90c660be8179062e04e4180886112160fb42a88924862f05f40bb886d07da0f944c0854f12f10c560bb817902f6224409c88a085730c5c18a8319092a123c0bb816d02f213ec197847304ba1c8c387857302ea17b42b389810272249215bc5cd09ea0c8c30b85430c2a167c19485fb02fa05dc0b684fb065e05ec2b98895056e25fc44489db11b627644eb861b05c60a74239822707da41fc0b08f00856f05f40bb816d056e0ae44568137133e268443b9081133922560be816d02f205ec49189351266219444a8931056e0ae4840c61b053a11cc11383ed1e0241fe392871102ea17b42b3507d826e12fc4d048ad82ee05e40bd88ad026e22527e4c61d053a11cc7e485b6a0f715cc4eb507989f60cbc2b95077865e0c8c1065075818641ce31c86209fbb3f744c240f981f204c27e0c1ff1ef53d2e1cd8a1d071a40bc09683369d9f41a401a86c9068929b61d1833906760d7c1c88ecf1e9527e6197832902f205f47e0413585520414240813493db29b44fc81b313d929b60d881b914d941c626d8168a0df018406b423184620362836c43109f941ae339900b1f3541a601a8630a0cf0d6c1f8835c9ebb3d740ec5065871a0fbc1c74faf86d23eba831c0230752263a830c6a70dc209042058245083a043a82fc1ef0fa541762708614a0b7402c19c505987360e227ffc3ef0afe3d847ff8418a0af109c19c50558a5a0e3a469c35f11a5414e0be8179011a284250cc50d143141460be8177065e0c8c10680b2a09f110c74448a782ee05ec45381191329413622082751d11412e0be817b00b541260be8177208f00ec1e080aea08b0d7c02e504382fa05e4045504182fa05e4046503f84ea299a733c0090a32399a81ec66b0d6d3f6617185f0934b06d452c49419ee2090a11ec0e30479234e0be817b035e012c03189e4917705dc0bd8941022a22ea442c41d048a044242dc17d02f62694469804b110902d62678fd8816702cc00280b483e721d408a885a83df07bc19381f2a077018402d847707fe13f2230c22707da15a222ec46109e2117281cc47708ad40de0168023162140d61cd8336a06711f423a835a83cf079c0f48330a0630c3426c85af0c3140be03483c1071540b680b85710802017a815c52d078e0e2a814c44108113f167e28704a047408c81483a9075635f2814cd93074a3612813c3131df140962fd859ca047307460983a31829408626985e70c29407e241847f06713ea61888fa8a03b11dc2ca48a986760e3419b847d09a222a2805c4cf2015406e28d8560a033067c153819a838307040ce501787fa15c280ac3ef07ad404e23c85caa023137430b4fa989ba3ea2807c4a51ec1403620082390ae1402e23b88c2a0130d9c27e5007829228f246ec17d02ee05ec46e885b013622aa802c4db0265400e09283492003199c3644fff88ea3ff626b84fc9ff712941c64ff984ea18bc0d546d380ca031c369808d1fef0bc41814ff588f217227f9c475081e116a7f8c2af0b953fbe14b858302e93fae26c8fea9fdb136c18581689fd70c342d786149fd30bcc2fd4fe7890e04c27f2c46b0bf93b4624385ca8b17162c177850b0a5617ea166c57b1da10b2e048808d0462035a135c2cb063a0b32134c26b064a09a27f1c02f06893f8624483a1071d3f7e1038e7e9fbb04e449441d39e5a074a7edc1af033927461e0838e932707840ea489391ee0454449488f91d6045c447492b9256264c09b89d092b70e7c208833a92a723944ad813b12a53f6620784a69faf026c04c8f589fab031c02e4fd3858207627e8c44704fe18ea7e7c275047d3f36217833a9f97276c09b89349f9302fc35d4fc782ba07dc05b4fc58c9e029a7aecf5d014d3f0e4be896f0232228250ec06714393f060f6808a9f7f0d7c7dd4fbd840a3d627ddc3a5005e3ade75b837a9f73065c0f64fb7836606a2657c1af195d3d667ac837a9f6b057c053469b8d3607627d9c1b31cf13ec6103802d03513ebe01c835a9f5b0ccc0b34fab857a1af27d4c55f0c31034e00280d501a608d40304fa782aa0564176810c9f4b01a4008416b861e05aa7cfc36706713e5636083449f2302dc0578f6d845a0362798c02716692f2e1d1837a926f07fc1d189368a7f0a2c2cf853f179638542bb8f6d01b92f2e29f850d0a260a2c7988da9179615dc2cf8f91086a03727b6c43504c23e425e5c26101b9069e0ff81a68a7f14fc7b2850d051605fc0088547187e01945e581e11b360aec35e82771aad151e2a3853e9e633e0414545478a1a0a2c7c08d3303fe3e540ea85351e621c142a34f658752081449b4aa99d7a075a38bc6470c4d14fe38b853f0516167c2868aa90afe144c7148f9f1eda3d927d1c2bb1b4d)) (q (ReplayFast.packedGroup 6 0x13ec197857302ee052c2a1814f007e0c540a6889508e605e447684b302da05d412e870f13020c6428f856882eb00fc0a6889502ee052c3cf84f50646130c2498491098a25f44bc8175130208242a985590522095c30a85a90a15095e2ff8256852305dc1a583bf12ee148c54d425789f213d422f420982ee1e7c27a8323039b186430b85ab0b520734297850a839b13d427d83d108a62a620bac4fb065e153c2b8414d829e05dc0a5803f02ea08240a684c30399053e0bb814b09f60cbc30f814e841305dc0a5803f062a11a40e6c1f512f905d60bb817d10da13ec197816187da053a0a6c03f02ee05e40a588ed096605b412e86b90e760b9c0a6414f8ae626020a6c03f02ee05e40a588ed09660c5415b84f9065a05342c085ca829b05dc0bc88ed06523f644c285fd0b1e25ec0728424829705e401f813909f60cbc0a585731249052e0b08179007e04e418a814b029e07342a1817d02f204e4430890b01320fb4113861f098e0c540b68473029a097427786a30e1e18fc10485690186149408a81131cf20104317414d82f205f40bb8329096212bc2458929123e17ec2fe85d7029a1564059842d1455053e01f813902f213d4191814e829700fc09c84f502f20c8c0a5814f8c32185c2cf814f112a05d425889290bae05342d585ad1242047448a4175807e0c54239829d02fa05e409c886107da089c30f8161098e05b4194832f1f9203f412e85250e4624040ba85810bfa17b417082dd1f72243a0a7c1790272053c18a414b82fa05e409c8861098e0c542a185550ab6157c48e809b029a052c0e6c895029f0ad418b414b88e6052a0a6c1790f1a0ca425884af1252247c2c485fc829705f40bc886107da089c30f84f902da13ec12e863d09de1c3c36d863f0ad20ebc0618523067a00f41b9891a807f00fc27d832f20f605ec01f88db039a2764239829d04ae05e4491817d111205dc4bf832d02da0cbc11383ed0522053c16d82df029605344e089b10dd600f40258ef513550a460bb816112fd053e0b183ed044e03f418d814f0cb2057c38f41cd84ae00fc0bd88db039a0a441694257807e20940bb897f056e05e419484fb065e187c30d89e313ae3f2c2eb85710a9a3f920e6c03f05c60ae40e6817b11b605e4491817d111205dc4bf82b709f20cb40b6831b04fa19bc34e82991356012c35989d304ae172a14cc03f05c60ae40e6817d11120adc83c829907da275a171c17712fe0bfc169c2b513890ae60bc803f124605dc4bf832905b60b8c4e084211f950a660bd88db02f2248c0bb897f09f205b413e869d1fe2095c4e984b908da058c07e42578b02163c7e584bf0be107360be8889044e41e44eb403f82ee22b40e68137007e11a4239899b133e07d627c832d0b4a172201fc177039a04dc0be887705aa22b4196816d065200fc4a5804b04460a6412b899d0c3e0fb415c82f912ea0ad44cf852503ea1bac06280df01c619544b680bf0d1a16e43938581030209b20fac2990446012c0bb817906520cbc03580710292254c09581f50cda0604347872685730a64111804b06360b4c32c82b884af05f40bb887702da13ec19785710a9e095c4cb80b312c60f9449f82fb13ba41d201fc177039a04dc456803f05220a744ba82b5133d10862c885fc856b13e419685a70b9100fe0e6813702ee0adc01f82fb05f2258c4ba8257133a0ad44d0907708420cb41918282884317fc2988aac856b13d41968329065e0c8c2fd85fd0bae17bc0e286190b5a03da12bc4fb065e15442b8403f839a04dc0be817710ee00fc1138256807f073409b82b502ee0b5415b84f902da3c0439e803f12da10844cf8ff10b02164483e85f1134110860e6813702ee05b415a82d520f22674780873d0e4a0ca421085fd0b02123a01fc16d039a04dc15a82d50d6e19ac45680e3007e04aa210c1cd05aa04dc15b817702f241f44d086570be2160c29c858112da22cc4a942b98292031215ac1770c3e095e83c899c807f05dc0e6813709f60cbc01f861f0ae6267201fc1cd02ee04dc456817d10ee00fc02086310dce01344c680e3048a0b540b681791e020c6c3768681114a24ac12b83331331095e452817d02ee05e427d817b083a12e4088889f02a201ac05d839f144201a4823842112ce290a0e6c8ad065a05f40bb816d02f20ca4197817b11f2219417e82b9126a17f42c082b50b22163c4888111125a0b4414a80eb08da277c169890320f224c411386b70cd6232c0958257007a06040e642d38096088c81e812a856b0ca40bc82b9126a17f40bb88f905fa22b427d832f126615cc49885cf05a60b4415a890712222284481852514fd2286194832f1f71173e0bc817d10ca089c239829d0c3a16040b685ce8bdf0cb4197855b01ee07122e7cf010e4a123e28f85b8857305dc0bc88f905fa22b416b82b912660a74239861b02f205f443284f502da13ec19783230ae624c411383ed1e021c9424785b71482167c24ac5430c31123e0bc832f09f615cc28f8930857317ac27c84f5065a0c8c15c86190c2a171c29585770bd10ae60bb817911f222b42d3811512310ade27a81790646173430a82b70b4e169415c848f115a125409b892f023a246224ac17712ea04644cd448f82ee05ec19485cd0bf605f40b6817909f60cbc4bf888913b6248c46d89d5138a186c25f82e308d2) (ReplayFast.packedGroup 6 0x9d4724498b806209d44c54997849e33ca4c6c1b3005a25e2471c02d11c52616188855f2021260e75e8ec0930309d479140a7840e029a4b5c03102be0ea44b54253840e094a4bfc24f047d25f60af82bb1eb925ee0ef81d492f318bc7d843cb87960ee427e497788aa0f2c1ae49019202090a4bac4990dce1b5478986ee91c73aec471496b840e25aa4b6c02b040a3e624b5cfc504a5259e015863092c719d40a245b5888609e42da84091d221c624a5c2bb1c8124fe13a8e84926b07fc73f493383be3baa498c5b1061a4042226c44d06b5014e0198361025206d4029492d836a06a2495cd8d01b6322a494cd9b01b6323a493c3a5196124960fb8f4892471104377492183be0aec7758ee71ced247e15e81d8923b0d04377491b9966036c70849198daa2f2a03ec1e100f924460f081d691f3057c47c490f89be05a2485c2511b610a46128829091d3222475090288ddb1bb415d88e891db0d7c47649038b9e39ec46d4901828a19dc35548ff88fa12047ea48fd849e1a3247dc44704f213ba326c3ab040e193247cc447024923d601983ab040a057c7ae48ed8172017a474c69903ad238e34c8f3291b709d47d945ab8d4a16ac35548cf9d8618b2466c02f0c61232e13a8e78916711047518888915b10fc1a348a9835e016a452ccdd036a330a450c6ad0e6122560198894913f031c003889e8a9b12642a6489f9faa0c5618a805e90ef21dc02d489d888200cc1a44895888222367549028861f0c3c0b44407893218c437384069113110478645ab9c9a3a442d548779dde04c4242805e81170c0c045486d89a212aa432c1b303622b62430c2330472023a39dc26505da042a393c2ab0b951c7e154847b1dc11c4e0a381428e1711040198ea48ddb00cc75d46bb85ca099235bce8708111ace01984448d470e6427e468f9fee023a346c2bb048119be1c790651ff919ae4df8965022e2332334c4d50265197632e896b022a233a32ec11d0232227232bc3a3186919560bd8179021118f631e8beb0496307a31fc3110c2d18f6126825117bd17e624c837c8bdf3a7c09145ed877e0e3c835838a8baf11fc2e245cf849a3f3a2d6c47b021916ae1a48fe1081916a625284911ffe0e3a2c8c453082d162e24c8e708b130aec7b88e768ad30afc24d8e888ab712a401f4555a0160e3a2a6c67b08150ad623682b4817f05cc05f453180623fe2277c033200505c630e8170898f019c7a544c386ca4022238c8a907150886238822085cf0fbc173414b844e052a15cc21f05710a762a1829c897f05fc82f42cd8a560b32259c4bf1fb103e624080f8839310d419c41c783920cac0e344b1805e40da257c06720b1124e2678ff2892314bc7fd448f806a06a2245c0390e1511ce0349048884b0c4c82e442189063fc21a5c2b11da10d0e1588fe686330c1c810431782fe3b1a18ac2ad02610b9e1f8833685c70c84195828082970fb406086fb02950b86223834685bf11bc29185b685a708a410542b98a8a15a215bc4ff072e0cdc1f8838a856b0394095842505ce19a214ec17702f20cbc1918095040e084c4734299893219f2148c0f50cba000a12bc44107a90826033838c83eb10fc79541cd8a321c4a0bac57d1d9905861e39054829f05f40bb800d001202ba0a5c2270acd03f61d48fbc817f0a7423985f8807f03f42a1814f02f200fc0a5813d02fa05dc09d885d20f223ec1f6861f0f0605b4194817502c202fc230870f04ba12c425788ff11ea17ec2fe85d70b1102fe01f814b027a04ec0ba80fd029e05e40be817710ba41e447d83ed0c3e0adc27c832d02da0ca40e6859f0bfe17ec55688ff09620b5c29c86b90d76254c34e80bf0be216042e588fd0a4a3fbc47188b311d107360bc817709f20cb42e4851f11f905860bc817d02ee217427c832d0a3614642ad85590b92239c05988f311fa027451a8a27145a288c29185251fa103f60bb8179007e052c09e813b02f6223427a832301fa18642d585ad11ee046447540fd82c205e401f814b027a05dc09d80fd11d20ca42fe88ff05ae12c40a7817d10ba41e447d83ed044e187c0bd888d056e13d40b684fb065e0c8c30c861702ea15ec2f486b90de214bc34e86390be614dc29c88f112a60e7c0f6806b032e031402588e281fb052c0bb803f027a04ec0bc83290bfa23fc16b84b1029e05f442e907911f60fb4113861f02f6223427a816d06460a5430c859f02ea1aec07e80bf05f23fbc47582b511f905d60bc817702f605d44464161829e05e401f814b027a05f40bb813b10ba41e447d83ed0c3e05ec44682b702da16040b088ff09620b5c2f8873b04ba05d6234847311ee07d447e4161807e052c09e813b02f205dc19485fb0aee1e0c2eb850a829f00fc0a5813d02f205dc09d878309ea0c8c26184930922131447b88f3039a05e401f814b027604f40bb84c511e61e0c1948559029e0b5c16888ff11d2162c2fe414f829600fc09e813b02ee05e426288f30abe239c17d854302f6223426188f703ea23f414e84e502fa217483c88fb07da089c30f82b709f205b427d8a410636148c32c866f11de0d2c1b98257007a2a5c062812b0686006453b814da0d21b220a5c17d02ee13ec197814b10da058401f8315029a22540bb8179029623b425984f502da13ec197832302ea053c2b886191302167c28f8fc8829f)))) (q (q (ReplayFast.packedGroup 6 0x13ec1e9809703b641ec24484ed0576289204bc1db02fa05dc0bc8097074a299c79981fd0d32398c04f886910be031409c837c818b076c1c89041142201dc471409f9e661a6473181fd074a05dc0bc809b11ce027c1be839100e6414a04fc48920f5025e0ed809f01fa08f47328f5906f63f5c16a82fb03fa07ec04b86cd0d9e299c72680c500da189a062c17702f60bdc7f189e102fa05dc0b6817b06be01341f589ef018a018c32c819706360a544b4423d81fa05ec0bb82f703b60e4482080731416284401a8f3303fa1a4c7268e43068a234c24740fd82ee05e4486809911e5027e0ed817d02ee05e4440887310c607f404f8a6701fa0e448208a0b00ee0cdc1af81638d823f8a07ec1371cc903de27a84fb003e0f44828832f064608340ed817d02f20ca40f8808d072203dc5488a9f20ee28c207bc4f509f60f4407b80fd20f2289a07bc17702f62a245348a290756081c47188c912c20454835401fa0fe17942bf801f0a3614ac7d0401f865a0c8c1408329058600fc244832f03e201ac07b833d211206040ed817d02ee05e427d817b153e29cc54085711dd60aec01882750d321a5c44188d112de24544e38e631d7639cc1f6804102be058c11e837f003e1b7243fc9b510fe026c4ae508b836a2a6a454ca231332289224aca2103fe07543498e430d3205f40bd80311e32402445489e681ef41fc24a832d06460a0407b84530bc93e867d090888bcb13d484540f78af6147484484f9065a16c42e580f70bca178c01f4495864613d424a509189f213ec1b949a382fa05ec46488810096268a4b8c15f114f05dc4538970a11f0e8c1d48a26a11b41fc27a857f2117129c83d507f89ea12ac83f508986520cbc0f65087865a0cbc0e2904a94a706e40da8a52941328242888a14a10b283415d8962a107129483a508183fa123a83fc03f06520c8c164507d89120acc01f507b86520c8c83a5079a0ee28c451181ff07463d6283bc3a501fa3d640fe8a72a0eb0b0c01f506b8002391a82fc4331f3e13f2219c43309f94176157905b845e072a7d2c0371f491cd61568734a0b3407c2e4504f88fe105a607c47b0902105a082c4810209301e6048c0f0746301a744c1970b3904c615481010261296e52d8e891b81296e24c849d1ba90d8e19f8362875f0cfc1d74a1780ce00420ddc1bb0d221c92503ca0714b6077450b50498ede0042503c1df03c2281a3cfc79f00211a7e04281588b731a7c2dc504787f60cda11cc401047106fe0df819a952f00b454b903d805a3aea81bc435021940a68148f0f111140861af81c8a0230064311500b85761012804c1ff0351400e15d86e98d321aac7758191832209022d0c6e91c86393401a843f04ee16847c74fff9ee23bb27fec19f033609140d786e282130564084466b8cba19aa6b0c4d309f904160828130834b069424e849b19f135366bc849d1aa52ab65568d61093a3532556c49b15593fee1c084aa8dff1b3437f854a921f02b448780b0847308e406a4ff98af2001c7ed84169fef15e420c4ff5847e1a9472682e09fe7120c2e24ff18aee16742cb8483055617227f7c579085a105a7f3c4750cdd3f9623a84cf09f93f6e7ed83389fc34194312838e9fbb402c457838e9fb70cec80584189fb31fdc3fd833f0ff93f560fe82051ab53f2e3f687cb0a721fc27e4c26103393f161228fc39fb614c27dec51d1a2d0e261f8838880a7005402942b589720ad22aac0690aa916a629785a89f73416c19d4977807625da15cc3e305713ece01d8fa49ebb07f45fe4955807601a44aa4f4b855209927a4c1fd131518de0fe863693bb06d4298495592aa2772795c3bf0ce535be13a8d6e9da309d401984410c5219f47688940930300c44c049dd80d20f0401d89dc8e130f043844f1384ee3d1a786c0351381070612d81c091bf1b143648e731d6a3e2c46f8e9c9deb0aec76345e18bc20e3a76ec27f1e8d3b46331813d02491ade21f86b708121b7c3738e430d5a237c7c54ecd84ea08fc46f82429d8f00d40ff81d291bf091411d819d035e3a3235bc43f0d6e3a720e9c8df048a090435286a71c86392c0e981a891bf06740cf81af03b6237c0d44ea988ea16c2385c3a30e15095e1d182569d4b19ec4914ea38a5a0732396c6290bd739cc39682410bd6174a750c279209d3a2624d8dcc91431a247d845d591421752743c2bb12813a1622182790c5219f43318e73024a04f47ce4e79801e3d7a73bc2051fa539763178e848847108c74b4e4984ee3a12720c0250252048a6aac2bf14723a1c74e49a9804e26a20a2c15f028932ce24c8edd0bf125060188275128132c610281d8926b00c413a893493070af44a04935857a24d22adc02d057a260a163c32306520b1c2ad4aad8932355254bc689035529061608ec093c714ac72e49df84ea09e46af49db8056057c4ed862893bb0d642aa835c92c700ac0af89630c51276e331812493af0af4586438989e60fdc2548388938318a475d89c0933f07fc75d86890d32275a45cc52f1171155623983c10aaa40ba138c26104e20c5a370c6e1133e1b9a138c19d03b606bc13849d983fe275e0ea8f2d0351275624e837c938b3fa42cc49c19ce61a6478549bf82be18aa4d8c25f033d26862ce859705563fd22f6c52d0bd9267e725899d8d5a3c2a2f5c5eb048a16724ccc0310576) (q (ReplayFast.packedGroup 6 0x28f4510806311ee103c2e583a1074a0eac52290551499172e52184ef04ea28fa031c643148610e4223833f14a2018c2be8305083515ee0be817702f221bc03688ee80c705f40bb817911e601b4439404982f605f437b84f909ea116447b887102f605f437b8063129a172c32a404582fa05ec50189e50c861bdc2bd404182ee05ec0248041008a228a2bdc323065a0ca41978a1309f213d422c8a110882255a03bc17f09f622e41cf406f89f205f40bb817909f60064009806f066601dc2bd837310ba190c51f886b1479217642e887194861104523485d82f205ec0858111000e412c2e5c1970002172c2208a6b128a29f22e5c00114ce251453c457b887213e4196817d02f205ec37b89e90c8604444fb826108860b1c2e589ff0af63b2203bc32d06460a02037c17d02ee05e403b885d00de23c203bc17d02ee01dc036887092bb23dc009801902fe13e427a817d02f6257437b835113d2190c24a845a92bb0d7c00084f909ea11643218a3f148628f413a8347200204924abc32d02ee0c8c5068281141609d44b948f782fa05dc0bc887500da23da4a6c17d02f6001c02e48eb82fa05dc01b80ac90d709d4475806d10d5251613a8ffc8177077405d4867803e410a09fc02b0c5219d409f409382fa05e400f809282832514433413f82be04fc83e8140928b05f40bb8179128a23c40388870928b05f40bb817900f201d442e4943893a258a49cc06920552396221867c90cf05f40bb817912ae23940398866921b3aec72748f5806200cc53341418056057c0a048dd858229da46bc3a112bd22160bc817b0c623aec37386ab0816221412048d3a10a2802464ca0d1436280450882bb11e922ee0fe87ca90b7007c19783230a56216c108489b885a3fda321c0db0c850c6e0be81790635215e0be817701da25c40af885f013a21aa024c17d02ee05ec437804910ad09b61968177065205ec1368a8314aa28fc128866a912b18bc0d440fd81fa29d2441d0071415220601a862f091d21fe1d48f2690fb0774732487b94860524508486390c6294c537487982fa05dc431887b03fa21e404d893890f705f40bb89a310fa02644a248638362269242fc17d02ee21fa42dc065208503160628ec08dbb0ca419190828427289c53384f502fa05dc27d832f06462a4410983d9040e21fa11ec23d14d11b060fe8f7a8cb30934527464382f205ec217810a8abb3dc44bf455789f62532276ca490a1a292a24ac2c71172179218dc27b0bc90bee1d18eb6853b299c54884f502fa05e427d832f0646289c1ec8213040e0a7442f809b12190bde7b88240858f13d416342958b9616c2070c441088e2a9a04fc4f509f60f4c0bb816d11ba273408a8994812f190c311401f812e2994534801f14ce0a5451183a520f6122415d89be812f0cb41918281013e0bdc844801f012e00c400281db065a05f4197817b01c206740d781cb00ba0d7c17d827503561a147258eea85f729e47e88a8685ef42240fdc17f059a41fa076c27504fe2a1a070c0e1000a076c0be817b048a065c02d81fb01da290c4f98a8d05ab00544ee40ed84ea05ec002817d00b603b44f480f713ce01944f280190dd903b613a80ec83f713e427d837302f629e44f88a7f147e0d840da898681c3002c00281db09f205f427d817b0caa09140cb805b20160dcc53c89f114fe0d840da88bb10b5027e19683230502038401880970016007c0ed81fb013e1954122900a852b025c194832f128507ee53c84f502fa05dc27d832f06460f441068a81016607fc84781fa81db26040be817b01da21ec02088b681db05f40bd804700862162070c0970016001400f908914f609d407681970caa038452240ed95362a2427c817d09f605ec02d89f506e60d8442d40e184ea2a240bb817902f606740d780e10a6210e444780ed0cd508f61d28a2281c30cb40be832f02f606bc0e590450c75027e04b801f03b605f40bb84f509f60f441978323041a02cc002809f02da00ac07081fb03fa081453941fb82ee05ec0ea88c912c21a4c7268117069103861978323041a05e40bd8a91040a290c48688c901c225b20b6c16d1512423c548416d874a0eac54f40f79e6603167228f46813f05f40bb84f509f60f441978323041a02cc51184951461025e07b81db012e299483f852b0bca0aec775857f0d2e3e8473985191f3a29d204bc01f012e076c6b78a78812f031483d8097006e007c04f80f709f213d419684fb065e0c8c83f84a70a5615fc7d0851903960dcc2e4828908be05b40fd817b088e09fc46b89a71396273c028852913f507ee15d8a8682db12240ed8329065e13b41c8904103e103f613a8a86818b025c07b817d02ee0ca419180ad015e15742ab907509ea41fc253857f1f41027e04b801f02fa05dc5448a69013e07dc05980ad074200dc4fa800702f205ec0628a450216107444a842f1531031600380351e3e0054364895f113a10e454c8fef1542144c54e409f803e2a24534809f0d26390c71e827514f5027e0ed81d4812f025c5148a6903fa076c0ea8097145229a40fe801f151200bc19182d30d2639347218f47091e06bc04f908b13e9027e0be817702f6018c1af83470232047444d4097803e13d427d83d306460b4c8448097013e0e445168329064641d427a84a71ec6143c519409fa112007c19182d309ea) (ReplayFast.packedGroup 6 0x52409f401f8226190c0208157006618a432f86231c9a0114031842d083a007c07a82e106be155a07aca1f01ea2ac20f9c447154215ac51940f58082294414880f51276298a0abc063022610b40248a930092143c546411380c61074024804509f213d422f804102ee05ec2538157152a2a2c5448443080e126447081131335055e02280e1006613d4253803f0566010475d86230c521a647268e8f02ae1024019804102fa05dc4af83a10ad628ac7bb80b282af102454c4063808a13e427a804908be018c04f817d02f2055c54a8a8b1512284422184991e06222c039892e82af0114020803301c2188c72680ed806638fa04fc57f082501be024804110f604fc51340638092011427c84f508be161c27d895b094d0126194832320ea13d402480630956129c2bf806f1db207ea037c4f500c6129c3218323008a0cb4142817b02fa1bdc197817f001a027c0ab801f2086084444180ed0f69018e024806309ea13e402284a508b607ec28d83bf1e56001400485e10a15018e191804509ea1852024c323008a0cb4142817b02fa1bdc0bc804904f611cc1c2852f0a5a0e0c10782c70676190c249806f10ae018a024c323008a0cb414284f502ee0ca427d817b0956129c2958643003e07cc1cf833b1ec6124c133819f0cd609b4024824b0cb107ce00f852b06460114196828509ea13ec821806510b60f5c0f9806f01da07f442f421190c627ec4f581b313dd07ee19184f5008a18620f9c17d02ee0cbc191820d016607cc511416d8b163abc2a6414f865a05f40bc8329065e0c8c54c827b142505060208eba80ef19d40a1406386460ca4164832d02f20cbc0bd8a0b135a27bc80388dd02522242024c32f09f615cc196817906520c8c52e8a5914be29841a785dd0aca093c0a48912808b0cb40be817906460a04022827b0092190c2be80630a3214b42858e67013e01dc43d84531e5501de19783230282082c03b4141878e053a03bc04100660ca419182c3007e18c4364800d0a5a05f40bb84fb065e02b403b85730ac1027e0bb817902f61e2c3b081150f0501de19e83a1060a3ab2031c049008a13d419186dd0c2d0126022832d06460a0402084f909ea0ca427d832f058e0b0c01f85ff041a012419e845900c601bc1ec897107562a945398ed11501018e0be8177016601a4475838121220cda024c045009211cc53c8a911332299a024c32f065205e40be804504f605b4037804900c6147424a817f03d6057c0a04063865a0c8c1408a79207e084a024c06f005605e40be804504f605b41948323058600fc2448041065e07c4024806314ca29ac15d888480c70cbc191820d02fa05dc0bc815f03fa21a4473807112a10126194817902fa011413d832f03e20c8c161803f070205b410682c7065a05ec02486f70a3a125403b8157013e018a0b6c32906460b0c01f84890082234a04fc32f064608340a49007144221e44f4406382f21e343c381cf0f110126464829d0292290a022c5e5065a0c8c14084f5065215f4161907f007e012419d833907220d7c022851d08a6161c03185e3001e11aa022c32906460b0c01f8489008223d431886c90daa011421c834706fa2a22022d07f065a0c8c14084f502fa05dc27d832f0bfe08341e880b3008a01be4548a3080930ca419182c3007e41fc2be832d050213d40be817709f60cbc21680b50bfe083403183d101660122031c4f9065a147414a40498c86010447a8ebb0d560cb41918281085a02d40228a2314422894519827512fd01160b684f509f60f5c0bd88a7013e047408b88d48083011402089f9000a01bc0318643009101be022908680c7011403189eb003a27a2031c045065a0ca41978323002e00541a74045808205e40be827b01260e44000817b003e066c82181af000a019484680490c86018c5108a29002a279c37b805d144e288c1af8fd11d6e28d41d180451461018e020817902fa09ec00f904300ca13d427d832f064601bc0fd820b00c60f5c0f941fb82fa05e413d908d09ea13ec1978323008a0f5c10881f382ee29a453983a902be08144b0406f809201040be817904f6007c821908d00ca00140cd84f502ee13ec1978323041601bc02283d703fa07cc0b68a0e83e70cb4197851d08a63c841ad406f865e0c8c020817902fa09ec00f904300ca082c0cd81af01260e4400084f5065a13ec144806307ae07f40d4885f0d1209fc7318aa3155e01b61d4837a80c70124020817d02f209ec00f90430016423483f8005033605fc04984f909ea0cb4197817b0a56142c28d81cb08be3eb402e40498636010603181f300320124020806f12b901260fd81f300c601b402441fb83e6006432184ec83e7286450a40639412006c52c850d14b9012600c801313d205ec0be86f7148613e427a832d0646291c22c844100920a04031406d89f213d4196817d02ee05e4191817b0c8607cc142845b00d907ce321817f09f213d4196817d02ee05e4191817b092a1474140845900db01240318117111e01b442c406382fa05e448b806d110d01260be817702f205ec08e889300da07ca022c17f0a32142c29681fa8083010419c841d02fe011402489fb13d2190c21a89f713e227f42da89ff00c627cc28e849480c713e427a833d0882116447b40498af60ce419b817d02f61bdc4a6805d000a00dc02486431486))) (q (q (ReplayFast.packedGroup 6 0x60c26c87750eda00240bf850306ba1de41b98771067e33d413c8cd6872b0e5419b461b8a222cda2fac7b502321f022d4c5a9102204543d345a9822e04643ce445d81d6038c3c84395810a170c004850307fe05ce09f837309b20d72042c5bf0b86160400482af05560a9415883250656016c03083ff027e1304042858f0b52122c199842d086a117426e8173072a213c08c8780872b0024030832506560b7430d81190ee61dd425d83df0c4a19542fa83950dae1ce232ac17f0a6e150477b81ed118918960bf806b03d6056c3b380790ec1186e0bf8325065620fc41b84bb07be186c2fa87390dae0e5403581eb02b61f5c03c87928c3705fc192832b0a6e150477b81ed136505ce0bf876d10162064408880d02e612ec1ef861b05ba11a435c869d0bea14dc2a08ef703da26ba2d4c00900c21dac3f98369085a117425cc1190ff902162e182b1055e16fc15582a5010a0cea15ac76503421da2041c7cf01061e2a042c00f021a0024030805b07fe04fc2d4803d0b0205fc1468325065602140f5815b06d2189422e865509720ad43c581190f2512e60bf876b0ece1de42a6818318e6110c63440858012018402d83ff027e1604146806b010e02142d4800900c200f41b4862508ba12e432ac80f0eee046442344b989721e2c3c981190ec112e625c82b50ed61d9c2a681830d6918963df8765056a1e122bdc57b09e613c40a0457b89c2002400685cb016e07dc3128503001213641ae85cb001a05fc6728d890caa138405780350ad615ec5e180c7165d1956004800d03ee194e27080b68c8704743cf46298a2a36ca2e5c4d90b95189613a8f788bdb09d43ef45cb8b96142400780090a060d7461681fd0bda1f9c1d48de70c0a134c6f5841b0fd6125c6e945ed8b96140c004835d185a3624107828704ea17b426a815f0f3917b6284800f0836204c6e984970c0a37aa2e5c4d90a12003c2f683a509a6106c42084991b420a1c2e545ed82fe30042f68c450b5210b428b8c5c8bdb30841438275088220422dcc509001e16e22f2c2c906711786284800f0856105a2eec24b0dc5172e13a880c8b77204419f88088b7311f423b84168b6f002428185b586b63e6c26b83b7027d16a6284800f082e133c20c45878a12003c0048503089e0d74268841a8af706c400b88808ad7077400d8f988aaf05fc01e804b0aad0fa61f484bb018217cc34e86528aaf071c3d9454d81e203ac3b044fd8f8a1f1c29187b8897f093c66f44a1858205fc25041e383c60e4c25f41438d3219dc0a1429788de0a5c2dd85830b7113ee1938325038908ce179817f046607b227cc4f90496242a27ccc91049a32ea27ac49d09db0b0441244c784a20b043fa44c383ba2eb208fc031023d129e189816889430aec673449585760b046da448f80e201cc3e9447382fe07ba238c2c3209110ce0bf83270656098a203cb1516c209dc59343d9853614942db4227844e030a1e5c3270656099a1c0c2a91ddd0d3e06d842f003d0d360168e5502be3b5a0d6c031035a3b0c09243478d4a1b7c78d433187521bfc1bf432f858207fc34d42f585ea0c0a196c32d15f62c241278ae0865b0cb4596825115c90cb6126824b15e50ca65af8b03049a2c9a191c86d08350c6e2bc842d003f007c20b430586760ce41c88fbe85c33acc247401f803e3f6a164c01f08650b1e00f8f3e8567007c82f429d803e3f9a14ac01f1fc10a4600f866e8513007c7fc4285803e358213dc01f1fc909ce00f8fdc84db007c1e5423d803e16a2118c01f0d45088600f85ec8427007c8364211803e131a0f3c01f03cd07ee00f903a83e7007c7dc417d803e130a0bdc01f08e105e600f8f6882ef007c7a04163803e3dba0b0c01f0941055e00f88c2829f007c457412d803e04b20a0c01f0c4904fe00f84fc8227007c19840fd803e03d41c5838f06663f941aa40f586ca03b61cb833681c3007c01d806906ae3f941c740b38c5a3f1c72a409380d20582037c0870461018e1d2802f02c5012613487f4808b0d3419b40419d7600fe3558f9c803f13d419180450c2a007c02280490082018c36e803f154e2a54220803302821a6446b817902fa09ec50f8177016607dc4c98aaa807f011400f80630dba05e40be827b008205dc01f80e1006605044af86890d320e8405981f71caa282c4c98a70807f012400f86dd1516110c47a8a8b02f205f413d8a110082050433e8699091200fc1598911151d018e02284f909ea012422f801f02f205f413d80ed00c6024c015804100de190c07a409382be00ac0bc817d04f60dd4020817702f62334223813f0dce257c22289db11560e84139809301fa05240728409029d03f60bb817d10ea05ec4558329065e08840f8895880c703b40bc817d003e09ec022804900822a54031864301c203f44ed40f595163a1453c40ed803e011427c84f50092117c0208a27146a00cc22386230c52257c7268e8f0742024c5158409083a111c07640938a5e403c252800b071d007e02280490082007c049839101ea044c5138a29146a28bc01984470c621acc2c586c906be28ac78a851303e5044e02480450082259c36a811315462a5409dc3a506f5044e020802b0092188c1008ebb0d5604fc4b386d50d92044c544837d02763e7453c4113805623e425b827f047903d6032886680c7010450f8a3514a2) (ReplayFast.packedGroup 6 0x1d0402784710ee112e6025901f027e0b1401e812b00de0024281867708e317141b983e588aa0d72162c32b009600f406b83e5025601bc0bf8503055e0a941588325063e05cc162847100a2195411d869a88e3003c004800d064a0c7c238876c87cb00f4025812b00de140c15582b106561dac2ab80510e9a1fdc06b8483027e0b1624185c512ee0dca025c12b05560ac4162804b0ed6155c028874d07fe1fda162c2b105560abc15a83e50ed60a943f984f700de17142d284b8856b002402d83ff00c1012e15a84e707fe0ac415282af0256130427b806f001e0024006817f064a0c7c2e281730bfe08ec162875100964122273c2b505620a94157812b098213dc037817f064a0c7c2e28173047613a402884e7103513a60078009001a4124273c5ff05890ad615882a5055e04ac260806f02fe0cac18f820d056a138c27384e909d61da43b88545009e1df4200874089d7014433b87e30802151441844e98eea014441544e782fe138c004800d07fe02c4273876900961d2a273c20509cb2fbc28b8c1089c735940dc8cce898b027460344c18eda195402583ff0e9d0ad615a81a100a2012c3f183ff0e950f96095806f02fe0a94195831f0982083418c817f074e0f9433544c1854a05fc03783a709ee04ac192831f0b8a0ca433585ff036609d4162865f100d0e9e1d38b0e87cb07fc2f643a79636093457c4319960e0c64595436187fe0cda18cc24d16c90be609f822387f20ff419b412b855e0ac43b282a5025616942fa412ba03e01bc2e24085809a1ee2037c06f0b860a9415882e7010902f613c82751639021609f84df09ae02143b68763023a1de2042c13f09ae137c2d4406f8b7e170c28480090a060abc155831f00de130409f80850f7a132426287c10f8618542ec859d081e3d5422b40858b8601bc260813f09d613a427185bf0b021424004850305560a94146831f010a1fcc3fd84c9098a1ff43ff8615063217642e687f50b3a201417c82d7081e17c422b873d06b23c041ff82230e99021618f828d05620a9415582af0b0216fc042806f017a170c260813f064a0f94095866b101a08ec161881e8257021415282af0b7e01bc2e184c1027e0c7c14682b10556160405e83e50cd6139c272800d0a0e05fc192832b098a18941ff83f706c21ae41c5822301be1bac095806b0cda07ac31c80c3012a0e9c04e8585072a2bfa312c06f098a132415282af0b7e170c260813f063e0a3415882ab0b02021405e83e5001e002428183590cde40dc312466f8a12204c408861508ae1764207859c87cb05fc028804b02e606dc262836107fe1954417823b0632206a1b0c74f0eb608ec18c8750836f20ac1ff875682e722940d881b91a6502f627584e909c613040078009001a05fc3b6876b0eca1dd4262877b0c2a0c642ec85cd20921e0411d82f905a219ac2f888a50e7a06dc780406f82fe0ac4192832b017a01bc1f2415b809e1dc2037c2b1017a01bc3a081730ee60abc3b282ab0ed60a943b680850b7e1424004817f0a06060c0ad859d06660d643b8804f0cde0d820adc2af056202f43b282ab0ed6060c0ed806f0e82003c00683250b1e04343bb808b02b51896351866a896b31840da8c6a82b705fc0ad87610a9a01c45bc417385620abc3b282ab0ed6003c006817f064a0cac1c881730b1e04343bb862508da1d9c047818302b615345bc446d82fe07b20b9c74102fe0c94195878102e60f960f6876682e70e44006817f03b6060c03a8541011e2e7205ec06f010a16fc2e1817f055e0aac15282b1064a0cac35a86d70f6a1ecc3de874707ca1b740f587af05b205cc3dd8075017a163c3e48541175a2efc13b8bd8817b1ecc007810d0f7e056c23680eb096a1e1450280bc82e7002428183f702e51b7615786d700de0a943da86b5010a170c00485030dba1eec1fb813f06e60d7426d81150f291b76006817f064a0cac1c886fe8daf1b5c35a806f010a170c006817f05560a94192832b063e012c3a786dd0dee1bfe0f6808e8def1d3c004850307ee04fc1b9835d09b604543a246dd8e9a05fc0f587490306229411d82c30ea11b5e35a800f05560ac481b86b9810a16fc2e182af05560a9436b858f0d721ed43d987bf0d4603ac57246b982fe19ac35c86a30dba203c0758aed03662b8235cc66b0fe61ae413c8b1c8daf14242ce842d02fe1b5c3da87b3080e1a8c2888afa8d4705fc36e82770d462c2a36ec17f15f2092c57146d782fe19ac36e83730dae13cc58e8b1115f22b8c5898457049610fc3fe46dd8012140c1ae8f550cb119ae0bf866a8d6b01bc04285bf001205fc28182af05560a941ac8339086a3c5436e88090f7219dc35a84070dae1b8e0d98afa8dbb1b74028804d0e8d1b76281800906b21ad436b83610a222c9a36bc17f0d721b5c351824b0f6a06cc57646d795c22bf45858b03160209dc21f85a1068d1ae60bf87f30f66101c13b81b316151ad60bf8af90a222c52351c24b04ee2bd234ec1b315c519ae3358afa8d370b0c40d4677809601443a94471847611c21b0c17f15f6335c1b08cdc8cdf2c2c13b8af88cd72c3c0d98b268cbf05fc4eb8afa872b1ec40c187ca80df170c1ca83fb027e138403746558f6a0144404406f810a170c1ca83fb05620a942df865905560abc03785a90ca9196626c813e8cab04fc3b587650ece)) (q (ReplayFast.packedGroup 6 0x140c09c82d101be180430185ff050220442d881150ef2121c158813f10e6002400682fd1a6e0d0c10687e9040a30141d3c0cd01590d0e69b8009001a034409880ad0fd2081460242fd8f4e04543bc8009001a0bf410687e9034207f40ff87c10e66307217ec009001a034409887e9015a07f4131c1ff183904c60688009001a083c115871100bd037e09c85cd05fa21342c085d910460a1c40887a70a1204543bc83a7090e0d0c2c180df0b3a04c413145838f4e0a1c439881085fb0b4409c82fd0bb2160217ec5b3050e20444118509109e0bf43fe85990476160a17ec7a70b66208c0838263826e1e4a083c50902fe0bb4131810704c90b462c7877905a21ff414f85a885a3163c3bc804b109a1874195831f0f4e04e441182fd05a2164c14382a10b3e17fc3e0820d0fd2086c05f85250a52212c80b882c8b27163c2d487788b1f012c42681391046142428182a3055220442d887fd047616042ec884f0b32160e2c18d3904fe36f22c0c8230f4e04f442441398f4e0c1c2f3884902720b0c1748792896712cc125824d193d12ce4cb8c6484ab09fc69740df81be16042c785930206213c3fe8793051e0b7412a84b290f7122472f4879a08e02ba43acebb200521ce08e82bb104521c6143880690df16a43b1454187660ed410744f98a76150442944bf82fe13e463684bf1a391aee0bf86ba90d70eec09f47eb8c3e1874428469d8a222dc225ac69d0fd612d2434c099189505760ae84390b5204743b64867899e04fa431c44304fe204242fcd5f0b9637d242ec5111b9d216e28e845306a921661b883390902017242bc49920c513862708416869b081c1a645d58baa3e72423c52f094a0e1a1d8cb6b03c22fea095c453077a0ec428e813f025611fc1ad80070be121062be841a8847126c2118a38820b0aa4082483f80763e6a41bc03700ca031c487482f83fa3ccc0168a56905700a40098eba835709dc0d542c9877a05f41644813977e203e2868bbc861f02bc18780b08fff002c18d47f7802e3c923f5c1b1037231f23ebc33f013630b2039c4a9070d01360268072846f08dc0e2469d95da1a7457045d78b1e175a271c7c709c62c623e3c1b103662d723dfcc6b0a1e31c23dcc50d19f51e460ab84a311611e1627984f708b11e0e0a783368f0314bc1c3477b87223ab23bac397027d17167f990570b89194e2978a1d206a3a6c1f886528ee7134426a80b68ecf098418b8fc920ba166a3b0c06904791d6e20d8741889e04fa39ec68f01191cee280859a87cb14741f2471f86ca04fa388c3f107fe02ba387c3b507151bfe21783388df715fc1a7438d80ce0e6c1c6428980ce0a222fac0391f5e17d41ac46f787f61c72375c0270bb91b7621f84088daf122449346b985763ae235ac4cf09551a8e15e84048d372ce42898b3c8d231b1c731872884f70d747aa827a8d0308a40f6416b89aa05aa33bc06913a119be26883ef027d19b626b81768cd711fc754465f883a0e4465946538a5e084c19984a30719189618e8327041500fe78c803e8beb135c16444b7896e2a147ce45f18afa105c225813e8bdb3d4c1d589911fc5171e14f8283063a09922e0c2771351164615681ca8ae70fdc1b942c9866e0ce41f782c88acf1cec0864557864e0cac13244eb81960232274c42f0b21139e7d3810a89c31c7c085429d853a1062264c47b0215130606680ae897b0d74833814087d7129420c4169862605a21f0c3eb075d09f61f0827c837714940dd83d889730c4430a40e384ee3c8a039c07301c62ad2230c4610df6089a238c2af02250fb6737837a87cf08dc80b43af8132087406142b18562121c770416989c205a21d3c4870562171a16dc2db074e22fc08e88b6874f045408b89a685b7252444b811912790b161f3856684fb13241d7422787da089a0f2c1e519de07845ca41e583be07745e4408184fa02040f242a5884e04fa13dce9b04f612ba144c52d044b0e6c0bd41bd874607fc75c415b84fe111c09140bd885a0a22025c04b09ba02f2095c48302430fc409f40bd8096407c173813e810719dc0ad874080df09e4090404f817a19aa025c12b0096013c04181bd0cd601bc09f85c1017901be027812b037a19ac041804b00de00240bf850305560ac4278847106b209d41d38b110ed63f6408a84db0f3506f6041804b025601bc00482af05560ac403084831fe604fc192832b063e08940de876b022a04643cd84db0ff906f6305820d02fe06f415282c503420814602824d18210b160bf81ed07290a960bf82a51996143c66842a58a12003c006850702fe068430084d909a60e3c3f5841b034906f60a88ccf04ea33820a8c151036638a41268da682a305446ba4083809e012c037800902fe0abc15582a505620cac18f87f3101a020c1d3806109063fcc09f81bd102a182c10687df0a8a35d46678151849a34da041c2b1054a1db440682ab009e012c095806f001205fc157828d064a0cac18f815100b601842418ff3027e06f440a860b041a1f7c04181b3044a15147ae422586560c7c305820d0012003432941bd865615ca0a8c2a505561fcc027812b00de05fc19481b30a1e2c22041c17f0fe620543ef822505721c3c38886810d2206f40c187cf03d6021c035808310160b6c07184bd02a1013e025812b00de002428182b1007a407c09f82c50972) (ReplayFast.packedGroup 6 0x11b61ec84698012017c00680ad07e6119c3d887c50a8a1ef2233c21507c1119626c80be88c702fc1fb865888bb03443d2875701321f9a1f9c0d1040a1f9a10dcc5b0a2e2ff20a8c17f0ff6086c0a88d12837305fc0dc43e185a22b621ecc00900be05fc1ec821509c6344a1ecc009001a02b43ca87470f6213f443443bb89ee0dac22c43af8a2a358a076c31320e202fa05ac0ed01690d8e1f983f907150b5e0259012859f205c2948808834305fc0f78b75034222ec5d742c582fe2e742888bce8573169430c42b58966361c44c8cd6817f05a405f40859aee172c705408381061d1c0428764853f143c694428d8496348a13ecd690a1e35ea124c511158508de2a6845d0eed08b60bf8f4a8373138c0dc8ccf036a344a10ec17f1df906860bf8b9f03be2f5a038c07103421f4a10dc8450a4a210a10ac21510a2149c41942158a4a14a441841b982fe2c1c3e38b18834301c40d0878680e3085403881b8842b1d0c03a878e838705fc50341bb842a210c40a8827100208ec81141b983421d520aec4f902b9068624780790e91052e03a853b02950596004817f055a01740e3415d8fb214dc3ed413982fe1d643a487570ea60cfc0f241318a5235a2061c3bb001200342838503016210042b040bf82ca13dc05f804b0186172206fc009001a05fc11581c30982082a068c0d10f3202743a240d18142026c3a540c3817e169c2ff86030096140c004816520ce037c0bf815d056200f4098813901a2016402b823703421e643d087450f52030c3d28545067e027461540c3843a0f740078009001a141c2e683ef042a1e8c83285d90bce1eb43cf84bb0a6e0b5c2f987390c721ac40618205058906861ee800d0a0e05bc265811d0fbe2054404874f0c3e119404c83e10ca218e436d86f1034220341f782151016419425d85d9103106862a2827c81a304e401e83dd001214fc06881a1023a1f7c40a81b900be20241fa84650a4e20341b186af057106e6006850702fe0ffc1f883f70e9e20341c580990a8a118460381b317f9068600685070f3a1e640d081b907fe0fc41fb87450f4a0e2c26241b98f521e8429382fd18150346004840107fa017a05fc2490a0600240b2906701be142423180d10c0617fc2d8820f05020a84146829f0546163c15a81b9022e11a43ca80bf07e610041fe87a501061d143d0833f013a2b520dcc2b50eca1dfc2338223017d034623182490a0600240b2906709ee037c143815d01a20ab4770805900ae06e408e88090e9e06ec1f987d7101906ee404881702fe20540e28523045635a462781fd0fbd06e63ce87ab0f4206e43d48523045a35a20dcc17f046d0346143853f037200f4068879d0f560a4c23382cf0f32068410d81bb1ad21ea429483fd0f410b3e1498311041e082c2a882170f5214940dd822d84ea36aa068c03d023a205c233846d01a21f7c188820f04163ea42a18551045a203440a874f0a4a026c23040d1853600f4279800903ee086c1d782cf01a21864190902d102a14940dd81fd189d034600485070a06181c089856d01a215841f8805e875f086c180829b0c3a05bc1ee86211e0218e439283af07b21d3c200881488db05fc19583250552161423641b9850e14fc27b817f1dc20cac19282a90b0a06e408e846d8fbe1fcc23687cf0306334c0fe8c00837305fc3ce8799009e068466981b91ad1118e004816509e6003438882550622118a29fc7b5023a1e52231c463077621e2231c5090a06186410682e30b610956004800d015a0fd405b42498b3e140c004816520ce037c284800f050e09247b084170bce057422384630b02095429f458184f214fe3ce8807026e1e2a231c10306060c9472b42498b3e0a1c281800902ca419c06f857b04fe09221d3c22d041509263ce85030012059483380df001a218c2238249066e1c441ff83f1184a1d3c04d880c84930e5c6e0853f1ba1059623183a702ca09222bdc5811a9211046af42498012140c1d3835b001e037c284800d0a0e04fc0a0860109a61824302841b052a15c405b82490af6160622184471a7d15ee2c0885e849300340a08009027e18243028571016e141c2698295001e142420d86010a060e9c1ad80df049215ec42f84411b9509260a0824904fe1e74406800d0282002409f86090c0a15c405b850709a60a5400785090836140c1d3835b0492037c811827710121f7c19f80a110c630921d3c4630012092406f800d0a0e140c24283a7097a04fc0a0860109a6182430282950ae202dc2c1879d101a1f7c0508c070b26218c2238c248b2715ec61d4583823a1e94811827504f2277c2c0c4411a9115c6004800d041a083c11680ae88c7037c124815c874f003c7b085b902c105760ae886e8493037c18683a706560a3402582a1053e0a8c143859f0c0217fc09f820d08c600242b88581017e0dc403040bf82fe160c27189ed0fd6163c10d81ff0406164c08b87ab0f361ea42928d33049202fa2c9c7eb0ed61dfc3be852507b234cc39282491e01163e3cc81170ed1160e0bf858f022e1eac3cc85830f51163e0bf877f0efa1da42c1c5251efa344a2c0c795022e1d921d3c30d05010d0e463813e85a305fc16881b503722fba17ec1fd040a3592168c17f17f206c4605426385a2098c60242d183fa081469b4139801200341d341318262083206fc7a70a12))))) (q (q (q (ReplayFast.packedGroup 6 0x24281813f04aa05c41ff83fb08020fd43f287ed0fce0d6429d81cf839e07ec6f083a91b8907ee1d583a51c01073e0bf81bb17f505c612a87cb001205fc2818171202a0fdc3f3845d06b206ec5fe8bf507462fca0ddc1bb03be30a20ddc1df0cae314a0b8c17f066e0dbc0e3413180a205fc11581310419057615d890c8297053c7a74131863e0712028c0ed017e136430385ff00a204fa081c475099101c60078509003d013e0768465009e01c405f86070bfe0bcc028c5070a0613dc028856d04560edc2b0405189ee0024006850702ba16dc22f404f817e05fc004800f01da052c134804f0a12141c13282ef0d7617a403885ff00a211ec18e84650aae00340ae81ce80a3124c2b3404f829611940bf81030aae01c402d80ed017e00240068507063e012c15485ff03f60574028804f0f9e1ed4167876d0caa061c581404f809e04543b2404f82fe013c08a81730efe1dc413c8275026101463ca80510f3905760a78477047204fc22f80af07fa082c80d405185521d8c3d08051009d052e05f84d9017e06ec23b814f00e2150c02d80ed001200342838503027e08e41ee83f70e220ff42ff85610c0e18942c285fd05063cf410a814b02ba1e8c3e9880b107620e441e87bb02de0bfc16c853902e10576284815d069e12fa0a5c79b0f9a1d3440087fb0ff2026c0a54215817e06ec23b813f00e217fc00485031e9a40e20ddc1bb0671073e03880bf0b6e17fc22f41bb80e202fc23a85b70bfe119422f4071817e40c40384109849e0a32081c0bf02fe16bc2e340b5840a07fc5b64071816a02fc3c18070820307f466740998f2e02643a440cf829e165205ac0bf00e2053c26b83ef02ed01c60768071062215c2048c17f011a2ff2038c0ed012201c4806845c80e300340768009016e016c0bf810100e200340768009016e0b4c15d87e103fe05fc272409180e200340768009016e016c0bf80910206086c05a80cf0faa073c3f34103801a03b400480b700b605fc080cbf104c61f2c0ef8c1a819f033c3ec81cf0fd9033e0bf85450f321f7c11d81150fba1da41348101026e1e2205ac8270fc2151440f4091817e0b5c14b85fd01da02fc02d807108ca117411c8297020608d4281817f038a0a9c1788009001e071c02b8359001a02dc21c85090a0e17a4244809102ee0fec06780b50716056408481bb042a08dc25f85650966249c65440918a06002411c835902ee0fec06781590121040e281800906b20a6c22e800d016e14240bf8103043a0bc411682690aae41bc1a78784852f140c00480bf00e21194076845d04720d6400680b700b61424283817f063a0c9c192829705de0bb42f482b9038a040c04883fb10ce11ec8374091801a141c0bf838b0122085416182050f961f9c1d581e4858705fc16e4297817e01c423280ed08ba08e414d805b05e20b5c192832702fe0714081821c847311dc1ff813e843b0bf40bf87e1072a08ec66e4071801a03b400480b700b602fc0bf821d05c2119411c83070bb60ae41618327064a0b94174809100e223040e28103052e0bc41028fcb072a344214bc29702a21f72038c00d0122002405b817f00e108e60068009016e05fc1dd8091047201c622e807116ee145c5b543bb801e0034174858d0586056418f808f0d76100409f84750b590b86232821d01da02fc17082f3a03a04fa170c17f07f60fdc1fc830705720b0c27d8468843b0b84004821d001a03b405b80bf05a611741fd846502ed0bc63ee87fb01421e6a170c21d066d0b767148d131242388210ec05b01da0b7419382e908c6087216ec30705850b4e0bf821a843b003400480b70122230422e807116e9016e05f805b043a11dc1ff865885371e7440680a10fbd0876239805b010e0cda10ad02304c61f9a0f6c50f15b9016e05f901d00b506e627b81768207085427e408d83fe2fba035c03505c1016e03582f302fe016c11781ec80b7087403581b9046611cc17980ed0182002402f805b017e1424007800d09b2176409f83f7011a0c0c1dd8103083108ce05f814f09ae08a67a7813e843b06e403582f3046611cc0ed80ed017e14240078009001a141c281821d042e0b4c2b085ff029e17640a0805f0b6e0fbc484808d08320c0c2eb8103042a119c041840701ee2c5210bc0af079e21aa0dcc06b01da1e542ed85d90f6e04f43e14151981603460ff8c4a80d711cc006817f08ca04fc03583f910c2023417881ec8183003400480af041e05fc0dc83f305a20f8456781b315a101ae232813f01da02fc004800d0a0e140c10e806b08c60fbc05782d30ac20ae41f785030a0e15840bf846d045e05940e2406b88e6119410e813f07ba01ac07680bf001a05fc2e6808d05e207b410b832b045e08a426082b9020e123c004800d015a14242cc80d102a203041ec883b0ff2149414b40c18fd61ea4428875d1002214c0b783010536030416e907287b314242cc83d9100a200c29b852518910f6614b85250ebe0fa442a429782fe30645fc824d189905463ee87ed0fe21d2c1f487e481a314242cc80d102a20fcc102814f0fba1fb43f887e50fde1f8c10a84bb0a6e0a5a0a8c3d9029e0542260c00d02fe11cc232808d05e207b4114813f017e141c28185610bfe0ede1db845e891f1e543a387b10f921eec3e287b301320fa616e853707d1118e05f847708c5) (q (ReplayFast.packedGroup 6 0x10366fc850f1c11027e0b0809e880f140420085c9064a0aac81244018a021cec1f4c3e90b2d0ffe01c835687fb109c17c43ef8e120fd427f84d507dd0fd633b83f389fe1c221f7c0b512a90bbe7f485fb05de067a1f5c2bb0582362a1f4c2ef0bf50f9e21780db08290f962168579082502ae05480ab00b904ae28e857d025624c21f0c44f08921dd41f284490e810d4e07a82f9070d0116033804507c200441a9903487cb0d9419b43e18736019c283838b029e40d21eec045142d033601b836f019a01721ecc42f1ead055e2168f6302ae0ce21e7c39d066d0f360ef882e877f0d9419c43bb8a5e03d401d80690cee0f042aa80e1099e28747ab80d8876f391480443b186de04fa090c775108e048419b430783fe0c1a1cac7ff1ec609cc78a40d9861e03647b683210df10e1613f81ac870301a4387436b8a1e2ec21b1c3ab0d8e3f8a1b0c441124d0d561b481c8868f006400d801315c10c9e5d0850f17350be624f813e81fb0efc28d80fd01ea0be40029055093e05f409f844906a90be61df851b05f103f61df851b01fa415400282f986b23cac26c817c85e712e430a856106423ca211ec2bd0c6d03f607e822189a612a207ec3bf04420bcc002823d087a128c296838b05f204fc07e8f9e860f09fc1808e5486072bd400b8c7286031c0c2d142ff84fe276a17cc51b09ee0fdc2ff845b06a90bce1df851b06b218140be413792a604dc4a742218016001c11040fd8a360efc296800501f902460fe809085e3145470842ed845e11c20d6c15f03fa06b2174c47d027d0b9636f85291e110b860158eba818b09dc15e80c485bb1b045de42d983fa0b6434981d885b3390c76e42d788721b5a169c207127e0b3676a8264855b013c166427b88f6219a02bc2ad00ae3b8210cc1fd1129020610c82d9031e02020a4c3a9040a3ae203ec3930292006403e4045800e0e6c74d903504f61cdc022903306ca0b3e1de813e84f7001c10884ff070a09ea162c029006a2be2161ce9b206a287415cc47d05530f1409f42a78852112c209429b800e09641f2813e82470d1c09142978a5e11aa148c36708920d6a147c1b520110a3600a8af8850b00545834283873624e2132c02b1f690096018802484b30d9c2264237803a322a119c2331b4612746c642338932126c6cc422d8cca089a10fc205043d0096015802515a108ae0128630844f110c13c8124843f00ac4be421591fa0aec10a86a6843b252c77388fc8437122404942159c9632c2088c089022104d609a838104b22362087c4e1021d082e23e828483c722c425541cf9f5e0da40dd866d06b106ee1738f54836f00cc7fa41a1806623e20b8c0670ca505960c084e282b700c40ad40e1878203820a8c3690be9052e0188f36828715fc1f541318a363d32080c3cd107d03b623e815681a714744bb40c19f4a004402e806701a502d6003800b016e02bc05a90471ed902fe28a8ca6816b001c00587111f21026628a8be68123009c49640758726125c738405b89a23fea027c0bf203a013a028c2bb02860762027c099017e19640048503046613cc02880bf009e17fc02d83f71e9a3d8c81c405b846613cc02885ff0a06013c05f80090121014603a805100b603b4004800d027e02d41fb83fb00be02bc060820f0f6102d6004800d016a1c4419b40b58a0e00341c580090a06083c3e587e70fca1fb429d8f55039d026623282f881230d6478a8456811f0ec40ee81df16e501d605f85070a0607dc119807509b20be42b04075817e196400680ed03ee002411980b700ea0244028805b0a0613cc04783f907ee0fec1ac805f01821ebc3de87c503ba06ec2a2823116e9023e0068507071602641b0808e813302440fb81a103fe0544042c50d181901d60fb80ed017e01d426c813f0296141c28185610802117203ac205012a016c05f8009001a141c0fe809909ae133c1488d5300ea35b422a844f010a151c7ea409983fa02d4102805b01da04fc6b681df0f2e026405083f50fa9014605f84d900a101d605a81fd1ada354c6a281df074a1f52028c13103ee014407680bf0872003c0068507027e09541318075047a0a442448165012204040ff851518190406629810118850596007800d047a098c05f8439040a02d40fe8fd51ada04062068671126502d6102817f020101d609f80bf029605c4076813103ee04fc12a805b00a202fc006816506be08e41fb845d011e02440d080b50a8a1f540db8075106906866298c3703c606820fdc1ff18a5059602880ed026204fc05f804f00b605c40b281fa83870c9c18141658a0600241ac821f0c3e07dc09f825502fe0cdc1ce81c907f611740e18091038e05940dd803d00ba07143d28757044e1c8421983010c7220343fd828f05b218820fdc1f704aa1e5c3ea80a10a8a024428a8c5282e303b4098813f00b6014405f817103f6082c1f38336841707dc12a87a90fb21e0c004817f0a06210c050809103760d641b581c683f707dc12a80090a0640541fc83f707f6210c3ec835908ba06ec0484171827e02fc1cb800d0a0e1e0c1c5413180b602fc007800d0a0e04c40b8823d0522128c09f81fb06c61fb20fdc13f001a141c14887cb03f61f9c33783f50fca1d2c047853b00ea0b120fdc13f00120034283850307420e2c1fb835908b105c605f84d900b604c43e5805101da) (ReplayFast.packedGroup 6 0x303c09f83f10452016c19b40b18142026c1a140a189ba013204ec0090a0604fc1e9847b090a0d6a04dc04f001a141c27984a920c90136041804d009e09ac006850702fe207c050838b071e026c3f080b101da037c1cc809d08c503b6050800d0a0e03ae269838e81bf013c284800f0952303c09f409d83b60024281835d001a141c1c5817f07320fec1fb809d027102c60bf827b07320fec0f787510fa2027604e808e8137141c00680a1071e0e2c027826b103e01340bf86250d021f44007800d009e09ac004816b0f3e14240bf84d3062212a41d38c0f0ea208c404d808e8143013c05080a989a612aa050c00f001a013c135800901621e7c40f804d02fe2094054847b09b204fc06f87e1014203ac30986170b4a0c7c19080ed06ee20741fc83fb07ee071423640ed882a30da075c47b027e141c28182230ac1037e26c800f001a00243cf881f009e083c2c2855109720c442a188270b4a0e9c06f882901d61d42054c00f0162142420d80a881d71edc04d82d10a4a1182058c04f04d6007c05880711df20c2c13a88068157013c26a84aa809b0134027826b001e002400680ab0162020c824879f01da20940758117104503b6027826b001e003405880090f3e142424480ed0835040e08a880681db013c08a8feb100d03ae02786b4816314240078669200a106a055c04d0152401477c830b0106013c135800f0012003482488230232201a054c071009e12b400f826b001e00240068083104a1e7c054849d093608f461840a9815212640af8c468153057c61e40838576007a038c04f095a007c1358aad05762092026c04f001a141c1c782210a0e00341c7838b093e1dd4283800d071e127c1c5804f001e00240bf850309ee16e4099804d0bc2040c21584e7021a112c23c81530d3e01742fd810705e6071c2b7858508d901360278509001e0134214841708f20fa42cd404d8a0600242dc8359009e01241f584f7003e05fc134804d1fb208ec03882e3061a0a04150806120de020c19640718b762032026c507001a0e3c24f85b90371012628180090b720d64283800d071e007c027826b001e05fc40d9049103e012413482b50fea0cfc411840f0896208414380eb00de201a024c4f7003e013c1358509001e10a420b844d104211e41438597100e0bd403780e50f19007e027826b0a12003c00685070a060124128807103ee007c026826305d20e2c2b083f909a6409c09f84a908ca303c1a0404d80e207dc1288049009e1424007845d095202c41548c0f02fe007c128804f00e207dc22e84a9009202c415485e1001e142420b842904d20a7402d826b0012003407680ab015210cc0aa8465103a206c82487510fea01343c640ed803e013c13584688163007c007850904a2013c03881f708ba12a420b80490a0e25541358009001a0e2c058846501da0fec40d881f104604fc19f85e108520ad222ec009001a1dca038c04f04a2117426784a9081e01c222ec04f04d611943f0825100921424007845d08ce13442a084a9209e04fa233c04f04d61194024800d0a0e0e2c0bf839b03de1f442338b9319bd119e0ef81dd177d118e0f787d088bb013c135846510461f8412880490a12003c004800d0a0e140c41484d3130a18fc2a884a907160d7440f8827082e03b440d833f0a463602174c01f009e094402d84d1001e142425482e9082d007e12884cf0a12013c254800f081e007a174c337053b0fc4174425188ba013c13584ed009e0124283800d071e261423280490452141c006838f08ba013c13587e1093634c40ff81fd1b3e0f1c60b4237a03e24c2114c509001e0034283829d083504be027886c809301240278509001e04bc19184d7029e12ac20c8475045104be02784ad08cd0126027850902fe08dc0248cd904a212b4255834f09e204ba024c237009211740278463095a12740bf81c702e61f0a231c2370a12003c1a7801f084e118c097c04f04d612ac26a84cf025e11a61a08465858211721a0c00f001200343cf8823022e4122024c45d009e09ac284800f02fe2c8c27a82c1095a12ac267834f1fde0cb4024423788ca08dc231825188ba013c1358509001e05fc160882504660d3c44d8c8b04d209446ca4237846e119422e804f04d61424007817f095a12ac26a84cf069e161c7f78269056a0d0464584c71b29094612887f4856b05fc134804f04d60fac15a87f486831174027826b058205fc1348009001a207c41187f5074a0d0431e80b703ee2432232c04f04d61424007817f094211ac25684ab099e0d3c7f7826908e108de027826b0a12003c0bf8469046e12b4267834f1fde09a423284a108e3338c3fa8513097d119600e8517192908de2848237069e1174027846488d71174027826b02fe13d466c423788c605fc11b8cd888d3013c284800f001212ac234834f003e106c163836f066e0fec02f873500b911a602784ab08cf1174232c26b046613b2231c45d009e09ac27a445d809e05fc22dcce70a2236b21a9c2051219082e105835288b33e1419b445788623a6a226c57d0be2127c20c443380ce1cf21dac2bf04810aa61da82a8882b08140ff8c08859f0cd4167436784ee3eaa1a9c51d1082001c25e4335884e0d9c19a42cf882a03d41678352882b0f8427f85050676109c19b836507fa04fc20d83bd000e0d721f9c3f3205d))) (q (q (ReplayFast.packedGroup 6 0x3692025c14d009508661568cb683a31b1c74880ec809712942bf849100963daa0c7c07b006a063c34e852f00363aec0ee801b0d3214447458c19061a312c2c481531899063e03d803503fa0b1c16e81b31f6e086434286871c9639cc4bd8bbf057607440c7824085bb0b74156803506122f4434981871c860634840430f855a36aa16ec2dd17a903b607686dc858f07f401a856a80970e5c25282c70016012a163d00f09b20b1a17fc44705fd0c3660c8fff189d0c260fe830903ba2f444a58bbc85a310fc33e4087810e0c3a09cc51d02710a8e75d86892011084601c81b880f701ec10882b084931444626407b856201ec0bec52f0cee128c1e0803b077605f41ab407b80f60ac407e82d10546006c00b824885a3009c016800c85473aec34486990a220a8c10c900918950a8e0d887c705a22b0a03dc2b10a5e00e403d8069205e0f0433b84a3054604fc1b683bb06ad01ee158851100f60c2e28a8c4880f71c741c88369007201ec00d801d170a2f3c1aa8bd312422ef203dc1fd005a086475d8627035e1a64323805f12f602e45e781dd00f50c267a98fa303a10bee6478be50d8232da178c39b07020b0a174c1b307990b8e0138ad485bf145c28a8de285a3077474541879d761a2434c9009030e3a2a15ac02d11c6061c10c412d856a04b215cc02d04310826297812da06a0e6c50e812d04110ac628882b0856b019c81a8e9b143a0adc15c42b18a2a375a153c5151b050a8e01c83c107f60c3a150c51105e10a767098fc11c2d08462978210852f00dc0084295894a14bc149c39507c909ce005849120ca012c19c827308250a062888c2684f714446ec426383621fdc450425d8a2a367212ac511187d094673d8f3a8477081c19842399c8a076211bc42d1ead08a67f78229113508c624483e4845310e443d42238746223420e8a6c8443257c7b3898e83d709e40158f22815f02bc0e7c57d09e212ac15340a9815205d20e6c453052212f20e2c67b0c6906ee8348918801300244f141b980120f720dbc009052d030600480c082ff00247af417780123a8a0b7c0091f4905ae0048e6082d300247d941538012073209cc009117104ce0048e52825f0024728401180120042094c0090a1504767f786b51135046e01c81ce823318bc0d5409d813a02aa08bc18b1e45045638086848223098418b81c900b2041a086c51d06d200e41ad81bb08aa05da081c8df0205041e21a81110675040e35b80ed9e1e3e3a075c44304fe3904761814a80d70eac103806a81bf3c5c7878444819f09dc7918ebb048a1a240ce81af0355030e13c81b6815f10b47b18573067102b6094815a815702f41f28f63052219bc1ae409d889e112421683bf027d026e0168e5c8107002450b407989460ce4038c371076101762168f6300af0ce41c8835f05f5013e1af8f14809b0c5402e404b873e109c2978294809315fc350401f86d62eaa007c24b05ed00362888ad88013020c026804f04d60024006804900f2003c413854f02d202da007c04f04d6012c281850900ae0124305804d00f2030c09f866b100e007c00785070ac615841e3812f083201c203cc0790096012430584a680f3013c13580791046015c403800f001200343214079809e09ac024855f103e154441383e30c3e012c3058057100e167c2a1804d012a003c004800d0b4a20a414980790f3e02bc0b784cd0472206c16f846f0e361c8c36d825d075a0dd424684ab104901e602580490c1a41c2038c27500e1015e0b4804b00921834140804f04d63fac15183408097013c212804f04d6012c4388279003d012e007800d009e09ac004879f0092013400f817f050e201c08a8275023621cc3b78cd308f603b410b81f700ae24343db81850312402a024c04f04d60274411804d003e14240078009001a05fc281809b04ea201c14382e3009205a41a0804b05460e84097832312620a04412848705620c7418481a504da1f840568a5b03fe031c22081eb02b22f346f887d10f1a01e443e404b8012003405580b68093013c135801f013609d4403804d001a141c024804b071e12a426a845d01570c242b8404b809e09ac00f809b04ea201c143809d009a142428182a91262012c243828106160d02024c04f04d6007c04d8275100e0a1c04e804d0a12003c281841700920aa423f89308093003c284841b093e0134004800d0a0e012204dc09d009a14240078009001a141c05580cf0136106c075804987160c3c1fd813f01be178402440eb813a003c28480ab0136105c027826b10460134004800d0a060aa4607847f209224c408c88708137013404e804f04d6208c067800f0a0e2554284800d0a0615ec254809b071e08dc09f40cf8a0e00341e280ea8157013c135809d10460134284800f001200340388323083612ac055845d0f3e15c408e8309100d027626c804f04d6027431f87e0813b0274026800903ee00347f680b7019e03b204ec1f7009a013c135809d0ede11ec076831320e103b6004800d016e095426b813e816307fc705409d809e09ac403800f0012003408a81690f3d0136027826b001e0024006809d009a401404190490f3e040c0278feb009b020c02680b109be0274027826b068102c604e8133009e09ac0418340814300d47598e8c813b013405080b105ce0272058c04f009a0284284800f0162) (ReplayFast.packedGroup 6 0x90c00e83a506c224a40af81b307ba0b346cf82ad1b4108fe11f8255006a41a436a849908320b44288825d98960ab4627423f84ba018c1af83a520d21b5424c870d06f104960928255024a08fc00b804b001a068428882c3184d049611f80170002012c00681a1000e0c44189827502be0b4c06e837711b6240c3448665024a10e442e838d0a3639e41ad836916a90e365a983551c3d0dde6e78b4f04ca384a189c49904ea057c15d8900862308fc00b801d009600340d08311125206cc1668d9f1afe146c08d8b24859b0ea410382cd1f610c4611f8017009600340d08415062206cc0af842b06260ddc15683cd1b5d0dde6dc851b01ba054459743139b0a0ab46c44311847e012c00681a1082a057c11684430c5a3a7c377423f809600340d0823f04aa1444613816d004e0b0e1dd8ad884cb146c08d423f9e920974006804b0342106c016849911ca1444116c30f1b4d06b628d8e78834308b411f801d034230c46198c1517c606cc13a84410719068600e8265058606b46f68df1055a37d413a81a0835b00741328275088206b2161c01d030a09961328d8f12560ab40d9815f0895023e1d880070586023c1568376858700d43138ed307f225e41d58207035e3b3c47680a4847f08b41d8864d011e0ab417f83e8845b0b0c00e8017062608b46118c3317c62b5c1aa8903187108b600e801708aa000411f815f01ba0c4422e82ad0a3639e423088db12061a241168e0c88c305445a1445d9bf22d1c48183551c110c466e38311055a1a241168dca88ab37b46518dc116820d544818df2847f09d449f86871ce6065411f4313982a363c49581b302be0c4c225cd970857233c0a543139afa043459142c387c60ec40168ebb0d120fc404782ad0586146c73c8312883700b475d8705040e0ea42a5441987463c9a132cd9312560eac13244178c621b54793400d801a08220bccadd02f22b7a16bcc190a1e307a163cc390a2630d2128cbdf11b62f9211ccbeb12062f920bcc27704a206aa006c00d0df605e2110c02d03fa0aec11c8fb682f3088420d82c682c710bc0bc839d02c50b1e16386fb00190b1e7a4802d05ae0034163800d082e106428880091b01106613185111b4d105e110800d082e10ac59080098a36002220bc98d164d0b5e025802d05ae0f8a1fcc263131a2d0a08bc6231c8609dc08b81aa85a70ea416943f1805a188c721893e86ef00b43118e4305fe236c6fe431191b6370a16bc6231c86260446d83f88587372c1888dc284430ddc1f8804b001a0b0c110857f05ad0fc602583e284430f8c1d28221003a32440af83dd192e323c4b582ad1925088611083e285af10bc39f82d7082d0f76223827f09dd08861d2802d04410b1e1d2822085870b0c00683dd07b2007416343dd85860074006857f069e32220e6c51d03990b0e0168ebb058502662888c9c80d70ea41a6400d80d6095403583dd002e02640064189887e0624377438d920618ec8108c388503064c0ca900a813301ac1ee801d00960264140424992461a0c0a5409981320ec424c8249039210d41af833b0722222472c837c850301ac1c6828107770da419b865f1ead0e36035804b0761089e0af88fa80d70a84113806b06c312641b04385855a325a1a4c277003a32940d0c8db1d86068217dcb430a1a2d12132c20704ca3b6c44e406b86ee01aa13dc193031a20ba0c2c3ab05a501ae025806b030a09ea153c2ad169509ee2a183f11b2d0616113843f070901ae1ee8227009611046c98001075601ac1a481850d86392c7a941898dce1ab436f8e43000206ac0c48f8a844f089c13d83dd003a0a9c28d817f055a12641c681fd057601442888ec1028e0eec17d42a7855a0a9c36085111bb90eee7259060844f09ec29583dd0096089c28d801702360eea113c0011b8635f40af88db12061a246e4866502a6089c6e5427b87ba005c025844b0dca105420c827a88970f7420784150a2238841458e2a885714445ae441b802e007457784b50799106628e851116ba00e41b48f10882b21fc3668e43031a3ec2207c04b0dc90fe61258ca487e317fc6c943e98a2237f21f1c5151b210b0e0fe802d0d121a6416143dd856a08221e9c5150a2e380a1dfc3910b150eee28a8b448493145c12443b18a2230ca1c6c5170a2236a2189c5171bf63834188c1b30355023e2888df8809714bc02584a5071a012c047876104e715fc252852f04e5012e0258312861739b468342438a223062104c5110615012e188820900d214bc0258035057609d422085ab04850eb64cc8d1a874f31b42868c6a87330c2468b404b809608240be83228703143458242098412023e1888381057609d404786bc872b2ffc2878bf887030c441bbc2bb0c6d0db6689850d1a350dae582850d16050b9e1738cec86b32fe42868bfa86872e5407e8b9e86833ef4676433f973e00646374331868e2adc00a8b78865b1434636432399da0c562868cee8627012c683850d00963422188c04b05d10c361568ce08613143468f42e999ba143466f42e78a1e33ca16ecb9500323192050c27f088e02820e1ce17055a384a06bc2cb0386035a161cfb712f63692025c04b0a5e287417382c30412012a163cc8f05d232420c7c0351d563e52025c04b00f7144428a8bce809701ec0c780690036012c150807b00361444768814d8a2a)) (q (ReplayFast.packedGroup 6 0x1aa187c8e31e5a0ae217fcc9105c31434647424982a20a7c03580a70155090e6de85131b6502ae05581158a1a3c72055c30f1b49029e7e2898080d70a7c055800d00d62fc414f80ab001a01ac2988bf9036a2b3c11b831280d70a7c12180ab00d6114c28e802d001a057c75d86270d123b4c0538ce104ea3ebc08a40a7805a0ea4053406b84860a7c055800d04923d240358ce082130424637424999ca0fc46924243801202aa0a8c51b0139045658389a91a2502ae12481150a3a114c0554115822a05441218bf085b7369c6d6823b893a08ea0a8c115034205446734115849204541ac8579053e14446278237069e09dc56c88650dd62f9208ac249053e045404e851b0a2209d4298809b036a08dc5834115853e0cf416d80a11d9604541a042db813a09260a68249053e0eb428e851b05b614442878d23022a34a216dc51d05b63b2c68b81158752081c08a8e4885b700b428b81171c5d09be68c89351a2509260a6826f06f20a7c1d6827508a600c4170809b1f5e1a247918319021226a465a80db049109be1bc857d08a60a7c094838d04de09d42d8834b204e154c42d86730906108401c872705b619740b986e30651053617f814d19b90e3614f838d075b0ddc1ca438d85c21a247a3437986f20a7a1c2c377070334a42878d1686f30e04018837706f2262c4c181fd18050e0613a827f0c5233921bcc2ff19b90dde28885150a2e388a1adcbdf0752324a1a4c2bb1f390cd626e855307ad0cb62878c5e8627143c2888bfe861f143c6d842ff8a1e144467142e58a2638c214fc29f010b0214605429f85ca1474229829f05ca082e2be84530a3a082c24488410826001c81984bc841718c436a8453131e0df41d0839110b60cec19a836504150b96015818b05fe0b9431886d506263c1c286830e86270c34172c2ff031634cc6b4802b0afe3aec31886ab0daa0d3c63e827912fe359c78382e51ec50bfe01582fe8623046c58e42ff8c621b5417f830d013a146c1ba8f63072201b46a6837c861f35b47b1839100d90c362868ef2828f1aac34c814685ff18c436a82cd1ace02747b1851b05cb0e440368d64859b144c6b1418b9d62062a0f5c24b03d50a7e7d780248537143c2888cd0828f0af47534121884e0482095c0fd025504de0a381368533147414d4107820e0c5a147c397067509662138740849315f4274411182223f220d6c51d04b100360c0800c821f036c08741838306332a0c5c3af1995060e28b8d6682a30b044a140e9851633ba059c18b0166075c074850d02a200341d64151801a0ab40d68499053e0aec75040e9801a060c0eb80e9000212642868cef1a3610641d186cd0da2393474783451e1e102a074c0e902a1061e07986dc81d302cc0eb850d01d200346774151855a003418440e98b4210fc36f86ee81cf0004074868b0812039c2f740b3801a09240598cdb02a233840c383bb15f5061e00381b5030e0b346728bf10a3a034c159825587723d520a8c00d055a146c6728151030e06d457d40b38166003419640b3849209540c18015077602ca12ec01515f509260c18001001a335c66d8499049211046728e5f0619092624c844104fe092437782e5116509560068cda8307060c0c5c04b07b5060e0c58e87093200340188ea511ca3aec66b8ce50d12060c1568afb051e33820c5c00d19b600c40c589991a15075e0068e6c831700341568fff1a190596003816482471b1472686630245060e1df871c81670e04006c5110306005c00e801b0166003415081d70df6062a0ebc01d0a2a246a0c1c03103420aec75d869903ae09440c1853084a33aec355868c844f04cc57342218a1a367210cc0c7106e0c74045418b970a04cc57640b38166103c0c5800d0016001c13a81d589320aec7bc86f5124a2402059c5110165061e221814b0d061bba059c40f03160034003800b016608b401881ff030e064c0c683b703a9070e74890288317070c140818a838702840c5c00d0316006c00b8511177a04cc59341a18a2205320c5c04b0a221aa4018816c830b363c2868d90824b1b1c731812482cb23fc44f412587461dec5e540b388861bbc1ea86df0742080472180b2814314c40c58980811f110406f4063967e0ab459d40618a3605fa006c04b001a0494201857f01b606840508061003a018c047825104721a247b1842d0d8e398c093c3911e6a3daa047c01d0a22023a08fc2ad15e1023e1d282d3044e086465a4063803a0ec41a48cad055a06146544061806a001c0478ebb0d121aac030825104963f3a030c51100c60d7c01a86230402106c17f827502be14c408f81af0362049c0308165055a2d82050c1c3003a24ac5ef8929074a06cc16680a1070a324a0e1c3e30486106c2888da705fe0c3a0d0c00d024a036c02581a10386007400b823f04422b345f082370471088606d82d3044232745768265196908fe64c8ca515d2240c11b8caa8387036c7a4851117ca092c01880e3133209720d0c00d024a036c201804b0342007400b892b17be2b946448929023606cc166851b1925068612183e3083614440c4cd810012369a092c00d00960684092823f0532070c12a849903121444385825c838708fc1b0851103850b0e5a982ad16ad070e1d282d3044e070a14cc03520d21b541618511187e0a6420c843f04b90b0e7a4823f847e) (ReplayFast.packedGroup 6 0x8f458c8baf1aee004c03f40a39c7635e40858dba813700241f082cf073607ac13580fd041e04ac04e820b0b8a0544012828701ea15bc12e815f014607f404d8b2f04c62f0a04dc27f013626e44db851f0625028e051815882bf0afc0af82751fbd057e13e82bf02be09e4212896e84bb00240a883e1059e00941cd81eb013a097469e8bc51662098e009899e84bb00944cc83b701f108fe01682d6831330cc2868c34815338342878dfc80130624054800902e902a6054820a831300241a8817582ea143c2898df682eb37ec2868e02828337f42868e04821707f4085898a813b02740a083e1059e04ac1cd81eb04160eb20a0c009013a0ec45fa409d867a05d404e818901fa0b3c095804b02a20e6c10581411a4a339413a823e8283012c13f823f1a4e33841a18b070026050211fc02d040e053473f8239057e346211cc50d1df5062604e80090d2902760ba809d0256003411c415187c203d41b483ff06720ef4152409d82ea003400480a907d2002404e815107a502760ba8009067a0274280834f0312026c131801d047e322a126c50d1aa105d60ba825d049a04ac669425d82ea09741f082cf073607ac6618cd517220afc03f85d5003212241f38c6084bb05d4126c009198d05d6126817504b204ae1f082cf073607ac07a812b0532216c199844c84b335c42868d68849b05d41f082cf073607ac2cf823984160dda0f5c273201d06266c98ca9003a07aa0bac0090a22353a04ec09d07a5026e13f809a82b308140844141857e2502084c2c1121901fe15e807e81f30aec1a9407f80560102035c2bd06a501260ac801500322b1200fc365079d0026004851d00fe15fc0e680070252178c0ba400980fe01ac00f800901f20124037c06f002a006455d406f95ca004c5be400980fe0024035807f003e04240a0806f002a2ca45938b0f15a625ac595416182c22b9400b8c6282c3007412e406f97be325c6498c7706b60d3200fc07f001201ac03f806f01f2012411c835102c2005400c801f05a62b120b0c10f05a605665c4801315e1043e5bd801315c501262bf80db085e012408784e7089205641928ee081f300e41ec83691eae109c02686f7084e15fc0b080d50eb60cac11a80f90915058e1988347002e007455a406f80fe01bc0a08009021201ac0b18189002a0d720c4cadb13322b420b1c335002a058c5b382d31639058e0858b171eca2c620a0c03906d23d5c38e8427073a09640a0835680df01fc037800900d604241ed818902c60c0a0c4c3db0312058e00e8015160e0b4c57c410981b6058a037c07f050e01ac1ec8237052209a4813810904ea09e4037801d19a50426084824d001a0e52126cbdd003a2fba084c15f12ca093400682d302110936126801d049e3342126cc61049a320a1aecbdd17da3f045f44335831232fc1698c8483131b040c48c8085af07f40e9410b84ee042a0c4c3a9043d042e000810a80ff0dd403f80a98afa114c28e80a9000e419c1ae8335025105e635e813583b63ff208ec2bd03a501fe08e807f00d600040bc820b05ae09d47fe81db03121af205cc23901b602e4217819f026a139a11cc239156600545b442398032004c566417980fe021208ec07f00d6047411b84e507b20e5400e823917bd047603f806b00020dd41ed80db07ae04741ca801710ca05e456943d787ae01aa1edc3db159e007456643db802e00545ed43d797de005c56843d5822a34d203fc07f041602aa1e6cdab0a1a36ca1dfc50d1a690c4e59380131779028e5878013174d01fe051807f00d6000413a810b9ffa076c07b40b981b610bc7e680891cea04d408540a380d60004189803906d23d5c38e842f084e0e4402680b907f609641ab83a106f61b34325815f01450c4e18983b99ae614346b543b7963e004c5da431380d60dd41898b1d1ae2005464280db023a057c15f849d0e5e35ea1c6cb150a1a2c5a1bcc3791592006457a4379802600545c6432d9586143c563431195da143c579423b802600541c6407f80d60c44196807f04f6338411d8ce680ff00041bc82db1a4e0ea4103893f0d12193c73180a500da01fc1c8871d16190ebe585801518e50de616d818d05a638ea0c6c275031a065436c814a865b0cb4661806b065a007400b8379046e05321bcc37515ca036c08e814c865b0cb41bc8cd4865b0c441d7832d046e0dda196c06b002e0cb21d7c31302be0afc24e862b075235da1c6cb8b0a1e2e12188c151062205340a8838d1a560b6e13a82da871b05441bb431182a205340a883111a560de61898cd2862301ac00b8311065a0a4628d803906d20a442da432d8a222d8a188c06b002e146c188831384f20b6e0af82bf093a240214fc6890d322762035c06b0626092660d850d1831082e216809d1f3e101a0c4c2bd065a3142035c06b04160a7a035c2db06a201ac124829f005a3aec344870506f236e46d981891b550de649f834086a33d8c216809d06723e7c1fb8351013d094e0ce905b033d06261d4825280d70a7c13f824905b601ac016833d1d76026c344831903120d2e2868dae868338d42898e388633038c65781aa85b70a7c16d820b805a082a16dc29f04920c4c01686310daa3aec38282db04fe36e46d983a9040e0c6216dc29f013636bc28682da865336dc2878da6863301b4299854886270a7c4c082451f86)))) (q (q (ReplayFast.packedGroup 6 0xb7e16f82e6862b007400b8aea861b3e4c6c14307887e168a178c0231a4d0b6600d801d16fd0b5e00d801d17110b4e75e8eea811f00cc04742cf8a2e37a2151c94719dd0a8628a85111c4d0a3628a8cbc82c3031c43b415d85820a720a4c25f0b39008e2a1802281f30ea4016841681d706d407540b380760f0403480e103720362035c443060d008e02b806b004501463b0852f05e209ca011c05100460a84054804b1ea1008e059802302c201445f88afb19b6215c66c804b1985008e14680b3054208d41b5802301f207fc15d849902920572146c0b300a2015c146804b01f10a365fa8aff198e0a3467d829b836a0ae207cc22317de03e457c40b381662bec0b08cc3004e05cc15140b38542014415d836b0536058c059816a85370b3c0c540b3802a088c0598c6a81e3034c109829a80a3015c028806b801233b4004831480a301446738cc319b6126c1974051854201ac05482d305ae00e40dc80f1074e073424d82bf1d2e01445b542d7854201ac66a8fc1021a34b2169c2a100d6080e07080a880d70ba4169806b18d22c045fb801501f101ae16982d705b2080c01182bf002a01aa011c023004e2fba16ccae100a22b3a16bcb0d048e300c07cc02301f10b4e12e82d315f6058416082cf19850b4e0e6825d054200ec16980dd025d0b4e15f816305a62b841678c6085a7058c15f849b01e23a5c55b82cf172103c633a86971296062a028c49b1cee081434c869700a23a44739840b01e20ed2167c1ff004e2432150c057064505260a483da85370ce47cf80d30e3d03861b4811b1eae03d4070428d99d2319c054801515fd09f6632801515f9038627f80e084af0af4677829d1729091e1508b0c845300cc3184127885a049c7b14223851a318210fc33904330fdc1cf40ef83a21c6203bc6d101de01da03cc07906e20a6a046c41d060901ae035808d1219015e02b836c829b004c0b6405780ae09f410c8cd9006601740a6421985a6015c12b8cda842b1b2436a8728837b10fc1114081875608144c44057837a0b4c040803305760e8c02b82150016049402e82cf0d321aac7758cb103b2076c0fb87bf05ae23f410c8bfe842b015c1d1822905b21efc16b8133043e08541ca421f843e2ffa040c0330101080e4cc8c608103015c15d83a3024a0b3c34c86ab068e3bac0ec820300ba0c3451b8a3b18e20904289824701010c3600a88fd16110c0e348869885b30e8c16742d780320c9a02bc42f00ae0cea166cd05018a340a118c0191d7e08c422241bd837a09f467c83a3199207fc67c8159059906f616982bb093206f40c542d384fa1a52167c3ed0e2a3e52166c1a50d710a8600a8c74853b24440098ebc846310e4118429b80d20aa421e42918862084c15484a3087909fe00980df887e037a13ec36d0316012c12e893505d109e61cd86d284df0e241b9426d8af20d3a134c6c91ed5099e6398ebf1745097612e8d1884cb006406f42639e721a644c9425d8a1a348212ac635049b125c121c41d1ee9063600b81b10a61045e0c68116846b00240e64221805a18bc789420d857a08fa0d3c1ff04ee39a40d341cd85420c2a06ac50d175901361b4803906aa10c402683fb01aa0cac11a8e570915040615e8236816309dc365409d84ea0272054c0a9039a0612054c243039a0834058810d06d2040401c83390442093412a840d1f8202a212ac339083a10c4136835708721b84204424d9a063f0467f4221883a00342888dfd1aaa37fa058c10d039a090c10683690072002408d83390e3a146c20e80b1001a0884373840908720d5c26e9014844318cc3568f0b044102c610784ad04d6093415f849b1aaa02c44dd424d9c1e1b0461e4243839a009211cc02d152e32bc791423784ea00c40bc4221929633fa106c1cd0012082e6f6850d1bdd07361dd8265001207340ebc2211b350736004810d039a0a742868e1900123f0470e41cd801205920c1cc3f0a1a31020b2cd5702bf14346ac415983ae003468341518c662672012c24d1a9d002601280090076073209ac49d05823a5a098cbd30a2e2e6a082c377019b08e468885131a29026e28686fc804b00940048ef1089e112401d8131027d0096012809b04160f54194824303fe39543428e4b019a143c7e98dac819b3f4c6df409b804a03346d38351013503360128151001a0d44004803b00620334672829f0df6325c78c8f39165e2f0c1b48f5702ca04ba066c1ff026a002472a86851c963a2c0ed814d033e066c80c86fb07963e341338f570e3a0c74082820d106e03341cf415186a20f520a5c3bf1a650096012828702a20564135820b068209e401882bb1dda3a1c35e86a5031a076c72185c51ffa052c4e4852104dd0566012815106a20d0413c8031001a0aec0bc8d230a1e344a0a8c99900490276018809c826b002401d8069078203d41f0815107ea06e424f80d88257005405340b98536060a012c02501470c341668d66804b15e411b834f04b2028c2868b15004a31f2051cb17004a31fa04ec1351c8d026e2878db680ff00ec12a4041964e1434594403f8e2e01f2012c2bb007d0026004812b00fe002404e83e1059e05441cd81eb01720924051802501360afc02040a398b21434628409b989e143462b407f801204ac1f082cf073607ac04e815101fa026c051807f1b7234dc16082d880ff) (q (ReplayFast.packedGroup 6 0x2aa03dc07b040e01640be80b280f7081c0ac8059022202740fd80fd01a2082403d823704723f0456d40d185920da412e84d907fd027607b80590222081c0f6801f05660274286850f0216315204ec10b013a181406840f780b204440ac82070152086c112827501ed089671785131c4907b6112820700b202a4088810b046e07b411cc0270b821a242878ebb00262dda11bcad916e2009c00980ce844b081c02c80a902b20444104c275043603dc104421b805a009c56f40f79ffa143c0ed80f718b908265b08c4f04722f52103c20900b107ee033820682b3034c02c811103f604e40ac42098222034c0ac41fb80b202ce05981111c2a086a0accddb03f5034e0ac80d30393016400682e882b3016408880ab01a7016404481590412022402c804b001a00d411281c906be0aec0698352844b012c0068ee509320e1415d8e928413016400680890525081e297822483d701940f540b380b2044405941eb873a13aa0c8c4990576251a0bcc2bb006a05e2088c5770221059e2868b50822310d4088876682a7366c6d5831301bd022615d823680ff36345918bb904fe365a03dc2bb047d016603d80db085e3f3419c83f700b20e6c044813300fe11dc0b3408980f6054c7e6805907360e44136808903220914055820903d6081a0c8cedf057608fc16340899f9a067c0448e7480b301ec21783391f9a0fdc06d80590322139a104c9d50de60ed202cc07b02a610bc19c826d01b6139c02c819d033609140ed900b0155065623b837282cf10bc06d80090dfe3f340b3839d05d5064600483470dfd054e03d826d0209034e24c904c816b00b4069401b803602d203fc16b02660dca03dc07b030201fc13840b5857a064203dc07b016a054c0d082b1032a0af401a81908177314415e8c1880f70a4403080b505320a3c32d83550722144428a807b041202ec5ad42998736196c1bb4291815202d4288851503422d6c24a81951f2e1ba2147c3770169049601a8125053d0a166ff820d1865090e24b81471cc63a44121414d96562f040a68d9283f7378c2878dd683a7074c11f81fa84e301b424a8237015508e6009823884c3125c1be421b9c22143c70d42079c6e143c71341ad8da2045615f85ea816b010c03f80b500c20ba46908d0919de0af402b821b209902d603f80b5020a072432d835f0722010c6848cfd19be125c7748935116610e468d8ef119dd02d6690807f840e01fc03680b5035a01b4142811504c2143428989351c51098608a806100da09c4130411580da0452142c06d03d509c6049860b095106b60368f8682eb004c047406d822201b2069c03505c502d670a811501673e040ba407f80fe02cc08281c9086a010c0348f5b00ae05dc1e382f30802101c2e18198816701fc0828153039a1ee40e4835f092e22cc7ad407f808601840d2807f020a196c1c887b906fa143417486d11ee6345a030c03b078205a407081b9016602d426d806080ff010c01d851d01a606b403f813e84c314342898e151bb6040c717406d862e3f24036822f0b21097612e8071066d09761cb80710bc9085634486ab1d99081e04a8207008501d60098074840f00b40fe827103d6083408a41eb8a1a0b920d4c1fd005a085475a863303523cb479941af833e06740ed81af105d058601b8160816703d4059417380d20a420a9c2a104b9041e17381ea81f30ca41d740ef85ae0cfa066c2d905b9031607a8298814b015c193406d84c2041a030c3c507dd010e1ac828f008603bc11a8cea8087062c077832300c2010c011836c8087031403080cd009602a4016865b07220db41038695075201b407c86cd0c96390c0528fb100863d9458240c580c20334142817300460bc46708153018a04341cc41738cb60d540b9869507360d5c286833082e70a6c2ad817305710a6e586829b1a3104260fe802d02110a161ba8061019a02a416d830305090b6e1ba830680c3033403082db01fa1a5216dc25d05b60ba2185c6310daa1b9c12a4307815200b481e86310d121b9c36a8ee3092e2c340488d188607196c1c885f90daa18cc520825c85f309dc73e8f8a82e705cc57d42cd8cea1c4a0a9c2850ab503be147830b03160d8416680cd05d2012c0a98d0304ee03bc183415380ae14ac0a942cd85d203341668399018a0972166c05702ee1a52149c2ad00ad0a3e004832300ae0b34296828f0096129466682931e850a3e02b82cd0a5a0334094c579085a0a4c094828f05f210042418f14859b015c17482cd055a0c0c663823d1a090c0e1ad81fd060a34ac181891e86b733341828f42859b1a54166835b0d820e621adccd305163332166c35b059a0c141c080c51a550d6e6638cd319aa0e9415e84b686af2c0c0098b9a85e714b482a838b09a60bca040c02f01010d4e6818447116a3e72182c42d060907ae5cb801918cd02361d2802f087e02344464195832a064c35182a0824307ac26c812086a3398c7488ebb123a3c9a165c6c90dce0d4206bc0d70d1e0b2a1a8c8ad1e1e1b72096c4ff02590d3e00e801715cd064675d8aa90d560642121c2430c690d362168e9a868f12141b943438a1a3792197c50d1b050a160118285065d0d065e3850d17910cd659c850d166d0cc6582801317390cbe0118c6e865714346e24329803a005c57a4327804633c2173c01b003a2e02064c0c90115) (ReplayFast.packedGroup 6 0x79a024c0630242025c05a811100920af40a38e631d22095411f8c24822305740e085791ec610b41c882ef0672165c03883eb20b211441f2848906fa1b4436a85eb0c663b0461740b5824202d40318111012d048602c807f02ba04840b98063012e01640ae807f024204447c0814c8223012408880150669048604580f281c7038c7c640638246048404b807f028606a478680631f02311a031c181028e3a440318182828705740e08579085a0bbc19c80710292165c080860f20b1048e02c815d00fe04840b9808b818e01940e0857902c210b417781491d12022a090c0970246048400a8f0c824300d40908111028504860c08143028e3a440318120824701fc0ae80f39ec610b41ce81c90671025e04b830c81c70c84064409780fe048c071809700b200d431886c90daa1ca40b98248812f01040eb809701e614346da40e3806a18c4071412380fe0054020812300b2049c0b9c06501ba0a5a093c1a90491048e0ae85791ec610b41ce82ef067205242cb859d02f20dcc15581570b92183c08040b38b7e271203fc1730166371405981731b2201fc0918dee816705cc05980891b0502ce04480350166100c0b98bbf024a006406f8daf1b660ab403e40b3811205cc6c18003006a05cc5df80190c621b2405940e38daa1b240ae8579024d02ce0ae8d9d0af2038c0594123806a048a0b9c0891f2601fc0b98175006a14346c7893700fa037c11641758032203a0b9c08900fe35fc5dd8d8d006a00fe00c803e80ff01fc0ae4169872e0a9405340d9814e0362065c0cb1d35059e1b1829e8197109c1cd82a9095e0ff40658432812f2c9c6cd80f31b59014e00a8027012e014a0aec0890155056601a802d1851054e31386cf13a9047e0cf811f0339053601a8f3081e7009c079411f938a0abc12940f3802a3c7c079411d83fe1522064c0650226079c06441018226079c0df407d811201f4409805900320bfa03ec08900fa0c3401a8ebb053e075c06f83cd01ef02ac0bb80ac80fb022403e8bc517762edc5dc803520d203ce0e286d5049901f60798089006a189c323906900f903ce044830c80f306dc03482b702e601e2071cf63085a0ce483483710f2209a2059cf63085a078c7b540a786760ce41b8877480f301e419c406f800201ea031c01901ee125c079840a80930d0c6ef400380060104053800300920854196821500b2018c00c831080c7002410a807500b2018c5748b4901f6093c75d80e3053e0532031c009042a0164037806301661a6a037c06f15ce087459e40639e1a018a024c0a7000601245608101157a3e0455f80fd02722b140d38ac88203040c56482ad1dea2b12024c05902020064575811d15ce3e0457480fd027201240d38378823b01640818379055a3bd40244101820204847c082fb01fa04e40be8159061e069c56f410180b2040408e8ae7006a040c75d8af5053e047a08ecf0d023905361538b46823b04047c08b330a5e047405a899f1ffe018a08ec06902f62ce41c881e11efe192474c410180b22bac59a803520223aec721829f06320b0a053c003014e040456540a780b2029c00c811c82872d647c08b4c8243059c5a7411d82022bda076c07f0a5a04a2048cebb053e0242057c30f043d01d61398121028501be1d180750375000e0378003015502461878c1c80eb0e440c7406f8006016411d82068007009c03a80031e0e086402c806f1d761a2414f80af02fa30740488da6815f086403a800900063c1c013805900de3aec14f80ec800701d4057805900de009c75d829f000603f40564003804e01d4057805900de000c32286311026002403ec05900fa086a076c14d1b3d03161e080c502d102be01380af01fa03b44e0802700b200540248b8f03fe0472076c027038502be0fc80af004e004c0f082d2815f00240138059138200545c18f81170101d610c805900de01d410a8027061a07b402c806f061a18c437386c901da01640378ebb053e0c3410a80af1b6614340a9407d8a1a01f2057c2ad015b36bc2868da680eb086403a805900de009c75d8623053e0804057852d02ee04a40ba80ad1b1605746c1421f9826305c06f8c20815f36ec5e0815d1b5d01d610c80af00ea01fe216821f1ec501d602c806f004e18c436a817500ea01fc10d839304660df20bacbb71776037c5e140ad82ea32340568da0815f02bc0138059043201bc31886d50dce08845dd8f2f17710886037863104361434001864500fb323c03e8d8e84371b543738d9d1e5e364203acd8b1afe360c03a8d7c84330164103801500262e1c2868b84842b10b418d8f63067209cc10c42098c621b9c15f8a390936107439640d3833e034c0ce4207804e27020e1c0131381048e13a84410246070c10a41f9804e01644e0801500262e1a0f8c2bd0c622aa4398853d0ba107b601380030c8232340298d9a83930dcc0bcc4f108ee12ac1f24111857a044417b415996ce088456d41119d062aa2085c03104ea3a0207dc035004e2cca07bc497057a090420286ab0d4e398c725872b04c20dfc48f85d307be07e407d40d3845e07c419281ca81a30cac6e140b384ee05e203dceb50c66276202cc0590df602cc03d81c8816701ec0598059046a034408282bb0cb60e442fc86d11ce63a52068c04b001a1a52059c07b01a6016404ec00d064501ee02c807b0222))) (q (q (ReplayFast.packedGroup 6 0x146468b843f016234641458d1080cb16843528e9c808b01ec0024037800a01ec022812d000a000c025800b00b2024428c8065006e144465b4037806e06cc65c80a7170901960028003008a012c0058059012214640218c7318ea024c21f82770093122433f40458016001402c80030122146403d804518ce19846394045817e003401a8045022e3302022c511092e0af47498cb6806f09dc21f8035060206aa005c00500b2000c28d800b01323192005c0050122002c01b801d0062146c03940378016012404880050a3614640018043006e33a467a804504ee01d403281d480eb000c6748cf501d201d2005c0050006146c28c804b025a002c67a804519ee09dc0f28faa814f07741b3807a80e714440b68dc28093001400180910a3614640058cf519da03ac57e400b8a360ac2002c18b01c2009406c800b0a32001419c8371080e028a002c00b09fe028c0248431000a1dd4039400581460704002819f037e097c308811280bf3f4c69e40058a32028c0e0905900920a24005850109fe271412f8197117a134c1c78387000a0ccc02f400b81c6039400584a3014e01c419b83970426028a005c00b0c0a029a005c0c10016181412e40c1809210c43c086050ee9002e2ac8781087a0e5c1998437000a002c24080c080930ecc1e1804881cb038401240e381c2009406cc0d90512035606a8baa81b3146404880d901ca038c078c0290719039669d8b1d057600a414e8d7081c7037c009838c81c3024406dcf810295036628d80ce81af35042878d46819f35042868d42819701b405140c59aae01b4062409181220592062c50f1ab902c6058807a8177000c676800d1bbd02be6a78c0b02de2c52056c0031a2a003471840979cc63a4412a409180060732016c02d08750226001805905e101fe1138be080fb09ec15a407b8342011203ac00300b2069403a8b9518ca33a467b8135058219d421186d1049901d6001803500f601d2029c00300a62c2a03dc0590006041c330806680f3069433e407585a205b4681406b96020054634400781b6032c003800b01260f1c49c8411093e0e5c06c406798e600645d14053800633d463980531a2d011600182e8808300340018059055a029200fc10500070114001801f00b2010409680748083007c00181fb00ce01ac03d81af03fa0914020802d05f1010603c806700820834719407b80ce01e402280bb184e3b1c625407980f2000c00f821100f2000c00f804500b201ba03cc01f000607ec022806700fa01ae00f82890005019e020801f00060574144834d00ce36ac6cd806b1b4d019e001801f025a0164022806700eb046c0374067808a007c001903506be0a2403d834a808b007c001839b00ce01141f940678006007c0ae845700b20d3413c903502e2019c13740418082043400f800303f601d403c801f02ba05dc001804100b240d413c835f00fe02246ef820d184d022601a8ec702ce02ea03fce2d041a312a03ccd81003e05740bb8da703fe000c6d2804100b20e6c81a810104f211641af831d041e30642f685fb0a7a14d44de4075803e000c0fd807500f2007c0ae817700fb14340ac849503a501e603a801f00f2000c81a835f00f70cbc01a807b0d920d1428683ab183501e607b801e80eb007c001804100b209e2020c01f0006016402080c500df019c1cd80f501ad010600f800303f6000c00f804102ba019c81a845704dd01060ae8003069a007a001c0590006022417f4003811201040ae801f0006013638e8f5701c20132031c5750b7a10a42cb40498426029a020c30d006a05740248003003e010403e807900c600640484063806a2ef45df8bc116de15944cf83ab00c50126186801f02ba05dc01a815d003e000c02480790082204c00c80ae809301f4020c15d003e000c0e085791ec610b403a816905de127c2cb83e508a2416200fc08900b2007c648805905c1007e037801f00920104054807f05f6009c067406f8082061200fc15d00920104037801f012e03c40a04097808201fc187818880ff010402480a9002a0bea037c0490152000a020c041009202a4037812b00123e045a7406f8082012405482d5001214347c08b508083012405480970082009c00481d702ba0c2c037850d1b5a3c1c4cf8da680df0574037899f1b5d01be783830b1b69012602480d1009202b403781850282040c105406f81c602b4024807f02ba01647b1842d00de0a1c1ce833906e60d1c7f8847705ea0f942ef818504ea0aec4e1891501ca2342071c0ad00fe05742bc842d01e60bbc19c81c10332165a056c04901a20124056818501c6012477a8df881c73bd402480ad0a1a3802056c049015a0342059c575033e02cc12940ad82ba01fc28c817f0aea012402c80ad01c604440b982850a1a381c1068c34820307040f389b10201044628c817f1ec60e740e7860b027d038e01a804902ba047c12282fb002a0942056c0490309018e031811c80930224024406f82ba3d8c216839d06720dc403884d9013d018e037870680930c34093807f02ba012402c806301c6049405640e3806e031c42c806502e63d8c2168157073a02d604f84db042d018e03f8049024a02b40ae805900c6066c0cf901904be038a031c15d02fe01642bb81e900c60c7c12d8f8305da1cec2cc84310c0a04fc17a81ea812f005402040638c0e) (ReplayFast.packedGroup 6 0xc288809d008500ce019807b077d00ce03d8d41164e0244019807b004a010424c8d69087e3ba45d583931ac5010600381d6806700cc020851105d1010604e8003161d00ce1ba809500f6027a005c0030016349a015c09302c5007e1e481d8800f001c015401d806a01e200bc27b0211002600e80a0800f00cc0048051006609d401880410096005c00680091306001c1674017801a002400b801d00b2007c0388ca08097010400180330012010c048805f0096021a02fc009000600cc01882751d76260c355805f12fe01ca020c03104ea000c019800900823aec35580ff00be25fc2e780738096319202fc0030012017c006800719e5017e00480071bd10106001800900b20332019c0730082001c13a80030066017c0568b090006010c0488ba10162006403b40ad800609d402f80430a1e02d4581824f1e46024400c813080bf145c05682bd00be260a056c511015901ce0038099017209d401980af00e60634057850f016b016463540af831a02bc058c05918e102be00a80768097100c02c804a8157032c63f40a79a6a14340658c7c80ff00dc051401f803e01fa04fc01f015d020e00f8082813b007c0b74093803e05aa048c01f0265022e00f90608113007c0974011803e0042035c31500d5021e1a7827c80f33ffc03d40779d0e01ea038c23d00f500de003803680bb000c012401f80ba007c065801f0315016e7c08024803f007c201805a80bb3c1400fc071003e017203ac2ad19ed01c6020805c80c70a0443a405f83261af202ec0dd00b2059200fc007003d016e02c80dc80a735b42868d6480a3001c06b404b99920024662403f821e012c01f4041800e028a01fc019157100ae0558007801209b421680070b9a00fc0158f6307220104028800303e609ac0128d2f18ee00cc16089d5093a054c03b89d280a30104015818500823d8c1c8800704da002403d8cc318ee34bc00e803302a501067b18391005600fc0038579085a0ce41af80510082009421c800900a61a947268e431e8a370c46d8ce880a70afc74a40518722000c0128041893a0102027c03101e100ae7b180070b9a04a4296826d069a055401f84390af210b400483831e2a0d7c23b877508a2136c01585cd04d602940f7804f03de01440f28193006a1112027c5cd04d6024c028403f800e173421683e506760364216857906760f9424480070b9a016c3ff80bd04da12ac26a803f004a000c03d82bb022a1a5c52081d903ee02dc0188043001e2f8a01fc007085a15e419d83e50722122401f8041835a275201fc26d000e10b419d839100f60f942e684ab09aa122402d87ff017a00244ea86d10daa19d4319803f1986017c16081f7028a02dc048403f807e08a4697403f803a31da015c2ef1341001e003826d0056321c0048d4b007e2c7c00a8041004a0d346b98bb503c21bb469e404186ea001c015803f0012352c019805d1af203cc076403f800e09b40158c870012352c019842d067234f41af808b176a0aec118402b800e0a5401280070082013c03c842d04da0024015830518f2350c045803f1751013e216833906de0dc404f87ff017a0024053845f042a136c26b8ec48083013c7b18391008201e40298fbb0161014e14a802480a304dc4a98905027a241a020c051085a085419c8f6307ee002413685790082018c03887ff017a181c029407186720dcc0388ff080c710b419c8f6307ee01443ff8579017a09b400482ad06e6014c0318071a03e17dc2cd825b0191014e190831f07ee0dcc0e584f103360f440434041885a0ce47b183f7072201441368041055a002435f80a480830d7c2bc8009004a010436a837d091206542094041808231e45888cc5003a08aa020c0410452007400b8ae28083088c66984470d65001e003807101120024136800d008210b42bc8f6306720fdc1af83730906166c1228053018601ea038c00904da000c00680a500ea1ffc21680bd042a3d8c19c80c7073a0dc405a807081130024001809c800f002400380bb0012000c2888cf6800f001c04485151c4d02262888007817e00d4001842d04da0224586804318ea0c6c7b1833919ce001c1c8835f1a0a09d475b83a105763bfc11881f71cd62e9205fc42d001200f406080bf1d3603ca06cc38302510306001845b036200d4136828d04ea177205fc0ed0111022e19c836f06e23d8c1c887ff0af202f41368e9b02ae0094058808b0daa0dec1be813b07421224042841309b63b12058c009019d022e1af808b013e10e40a784db1d8a396c042408b990e00cc3188fbb003a02140458cd4814f0ce41b8836f013e114409f40998006028a049c1df09850246001808480f3021403ac003001a010a039c0150ab9019e01480de809700f400a810e80930a245d6400f803a003a022c003009500de002817e801700c400180fd0012010c6878ef1087202a402c824700f100162808519012200140058037008a0124288803500ce00740068e330a2e0824717406784963e2c0e886aa80930114005800500060244021807300ce10fc13b807519f6012c04980491a3101d6002804500ce02440058075006d019e039800500060114005803500b21464681804b025a34b403381f11a3d01ce0488005001600dc022807300ea000c28c830880eb00d42d086a50dbe188c0c38f8a80e7002c00280030122)) (q (ReplayFast.packedGroup 5 0x4008809900060024007806d00c201bc07e80850026034c122801b00a5004e001814a8023000c02e8013077e3e040088013800e000c6ab8f811a65003e0548039000606e402680a28003003c00180010082004c042802f002a017400b843f01be00640fa839b01462eac036826518f90066001850d014601b40408c7f1ada006402440178006096200ac003011a1a447bf8d3a8027010401e833d006602747c0805c8023001c001815e801f001c02180010122004402c800f18d234345cc80190039003e02b833d0086000401e8033013a0044007803500b20aec04884991d26099a008c0070086027419e803d006602446648b91004a06446664001800201dc008400f800e016467c8d0318ce10fc13b841f1a0200dc68282bd001d004600882c50002334c00380df1991004600380290002004c001816500060cf4008800301be2c7400a8289002e009200ac003176620ac7bf4013800e01ec01040018002012c1744001800e00040148013002a016403580f904ee10fc16580e70cce3ad4465815b008e2b8200ac0070002332466982cb0d5a0d22009c0070002000c0098b13009e2c72009c0030002004c00a804500a2013c5d9405180060a24012824300fe0ee2022c00700060142014c00700ae000c014804b008a2c4c00a8051818a31ea022c0010006014458e8b1903ea06f402e839b162e011401f40518002000c00a804f01963212027c1510595012e0018b0f002a029a022c06d013500a60038003005200866988b0f00ce34ea008c02109620044042806900b500a6003800302ca0114122819f0052013c06f402983b6000c0148b1c808b013c1284041800e00b600181648037081400d402980520b4a00dc2bb003d005e1a88f7e801f019467d400d836a0462004c0cf008a00340048cf700b2029401b82de8013001c006804500120d040258ceb092e01ec15e82a2801b00241a0800d00f6003c020802d1b9a03ec00d400f800e00241a081dd00f6003402c800f1baa326c12586a2801f144405d807100f5002600380cf00be0164028807b00120af400b8071184a326c048814d001d01c615e80970dd10026067805f001a016403d80091941017e00380cf00b201140218ceb18ca029403d809101122bf404380211f1209d467a898300e90146067804b808201140168ce91666061400681b11b9a0af408540458006033a016c0410006011403d802d009633dc57e802700b202941418256809701ec288804b057a02ea025c07b0c3606c4085402d8006010c016807d15a900b60018043008a06c428a8c2907d600b2020c0cf01a2000c0208ced0176005c04e8c268083) (ReplayFast.packedGroup 4 0x10062000a000c00500c60002002c07b00071afc000c007000a000402e800301b5001e003802d0009000600280030002002409c83b900c2021408680fd0016004c05982bd048a014c102801e8013003c00380050006003404e80850012020c81a8e9b05120d7c02a841d033623a40ed85ed1ab5003e0078009000a000c006809d010a00bc0088005000634d47bf8f390155004600480050006003404e8085005e0004051850d00da05dc17e826318f9003e002800301a900360038009001a001474d9035083a0d7c00188e902c9003600380050006002c036803f011e0592005c099000b062c03b818b00b2001405280430016027414181628017001c0c5807b000a002c00481a5057641340e6400b8316016405282ad00010016021806103160164054802b00ed0006002800700220004004800f0086016432d8061199200941c882e90bf2126415d86d10d9e0b340454005800200240078043007602240118005199e34940778d130016080c583400b80f6009c0064005800e003c011801100020024021803b0112001407e80370236071c015800b19922e44630802519aa25d433c81348017001c000800901fa003c0218011006e06942568ef1087201ec0058235057609ac2b4867d034626aa008c105001f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27004 : (runProg 6 (evenMask 217) (s27004,get4 s27004 0) p27004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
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
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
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
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6523 := (m.poolC false [24, 57] [63] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h11 h13 h21 h50 h66 h75 h77 h83 h85 h89 h98 h110 h116 h118 h127
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
  have u9 := (R u13 (R u11 (R u1 Z417 1) 11) 13)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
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
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s27004 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4454,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1162 21),Z6030,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u112 Z2076 112),Z7093,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u127 Z3249 127),(R Z7808 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z282,Z4818,Z282,Z282⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),(R Z6518 u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨(R u112 Z2281 112),(R Z7223 u83 83),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3456⟩,⟨⟨Z497,Z5077,Z497,Z497⟩,⟨(R u32 Z1580 32),Z6799,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u113 Z2512 113),Z7543,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3821⟩,⟨⟨Z883,Z5264,Z883,Z883⟩,⟨Z1899,Z6909,Z1899,Z1899⟩,⟨Z2946,(R (R Z7699 u89 89) u116 116),Z2946,Z2946⟩,Z4114⟩⟩,⟨⟨⟨Z88,Z4526,Z88,Z88⟩,⟨(R u32 Z1215 32),Z6102,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2158 u34 34),(R Z7126 u89 89),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3317,(R (R Z7833 u116 116) u118 118),Z3317,Z3317⟩⟩,⟨⟨Z320,Z4926,Z320,Z320⟩,⟨(R u96 Z1444 96),Z6618,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2333,Z7264,Z2333,Z2333⟩,Z3533⟩,⟨⟨(R u11 (R Z534 u9 9) 11),Z5142,(R u11 (R Z534 u9 9) 11),(R u11 (R Z534 u9 9) 11)⟩,⟨(R u96 Z1645 96),(R Z6830 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u50 Z2643 50),(R Z7560 u118 118),(R u50 Z2643 50),(R u50 Z2643 50)⟩,Z3861⟩,⟨⟨Z941,Z5305,Z941,Z941⟩,⟨Z1977,Z6956,Z1977,Z1977⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7716 u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4214⟩⟩,⟨⟨⟨Z152,Z4630,Z152,Z152⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6191 u89 89),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u11 Z2204 11),(R Z7153 u118 118),(R u11 Z2204 11),(R u11 Z2204 11)⟩,Z3351⟩,⟨⟨Z377,Z4947,Z377,Z377⟩,⟨(R u21 (R u13 Z1486 13) 21),Z6724,(R u21 (R u13 Z1486 13) 21),(R u21 (R u13 Z1486 13) 21)⟩,⟨Z2401,Z7292,Z2401,Z2401⟩,Z3644⟩,⟨⟨(R u13 (R (R Z640 u5 5) u9 9) 13),Z5198,(R u13 (R (R Z640 u5 5) u9 9) 13),(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,⟨Z1783,Z6856,Z1783,Z1783⟩,⟨Z2754,(R (R Z7599 u83 83) u116 116),Z2754,Z2754⟩,Z3974⟩,⟨⟨Z1029,Z5603,Z1029,Z1029⟩,⟨Z2016,(R Z6988 u89 89),Z2016,Z2016⟩,⟨Z3088,Z7769,Z3088,Z3088⟩,Z4290⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4757,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1353,Z6390,Z1353,Z1353⟩,⟨(R Z2241 u75 75),(R Z7202 u83 83),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3424⟩,⟨⟨Z470,Z5042,Z470,Z470⟩,⟨(R u32 Z1534 32),Z6750,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u127 (R u112 Z2437 112) 127),(R Z7518 u89 89),(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,Z3701⟩,⟨⟨(R u13 (R u11 Z736 11) 13),Z5227,(R u13 (R u11 Z736 11) 13),(R u13 (R u11 Z736 11) 13)⟩,⟨Z1828,(R Z6872 u116 116),Z1828,Z1828⟩,⟨Z2836,(R Z7617 u83 83),Z2836,Z2836⟩,Z4050⟩,⟨⟨(R u21 Z1105 21),(R Z5903 u83 83),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u48 Z2035 48),Z7044,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u127 Z3143 127),(R Z7787 u118 118),(R u127 Z3143 127),(R u127 Z3143 127)⟩,Z4378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4474,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1173,Z6046,Z1173,Z1173⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7099 u83 83),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u127 Z3253 127),Z7812,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z293,Z4854,Z293,Z293⟩,⟨(R (R Z1411 u75 75) u83 83),Z6570,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨Z2295,(R Z7239 u89 89),Z2295,Z2295⟩,Z3505⟩,⟨⟨(R Z506 u66 66),Z5100,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u96 Z1603 96),Z6803,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2519 113),(R Z7547 u118 118),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3828⟩,⟨⟨Z897,Z5270,Z897,Z897⟩,⟨(R Z1919 u97 97),Z6913,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2978,(R Z7703 u89 89),Z2978,Z2978⟩,Z4134⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4542,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u96 Z1229 96),Z6138,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2165,(R Z7140 u118 118),Z2165,Z2165⟩,⟨Z3323,(R Z7837 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z335,Z4930,Z335,Z335⟩,⟨(R u96 Z1451 96),(R Z6658 u116 116),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2344 u77 77) u110 110),Z7268,(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,Z3559⟩,⟨⟨(R u11 Z567 11),Z5146,(R u11 Z567 11),(R u11 Z567 11)⟩,⟨(R u96 Z1650 96),(R (R Z6834 u89 89) u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2648,Z7564,Z2648,Z2648⟩,Z3868⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5363,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1993,(R Z6962 u83 83),Z1993,Z1993⟩,⟨(R u127 Z3037 127),(R (R Z7720 u89 89) u116 116),(R u127 Z3037 127),(R u127 Z3037 127)⟩,Z4238⟩⟩,⟨⟨⟨Z156,Z4674,Z156,Z156⟩,⟨Z1312,(R Z6210 u116 116),Z1312,Z1312⟩,⟨Z2217,(R (R Z7158 u116 116) u118 118),Z2217,Z2217⟩,Z3378⟩,⟨⟨Z382,Z4971,Z382,Z382⟩,⟨(R (R Z1516 u77 77) u85 85),Z6729,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2406 48),(R Z7494 u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3651⟩,⟨⟨(R u13 Z676 13),Z5202,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R (R Z1791 u33 33) u51 51),Z6860,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7603 u83 83),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3990⟩,⟨⟨(R (R Z1039 u83 83) u116 116),Z5660,(R (R Z1039 u83 83) u116 116),(R (R Z1039 u83 83) u116 116)⟩,⟨Z2020,(R Z7004 u118 118),Z2020,Z2020⟩,⟨(R (R Z3103 u116 116) u128 128),Z7773,(R (R Z3103 u116 116) u128 128),(R (R Z3103 u116 116) u128 128)⟩,Z4306⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4770,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1357 u89 89),(R Z6418 u83 83),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u48 Z2249 48),Z7208,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3433⟩,⟨⟨Z474,Z5060,Z474,Z474⟩,⟨(R u96 Z1548 96),Z6756,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2459 48),Z7531,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3708⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5239,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R u98 Z1848 98),Z6884,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2865,(R (R Z7621 u83 83) u116 116),Z2865,Z2865⟩,Z4066⟩,⟨⟨Z1138,Z5962,Z1138,Z1138⟩,⟨(R u48 Z2045 48),Z7049,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3156,Z7795,Z3156,Z3156⟩,Z4398⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4490,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R Z1198 u85 85),Z6066,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2116,(R Z7104 u83 83),Z2116,Z2116⟩,⟨(R u127 Z3257 127),(R (R Z7818 u116 116) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z298 u66 66),Z4910,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1419 32),Z6586,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u13 Z2308 13),(R (R Z7243 u89 89) u118 118),(R u13 Z2308 13),(R u13 Z2308 13)⟩,Z3515⟩,⟨⟨(R Z511 u66 66),Z5122,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u127 (R u96 Z1607 96) 127),(R Z6809 u83 83),(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u50 (R u49 Z2526 49) 50),(R (R Z7552 u116 116) u118 118),(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩,Z3832⟩,⟨⟨(R u50 Z901 50),Z5275,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1924,(R Z6946 u83 83),Z1924,Z1924⟩,⟨Z2985,(R (R Z7707 u89 89) u118 118),Z2985,Z2985⟩,Z4162⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z4574,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,⟨(R u96 Z1241 96),Z6154,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u98 Z2176 98),Z7145,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3327,(R Z7841 u116 116),Z3327,Z3327⟩⟩,⟨⟨Z349,Z4934,Z349,Z349⟩,⟨(R u96 Z1458 96),Z6702,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2351 48),Z7277,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3566⟩,⟨⟨(R Z614 u75 75),Z5183,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z6838 u89 89),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u50 Z2745 50),(R (R Z7581 u83 83) u89 89),(R u50 Z2745 50),(R u50 Z2745 50)⟩,Z3872⟩,⟨⟨Z992,Z5459,Z992,Z992⟩,⟨Z2004,(R Z6968 u83 83),Z2004,Z2004⟩,⟨Z3049,(R (R Z7724 u89 89) u118 118),Z3049,Z3049⟩,Z4258⟩⟩,⟨⟨⟨Z161,Z4710,Z161,Z161⟩,⟨Z1327,Z6226,Z1327,Z1327⟩,⟨Z2227,(R Z7162 u116 116),Z2227,Z2227⟩,Z3392⟩,⟨⟨Z398,Z4991,Z398,Z398⟩,⟨(R u32 Z1520 32),(R Z6735 u83 83),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2429 112),(R Z7498 u83 83),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3666⟩,⟨⟨Z697,Z5208,Z697,Z697⟩,⟨Z1799,(R Z6864 u118 118),Z1799,Z1799⟩,⟨(R u127 Z2822 127),(R (R Z7607 u83 83) u118 118),(R u127 Z2822 127),(R u127 Z2822 127)⟩,Z4006⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5720,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z2024,(R Z7023 u116 116),Z2024,Z2024⟩,⟨(R (R (R Z3127 u53 53) u57 57) u63 63),(R Z7777 u118 118),(R (R (R Z3127 u53 53) u57 57) u63 63),(R (R (R Z3127 u53 53) u57 57) u63 63)⟩,Z4326⟩⟩,⟨⟨⟨Z261,Z4775,Z261,Z261⟩,⟨(R u11 Z1368 11),(R (R Z6430 u83 83) u118 118),(R u11 Z1368 11),(R u11 Z1368 11)⟩,⟨(R u48 Z2260 48),Z7212,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3443⟩,⟨⟨Z478,Z5064,Z478,Z478⟩,⟨(R u96 Z1559 96),Z6760,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2473 112),Z7535,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3758⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5250,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u98 Z1859 98),(R Z6895 u116 116),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R (R Z2890 u118 118) u128 128),(R (R Z7625 u83 83) u118 118),(R (R Z2890 u118 118) u128 128),(R (R Z2890 u118 118) u128 128)⟩,Z4082⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z5986 u89 89),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u112 Z2061 112),(R Z7084 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3181,Z7799,Z3181,Z3181⟩,Z4414⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4506,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u32 Z1203 32),(R Z6082 u118 118),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2134 u97 97),(R (R Z7122 u89 89) u116 116),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R (R u127 Z3262 127) u128 128),(R Z7823 u118 118),(R (R u127 Z3262 127) u128 128),(R (R u127 Z3262 127) u128 128)⟩⟩,⟨⟨Z308,Z4922,Z308,Z308⟩,⟨(R u32 Z1430 32),Z6602,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u13 Z2313 13),Z7257,(R u13 Z2313 13),(R u13 Z2313 13)⟩,Z3524⟩,⟨⟨(R u11 Z522 11),Z5133,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u32 Z1631 32),(R Z6814 u83 83),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u113 Z2612 113),(R Z7556 u116 116),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3856⟩,⟨⟨(R Z930 u66 66),Z5293,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1954,Z6952,Z1954,Z1954⟩,⟨(R Z2994 u114 114),(R Z7711 u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4198⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4606,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u96 Z1247 96),Z6178,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2189,Z7149,Z2189,Z2189⟩,⟨Z3335,Z7849,Z3335,Z3335⟩⟩,⟨⟨Z353,Z4941,Z353,Z353⟩,⟨(R u13 Z1482 13),(R Z6718 u83 83),(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨(R u48 Z2361 48),(R Z7282 u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3617⟩,⟨⟨(R u13 Z622 13),Z5194,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R Z6851 u118 118),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨Z2749,(R (R Z7585 u83 83) u89 89),Z2749,Z2749⟩,Z3877⟩,⟨⟨Z1005,Z5529,Z1005,Z1005⟩,⟨Z2010,(R Z6984 u89 89),Z2010,Z2010⟩,⟨Z3077,(R Z7728 u89 89),Z3077,Z3077⟩,Z4274⟩⟩,⟨⟨⟨Z187,Z4739,Z187,Z187⟩,⟨Z1347,(R Z6378 u116 116),Z1347,Z1347⟩,⟨(R Z2237 u75 75),(R Z7166 u118 118),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3397⟩,⟨⟨Z405,Z5004,Z405,Z405⟩,⟨(R u32 Z1530 32),(R Z6742 u116 116),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u127 (R u112 Z2433 112) 127),(R Z7514 u89 89),(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,Z3677⟩,⟨⟨(R (R Z721 u77 77) u110 110),Z5216,(R (R Z721 u77 77) u110 110),(R (R Z721 u77 77) u110 110)⟩,⟨(R Z1814 u97 97),Z6868,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u127 Z2830 127),(R (R Z7613 u83 83) u118 118),(R u127 Z2830 127),(R u127 Z2830 127)⟩,Z4026⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5744,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z2028,(R Z7029 u118 118),Z2028,Z2028⟩,⟨(R u127 Z3134 127),(R Z7783 u116 116),(R u127 Z3134 127),(R u127 Z3134 127)⟩,Z4354⟩⟩,⟨⟨⟨Z267,Z4785,Z267,Z267⟩,⟨(R u11 Z1376 11),(R Z6498 u89 89),(R u11 Z1376 11),(R u11 Z1376 11)⟩,⟨(R u112 Z2274 112),(R Z7218 u83 83),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3449⟩,⟨⟨Z489,Z5068,Z489,Z489⟩,⟨(R u32 Z1573 32),(R Z6793 u83 83),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2483 112),Z7539,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3762⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5260,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1893 u5 5) u33 33),Z6903,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2927 113),(R Z7629 u83 83),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4098⟩,⟨⟨(R u21 Z1149 21),(R Z6005 u116 116),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u112 Z2070 112),(R Z7089 u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3207 u110 110) u128 128),(R Z7804 u116 116),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩,Z4434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z4458,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u21 Z1163 21),Z6034,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2083,Z7094,Z2083,Z2083⟩,⟨(R u127 Z3250 127),(R Z7809 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z287,Z4838,Z287,Z287⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z6522 u89 89),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u112 Z2285 112),(R Z7224 u83 83),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3500⟩,⟨⟨Z498,Z5083,Z498,Z498⟩,⟨(R u96 Z1599 96),(R Z6800 u116 116),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2514 113),Z7544,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3823⟩,⟨⟨Z894,Z5265,Z894,Z894⟩,⟨Z1905,Z6910,Z1905,Z1905⟩,⟨Z2959,(R (R Z7700 u89 89) u118 118),Z2959,Z2959⟩,Z4122⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4530,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u32 Z1218 32),(R Z6118 u83 83),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2161 u34 34),Z7137,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z3319,(R (R Z7834 u116 116) u118 118),Z3319,Z3319⟩⟩,⟨⟨(R Z322 u5 5),Z4927,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u96 Z1445 96),Z6622,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2335,Z7265,Z2335,Z2335⟩,Z3542⟩,⟨⟨(R u11 (R Z536 u9 9) 11),Z5143,(R u11 (R Z536 u9 9) 11),(R u11 (R Z536 u9 9) 11)⟩,⟨(R u96 Z1646 96),(R Z6831 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2645,Z7561,Z2645,Z2645⟩,Z3863⟩,⟨⟨Z944,Z5332,Z944,Z944⟩,⟨Z1989,Z6957,Z1989,Z1989⟩,⟨(R (R (R Z3025 u51 51) u57 57) u63 63),(R Z7717 u89 89),(R (R (R Z3025 u51 51) u57 57) u63 63),(R (R (R Z3025 u51 51) u57 57) u63 63)⟩,Z4218⟩⟩,⟨⟨⟨Z153,Z4634,Z153,Z153⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6198,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u11 Z2205 11),Z7154,(R u11 Z2205 11),(R u11 Z2205 11)⟩,Z3352⟩,⟨⟨Z378,Z4950,Z378,Z378⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R Z6725 u116 116),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2402 48),(R (R Z7490 u83 83) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3645⟩,⟨⟨(R u13 (R (R Z643 u5 5) u9 9) 13),Z5199,(R u13 (R (R Z643 u5 5) u9 9) 13),(R u13 (R (R Z643 u5 5) u9 9) 13)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6857 u116 116),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2787,(R (R Z7600 u83 83) u118 118),Z2787,Z2787⟩,Z3978⟩,⟨⟨(R Z1036 u83 83),Z5656,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z2017,(R Z6990 u89 89),Z2017,Z2017⟩,⟨Z3094,(R Z7770 u116 116),Z3094,Z3094⟩,Z4294⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4760,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R Z1354 u89 89),Z6394,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2242,(R Z7204 u89 89),Z2242,Z2242⟩,Z3427⟩,⟨⟨Z471,Z5057,Z471,Z471⟩,⟨(R u32 Z1535 32),(R Z6751 u83 83),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2456 48),(R Z7519 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3703⟩,⟨⟨(R u13 (R u11 Z737 11) 13),Z5230,(R u13 (R u11 Z737 11) 13),(R u13 (R u11 Z737 11) 13)⟩,⟨Z1843,(R Z6873 u116 116),Z1843,Z1843⟩,⟨Z2840,(R (R (R Z7618 u83 83) u116 116) u118 118),Z2840,Z2840⟩,Z4054⟩,⟨⟨Z1114,Z5951,Z1114,Z1114⟩,⟨(R u48 Z2038 48),Z7045,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u127 Z3145 127),(R Z7788 u118 118),(R u127 Z3145 127),(R u127 Z3145 127)⟩,Z4382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4478,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1195 u83 83) u85 85),(R Z6050 u83 83),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7101 u83 83) u116 116),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u127 Z3254 127),Z7813,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z294 u66 66),Z4889,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),Z6574,(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨(R u13 Z2302 13),(R Z7240 u89 89),(R u13 Z2302 13),(R u13 Z2302 13)⟩,Z3506⟩,⟨⟨(R Z507 u66 66),Z5104,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u96 Z1604 96),Z6804,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),Z7548,(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩,Z3829⟩,⟨⟨(R u50 Z898 50),Z5271,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R Z1920 u97 97),Z6914,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2979,(R Z7704 u89 89),Z2979,Z2979⟩,Z4142⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z4558,(R u11 (R u1 Z99 1) 11),(R u11 (R u1 Z99 1) 11)⟩,⟨(R u96 Z1232 96),Z6142,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2166,Z7141,Z2166,Z2166⟩,⟨Z3324,(R Z7838 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z344,Z4931,Z344,Z344⟩,⟨(R u96 Z1452 96),(R Z6682 u118 118),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2345 u77 77) u110 110),Z7269,(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,Z3560⟩,⟨⟨Z591,Z5160,Z591,Z591⟩,⟨(R u96 Z1652 96),(R Z6835 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2718 113),Z7565,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3869⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5368,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1996,(R (R Z6965 u83 83) u116 116),Z1996,Z1996⟩,⟨(R u127 Z3042 127),(R (R Z7721 u89 89) u116 116),(R u127 Z3042 127),(R u127 Z3042 127)⟩,Z4242⟩⟩,⟨⟨⟨Z158,Z4678,Z158,Z158⟩,⟨Z1315,(R Z6214 u118 118),Z1315,Z1315⟩,⟨Z2218,(R Z7159 u116 116),Z2218,Z2218⟩,Z3384⟩,⟨⟨Z383,Z4974,Z383,Z383⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z6730,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2408 48),(R (R Z7495 u83 83) u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3654⟩,⟨⟨(R u13 Z677 13),Z5203,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨Z1796,Z6861,Z1796,Z1796⟩,⟨(R (R (R Z2813 u51 51) u53 53) u63 63),(R Z7604 u83 83),(R (R (R Z2813 u51 51) u53 53) u63 63),(R (R (R Z2813 u51 51) u53 53) u63 63)⟩,Z3994⟩,⟨⟨(R (R Z1040 u83 83) u116 116),Z5666,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨Z2021,(R Z7016 u116 116),Z2021,Z2021⟩,⟨(R (R Z3104 u116 116) u128 128),Z7774,(R (R Z3104 u116 116) u128 128),(R (R Z3104 u116 116) u128 128)⟩,Z4314⟩⟩,⟨⟨⟨Z247,Z4772,Z247,Z247⟩,⟨(R Z1358 u89 89),(R Z6422 u83 83),(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u48 Z2254 48),(R Z7209 u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3434⟩,⟨⟨Z475,Z5061,Z475,Z475⟩,⟨(R u96 Z1556 96),Z6757,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2460 48),Z7532,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3710⟩,⟨⟨(R Z774 u77 77),Z5241,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1851,Z6887,Z1851,Z1851⟩,⟨Z2866,(R (R Z7622 u83 83) u116 116),Z2866,Z2866⟩,Z4070⟩,⟨⟨(R Z1142 u85 85),Z5974,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2048 48),Z7050,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3158,Z7796,Z3158,Z3158⟩,Z4402⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4494,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1199 u83 83),Z6074,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R Z2130 u97 97),(R Z7119 u89 89),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R (R u127 Z3258 127) u128 128),(R Z7819 u116 116),(R (R u127 Z3258 127) u128 128),(R (R u127 Z3258 127) u128 128)⟩⟩,⟨⟨(R Z299 u66 66),Z4915,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1420 32),Z6590,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u13 Z2310 13),(R Z7244 u89 89),(R u13 Z2310 13),(R u13 Z2310 13)⟩,Z3519⟩,⟨⟨(R u11 Z517 11),Z5123,(R u11 Z517 11),(R u11 Z517 11)⟩,⟨(R u127 (R u96 Z1608 96) 127),(R Z6811 u83 83),(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7553 u116 116),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3852⟩,⟨⟨(R u50 Z902 50),Z5280,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨Z1934,(R Z6948 u89 89),Z1934,Z1934⟩,⟨Z2988,(R Z7708 u89 89),Z2988,Z2988⟩,Z4166⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z4578,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,⟨(R u96 Z1242 96),Z6158,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u98 Z2177 98),(R Z7146 u116 116),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3328,(R Z7842 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z350,Z4935,Z350,Z350⟩,⟨Z1466,Z6713,Z1466,Z1466⟩,⟨(R u48 Z2352 48),(R (R Z7278 u116 116) u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3613⟩,⟨⟨(R Z616 u75 75),Z5184,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u98 Z1749 98),Z6848,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u50 Z2746 50),(R (R (R Z7582 u83 83) u89 89) u116 116),(R u50 Z2746 50),(R u50 Z2746 50)⟩,Z3874⟩,⟨⟨Z993,Z5495,Z993,Z993⟩,⟨Z2006,(R Z6969 u83 83),Z2006,Z2006⟩,⟨Z3052,(R (R Z7725 u89 89) u118 118),Z3052,Z3052⟩,Z4262⟩⟩,⟨⟨⟨Z165,Z4714,Z165,Z165⟩,⟨Z1328,(R Z6350 u83 83),Z1328,Z1328⟩,⟨Z2229,(R Z7163 u118 118),Z2229,Z2229⟩,Z3393⟩,⟨⟨Z401,Z4992,Z401,Z401⟩,⟨(R u32 Z1521 32),(R Z6737 u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u127 (R u112 Z2430 112) 127),(R Z7499 u83 83),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,Z3668⟩,⟨⟨Z714,Z5211,Z714,Z714⟩,⟨Z1800,Z6865,Z1800,Z1800⟩,⟨(R u127 Z2827 127),(R Z7608 u83 83),(R u127 Z2827 127),(R u127 Z2827 127)⟩,Z4010⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5733,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z2025,(R Z7024 u116 116),Z2025,Z2025⟩,⟨(R (R Z3130 u53 53) u57 57),Z7780,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4334⟩⟩,⟨⟨⟨Z262,Z4776,Z262,Z262⟩,⟨(R u11 Z1370 11),(R Z6434 u83 83),(R u11 Z1370 11),(R u11 Z1370 11)⟩,⟨(R u48 Z2261 48),Z7213,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3445⟩,⟨⟨Z479,Z5065,Z479,Z479⟩,⟨(R u96 Z1560 96),Z6761,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2474 112),Z7536,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3759⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5252,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1869 u116 116),(R Z6896 u118 118),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R (R Z2892 u116 116) u118 118) u128 128),(R (R Z7626 u83 83) u118 118),(R (R (R Z2892 u116 116) u118 118) u128 128),(R (R (R Z2892 u116 116) u118 118) u128 128)⟩,Z4086⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z5994,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u112 Z2064 112),Z7086,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3182,Z7800,Z3182,Z3182⟩,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4514,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1206 32),Z6086,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2135 u97 97),(R (R Z7123 u89 89) u118 118),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7824 u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z309,Z4923,Z309,Z309⟩,⟨(R u32 Z1431 32),(R Z6606 u116 116),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u13 Z2314 13),Z7258,(R u13 Z2314 13),(R u13 Z2314 13)⟩,Z3525⟩,⟨⟨(R u11 Z529 11),Z5138,(R u11 Z529 11),(R u11 Z529 11)⟩,⟨(R u32 Z1642 32),(R Z6815 u83 83),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2613 113),(R Z7557 u118 118),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3858⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z5298,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u98 Z1957 98),(R Z6953 u116 116),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R Z2996 u114 114),(R (R Z7712 u89 89) u116 116),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4202⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4610,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1255,Z6179,Z1255,Z1255⟩,⟨(R u11 Z2193 11),Z7150,(R u11 Z2193 11),(R u11 Z2193 11)⟩,⟨Z3337,Z7851,Z3337,Z3337⟩⟩,⟨⟨Z354,Z4942,Z354,Z354⟩,⟨(R u21 (R u13 Z1483 13) 21),(R Z6720 u89 89),(R u21 (R u13 Z1483 13) 21),(R u21 (R u13 Z1483 13) 21)⟩,⟨(R u48 Z2362 48),(R Z7284 u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3618⟩,⟨⟨(R u13 Z628 13),Z5195,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z6852,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨Z2750,(R (R Z7586 u83 83) u89 89),Z2750,Z2750⟩,Z3878⟩,⟨⟨Z1014,Z5537,Z1014,Z1014⟩,⟨Z2013,(R Z6985 u89 89),Z2013,Z2013⟩,⟨Z3078,(R Z7729 u89 89),Z3078,Z3078⟩,Z4278⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4745,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1348,(R Z6381 u118 118),Z1348,Z1348⟩,⟨(R Z2238 u75 75),Z7167,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3399⟩,⟨⟨(R u65 Z441 65),Z5007,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1531 32),Z6744,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2434 112),(R Z7515 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3680⟩,⟨⟨(R Z723 u110 110),Z5217,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R Z1815 u97 97),(R (R Z6869 u116 116) u118 118),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u127 Z2831 127),(R Z7614 u83 83),(R u127 Z2831 127),(R u127 Z2831 127)⟩,Z4030⟩,⟨⟨Z1095,Z5745,Z1095,Z1095⟩,⟨Z2029,Z7039,Z2029,Z2029⟩,⟨(R u127 Z3135 127),(R Z7784 u116 116),(R u127 Z3135 127),(R u127 Z3135 127)⟩,Z4362⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4787,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u11 Z1377 11),(R Z6502 u89 89),(R u11 Z1377 11),(R u11 Z1377 11)⟩,⟨(R u112 Z2275 112),(R Z7220 u83 83),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3452⟩,⟨⟨Z491,Z5069,Z491,Z491⟩,⟨(R u32 Z1574 32),(R Z6795 u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2485 112),(R Z7540 u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3763⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5261,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6904 u83 83),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2930 113),(R Z7630 u83 83),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4102⟩,⟨⟨(R u21 Z1151 21),(R Z6006 u116 116),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u112 Z2071 112),(R Z7090 u118 118),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R (R Z3208 u110 110) u118 118) u128 128),(R Z7805 u116 116),(R (R (R Z3208 u110 110) u118 118) u128 128),(R (R (R Z3208 u110 110) u118 118) u128 128)⟩,Z4438⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4462,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1164 21),Z6035,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z2104 u33 33) u57 57),(R (R Z7096 u83 83) u89 89),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R u127 Z3251 127),(R Z7810 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z288,Z4839,Z288,Z288⟩,⟨(R (R Z1409 u75 75) u89 89),(R Z6523 u89 89),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u112 Z2286 112),(R Z7225 u83 83),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3501⟩,⟨⟨Z501,Z5091,Z501,Z501⟩,⟨(R u96 Z1601 96),(R Z6801 u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2515 113),Z7545,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3824⟩,⟨⟨Z895,Z5266,Z895,Z895⟩,⟨Z1911,(R Z6911 u116 116),Z1911,Z1911⟩,⟨Z2962,(R Z7701 u89 89),Z2962,Z2962⟩,Z4126⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z4534,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,⟨(R u32 Z1219 32),(R Z6126 u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2162 u34 34),Z7138,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3320,(R (R Z7835 u116 116) u118 118),Z3320,Z3320⟩⟩,⟨⟨(R Z323 u5 5),Z4928,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u96 Z1446 96),Z6638,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2338,(R Z7266 u116 116),Z2338,Z2338⟩,Z3555⟩,⟨⟨(R u11 (R Z538 u9 9) 11),Z5144,(R u11 (R Z538 u9 9) 11),(R u11 (R Z538 u9 9) 11)⟩,⟨(R u96 Z1648 96),(R Z6832 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2646,Z7562,Z2646,Z2646⟩,Z3864⟩,⟨⟨(R Z957 u17 17),Z5353,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1990,Z6958,Z1990,Z1990⟩,⟨(R u127 Z3031 127),(R (R (R Z7718 u89 89) u116 116) u118 118),(R u127 Z3031 127),(R u127 Z3031 127)⟩,Z4222⟩⟩,⟨⟨⟨Z154,Z4638,Z154,Z154⟩,⟨Z1307,Z6202,Z1307,Z1307⟩,⟨(R u11 Z2208 11),Z7156,(R u11 Z2208 11),(R u11 Z2208 11)⟩,Z3372⟩,⟨⟨Z379,Z4962,Z379,Z379⟩,⟨(R (R Z1514 u85 85) u89 89),Z6727,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2403 48),(R Z7492 u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3647⟩,⟨⟨(R u13 (R (R Z644 u5 5) u9 9) 13),Z5200,(R u13 (R (R Z644 u5 5) u9 9) 13),(R u13 (R (R Z644 u5 5) u9 9) 13)⟩,⟨(R (R Z1788 u33 33) u51 51),(R Z6858 u118 118),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨Z2797,(R Z7601 u83 83),Z2797,Z2797⟩,Z3982⟩,⟨⟨(R (R Z1037 u83 83) u116 116),Z5658,(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨Z2018,(R Z6991 u89 89),Z2018,Z2018⟩,⟨(R (R Z3099 u116 116) u128 128),(R Z7771 u118 118),(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩,Z4298⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4763,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1355 u89 89),(R (R Z6406 u83 83) u89 89),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2247 48),Z7206,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3428⟩,⟨⟨Z472,Z5058,Z472,Z472⟩,⟨(R u96 Z1546 96),(R Z6753 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2457 48),(R Z7520 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3704⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5235,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R u98 Z1845 98),Z6878,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2841,(R (R Z7619 u83 83) u116 116),Z2841,Z2841⟩,Z4058⟩,⟨⟨Z1121,Z5954,Z1121,Z1121⟩,⟨(R u48 Z2039 48),(R Z7047 u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u127 Z3146 127),(R Z7790 u118 118),(R u127 Z3146 127),(R u127 Z3146 127)⟩,Z4386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4482,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1196 u83 83) u85 85),(R Z6058 u89 89),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7102 u83 83) u118 118),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u127 Z3255 127),Z7815,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z295 u66 66),Z4904,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1413,(R Z6578 u116 116),Z1413,Z1413⟩,⟨(R u13 Z2304 13),(R Z7241 u89 89),(R u13 Z2304 13),(R u13 Z2304 13)⟩,Z3510⟩,⟨⟨(R Z509 u66 66),Z5107,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u127 (R u96 Z1605 96) 127),Z6805,(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R u50 (R u49 Z2523 49) 50),Z7550,(R u50 (R u49 Z2523 49) 50),(R u50 (R u49 Z2523 49) 50)⟩,Z3830⟩,⟨⟨(R u50 Z899 50),Z5272,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R Z1922 u97 97),Z6915,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2982,(R Z7705 u89 89),Z2982,Z2982⟩,Z4146⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4566,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 Z1235 96),(R Z6146 u116 116),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u98 Z2170 98),Z7143,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3325,(R Z7839 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z347,Z4932,Z347,Z347⟩,⟨(R u96 Z1456 96),(R Z6686 u118 118),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z2346 u77 77) u110 110),Z7270,(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,Z3561⟩,⟨⟨(R Z612 u75 75),Z5173,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u96 Z1653 96),(R Z6836 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2719 113),Z7566,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3870⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z5380,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z2001,(R (R Z6966 u83 83) u118 118),Z2001,Z2001⟩,⟨(R u127 Z3043 127),(R (R Z7722 u89 89) u116 116),(R u127 Z3043 127),(R u127 Z3043 127)⟩,Z4246⟩⟩,⟨⟨⟨Z159,Z4682,Z159,Z159⟩,⟨Z1316,Z6218,Z1316,Z1316⟩,⟨Z2223,(R Z7160 u116 116),Z2223,Z2223⟩,Z3385⟩,⟨⟨Z386,Z4979,Z386,Z386⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z6731,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2410 48),(R (R Z7496 u83 83) u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3663⟩,⟨⟨(R u13 Z679 13),Z5205,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨Z1797,Z6862,Z1797,Z1797⟩,⟨(R u127 Z2818 127),(R Z7605 u83 83),(R u127 Z2818 127),(R u127 Z2818 127)⟩,Z3998⟩,⟨⟨(R Z1041 u116 116),Z5681,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z2022,Z7018,Z2022,Z2022⟩,⟨Z3105,Z7775,Z3105,Z3105⟩,Z4318⟩⟩,⟨⟨⟨Z258,Z4773,Z258,Z258⟩,⟨Z1359,(R (R Z6425 u83 83) u116 116),Z1359,Z1359⟩,⟨(R u48 Z2255 48),(R Z7210 u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3436⟩,⟨⟨Z476,Z5062,Z476,Z476⟩,⟨(R u96 Z1557 96),(R Z6758 u116 116),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2463 48),(R Z7533 u116 116),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3715⟩,⟨⟨Z777,Z5242,Z777,Z777⟩,⟨Z1853,(R Z6888 u83 83),Z1853,Z1853⟩,⟨Z2876,(R (R Z7623 u83 83) u118 118),Z2876,Z2876⟩,Z4074⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R Z5977 u83 83),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u48 Z2050 48),Z7051,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3163,(R Z7797 u116 116),Z3163,Z3163⟩,Z4406⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4498,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1200 u83 83) u85 85),(R Z6078 u116 116),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R Z2131 u97 97),(R Z7120 u89 89),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R (R u127 Z3260 127) u128 128),(R Z7820 u116 116),(R (R u127 Z3260 127) u128 128),(R (R u127 Z3260 127) u128 128)⟩⟩,⟨⟨Z300,Z4916,Z300,Z300⟩,⟨(R u32 Z1425 32),Z6594,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u13 Z2311 13),(R Z7245 u89 89),(R u13 Z2311 13),(R u13 Z2311 13)⟩,Z3521⟩,⟨⟨(R u11 Z518 11),Z5127,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u32 Z1628 32),(R (R Z6812 u83 83) u116 116),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7554 u116 116),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3854⟩,⟨⟨(R u50 Z903 50),Z5286,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R Z1950 u34 34),Z6950,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2991,(R Z7709 u89 89),Z2991,Z2991⟩,Z4190⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4590,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 Z1244 96),Z6162,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u98 Z2182 98),(R Z7147 u118 118),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z3331,(R Z7844 u118 118),Z3331,Z3331⟩⟩,⟨⟨Z351,Z4938,Z351,Z351⟩,⟨(R u13 Z1472 13),Z6714,(R u13 Z1472 13),(R u13 Z1472 13)⟩,⟨(R u48 Z2359 48),(R Z7279 u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3615⟩,⟨⟨Z617,Z5185,Z617,Z617⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z6849,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u50 Z2747 50),(R (R (R Z7583 u83 83) u89 89) u118 118),(R u50 Z2747 50),(R u50 Z2747 50)⟩,Z3875⟩,⟨⟨Z999,Z5524,Z999,Z999⟩,⟨Z2007,(R Z6970 u83 83),Z2007,Z2007⟩,⟨Z3054,(R (R Z7726 u89 89) u118 118),Z3054,Z3054⟩,Z4266⟩⟩,⟨⟨⟨Z177,Z4722,Z177,Z177⟩,⟨Z1330,(R Z6358 u89 89),Z1330,Z1330⟩,⟨Z2232,(R Z7164 u118 118),Z2232,Z2232⟩,Z3394⟩,⟨⟨Z403,Z4994,Z403,Z403⟩,⟨(R u32 Z1522 32),Z6739,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2431 112),(R Z7500 u83 83),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3670⟩,⟨⟨(R (R Z719 u77 77) u110 110),Z5212,(R (R Z719 u77 77) u110 110),(R (R Z719 u77 77) u110 110)⟩,⟨(R Z1812 u97 97),Z6866,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u127 Z2828 127),(R Z7611 u83 83),(R u127 Z2828 127),(R u127 Z2828 127)⟩,Z4014⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5738,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z2026,(R Z7025 u116 116),Z2026,Z2026⟩,⟨(R (R (R Z3131 u53 53) u57 57) u63 63),Z7781,(R (R (R Z3131 u53 53) u57 57) u63 63),(R (R (R Z3131 u53 53) u57 57) u63 63)⟩,Z4338⟩⟩,⟨⟨⟨Z263,Z4778,Z263,Z263⟩,⟨(R u11 Z1374 11),(R Z6442 u83 83),(R u11 Z1374 11),(R u11 Z1374 11)⟩,⟨(R u112 Z2269 112),Z7214,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3446⟩,⟨⟨(R Z484 u9 9),Z5066,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1561 96),Z6762,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2476 112),Z7537,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3760⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5253,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1871,Z6897,Z1871,Z1871⟩,⟨(R u113 Z2921 113),(R Z7627 u83 83),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4090⟩,⟨⟨(R Z1147 u118 118),Z5998,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u112 Z2065 112),Z7087,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3184,Z7801,Z3184,Z3184⟩,Z4426⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4518,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u32 Z1209 32),Z6090,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2136,(R Z7124 u89 89),Z2136,Z2136⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7825 u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z310,Z4924,Z310,Z310⟩,⟨(R u32 Z1432 32),(R Z6610 u118 118),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u13 Z2315 13),(R Z7259 u116 116),(R u13 Z2315 13),(R u13 Z2315 13)⟩,Z3528⟩,⟨⟨(R u11 Z531 11),Z5140,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u96 Z1643 96),(R Z6816 u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2615 113),(R Z7558 u118 118),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3859⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z5303,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u98 Z1963 98),(R Z6954 u118 118),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R Z2997 u114 114),(R (R Z7713 u89 89) u118 118),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4206⟩⟩,⟨⟨⟨Z141,Z4614,Z141,Z141⟩,⟨(R (R Z1275 u9 9) u17 17),(R Z6182 u83 83),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u11 Z2202 11),Z7151,(R u11 Z2202 11),(R u11 Z2202 11)⟩,Z3338⟩,⟨⟨Z359,Z4944,Z359,Z359⟩,⟨(R u21 Z1484 21),Z6722,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2363 48),(R Z7286 u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3619⟩,⟨⟨(R u13 Z634 13),Z5196,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨Z1765,Z6853,Z1765,Z1765⟩,⟨(R u50 Z2752 50),(R (R Z7587 u83 83) u89 89),(R u50 Z2752 50),(R u50 Z2752 50)⟩,Z3879⟩,⟨⟨Z1015,Z5582,Z1015,Z1015⟩,⟨Z2014,(R (R Z6986 u89 89) u116 116),Z2014,Z2014⟩,⟨Z3081,(R Z7730 u89 89),Z3081,Z3081⟩,Z4282⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4751,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1350,(R Z6382 u118 118),Z1350,Z1350⟩,⟨(R Z2239 u75 75),Z7170,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3412⟩,⟨⟨(R (R (R Z455 u75 75) u77 77) u89 89),Z5030,(R (R (R Z455 u75 75) u77 77) u89 89),(R (R (R Z455 u75 75) u77 77) u89 89)⟩,⟨(R u32 Z1532 32),Z6745,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u127 (R u112 Z2435 112) 127),(R (R Z7516 u89 89) u116 116),(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,Z3688⟩,⟨⟨Z724,Z5223,Z724,Z724⟩,⟨(R Z1817 u97 97),(R Z6870 u116 116),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2832,(R Z7615 u83 83),Z2832,Z2832⟩,Z4034⟩,⟨⟨(R u21 Z1101 21),Z5883,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2030,(R Z7040 u83 83),Z2030,Z2030⟩,⟨Z3138,(R Z7785 u116 116),Z3138,Z3138⟩,Z4370⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4791,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u11 Z1379 11),(R Z6506 u89 89),(R u11 Z1379 11),(R u11 Z1379 11)⟩,⟨(R u112 Z2279 112),(R (R Z7221 u83 83) u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3454⟩,⟨⟨Z492,Z5070,Z492,Z492⟩,⟨(R u32 Z1575 32),Z6797,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R (R u112 (R Z2487 u110 110) 112) u128 128),(R Z7541 u118 118),(R (R u112 (R Z2487 u110 110) 112) u128 128),(R (R u112 (R Z2487 u110 110) 112) u128 128)⟩,Z3764⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5262,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6906 u89 89),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2933 113),(R Z7697 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4106⟩,⟨⟨(R u21 Z1160 21),Z6018,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u112 Z2073 112),Z7091,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R (R Z3210 u110 110) u118 118) u128 128),(R Z7806 u116 116),(R (R (R Z3210 u110 110) u118 118) u128 128),(R (R (R Z3210 u110 110) u118 118) u128 128)⟩,Z4446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4470,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1167,Z6045,Z1167,Z1167⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7098 u83 83),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u127 Z3252 127),(R Z7811 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z289,Z4843,Z289,Z289⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),(R Z6526 u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨(R u112 Z2287 112),(R Z7226 u83 83),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3503⟩,⟨⟨Z504,Z5097,Z504,Z504⟩,⟨(R u127 (R u96 Z1602 96) 127),Z6802,(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨(R u113 Z2517 113),(R Z7546 u116 116),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3825⟩,⟨⟨(R u50 Z896 50),Z5268,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R Z1918 u97 97),(R Z6912 u118 118),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2965,(R Z7702 u89 89),Z2965,Z2965⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4538,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u32 Z1221 32),Z6134,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u98 Z2164 98),(R Z7139 u116 116),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3321,(R (R Z7836 u116 116) u118 118),Z3321,Z3321⟩⟩,⟨⟨(R Z326 u5 5),Z4929,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u96 Z1450 96),Z6646,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R Z2343 u77 77) u110 110),(R Z7267 u118 118),(R (R Z2343 u77 77) u110 110),(R (R Z2343 u77 77) u110 110)⟩,Z3557⟩,⟨⟨Z565,Z5145,Z565,Z565⟩,⟨(R u96 Z1649 96),(R (R Z6833 u89 89) u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2647,Z7563,Z2647,Z2647⟩,Z3866⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5357,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1992,(R (R Z6960 u83 83) u89 89),Z1992,Z1992⟩,⟨(R u127 Z3032 127),(R (R Z7719 u89 89) u116 116),(R u127 Z3032 127),(R u127 Z3032 127)⟩,Z4230⟩⟩,⟨⟨⟨Z155,Z4650,Z155,Z155⟩,⟨Z1311,Z6206,Z1311,Z1311⟩,⟨(R u11 Z2209 11),Z7157,(R u11 Z2209 11),(R u11 Z2209 11)⟩,Z3375⟩,⟨⟨Z380,Z4968,Z380,Z380⟩,⟨(R (R Z1515 u77 77) u89 89),Z6728,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2405 48),(R Z7493 u83 83),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3649⟩,⟨⟨Z671,Z5201,Z671,Z671⟩,⟨(R (R Z1789 u33 33) u51 51),Z6859,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u63 63),(R Z7602 u83 83),(R (R (R Z2809 u51 51) u53 53) u63 63),(R (R (R Z2809 u51 51) u53 53) u63 63)⟩,Z3986⟩,⟨⟨(R (R Z1038 u83 83) u116 116),Z5659,(R (R Z1038 u83 83) u116 116),(R (R Z1038 u83 83) u116 116)⟩,⟨Z2019,(R Z7003 u116 116),Z2019,Z2019⟩,⟨(R Z3101 u128 128),Z7772,(R Z3101 u128 128),(R Z3101 u128 128)⟩,Z4302⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4769,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1356 u89 89),(R Z6414 u83 83),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u48 Z2248 48),Z7207,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3430⟩,⟨⟨Z473,Z5059,Z473,Z473⟩,⟨(R u96 Z1547 96),Z6755,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2458 48),(R Z7521 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3706⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5237,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R u98 Z1846 98),Z6879,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2864,(R (R Z7620 u83 83) u116 116),Z2864,Z2864⟩,Z4062⟩,⟨⟨Z1133,Z5958,Z1133,Z1133⟩,⟨(R u48 Z2044 48),(R Z7048 u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u127 Z3147 127),Z7792,(R u127 Z3147 127),(R u127 Z3147 127)⟩,Z4390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4486,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1197 u83 83) u85 85),(R Z6059 u89 89),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2110,(R Z7103 u83 83),Z2110,Z2110⟩,⟨(R u127 Z3256 127),Z7817,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z296 u66 66),Z4909,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1414 32),(R Z6582 u118 118),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u13 Z2305 13),(R (R Z7242 u89 89) u116 116),(R u13 Z2305 13),(R u13 Z2305 13)⟩,Z3512⟩,⟨⟨(R Z510 u66 66),Z5116,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1606 96),(R (R Z6807 u83 83) u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u50 (R u49 Z2524 49) 50),Z7551,(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩,Z3831⟩,⟨⟨Z900,Z5274,Z900,Z900⟩,⟨(R Z1923 u97 97),Z6916,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2984,(R (R Z7706 u89 89) u116 116),Z2984,Z2984⟩,Z4154⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4570,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u96 Z1238 96),(R Z6150 u118 118),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u98 Z2171 98),Z7144,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3326,(R Z7840 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z348,Z4933,Z348,Z348⟩,⟨(R u96 Z1457 96),Z6694,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2349 48),(R Z7272 u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3564⟩,⟨⟨(R Z613 u75 75),Z5178,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u96 Z1655 96),(R Z6837 u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2724 113),(R (R Z7579 u83 83) u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3871⟩,⟨⟨Z989,Z5450,Z989,Z989⟩,⟨Z2002,(R Z6967 u83 83),Z2002,Z2002⟩,⟨(R u127 Z3044 127),(R (R Z7723 u89 89) u118 118),(R u127 Z3044 127),(R u127 Z3044 127)⟩,Z4254⟩⟩,⟨⟨⟨Z160,Z4686,Z160,Z160⟩,⟨Z1317,Z6222,Z1317,Z1317⟩,⟨Z2226,(R Z7161 u116 116),Z2226,Z2226⟩,Z3388⟩,⟨⟨Z392,Z4985,Z392,Z392⟩,⟨Z1519,Z6734,Z1519,Z1519⟩,⟨(R u112 Z2428 112),(R Z7497 u83 83),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3665⟩,⟨⟨(R u13 Z680 13),Z5206,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨Z1798,(R Z6863 u116 116),Z1798,Z1798⟩,⟨(R u127 Z2821 127),(R (R Z7606 u83 83) u116 116),(R u127 Z2821 127),(R u127 Z2821 127)⟩,Z4002⟩,⟨⟨(R u21 Z1044 21),Z5695,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2023,(R (R Z7022 u116 116) u118 118),Z2023,Z2023⟩,⟨Z3115,(R Z7776 u116 116),Z3115,Z3115⟩,Z4322⟩⟩,⟨⟨⟨Z260,Z4774,Z260,Z260⟩,⟨Z1360,(R (R Z6426 u83 83) u116 116),Z1360,Z1360⟩,⟨(R u48 Z2259 48),Z7211,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3437⟩,⟨⟨Z477,Z5063,Z477,Z477⟩,⟨(R u96 Z1558 96),(R Z6759 u118 118),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2471 48),(R Z7534 u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3756⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5247,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u98 Z1857 98),(R Z6890 u89 89),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R (R Z2887 u116 116) u118 118) u128 128),(R (R Z7624 u83 83) u118 118),(R (R (R Z2887 u116 116) u118 118) u128 128),(R (R (R Z2887 u116 116) u118 118) u128 128)⟩,Z4078⟩,⟨⟨(R (R Z1144 u85 85) u118 118),(R Z5978 u83 83),(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u112 Z2058 112),(R Z7082 u83 83),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3165,(R Z7798 u118 118),Z3165,Z3165⟩,Z4410⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4502,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1201,(R Z6081 u118 118),Z1201,Z1201⟩,⟨(R Z2133 u97 97),(R Z7121 u89 89),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R (R u127 Z3261 127) u128 128),(R Z7821 u116 116),(R (R u127 Z3261 127) u128 128),(R (R u127 Z3261 127) u128 128)⟩⟩,⟨⟨Z306,Z4921,Z306,Z306⟩,⟨(R u32 Z1426 32),Z6598,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2312,(R Z7246 u89 89),Z2312,Z2312⟩,Z3522⟩,⟨⟨(R u11 Z519 11),Z5132,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u32 Z1629 32),(R (R Z6813 u83 83) u118 118),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7555 u116 116),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3855⟩,⟨⟨Z920,Z5287,Z920,Z920⟩,⟨(R u98 Z1951 98),Z6951,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R Z2993 u114 114),(R Z7710 u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4194⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4598,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u96 Z1245 96),Z6177,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2185 u110 110),Z7148,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3333,(R Z7847 u118 118),Z3333,Z3333⟩⟩,⟨⟨Z352,Z4940,Z352,Z352⟩,⟨(R u13 Z1476 13),Z6717,(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨(R u48 Z2360 48),(R Z7281 u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3616⟩,⟨⟨(R u13 Z621 13),Z5193,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R Z6850 u116 116),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨Z2748,(R (R Z7584 u83 83) u89 89),Z2748,Z2748⟩,Z3876⟩,⟨⟨Z1001,Z5528,Z1001,Z1001⟩,⟨Z2009,(R Z6983 u89 89),Z2009,Z2009⟩,⟨Z3075,(R Z7727 u89 89),Z3075,Z3075⟩,Z4270⟩⟩,⟨⟨⟨Z184,Z4734,Z184,Z184⟩,⟨Z1333,(R Z6359 u89 89),Z1333,Z1333⟩,⟨Z2236,(R Z7165 u118 118),Z2236,Z2236⟩,Z3395⟩,⟨⟨Z404,Z4996,Z404,Z404⟩,⟨(R u32 Z1523 32),Z6740,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2432 112),(R Z7513 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3675⟩,⟨⟨(R (R Z720 u77 77) u110 110),Z5213,(R (R Z720 u77 77) u110 110),(R (R Z720 u77 77) u110 110)⟩,⟨(R Z1813 u97 97),Z6867,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2829,(R (R Z7612 u83 83) u116 116),Z2829,Z2829⟩,Z4018⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5743,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z2027,(R Z7027 u118 118),Z2027,Z2027⟩,⟨(R u127 Z3133 127),(R (R Z7782 u116 116) u118 118),(R u127 Z3133 127),(R u127 Z3133 127)⟩,Z4346⟩⟩,⟨⟨⟨Z265,Z4779,Z265,Z265⟩,⟨Z1375,(R Z6446 u83 83),Z1375,Z1375⟩,⟨(R u112 Z2273 112),(R (R Z7216 u83 83) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3447⟩,⟨⟨Z488,Z5067,Z488,Z488⟩,⟨Z1572,Z6763,Z1572,Z1572⟩,⟨(R u112 Z2481 112),Z7538,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3761⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5258,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1873,Z6898,Z1873,Z1873⟩,⟨(R u113 Z2924 113),(R Z7628 u83 83),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4094⟩,⟨⟨Z1148,Z6002,Z1148,Z1148⟩,⟨(R u112 Z2067 112),Z7088,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3191,(R (R Z7803 u116 116) u118 118),Z3191,Z3191⟩,Z4430⟩⟩⟩,⟨⟨⟨⟨(R Z61 u34 34),Z4522,(R Z61 u34 34),(R Z61 u34 34)⟩,⟨(R u32 Z1210 32),Z6094,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2146,(R Z7125 u89 89),Z2146,Z2146⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7827,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z317,Z4925,Z317,Z317⟩,⟨(R u96 Z1440 96),Z6614,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2332,Z7262,Z2332,Z2332⟩,Z3531⟩,⟨⟨(R u11 (R Z533 u9 9) 11),Z5141,(R u11 (R Z533 u9 9) 11),(R u11 (R Z533 u9 9) 11)⟩,⟨(R u96 Z1644 96),(R Z6817 u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u50 Z2639 50),(R Z7559 u118 118),(R u50 Z2639 50),(R u50 Z2639 50)⟩,Z3860⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z5304,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6955,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2999,(R Z7714 u89 89),Z2999,Z2999⟩,Z4210⟩⟩,⟨⟨⟨Z146,Z4626,Z146,Z146⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6190 u89 89),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2203,(R Z7152 u116 116),Z2203,Z2203⟩,Z3339⟩,⟨⟨Z360,Z4946,Z360,Z360⟩,⟨(R u13 Z1485 13),Z6723,(R u13 Z1485 13),(R u13 Z1485 13)⟩,⟨(R u48 Z2364 48),Z7288,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3620⟩,⟨⟨(R u13 (R (R Z639 u5 5) u9 9) 13),Z5197,(R u13 (R (R Z639 u5 5) u9 9) 13),(R u13 (R (R Z639 u5 5) u9 9) 13)⟩,⟨Z1770,Z6854,Z1770,Z1770⟩,⟨(R u50 Z2753 50),(R Z7598 u83 83),(R u50 Z2753 50),(R u50 Z2753 50)⟩,Z3881⟩,⟨⟨Z1027,Z5592,Z1027,Z1027⟩,⟨Z2015,(R (R Z6987 u89 89) u118 118),Z2015,Z2015⟩,⟨Z3082,(R Z7731 u89 89),Z3082,Z3082⟩,Z4286⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4754,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1351,Z6386,Z1351,Z1351⟩,⟨(R Z2240 u75 75),Z7171,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3417⟩,⟨⟨Z459,Z5031,Z459,Z459⟩,⟨(R u32 Z1533 32),Z6746,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2436 112),(R (R Z7517 u89 89) u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3699⟩,⟨⟨(R u13 (R u11 Z735 11) 13),Z5225,(R u13 (R u11 Z735 11) 13),(R u13 (R u11 Z735 11) 13)⟩,⟨Z1818,(R Z6871 u116 116),Z1818,Z1818⟩,⟨(R u127 Z2833 127),(R Z7616 u83 83),(R u127 Z2833 127),(R u127 Z2833 127)⟩,Z4038⟩,⟨⟨(R u21 Z1102 21),Z5887,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u48 Z2032 48),(R Z7042 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3141,(R Z7786 u116 116),Z3141,Z3141⟩,Z4374⟩⟩,⟨⟨⟨Z281,Z4814,Z281,Z281⟩,⟨(R u11 Z1380 11),(R (R Z6510 u89 89) u116 116),(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨(R u112 Z2280 112),(R (R Z7222 u83 83) u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3455⟩,⟨⟨Z495,Z5071,Z495,Z495⟩,⟨(R u32 Z1578 32),Z6798,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u113 Z2511 113),Z7542,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3820⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5263,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6908,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2936 113),(R Z7698 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4110⟩,⟨⟨(R u21 Z1161 21),Z6022,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u112 Z2074 112),Z7092,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u127 Z3248 127),(R Z7807 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z4450⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27004 ok27004)
