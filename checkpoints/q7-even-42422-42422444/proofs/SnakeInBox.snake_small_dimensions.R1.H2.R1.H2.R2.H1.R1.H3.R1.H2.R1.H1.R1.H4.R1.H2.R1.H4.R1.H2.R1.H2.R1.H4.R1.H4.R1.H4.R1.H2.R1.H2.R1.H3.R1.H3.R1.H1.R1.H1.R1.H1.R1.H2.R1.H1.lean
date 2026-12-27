import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s34844 : Store4 := (node (node (node (node (node (node (lf 1589410) (lf 3285391) (lf 1589410) (lf 1589410)) (node (lf 1482805) (lf 954876383787122766) (lf 1482805) (lf 1482805)) (node (lf 16174948497) (lf 1157559260491448428) (lf 16174948497) (lf 16174948497)) (node (lf 68727597867061) (lf 1108013059601661988) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 114910844559501) (lf 878288798956634136) (lf 114910844559501) (lf 114910844559501)) (node (lf 8389107771) (lf 9372062974519473537064) (lf 8389107771) (lf 8389107771)) (node (lf 8120901717) (lf 1062924286098292744) (lf 8120901717) (lf 8120901717)) (node (lf 140204713140443) (lf 1098993765584617514) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1288081174635479071) (lf 1144003926154002462) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 178126521466949) (lf 9298140915524447191126) (lf 178126521466949) (lf 178126521466949)) (node (lf 6376054863) (lf 945832893065084940) (lf 6376054863) (lf 6376054863)) (node (lf 3178761) (lf 9076843027138708570180) (lf 3178761) (lf 3178761))) (node (node (lf 1417261) (lf 900827139937992756) (lf 1417261) (lf 1417261)) (node (lf 51132458688525) (lf 11140382753) (lf 51132458688525) (lf 51132458688525)) (node (lf 8255283307) (lf 1107963581577969678) (lf 8255283307) (lf 8255283307)) (lf 3506491))) (node (node (node (lf 1155085) (lf 3473785) (lf 1155085) (lf 1155085)) (node (lf 34638307680295) (lf 1117010366271782998) (lf 34638307680295) (lf 34638307680295)) (node (lf 1089990970819895490) (lf 8707493781512778776584) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 66528440377431) (lf 8560172046994641551398) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 14228553884) (lf 1080953530968047640) (lf 14228553884) (lf 14228553884)) (node (lf 16980091037) (lf 9298086849239174463532) (lf 16980091037) (lf 16980091037)) (node (lf 1794139) (lf 115457848393736) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 1062957271447273522) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319069) (lf 963877533915988008) (lf 1319069) (lf 1319069)) (node (lf 117661570228418) (lf 945830694041690120) (lf 117661570228418) (lf 117661570228418)) (node (lf 9371950412022486253726) (lf 108861046964236) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3490065) (lf 8707809069770579001418) (lf 3490065) (lf 3490065))) (node (node (lf 129754184654988) (lf 918834390481076278) (lf 129754184654988) (lf 129754184654988)) (node (lf 130306960629957) (lf 141303753916458) (lf 130306960629957) (lf 130306960629957)) (node (lf 13429788193594314407980) (lf 8707908115977032499214) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3227975))) (node (node (node (lf 918828892453732493) (lf 3441023) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8120639543) (lf 1144052854756982908) (lf 8120639543) (lf 8120639543)) (node (lf 14564368581) (lf 74770146426888) (lf 14564368581) (lf 14564368581)) (node (lf 1144050111280234678) (lf 134151559610406) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1253513) (lf 900827138327379996) (lf 1253513) (lf 1253513)) (node (lf 12819292335) (lf 9150503897146556252218) (lf 12819292335) (lf 12819292335)) (node (lf 138003407855819) (lf 8707502790911056789516) (lf 138003407855819) (lf 138003407855819)) (node (lf 14093889002893577470046) (lf 1126010965704917042) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 819750800968704162) (lf 918841537910636588) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 128107668906183) (lf 78073982910478) (lf 128107668906183) (lf 128107668906183)) (node (lf 1810641) (lf 129751768203276) (lf 1810641) (lf 1810641)) (node (lf 3440927) (lf 134154512400466) (lf 3440927) (lf 3440927))) (node (node (lf 1450033) (lf 963872585778118714) (lf 1450033) (lf 1450033)) (node (lf 12322848423588720623630) (lf 891820483057057825) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 13577380161131920359472) (lf 3355787300) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3277139))) (node (node (node (lf 113261375783055) (lf 900827137522073616) (lf 113261375783055) (lf 113261375783055)) (node (lf 16711622809) (lf 9298113862040845713436) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631495) (lf 8707610875103090622472) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905641107641) (lf 1062957271447273514) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1286173) (lf 756694358199435294) (lf 1286173) (lf 1286173)) (node (lf 1548473) (lf 9371909869724328706120) (lf 1548473) (lf 1548473)) (node (lf 14832853205) (lf 8560036924712169029644) (lf 14832853205) (lf 14832853205)) (node (lf 1056889) (lf 1126035154961088562) (lf 1056889) (lf 1056889))) (node (node (lf 97318121824393) (lf 900815593925050414) (lf 97318121824393) (lf 97318121824393)) (node (lf 50033081294923) (lf 8657453092) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642313) (lf 9002758783581515202574) (lf 66528037642313) (lf 66528037642313)) (lf 3522857)) (node (node (lf 11879686289) (lf 1080973874818842696) (lf 11879686289) (lf 11879686289)) (node (lf 5436465169) (lf 945866977925742625) (lf 5436465169) (lf 5436465169)) (node (lf 8255365235) (lf 891820483057057828) (lf 8255365235) (lf 8255365235)) (lf 3440993)))) (node (node (node (node (lf 40134926016521) (lf 3457393) (lf 40134926016521) (lf 40134926016521)) (node (lf 64325255864357) (lf 1080977173353726030) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839167571) (lf 17248993398) (lf 5839167571) (lf 5839167571)) (node (lf 13724936103172250681396) (lf 91262820892710) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 7674638256168252850316) (lf 783715955561054232) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094009373) (lf 9297969755648862617644) (lf 4094009373) (lf 4094009373)) (node (lf 8120901657) (lf 7748515291257270468616) (lf 8120901657) (lf 8120901657)) (node (lf 9372081034555501134042) (lf 15570108458) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1826975) (lf 810740302842593320) (lf 1826975) (lf 1826975)) (node (lf 116561655931074) (lf 9298276025712291807322) (lf 116561655931074) (lf 116561655931074)) (node (lf 6375989279) (lf 1098955282677383180) (lf 6375989279) (lf 6375989279)) (node (lf 3178765) (lf 135253084520516) (lf 3178765) (lf 3178765))) (node (node (lf 24741897609229) (lf 927848737702264884) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132458639373) (lf 17247387690) (lf 51132458639373) (lf 51132458639373)) (node (lf 8255266859) (lf 7453376396575170412558) (lf 8255266859) (lf 8255266859)) (lf 3440961))) (node (node (node (lf 42334217805837) (lf 3219847) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416639143) (lf 1080983768276009050) (lf 12416639143) (lf 12416639143)) (node (lf 51132995625029) (lf 639585916695986184) (lf 51132995625029) (lf 51132995625029)) (node (lf 69826975260759) (lf 8707755006783841157158) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14429905055) (lf 1144003925751349272) (lf 14429905055) (lf 14429905055)) (node (lf 4228341791) (lf 7379508373079091216430) (lf 4228341791) (lf 4228341791)) (node (lf 12765696389844770185298) (lf 127552476479496) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 139105067245789) (lf 945864778902454322) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 29140078370853) (lf 1080971124227833896) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259987013) (lf 1157552656710696968) (lf 57729259987013) (lf 57729259987013)) (node (lf 1056863) (lf 8560199054298754662412) (lf 1056863) (lf 1056863)) (node (lf 3424537) (lf 9003056054142271029322) (lf 3424537) (lf 3424537))) (node (node (lf 26941189349415) (lf 963870386754863158) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898132676) (lf 141300800766002) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091597) (lf 134149948997646) (lf 139104396091597) (lf 139104396091597)) (lf 3539273))) (node (node (node (lf 43433863553039) (lf 734170311808974864) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825541145) (lf 6641512492847125954576) (lf 3825541145) (lf 3825541145)) (node (lf 16443482325) (lf 945830694041714696) (lf 16443482325) (lf 16443482325)) (node (lf 113643749955258445950943288) (lf 108856349179946) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14563877001) (lf 954852741669879836) (lf 14563877001) (lf 14563877001)) (node (lf 17114325167) (lf 9298122885732774887482) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956933029675210) (lf 882782497342259212) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14093889002893308837950) (lf 1098993765584617522) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1384489) (lf 954870334929666092) (lf 1384489) (lf 1384489)) (node (lf 114912455598217) (lf 78073983025166) (lf 114912455598217) (lf 114912455598217)) (node (lf 2105553) (lf 135249326424076) (lf 2105553) (lf 2105553)) (node (lf 3178789) (lf 9224480037820018114642) (lf 3178789) (lf 3178789))) (node (node (lf 7583703087) (lf 1135009371618508858) (lf 7583703087) (lf 7583703087)) (node (lf 114912858267791) (lf 1062957271447273505) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057660081) (lf 127550328487972) (lf 132507057660081) (lf 132507057660081)) (lf 3539285))) (node (node (node (lf 82208726765350394861289480) (lf 954852740864573456) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 67624193450035) (lf 9298239962830412316700) (lf 67624193450035) (lf 67624193450035)) (node (lf 16577650899) (lf 9224119709167897591816) (lf 16577650899) (lf 16577650899)) (node (lf 9445854497302006923448) (lf 945864778902454314) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10478164998020239958028) (lf 819744752982736926) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 2105529) (lf 9298239987019668127816) (lf 2105529) (lf 2105529)) (node (lf 14832804045) (lf 76969169731596) (lf 14832804045) (lf 14832804045)) (node (lf 2105593) (lf 9076689904751377694788) (lf 2105593) (lf 2105593))) (node (node (lf 128104447402121) (lf 927848737299611694) (lf 128104447402121) (lf 128104447402121)) (node (lf 1486246157188972619) (lf 115454224138273) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1621361844068098088) (lf 945833992576647182) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3309867)) (node (node (lf 16174686353) (lf 1144024267454660680) (lf 16174686353) (lf 16174686353)) (node (lf 7583965257) (lf 1157554860163170378) (lf 7583965257) (lf 7583965257)) (node (lf 8255332403) (lf 13153894436) (lf 8255332403) (lf 8255332403)) (lf 3539297)))) (node (node (node (node (lf 92919001391241) (lf 3178869) (lf 92919001391241) (lf 92919001391241)) (node (lf 11363716799950966136882) (lf 1144027565989544014) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6107619411) (lf 630578717038575624) (lf 6107619411) (lf 6107619411)) (node (lf 139104933028021) (lf 11140415526) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12147990681) (lf 837759151089598488) (lf 12147990681) (lf 12147990681)) (node (lf 12685107373) (lf 9297996777246626889772) (lf 12685107373) (lf 12685107373)) (node (lf 14564384921) (lf 8560181037701221892104) (lf 14564384921) (lf 14564384921)) (node (lf 9298289549712696230074) (lf 16375513130) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12819095695) (lf 900827139132686376) (lf 12819095695) (lf 12819095695)) (node (lf 1468220762757857351) (lf 141300398063649) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 17114587355) (lf 7748515293456293724172) (lf 17114587355) (lf 17114587355)) (node (lf 3211535) (lf 8707908146763358076998) (lf 3211535) (lf 3211535))) (node (node (lf 59926672416805) (lf 981883685752750132) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724082885) (lf 141300800765994) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846250187) (lf 9076689875064563744782) (lf 16846250187) (lf 16846250187)) (lf 3547567))) (node (node (node (lf 95118293082253) (lf 3416479) (lf 95118293082253) (lf 95118293082253)) (node (lf 135802505322663) (lf 1117024659922944112) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311307530437) (lf 7748272096877392019464) (lf 119311307530437) (lf 119311307530437)) (node (lf 13798732086116386258998) (lf 111061815083046) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 14362787992) (lf 774708756574732316) (lf 14362787992) (lf 14362787992)) (node (lf 8523341879) (lf 7896107282434980642868) (lf 8523341879) (lf 8523341879)) (node (lf 138003542139083) (lf 129751499767816) (lf 138003542139083) (lf 138003542139083)) (node (lf 139104664527037) (lf 1107994367903711282) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 160532187676709) (lf 1144006675268616232) (lf 160532187676709) (lf 160532187676709)) (node (lf 57730333745221) (lf 141296639754252) (lf 57730333745221) (lf 57730333745221)) (node (lf 729121) (lf 8560235083095773691916) (lf 729121) (lf 729121)) (node (lf 3375389) (lf 9224434997425697816650) (lf 3375389) (lf 3375389))) (node (node (lf 11142112670088899674126) (lf 1116992774085738550) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 8707854107422429315212) (lf 141303082745906) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135039063399416012) (lf 91262283989028) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3293515))) (node (node (node (lf 1216014783430656015) (lf 756694357259911184) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12416639145) (lf 7822320286348798918672) (lf 12416639145) (lf 12416639145)) (node (lf 48934106587207) (lf 1107960283042971656) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554793) (lf 129749620244522) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12550660253) (lf 981874339434151964) (lf 12550660253) (lf 12550660253)) (node (lf 516129) (lf 9150666026733141884986) (lf 516129) (lf 516129)) (node (lf 8389369947) (lf 1044912086343516172) (lf 8389369947) (lf 8389369947)) (node (lf 140204310257855) (lf 1126027458379579442) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 57727112241189) (lf 1080958479508570156) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906121) (lf 17248141326) (lf 128107668906121) (lf 128107668906121)) (node (lf 1990891) (lf 945833992576598030) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 135255500439656) (lf 3309861) (lf 3309861))) (node (node (lf 3288670225) (lf 927851485340483656) (lf 3288670225) (lf 3288670225)) (node (lf 936862535504150670) (lf 1157560357318737988) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1153054011597390000) (lf 137447141097508) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3490135))) (node (node (node (lf 79724190736521) (lf 1080953530431176720) (lf 79724190736521) (lf 79724190736521)) (node (lf 11585104751533025091626) (lf 7379535391378320605224) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 16577650887) (lf 1044909887320309768) (lf 16577650887) (lf 16577650887)) (node (lf 69827377979499) (lf 945866977925742634) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 12684861581) (lf 918823944785068062) (lf 12684861581) (lf 12684861581)) (node (lf 1630403) (lf 8855401037858544992332) (lf 1630403) (lf 1630403)) (node (lf 14832738461) (lf 945832893065019404) (lf 14832738461) (lf 14832738461)) (node (lf 3252619) (lf 8560235113882099269700) (lf 3252619) (lf 3252619))) (node (node (lf 1044936280432255142) (lf 981880387217866798) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1053962173263995074) (lf 141303082745892) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 136905372803241) (lf 1125977980355821582) (lf 136905372803241) (lf 136905372803241)) (lf 3326259)) (node (node (lf 63225610018867) (lf 963882481382768716) (lf 63225610018867) (lf 63225610018867)) (node (lf 14027448521) (lf 1157562556744679498) (lf 14027448521) (lf 14027448521)) (node (lf 16443662547) (lf 945866977925742628) (lf 16443662547) (lf 16443662547)) (lf 3260771)))) (node (node (node (node (lf 92369178460297) (lf 3375481) (lf 92369178460297) (lf 92369178460297)) (node (lf 134153036562613) (lf 1117009266760155220) (lf 134153036562613) (lf 134153036562613)) (node (lf 120410953392339) (lf 7231754255613330292744) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135043461982863540) (lf 1062940778772709414) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 12080873624) (lf 927831143637172248) (lf 12080873624) (lf 12080873624)) (node (lf 12685058205) (lf 9298059827641410191404) (lf 12685058205) (lf 12685058205)) (node (lf 16711885001) (lf 8707773004689676255240) (lf 16711885001) (lf 16711885001)) (node (lf 68727732019293) (lf 891820483057057842) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 270365) (lf 927848736896958504) (lf 270365) (lf 270365)) (node (lf 118211393167559) (lf 74769206878216) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967038111) (lf 9076680866765797359628) (lf 14967038111) (lf 14967038111)) (node (lf 3375377) (lf 134153707094086) (lf 3375377) (lf 3375377))) (node (node (lf 130304007577741) (lf 1144013272338382900) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793849485) (lf 344097) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727060930605) (lf 8707809036785230168078) (lf 68727060930605) (lf 68727060930605)) (lf 3293509))) (node (node (node (lf 94568470151309) (lf 3539325) (lf 94568470151309) (lf 94568470151309)) (node (lf 1515577) (lf 1144046259834699888) (lf 1515577) (lf 1515577)) (node (lf 134704470319301) (lf 9002650693891923230728) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310192311) (lf 8707908129171172032550) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1261056276323049480) (lf 810737553593761820) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 12819325111) (lf 8855337977568157040698) (lf 12819325111) (lf 12819325111)) (node (lf 14967070931) (lf 639588115316588556) (lf 14967070931) (lf 14967070931)) (node (lf 9445872510601273245884) (lf 1062960569982206002) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 161631296618535) (lf 837764099630121004) (lf 161631296618535) (lf 161631296618535)) (node (lf 128106595147973) (lf 909804099200434188) (lf 128106595147973) (lf 128106595147973)) (node (lf 1827033) (lf 9224317869750525509644) (lf 1827033) (lf 1827033)) (node (lf 3490077) (lf 8707908153360427843666) (lf 3490077) (lf 3490077))) (node (node (lf 104465417232550) (lf 900827140340645946) (lf 104465417232550) (lf 104465417232550)) (node (lf 52232104534087) (lf 2105394) (lf 52232104534087) (lf 52232104534087)) (node (lf 1135039063399170220) (lf 945847186716147748) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3457357))) (node (node (node (lf 113811198713999) (lf 810737552788455440) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416622745) (lf 9372062965723380514840) (lf 12416622745) (lf 12416622745)) (node (lf 14564384979) (lf 7305658325498614562824) (lf 14564384979) (lf 14564384979)) (node (lf 136905775456441) (lf 891820483057057834) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12483543196) (lf 1134996726765027356) (lf 12483543196) (lf 12483543196)) (node (lf 1564861) (lf 8855355999663247949896) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 1125976880844144652) (lf 6241820701) (lf 6241820701)) (node (lf 1153061708849987774) (lf 16509747250) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 26940786647049) (lf 1144008874291871788) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262138234951729288) (lf 2818867233) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1990819) (lf 1098956382188896270) (lf 1990819) (lf 1990819)) (lf 3227943)) (node (node (lf 11879702697) (lf 963880282359513160) (lf 11879702697) (lf 11879702697)) (node (lf 1712209) (lf 17248600134) (lf 1712209) (lf 1712209)) (node (lf 7986913395) (lf 115454224252964) (lf 7986913395) (lf 7986913395)) (lf 3539291))) (node (node (node (lf 114908697059465) (lf 1144003925214478352) (lf 114908697059465) (lf 114908697059465)) (node (lf 1548349) (lf 9297996775047603634216) (lf 1548349) (lf 1548349)) (node (lf 5973401673) (lf 891787497708077064) (lf 5973401673) (lf 5973401673)) (node (lf 68727731871803) (lf 1126010965704917034) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 14832345229) (lf 981874339568369694) (lf 14832345229) (lf 14832345229)) (node (lf 46734412161093) (lf 9298276018015710412876) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087639) (lf 1125976880844193804) (lf 6376087639) (lf 6376087639)) (node (lf 3482023) (lf 9076743947946906239044) (lf 3482023) (lf 3482023))) (node (node (lf 32438747504683) (lf 1144009973803499566) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132458688581) (lf 91270269976614) (lf 51132458688581) (lf 51132458688581)) (node (lf 136355549880488) (lf 945833992576712718) (lf 136355549880488) (lf 136355549880488)) (lf 3473717)) (node (node (lf 63225878470707) (lf 1135019267223158860) (lf 63225878470707) (lf 63225878470707)) (node (lf 16174948557) (lf 1157560358258262098) (lf 16174948557) (lf 16174948557)) (node (lf 2007157) (lf 1062964968028782628) (lf 2007157) (lf 2007157)) (lf 3211625))))) (node (node (node (node (node (lf 1122313) (lf 3375473) (lf 1122313) (lf 1122313)) (node (lf 31339638579237) (lf 963883580894396494) (lf 31339638579237) (lf 31339638579237)) (node (lf 8855378520966094717072) (lf 1157560360003092588) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 66528305913909) (lf 15838576676) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 114910844559497) (lf 756694357796782104) (lf 114910844559497) (lf 114910844559497)) (node (lf 4094074925) (lf 6862999537914772619308) (lf 4094074925) (lf 4094074925)) (node (lf 5973385241) (lf 9127215112) (lf 5973385241) (lf 5973385241)) (node (lf 140204713140411) (lf 1108000964973576234) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 10551960982613844549646) (lf 774711505823563816) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 117111747322053) (lf 9371927891819419615318) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604055) (lf 1044912086343630860) (lf 8523604055) (lf 8523604055)) (node (lf 3211529) (lf 129755526299716) (lf 3211529) (lf 3211529))) (node (node (lf 26941055131685) (lf 918833290969448500) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551710733) (lf 17248337958) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742795) (lf 1125977980355887118) (lf 7315742795) (lf 7315742795)) (lf 3350935))) (node (node (node (lf 24740957921293) (lf 3506553) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424633258023) (lf 1135024764781297750) (lf 65424633258023) (lf 65424633258023)) (node (lf 1089990970954113218) (lf 76974940848136) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 69827109511255) (lf 8707745999584586399782) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12282224793) (lf 1116982327987077144) (lf 12282224793) (lf 12282224793)) (node (lf 1564735) (lf 9150539918246993887276) (lf 1564735) (lf 1564735)) (node (lf 51133398278219) (lf 9076743914961557405704) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672121417788) (lf 13153894450) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319065) (lf 981877088682983464) (lf 1319065) (lf 1319065)) (node (lf 1646665) (lf 945830697196208136) (lf 1646665) (lf 1646665)) (node (lf 778333) (lf 9002902897670079692812) (lf 778333) (lf 778333)) (node (lf 3522833) (lf 115462277578826) (lf 3522833) (lf 3522833))) (node (node (lf 1062952877965025420) (lf 927841589735833654) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 121509793800333) (lf 141304022384682) (lf 121509793800333) (lf 121509793800333)) (node (lf 13429734148749316948012) (lf 127552879132686) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3293511))) (node (node (node (lf 1171471) (lf 3473791) (lf 1171471) (lf 1171471)) (node (lf 3825639465) (lf 1144052856904466556) (lf 3825639465) (lf 3825639465)) (node (lf 16443449557) (lf 882780298319003656) (lf 16443449557) (lf 16443449557)) (node (lf 66528440393833) (lf 135251071254566) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1515673) (lf 918823944650850332) (lf 1515673) (lf 1515673)) (node (lf 12819292319) (lf 8855392020763685584954) (lf 12819292319) (lf 12819292319)) (node (lf 14698569931) (lf 78074720927756) (lf 14698569931) (lf 14698569931)) (node (lf 14093889002893577470014) (lf 1044950569250865202) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 95668787273890) (lf 927836092177694764) (lf 95668787273890) (lf 95668787273890)) (node (lf 119310502125705) (lf 78073982959630) (lf 119310502125705) (lf 119310502125705)) (node (lf 2105565) (lf 9003074034455920082956) (lf 2105565) (lf 2105565)) (node (lf 3473695) (lf 135254024044626) (lf 3473695) (lf 3473695))) (node (node (lf 3288719405) (lf 981886984287633466) (lf 3288719405) (lf 3288719405)) (node (lf 12322848423588720590862) (lf 891820487016497220) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 111225898279994892218925104) (lf 108856349114404) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3293523))) (node (node (node (lf 113261375897743) (lf 918823943845543952) (lf 113261375897743) (lf 113261375897743)) (node (lf 9150418326558640242840) (lf 8855401011470265925660) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 135804653068499) (lf 91268592222216) (lf 135804653068499) (lf 135804653068499)) (node (lf 9445854497302812360920) (lf 13153894442) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1279072873855819788) (lf 774708756708950046) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 1548465) (lf 9298140907827865796680) (lf 1548465) (lf 1548465)) (node (lf 14832853197) (lf 8707610877302113878028) (lf 14832853197) (lf 14832853197)) (node (lf 1056881) (lf 7748524331441874059332) (lf 1056881) (lf 1056881))) (node (node (lf 128104984289447) (lf 900827139535339566) (lf 128104984289447) (lf 128104984289447)) (node (lf 58829174317131) (lf 17247387684) (lf 58829174317131) (lf 58829174317131)) (node (lf 66528037642281) (lf 78068681359374) (lf 66528037642281) (lf 66528037642281)) (lf 3162411)) (node (node (lf 16174686381) (lf 1117002669690388552) (lf 16174686381) (lf 16174686381)) (node (lf 5436448841) (lf 945866981079924810) (lf 5436448841) (lf 5436448841)) (node (lf 7986896979) (lf 909834881834975268) (lf 7986896979) (lf 7986896979)) (lf 3473761)))) (node (node (node (node (lf 40134926082057) (lf 3482023) (lf 40134926082057) (lf 40134926082057)) (node (lf 64325524299813) (lf 1117005968225271886) (lf 64325524299813) (lf 64325524299813)) (node (lf 63228026200147) (lf 17249026170) (lf 63228026200147) (lf 63228026200147)) (node (lf 13724918087124272185396) (lf 882796790993469478) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 7674638256168252850312) (lf 878297595049787416) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8389107757) (lf 7527109346167288709164) (lf 8389107757) (lf 8389107757)) (node (lf 14564384981) (lf 8560172030501967134728) (lf 14564384981) (lf 14564384981)) (node (lf 9372081034555501134010) (lf 15838576682) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 12819095695) (lf 819747502097350696) (lf 12819095695) (lf 12819095695)) (node (lf 116561924366530) (lf 9372063002007264231514) (lf 116561924366530) (lf 116561924366530)) (node (lf 8523603999) (lf 1125976880844259340) (lf 8523603999) (lf 8523603999)) (node (lf 3244301) (lf 7748542346939895201862) (lf 3244301) (lf 3244301))) (node (node (lf 59926403964965) (lf 954862087988478004) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551661581) (lf 107760797122602) (lf 59928551661581) (lf 59928551661581)) (node (lf 7181262891) (lf 7748524301755060109326) (lf 7181262891) (lf 7181262891)) (lf 3473729))) (node (node (node (lf 1206988891270283277) (lf 3244411) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 135802102669479) (lf 1117012565295038554) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135158341) (lf 639585917232857096) (lf 64327135158341) (lf 64327135158341)) (node (lf 69826975031351) (lf 108862791794726) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12215107736) (lf 734173611149213724) (lf 12215107736) (lf 12215107736)) (node (lf 8523341883) (lf 8855364992568851546158) (lf 8523341883) (lf 8523341883)) (node (lf 12765696389844770185290) (lf 9003056017858387312648) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 139105067245757) (lf 1044943972181000242) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1315079681447624741) (lf 1116985077504344104) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 40136939708425) (lf 17248092168) (lf 40136939708425) (lf 40136939708425)) (node (lf 778273) (lf 8707773006888699510796) (lf 778273) (lf 778273)) (node (lf 3473689) (lf 9076843030437243453514) (lf 3473689) (lf 3473689))) (node (node (lf 34637770743847) (lf 981884785264377910) (lf 34637770743847) (lf 34637770743847)) (node (lf 8117504253868195217548) (lf 141301337702450) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091565) (lf 135249460641806) (lf 139104396091565) (lf 139104396091565)) (lf 3162443))) (node (node (node (lf 43433863667727) (lf 878285499884830736) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639529) (lf 6862873421732043227152) (lf 8120639529) (lf 8120639529)) (node (lf 16443416773) (lf 1044909887320260616) (lf 16443416773) (lf 16443416773)) (node (lf 113643749955258445950812216) (lf 111055640870954) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14564139161) (lf 954870333855924252) (lf 14564139161) (lf 14564139161)) (node (lf 17114325151) (lf 9371909862027747311674) (lf 17114325151) (lf 17114325151)) (node (lf 1810525) (lf 891789696731217932) (lf 1810525) (lf 1810525)) (node (lf 140204578889951) (lf 1108000964973576242) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 26940786663461) (lf 963864889196724268) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906181) (lf 945833995731091470) (lf 128107668906181) (lf 128107668906181)) (node (lf 9445732885817342951584) (lf 747675606019506190) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3195173) (lf 129757942218856) (lf 3195173) (lf 3195173))) (node (node (lf 3288703017) (lf 1144016570873266234) (lf 3288703017) (lf 3288703017)) (node (lf 122609439662223) (lf 1157554859760517188) (lf 122609439662223) (lf 122609439662223)) (node (lf 132506789224625) (lf 129749620178980) (lf 132506789224625) (lf 132506789224625)) (lf 3359063))) (node (node (node (lf 82209907429036952849072140) (lf 963859940119330832) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 67624193450027) (lf 8855419026968287068190) (lf 67624193450027) (lf 67624193450027)) (node (lf 135804653068487) (lf 74770146476040) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445854496202495295672) (lf 1044943972181000234) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1286285) (lf 837759151492251678) (lf 1286285) (lf 1286285)) (node (lf 2105521) (lf 9298276015816687157320) (lf 2105521) (lf 2105521)) (node (lf 16980353237) (lf 882782497342308364) (lf 16980353237) (lf 16980353237)) (node (lf 2105585) (lf 7748542345840383574084) (lf 2105585) (lf 2105585))) (node (node (lf 128104984289417) (lf 954858789453594670) (lf 128104984289417) (lf 128104984289417)) (node (lf 120410416455883) (lf 141301337702436) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621357445551554600) (lf 1044913185855193102) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3326251)) (node (node (lf 8855234388183685070992) (lf 927853684363739212) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436416017) (lf 17248632906) (lf 5436416017) (lf 5436416017)) (node (lf 7718199347) (lf 1044943972181000228) (lf 7718199347) (lf 7718199347)) (lf 3162467)))) (node (node (node (node (lf 110511187435657) (lf 3277173) (lf 110511187435657) (lf 110511187435657)) (node (lf 11363716799950966136868) (lf 963886879429279828) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7718232147) (lf 6124949611188743929864) (lf 7718232147) (lf 7718232147)) (node (lf 136905641074869) (lf 891803990382493734) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14295474329) (lf 878304192119652376) (lf 14295474329) (lf 14295474329)) (node (lf 12685107357) (lf 9371783753541599313964) (lf 12685107357) (lf 12685107357)) (node (lf 14564368585) (lf 108860778528776) (lf 14564368585) (lf 14564368585)) (node (lf 9372076526007534436538) (lf 16509747242) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 14966579343) (lf 918826693899681832) (lf 14966579343) (lf 14966579343)) (node (lf 179225630408775) (lf 141300800765985) (lf 179225630408775) (lf 179225630408775)) (node (lf 14967070879) (lf 8707745985290935238668) (lf 14967070879) (lf 14967070879)) (node (lf 3244303) (lf 127556637229126) (lf 3244303) (lf 3244303))) (node (node (lf 33538124849165) (lf 1080962877555081268) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323595) (lf 115454224187425) (lf 130306155323595) (lf 130306155323595)) (node (lf 137454793089226) (lf 8707773007988211138574) (lf 137454793089226) (lf 137454793089226)) (lf 3178821))) (node (node (node (lf 112710479126669) (lf 3441021) (lf 112710479126669) (lf 112710479126669)) (node (lf 16577454263) (lf 1135039058432458864) (lf 16577454263) (lf 16577454263)) (node (lf 134704738771155) (lf 8559928836122088685576) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204444672215) (lf 8707809049979369701414) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14362787998) (lf 878296495806578716) (lf 14362787998) (lf 14362787998)) (node (lf 4228243487) (lf 8855419039062914973748) (lf 4228243487) (lf 4228243487)) (node (lf 14832853195) (lf 134149546344456) (lf 14832853195) (lf 14832853195)) (node (lf 9445872513900345131228) (lf 1126008766681628722) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1368103) (lf 783720904101576748) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 76969169657868) (lf 57729259970569) (lf 57729259970569)) (node (lf 663585) (lf 8707809035685718540300) (lf 663585) (lf 663585)) (node (lf 3391773) (lf 134153975529546) (lf 3391773) (lf 3391773))) (node (node (lf 97318524477583) (lf 1135007172595253302) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898083468) (lf 409633) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135039063399415980) (lf 91262820859940) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3342667))) (node (node (node (lf 1216014783430770703) (lf 878294295977984016) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416639129) (lf 9150485859658302554128) (lf 12416639129) (lf 12416639129)) (node (lf 65426781003847) (lf 1125974681820889096) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775554777) (lf 409642) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14698143901) (lf 981891931620196380) (lf 14698143901) (lf 14698143901)) (node (lf 499745) (lf 9298239979323086733370) (lf 499745) (lf 499745)) (node (lf 6241869853) (lf 1062926485121433612) (lf 6241869853) (lf 6241869853)) (node (lf 1153061709118619870) (lf 15838576690) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 26940786663433) (lf 1116987276527599660) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262142083443769540) (lf 1098956383061966862) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925315) (lf 1044913185855143950) (lf 1925315) (lf 1925315)) (node (lf 3326245) (lf 137454792163436) (lf 3326245) (lf 3326245))) (node (node (lf 7583703081) (lf 927851487487967304) (lf 7583703081) (lf 7583703081)) (node (lf 999913480378728590) (lf 1157536168196784198) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1153054011328954544) (lf 107756703334436) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3359067))) (node (node (node (lf 97316511015053) (lf 1116982327450206224) (lf 97316511015053) (lf 97316511015053)) (node (lf 16845873339) (lf 8043618178033072422952) (lf 16845873339) (lf 16845873339)) (node (lf 9076798002144061571270) (lf 9127149576) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827377979483) (lf 1062960569982205994) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 14832345229) (lf 927831144039825438) (lf 14832345229) (lf 14832345229)) (node (lf 1663171) (lf 8855419052257054507084) (lf 1663171) (lf 1663171)) (node (lf 16980353181) (lf 1062926485121482764) (lf 16980353181) (lf 16980353181)) (node (lf 3318163) (lf 8707809066472044118084) (lf 3318163) (lf 3318163))) (node (node (lf 1044931881915957384) (lf 1080959579020197934) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1053962173398212802) (lf 1318948) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 132506789159081) (lf 882783596854001678) (lf 132506789159081) (lf 132506789159081)) (lf 3375413)) (node (node (lf 3959857203) (lf 981896879892283468) (lf 3959857203) (lf 3959857203)) (node (lf 16174948559) (lf 1157554860700041298) (lf 16174948559) (lf 16174948559)) (node (lf 16846348531) (lf 1062960569982205988) (lf 16846348531) (lf 16846348531)) (lf 3309923)))) (node (node (node (node (lf 109961364504713) (lf 3408249) (lf 109961364504713) (lf 109961364504713)) (node (lf 1499191) (lf 1135023665269669972) (lf 1499191) (lf 1499191)) (node (lf 133605361361107) (lf 7305541231908302716936) (lf 133605361361107) (lf 133605361361107)) (node (lf 1117027414004367540) (lf 11140481062) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 14228357272) (lf 954852741401444376) (lf 14228357272) (lf 14228357272)) (node (lf 16980091061) (lf 8043699245025388494892) (lf 16980091061) (lf 16980091061)) (node (lf 14564270233) (lf 111059801817096) (lf 14564270233) (lf 14564270233)) (node (lf 68727732019261) (lf 909834881834975282) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 270361) (lf 954855490918711336) (lf 270361) (lf 270361)) (node (lf 963883583378350274) (lf 141296371269640) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 17114587343) (lf 7453376395475658784780) (lf 17114587343) (lf 17114587343)) (node (lf 3408145) (lf 135253218738246) (lf 3408145) (lf 3408145))) (node (node (lf 130304812884109) (lf 837769597188259894) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886871693) (lf 2105386) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722466349) (lf 115458251046926) (lf 62129722466349) (lf 62129722466349)) (lf 3342661))) (node (node (node (lf 112160656195725) (lf 3359103) (lf 112160656195725) (lf 112160656195725)) (node (lf 3825655861) (lf 1135043456478969976) (lf 3825655861) (lf 3825655861)) (node (lf 14295916741) (lf 9224011622776840503304) (lf 14295916741) (lf 14295916741)) (node (lf 1144050661371822294) (lf 127554489745446) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1261056277933719577) (lf 819744752848519196) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12819325103) (lf 9150485882748046737466) (lf 12819325103) (lf 12819325103)) (node (lf 138003676356811) (lf 639588115719241740) (lf 138003676356811) (lf 138003676356811)) (node (lf 2089087) (lf 13556596786) (lf 2089087) (lf 2089087))) (node (node (lf 161631833489447) (lf 900814494413422636) (lf 161631833489447) (lf 161631833489447)) (node (lf 110514274869385) (lf 1157554856002420748) (lf 110514274869385) (lf 110514274869385)) (node (lf 1827025) (lf 8707908114877520871436) (lf 1827025) (lf 1827025)) (node (lf 3522845) (lf 127557442535506) (lf 3522845) (lf 3522845))) (node (node (lf 96768768655502) (lf 918836589504331834) (lf 96768768655502) (lf 96768768655502)) (node (lf 43435743043599) (lf 141303619682354) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 1044926379994693668) (lf 1974385) (lf 1974385)) (lf 3490125))) (node (node (node (lf 113811198828687) (lf 819744752043212816) (lf 113811198828687) (lf 113811198828687)) (node (lf 16711622837) (lf 9150485866255372320796) (lf 16711622837) (lf 16711622837)) (node (lf 135804250415303) (lf 7453232278088559411208) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775325369) (lf 909834881834975274) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14631026844) (lf 1135014318951071772) (lf 14631026844) (lf 14631026844)) (node (lf 1564857) (lf 9298077857433082495048) (lf 1564857) (lf 1564857)) (node (lf 8389369933) (lf 747674507313201164) (lf 8389369933) (lf 8389369933)) (node (lf 2105473) (lf 16778215474) (lf 2105473) (lf 2105473))) (node (node (lf 57727112224777) (lf 810743601377476654) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769480) (lf 8657387556) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1597603) (lf 7748380186566983991310) (lf 1597603) (lf 1597603)) (lf 3309863)) (node (node (lf 11879702673) (lf 963880284506996808) (lf 11879702673) (lf 11879702673)) (node (lf 5436465229) (lf 1157559257941311558) (lf 5436465229) (lf 5436465229)) (node (lf 8255348851) (lf 127550328553508) (lf 8255348851) (lf 8255348851)) (lf 3318163))) (node (node (node (lf 114910844559503) (lf 734172511369134104) (lf 114910844559503) (lf 114910844559503)) (node (lf 4094124085) (lf 9371783751342576058408) (lf 4094124085) (lf 4094124085)) (node (lf 8120901719) (lf 909801896485994504) (lf 8120901719) (lf 8120901719)) (node (lf 69827243696219) (lf 1044950569250865194) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 14832607389) (lf 1080953531370700830) (lf 14832607389) (lf 14832607389)) (node (lf 1459212463857270853) (lf 9150666037728258162766) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376087631) (lf 882782497342373900) (lf 6376087631) (lf 6376087631)) (node (lf 3514795) (lf 9224317900536851087428) (lf 3514795) (lf 3514795))) (node (node (lf 1342130966160048171) (lf 819754099167117364) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 59928551710789) (lf 141298384584742) (lf 59928551710789) (lf 59928551710789)) (node (lf 131957033337000) (lf 1044913185855258638) (lf 131957033337000) (lf 131957033337000)) (lf 3359031)) (node (node (lf 7717969971) (lf 1144026466477916236) (lf 7717969971) (lf 7717969971)) (node (lf 14027432081) (lf 1157562557281550418) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867123) (lf 14093533220) (lf 68727597867123) (lf 68727597867123)) (lf 3309929))))) (node (node (node (node (node (lf 22541666230281) (lf 3408241) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538661834789) (lf 981897979403911246) (lf 33538661834789) (lf 33538661834789)) (node (lf 1728595) (lf 1157562559026380908) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 1126029657402867748) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6493974569610265067656) (lf 774708756306296856) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4094074909) (lf 7822230229749414133804) (lf 4094074909) (lf 4094074909)) (node (lf 8120901705) (lf 1098953083654127624) (lf 8120901705) (lf 8120901705)) (node (lf 139105067032763) (lf 1126015363751493674) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1302671) (lf 783718705078321192) (lf 1302671) (lf 1302671)) (node (lf 954875284611965122) (lf 9150666044325327929434) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6376054815) (lf 1062926485121548300) (lf 6376054815) (lf 6376054815)) (node (lf 3293449) (lf 9003074065242245660740) (lf 3293449) (lf 3293449))) (node (node (lf 59926672416811) (lf 918841538447507508) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535388872717) (lf 3355787297) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742763) (lf 8707745986390446866446) (lf 7315742763) (lf 7315742763)) (lf 3375425))) (node (node (node (lf 42333143965709) (lf 3539321) (lf 42333143965709) (lf 42333143965709)) (node (lf 65425170161703) (lf 1135024766928781398) (lf 65425170161703) (lf 65425170161703)) (node (lf 1744981) (lf 639585916293333000) (lf 1744981) (lf 1744981)) (node (lf 69827109511223) (lf 107763280150566) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14429708441) (lf 1134996726496591896) (lf 14429708441) (lf 14429708441)) (node (lf 4228341815) (lf 9298113870836938735660) (lf 4228341815) (lf 4228341815)) (node (lf 52232909905995) (lf 9224317867551502254088) (lf 52232909905995) (lf 52232909905995)) (node (lf 114852675792886373586534460) (lf 1098986069003108402) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319057) (lf 981891932425502760) (lf 1319057) (lf 1319057)) (node (lf 44535120453701) (lf 1044909887320236040) (lf 44535120453701) (lf 44535120453701)) (node (lf 778329) (lf 9076689873965052117004) (lf 778329) (lf 778329)) (node (lf 3375385) (lf 9224317903835385970762) (lf 3375385) (lf 3375385))) (node (node (lf 129754989961356) (lf 927848737836482614) (lf 129754989961356) (lf 129754989961356)) (node (lf 130305886822541) (lf 111055640870945) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429788191944845393964) (lf 9003056021156922195982) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3342663))) (node (node (node (lf 25840603766799) (lf 3506559) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825639449) (lf 6346364587667236257808) (lf 3825639449) (lf 3825639449)) (node (lf 134705007206597) (lf 891787497707962376) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528306077785) (lf 137450094542886) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1777817) (lf 927831143905607708) (lf 1777817) (lf 1777817)) (node (lf 17114325175) (lf 8043744288718243676218) (lf 17114325175) (lf 17114325175)) (node (lf 16846119123) (lf 76968632811532) (lf 16846119123) (lf 16846119123)) (node (lf 115457138711704186634616894) (lf 1062964968028782642) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 100066833784994) (lf 927848737165393964) (lf 100066833784994) (lf 100066833784994)) (node (lf 128106595147913) (lf 141296773971982) (lf 128106595147913) (lf 128106595147913)) (node (lf 1777873) (lf 9076861010750892507148) (lf 1777873) (lf 1777873)) (node (lf 3490079) (lf 9076897078030818508882) (lf 3490079) (lf 3490079))) (node (node (lf 3288719401) (lf 1080966176089964602) (lf 3288719401) (lf 3288719401)) (node (lf 114912858300615) (lf 1157536168062566468) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507057856721) (lf 111055640805412) (lf 132507057856721) (lf 132507057856721)) (lf 3391829))) (node (node (node (lf 1187857) (lf 927831143100301328) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 8855419025868775440412) (lf 1531963) (lf 1531963)) (node (lf 135804116164807) (lf 9002758780282980319240) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302812360888) (lf 1098986069003108394) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1279072875734892573) (lf 783715955963707422) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 2105533) (lf 9371927884122838220872) (lf 2105533) (lf 2105533)) (node (lf 16980353243) (lf 91268860657676) (lf 16980353243) (lf 16980353243)) (node (lf 2105599) (lf 8707755023276515573828) (lf 2105599) (lf 2105599))) (node (node (lf 101716168335497) (lf 918829992434565166) (lf 101716168335497) (lf 101716168335497)) (node (lf 1486246156383649867) (lf 108856349065249) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 62129453998121) (lf 891790796242894862) (lf 62129453998121) (lf 62129453998121)) (lf 3195179)) (node (node (lf 11879653521) (lf 1135017068199903304) (lf 11879653521) (lf 11879653521)) (node (lf 7583965261) (lf 1157540566511796298) (lf 7583965261) (lf 7583965261)) (node (lf 7986896947) (lf 1044942872669356068) (lf 7986896947) (lf 7986896947)) (lf 3490145)))) (node (node (node (node (lf 1188989886728896521) (lf 3506545) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11363464596172608782372) (lf 1135020366734786638) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 6107603027) (lf 1157560360539963508) (lf 6107603027) (lf 6107603027)) (node (lf 139104933028083) (lf 891803990382428198) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7674638256168252833928) (lf 810737553325326360) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8389107741) (lf 8043618180232095678508) (lf 8389107741) (lf 8389107741)) (node (lf 14564384969) (lf 8707745983091911983112) (lf 14564384969) (lf 14564384969)) (node (lf 9372081034555501002938) (lf 1099008059235991594) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 14966579343) (lf 837761900606865448) (lf 14966579343) (lf 14966579343)) (node (lf 1630279) (lf 9298276037806919712880) (lf 1630279) (lf 1630279)) (node (lf 14967070935) (lf 7305793435686459179020) (lf 14967070935) (lf 14967070935)) (node (lf 3293453) (lf 115462009143366) (lf 3293453) (lf 3293453))) (node (node (lf 59927477723179) (lf 954870335466537012) (lf 59927477723179) (lf 59927477723179)) (node (lf 100344827939109294114947084) (lf 141300398063658) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846266603) (lf 8707754993589701623822) (lf 16846266603) (lf 16846266603)) (lf 3506497))) (node (node (node (lf 1207006484530069517) (lf 3375485) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 16577405111) (lf 1135026963804553306) (lf 16577405111) (lf 16577405111)) (node (lf 12544308438262711230546) (lf 7305550239107557474312) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 13798732086666477846614) (lf 9224263840848648126502) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 14362591384) (lf 878288799225069596) (lf 14362591384) (lf 14362591384)) (node (lf 4228309039) (lf 9298086850338686091310) (lf 4228309039) (lf 4228309039)) (node (lf 138003542139091) (lf 9076842994153359736840) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067180221) (lf 13288128562) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 160531650773029) (lf 1134999476013858856) (lf 160531650773029) (lf 160531650773029)) (node (lf 57730333745223) (lf 1157560353292206088) (lf 57730333745223) (lf 57730333745223)) (node (lf 761945) (lf 111060070252556) (lf 761945) (lf 761945)) (node (lf 3490073) (lf 129755928952906) (lf 3490073) (lf 3490073))) (node (node (lf 25841409253391) (lf 1080963977066709046) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707800064226900869260) (lf 127550328553505) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057627309) (lf 137448483930126) (lf 132507057627309) (lf 132507057627309)) (lf 3195211))) (node (node (node (lf 1215997190170869775) (lf 734172510832263184) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 8120639513) (lf 7379382255796850196496) (lf 8120639513) (lf 8120639513)) (node (lf 9003002018649834406084) (lf 1062924286098178056) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 113643749955258445145505848) (lf 115454224252970) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12416393353) (lf 963859940924637212) (lf 12416393353) (lf 12416393353)) (node (lf 9371806279240076607646) (lf 8855419042361449857082) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241869909) (lf 909804095509135372) (lf 6241869909) (lf 6241869909)) (node (lf 140204578889919) (lf 1126015363751493682) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 31338833174565) (lf 963877534184423468) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595131529) (lf 9529729038) (lf 128106595131529) (lf 128106595131529)) (node (lf 942187) (lf 78068144439310) (lf 942187) (lf 942187)) (node (lf 3227941) (lf 9003074085033454960744) (lf 3227941) (lf 3227941))) (node (node (lf 3288702993) (lf 918844286085726280) (lf 3288702993) (lf 3288702993)) (node (lf 999913480378728646) (lf 17248583748) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1153054011597586640) (lf 344100) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3408215))) (node (node (node (lf 82209907429036952849072136) (lf 963877532305375248) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 67623924949035) (lf 9150666011339979096094) (lf 67623924949035) (lf 67623924949035)) (node (lf 14967038151) (lf 891787497708011528) (lf 14967038151) (lf 14967038151)) (node (lf 2056315) (lf 1062958370958917674) (lf 2056315) (lf 2056315))) (node (node (lf 1548445) (lf 878304192522305566) (lf 1548445) (lf 1548445)) (node (lf 9445588753034933305504) (lf 9372062992111659581512) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832803997) (lf 891789696731267084) (lf 14832803997) (lf 14832803997)) (node (lf 3187075) (lf 9002920942854914785348) (lf 3187075) (lf 3187075))) (node (node (lf 128105521160329) (lf 963865988708352046) (lf 128105521160329) (lf 128105521160329)) (node (lf 129207314784459) (lf 127550328438817) (lf 129207314784459) (lf 129207314784459)) (node (lf 1621361843598065704) (lf 1062927584633110542) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3391789)) (node (node (lf 32439284441139) (lf 927853686511222860) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965201) (lf 1157559258209747018) (lf 7583965201) (lf 7583965201)) (node (lf 16577896691) (lf 1062958370958917668) (lf 16577896691) (lf 16577896691)) (lf 3195235)))) (node (node (node (node (lf 110512261177481) (lf 3211639) (lf 110512261177481) (lf 110512261177481)) (node (lf 16443187381) (lf 981901277938794580) (lf 16443187381) (lf 16443187381)) (node (lf 7718264915) (lf 630578717441228808) (lf 7718264915) (lf 7718264915)) (node (lf 139104664330421) (lf 945847186716246054) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14295670937) (lf 900809545872900120) (lf 14295670937) (lf 14295670937)) (node (lf 16980091067) (lf 7527172396562072010796) (lf 16980091067) (lf 16980091067)) (node (lf 16711885013) (lf 7748542312855034740744) (lf 16711885013) (lf 16711885013)) (node (lf 2072701) (lf 16778215466) (lf 2072701) (lf 2072701))) (node (node (lf 1318945) (lf 918841537642201128) (lf 1318945) (lf 1318945)) (node (lf 179226167279687) (lf 141303082745889) (lf 179226167279687) (lf 179226167279687)) (node (lf 14967038159) (lf 107761535320076) (lf 14967038159) (lf 14967038159)) (node (lf 3293455) (lf 9076843028238220197958) (lf 3293455) (lf 3293455))) (node (node (lf 59926403915789) (lf 1116991674574110772) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082829) (lf 141301337702442) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 111060204470286) (lf 1941613) (lf 1941613)) (lf 3195205))) (node (node (node (lf 112711552868493) (lf 3473789) (lf 112711552868493) (lf 112711552868493)) (node (lf 16577388711) (lf 1135039060579942512) (lf 16577388711) (lf 16577388711)) (node (lf 14564368595) (lf 8707502788712033533960) (lf 14564368595) (lf 14564368595)) (node (lf 140204444672183) (lf 115459861659686) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1253401) (lf 783715955829489692) (lf 1253401) (lf 1253401)) (node (lf 8523341871) (lf 7379535399074901999670) (lf 8523341871) (lf 8523341871)) (node (lf 16846135515) (lf 135249057988616) (lf 16846135515) (lf 16846135515)) (node (lf 9445872513900345000124) (lf 945866977925742642) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 30239724216359) (lf 810742501865848876) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135754527527676485877768) (lf 76974471397388) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 106390194915959185433296928) (lf 115458116829196) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3440925) (lf 135253487173706) (lf 3440925) (lf 3440925))) (node (node (lf 105015105872015) (lf 1144014371850010678) (lf 105015105872015) (lf 105015105872015)) (node (lf 1695823) (lf 1318962) (lf 1695823) (lf 1695823)) (node (lf 1080994218401956012) (lf 882796790993436708) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3391821))) (node (node (node (lf 96217938927759) (lf 774708755769425936) (lf 96217938927759) (lf 96217938927759)) (node (lf 16711622839) (lf 7822176175558769311768) (lf 16711622839) (lf 16711622839)) (node (lf 12618104422856315822162) (lf 747672308289945608) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 136905775554745) (lf 134148203626538) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698373277) (lf 1080953531236483100) (lf 14698373277) (lf 14698373277)) (node (lf 401441) (lf 9298276008120105762874) (lf 401441) (lf 401441)) (node (lf 6241820749) (lf 9395535884) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099733975230) (lf 1126029657402867762) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 31338833174537) (lf 1135001675037114412) (lf 31338833174537) (lf 31338833174537)) (node (lf 7969930299079227113608) (lf 91262015537185) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925283) (lf 1062927584633061390) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 9224471044914414518380) (lf 3162407) (lf 3162407))) (node (node (lf 7583703057) (lf 954873083104755784) (lf 7583703057) (lf 7583703057)) (node (lf 999913480378695822) (lf 1157552660871446598) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 9445818463007429755056) (lf 108856349179940) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3391835))) (node (node (node (lf 114908697059469) (lf 1134996725959720976) (lf 114908697059469) (lf 114908697059469)) (node (lf 16845889723) (lf 8855274917277769089064) (lf 16845889723) (lf 16845889723)) (node (lf 1777753) (lf 1098953083654062088) (lf 1777753) (lf 1777753)) (node (lf 69827377979451) (lf 13556596778) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 14832607389) (lf 954852741804097566) (lf 14832607389) (lf 14832607389)) (node (lf 1728707) (lf 9298140910026889052236) (lf 1728707) (lf 1728707)) (node (lf 9298154428528259072156) (lf 9395585036) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3350935) (lf 115461874925636) (lf 3350935) (lf 3350935))) (node (node (lf 1044936279962468488) (lf 1116988376039227438) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1679437) (lf 2105380) (lf 1679437) (lf 1679437)) (node (lf 136904835670185) (lf 891790796242960398) (lf 136904835670185) (lf 136904835670185)) (lf 3391797)) (node (node (lf 7717953587) (lf 1080976071694614604) (lf 7717953587) (lf 7717953587)) (node (lf 14027448465) (lf 14094180434) (lf 14027448465) (lf 14027448465)) (node (lf 16577880275) (lf 13556596772) (lf 16577880275) (lf 16577880275)) (lf 3342691)))) (node (node (node (node (lf 109962438246537) (lf 3424633) (lf 109962438246537) (lf 109962438246537)) (node (lf 31339772796967) (lf 1144030864524427348) (lf 31339772796967) (lf 31339772796967)) (node (lf 133605361377491) (lf 7748263089678137262088) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135041812513849524) (lf 1098969576328544294) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 116560313417880) (lf 963859940656201752) (lf 116560313417880) (lf 116560313417880)) (node (lf 12684992669) (lf 9150503889449974857772) (lf 12684992669) (lf 12684992669)) (node (lf 16711884953) (lf 8560235080896750436360) (lf 16711884953) (lf 16711884953)) (node (lf 68727329366109) (lf 945863679390810162) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270353) (lf 954870334661230632) (lf 270353) (lf 270353)) (node (lf 113263121064130) (lf 747672307484598280) (lf 113263121064130) (lf 113263121064130)) (node (lf 14966972575) (lf 7748524300655548481548) (lf 14966972575) (lf 14966972575)) (node (lf 3440913) (lf 137452242026566) (lf 3440913) (lf 3440913))) (node (node (lf 103365905588364) (lf 900819991971561526) (lf 103365905588364) (lf 103365905588364)) (node (lf 130306155323589) (lf 134148203560993) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792233005) (lf 9076743918260092289038) (lf 68726792233005) (lf 68726792233005)) (lf 3162439))) (node (node (node (lf 112161729937549) (lf 3383707) (lf 112161729937549) (lf 112161729937549)) (node (lf 3825655849) (lf 1135043458626453624) (lf 3825655849) (lf 3825655849)) (node (lf 16443416787) (lf 747672307484622856) (lf 16443416787) (lf 16443416787)) (node (lf 1144050661371822262) (lf 9076843010646034153510) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 10330573028833030774792) (lf 837759151358033948) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819325087) (lf 9298059835337991585850) (lf 12819325087) (lf 12819325087)) (node (lf 14967070923) (lf 639588116256112652) (lf 14967070923) (lf 14967070923)) (node (lf 69827243728991) (lf 1098989367538040882) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 161631833538599) (lf 900827139401121836) (lf 161631833538599) (lf 161631833538599)) (node (lf 128107132035271) (lf 17248124940) (lf 128107132035271) (lf 128107132035271)) (node (lf 2105567) (lf 127552744914956) (lf 2105567) (lf 2105567)) (node (lf 3359007) (lf 9224416987425234813010) (lf 3359007) (lf 3359007))) (node (node (lf 104465417232526) (lf 927843788759089210) (lf 104465417232526) (lf 104465417232526)) (node (lf 52232104534031) (lf 141303753916466) (lf 52232104534031) (lf 52232104534031)) (node (lf 13577380161132188991536) (lf 1062940778772611108) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3359055))) (node (node (node (lf 95668115996815) (lf 837759150552727568) (lf 95668115996815) (lf 95668115996815)) (node (lf 12416524441) (lf 7822338307344378200092) (lf 12416524441) (lf 12416524441)) (node (lf 14564384967) (lf 7748380183268449107976) (lf 14564384967) (lf 14564384967)) (node (lf 136905641238745) (lf 945863679390810154) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14631256220) (lf 1144003926019784732) (lf 14631256220) (lf 14631256220)) (node (lf 1564849) (lf 8043744296414825070664) (lf 1564849) (lf 1564849)) (node (lf 6241755165) (lf 7453232280287582666764) (lf 6241755165) (lf 6241755165)) (node (lf 1056895) (lf 1108019656671526962) (lf 1056895) (lf 1056895))) (node (node (lf 89464347826477860678582280) (lf 819750800632234030) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8560262142083443753096) (lf 17247322148) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 133056612024482) (lf 8560036925811680657422) (lf 133056612024482) (lf 133056612024482)) (lf 3326247)) (node (node (lf 16174686383) (lf 981894680869027912) (lf 16174686383) (lf 16174686383)) (node (lf 5436465225) (lf 1157560357452955718) (lf 5436465225) (lf 5436465225)) (node (lf 7852679251) (lf 129749620244516) (lf 7852679251) (lf 7852679251)) (lf 3375457))) (node (node (node (lf 97316510998665) (lf 878287699444989976) (lf 97316510998665) (lf 97316510998665)) (node (lf 4094124077) (lf 9298140890235679752232) (lf 4094124077) (lf 4094124077)) (node (lf 5973401625) (lf 945830694041829384) (lf 5973401625) (lf 5973401625)) (node (lf 69827243499579) (lf 1062964968028782634) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1302559) (lf 1116982328389730334) (lf 1302559) (lf 1302559)) (node (lf 178125984563269) (lf 9298239990318203011150) (lf 178125984563269) (lf 178125984563269)) (node (lf 8523604059) (lf 891789696731332620) (lf 8523604059) (lf 8523604059)) (node (lf 3547567) (lf 8707908145663846449220) (lf 3547567) (lf 3547567))) (node (node (lf 1342130966965354539) (lf 837768497676632116) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 42336231399437) (lf 1044926379994693665) (lf 42336231399437) (lf 42336231399437)) (node (lf 136355079848104) (lf 9529868302) (lf 136355079848104) (lf 136355079848104)) (lf 3359035)) (node (node (lf 7718002739) (lf 1144026468625399884) (lf 7718002739) (lf 7718002739)) (node (lf 16174948553) (lf 17248878696) (lf 16174948553) (lf 16174948553)) (node (lf 64329148440629) (lf 1062977062656868388) (lf 64329148440629) (lf 64329148440629)) (lf 3178861))))) (node (node (node (node (node (lf 40133852274697) (lf 3441009) (lf 40133852274697) (lf 40133852274697)) (node (lf 64324987412517) (lf 1080977171206242382) (lf 64324987412517) (lf 64324987412517)) (node (lf 50033618231379) (lf 17248977012) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724936103172250681428) (lf 16509747236) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 7674566190327676371080) (lf 878296495538143256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8389107765) (lf 9150395803058917769260) (lf 8389107765) (lf 8389107765)) (node (lf 5973286937) (lf 1125974681821003784) (lf 5973286937) (lf 5973286937)) (node (lf 140204578660539) (lf 1062977062656868394) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1564831) (lf 878297596123529256) (lf 1564831) (lf 1564831)) (node (lf 112163609419970) (lf 9298239996915272777818) (lf 112163609419970) (lf 112163609419970)) (node (lf 8523604047) (lf 9395650572) (lf 8523604047) (lf 8523604047)) (node (lf 3326217) (lf 9224434994127162933316) (lf 3326217) (lf 3326217))) (node (node (lf 33538124898341) (lf 927840490224205876) (lf 33538124898341) (lf 33538124898341)) (node (lf 59929625468997) (lf 10804936746) (lf 59929625468997) (lf 59929625468997)) (node (lf 8255266891) (lf 107761669537806) (lf 8255266891) (lf 8255266891)) (lf 3408193))) (node (node (node (lf 42334217707533) (lf 3187075) (lf 42334217707533) (lf 42334217707533)) (node (lf 11437512784544570728486) (lf 1144031964036055126) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 48933972369477) (lf 6124958618387998687240) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528440148023) (lf 7748524314949199642662) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14429905049) (lf 1135014318682636312) (lf 14429905049) (lf 14429905049)) (node (lf 4228341807) (lf 9298276000423524368428) (lf 4228341807) (lf 4228341807)) (node (lf 67626072694859) (lf 8707908112678497615880) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245805) (lf 909835981346619442) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1368227) (lf 1080956280485314600) (lf 1368227) (lf 1368227)) (node (lf 48933166964805) (lf 1044909888998539272) (lf 48933166964805) (lf 48933166964805)) (node (lf 778321) (lf 7748542315054057996300) (lf 778321) (lf 778321)) (node (lf 3408153) (lf 127556905664586) (lf 3408153) (lf 3408153))) (node (node (lf 1433647) (lf 954863187500105782) (lf 1433647) (lf 1433647)) (node (lf 130306960629901) (lf 111059332055090) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091627) (lf 129751902421006) (lf 139104396091627) (lf 139104396091627)) (lf 3457353))) (node (node (node (lf 43432789811215) (lf 3539327) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639541) (lf 6420151563962208682000) (lf 8120639541) (lf 8120639541)) (node (lf 14832804037) (lf 909801896485879816) (lf 14832804037) (lf 14832804037)) (node (lf 113643749955258445950943320) (lf 107756703334442) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12416393353) (lf 927848736091652124) (lf 12416393353) (lf 12416393353)) (node (lf 12819226783) (lf 8855401027962940342330) (lf 12819226783) (lf 12819226783)) (node (lf 16846119115) (lf 76969169682444) (lf 16846119115) (lf 16846119115)) (node (lf 14093889002893577273406) (lf 14093533234) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 100067236438178) (lf 954857689941966892) (lf 100067236438178) (lf 100067236438178)) (node (lf 128107132035269) (lf 78068681285646) (lf 128107132035269) (lf 128107132035269)) (node (lf 2105561) (lf 9224434963340837355532) (lf 2105561) (lf 2105561)) (node (lf 3522847) (lf 9224471030620763357266) (lf 3522847) (lf 3522847))) (node (node (lf 3288719377) (lf 1116994973108994106) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300559) (lf 945863682545041476) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057856689) (lf 115454224187428) (lf 132507057856689) (lf 132507057856689)) (lf 3424597))) (node (node (node (lf 9346855575561) (lf 927848735286345744) (lf 9346855575561) (lf 9346855575561)) (node (lf 67624059232307) (lf 9150666010240467468316) (lf 67624059232307) (lf 67624059232307)) (node (lf 14430134471) (lf 9076545756577952743432) (lf 14430134471) (lf 14430134471)) (node (lf 9445854497302812229816) (lf 1107993268392067114) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10478164998020239958028) (lf 810737553727979550) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1515697) (lf 9150666034429723279432) (lf 1515697) (lf 1515697)) (node (lf 14832853149) (lf 9076545758776975998988) (lf 14832853149) (lf 14832853149)) (node (lf 2105597) (lf 108864805060676) (lf 2105597) (lf 2105597))) (node (node (lf 128105521160359) (lf 927837191689322542) (lf 128105521160359) (lf 128105521160359)) (node (lf 1486246157188956235) (lf 141300800765988) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 66527500509225) (lf 909805195020812302) (lf 66527500509225) (lf 66527500509225)) (lf 3244331)) (node (node (lf 16174686377) (lf 1135017070347386952) (lf 16174686377) (lf 16174686377)) (node (lf 5436448785) (lf 1157552661139882058) (lf 5436448785) (lf 5436448785)) (node (lf 8255332435) (lf 1062957271447273508) (lf 8255332435) (lf 8255332435)) (lf 3514795)))) (node (node (node (node (lf 1188989886728962057) (lf 3539313) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 93091568025198314593337380) (lf 1135020368882270286) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7718215763) (lf 5239505895649074839560) (lf 7718215763) (lf 7718215763)) (node (lf 139104933028053) (lf 945847186716180518) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 679987) (lf 819744752580083736) (lf 679987) (lf 679987)) (node (lf 12685107381) (lf 8855274919476792344620) (lf 12685107381) (lf 12685107381)) (node (lf 16711885015) (lf 107761266884616) (lf 16711885015) (lf 16711885015)) (node (lf 9372081034554964132026) (lf 1126029657402867754) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14966841503) (lf 900812295390167080) (lf 14966841503) (lf 14966841503)) (node (lf 47834058006599) (lf 9372081032898448162936) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070927) (lf 7453367388276404027404) (lf 14967070927) (lf 14967070927)) (node (lf 3326221) (lf 9224317901636362715206) (lf 3326221) (lf 3326221))) (node (node (lf 59926403964941) (lf 963869287243235380) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114897932) (lf 141300532297770) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726091) (lf 108861181181966) (lf 15906726091) (lf 15906726091)) (lf 3522881))) (node (node (node (lf 1207006484530167821) (lf 3391869) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12819292327) (lf 1144034163059310682) (lf 12819292327) (lf 12819292327)) (node (lf 12544308438262711230532) (lf 7453124191697502322696) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 13798705064518622036022) (lf 8707773021182350671910) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 117659959279768) (lf 756694358065217564) (lf 117659959279768) (lf 117659959279768)) (node (lf 4228309023) (lf 7600959377255090946100) (lf 4228309023) (lf 4228309023)) (node (lf 14832853203) (lf 9224416946743304585224) (lf 14832853203) (lf 14832853203)) (node (lf 139104664527069) (lf 1098987168514752562) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 160532187643941) (lf 1135014319756378152) (lf 160532187643941) (lf 160532187643941)) (node (lf 57729259986953) (lf 141296639705100) (lf 57729259986953) (lf 57729259986953)) (node (lf 1056857) (lf 9002920912068589207564) (lf 1056857) (lf 1056857)) (node (lf 3522841) (lf 9003074068540780544074) (lf 3522841) (lf 3522841))) (node (node (lf 34637770743823) (lf 1080971125167358006) (lf 34637770743823) (lf 34637770743823)) (node (lf 8707854109071898132620) (lf 127552006717490) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127393965) (lf 9076897040647423164430) (lf 139104127393965) (lf 139104127393965)) (lf 3244363))) (node (node (node (lf 1216014782356914191) (lf 734173610343907344) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12416639157) (lf 6198817656675055681552) (lf 12416639157) (lf 12416639157)) (node (lf 1761367) (lf 9127100424) (lf 1761367) (lf 1761367)) (node (lf 113643749955257345633878072) (lf 127550328553514) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14563877001) (lf 963877533110681628) (lf 14563877001) (lf 14563877001)) (node (lf 516157) (lf 9150566947541339553850) (lf 516157) (lf 516157)) (node (lf 6241869901) (lf 945832893064970252) (lf 6241869901) (lf 6241869901)) (node (lf 140204578693311) (lf 15570108466) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 22542605918217) (lf 981879287706239020) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035209) (lf 9530515470) (lf 128107132035209) (lf 128107132035209)) (node (lf 23757471850) (lf 78068681310222) (lf 23757471850) (lf 23757471850)) (node (lf 3260709) (lf 134155988795496) (lf 3260709) (lf 3260709))) (node (node (lf 7583703085) (lf 918844288233209928) (lf 7583703085) (lf 7583703085)) (node (lf 8191291231262545068174) (lf 1157559257807093828) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153054011597586608) (lf 134148203560996) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 3424599))) (node (node (node (lf 82209907429036952849055752) (lf 981874338628845584) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11585104751533025091634) (lf 9298239963929923944478) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16577716439) (lf 945830694041763848) (lf 16577716439) (lf 16577716439)) (node (lf 69827377979507) (lf 13288128554) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 1810589) (lf 900809546275553310) (lf 1810589) (lf 1810589)) (node (lf 1614019) (lf 9298113888429124780108) (lf 1614019) (lf 1614019)) (node (lf 16980353229) (lf 909804095509184524) (lf 16980353229) (lf 16980353229)) (node (lf 3219847) (lf 9224281871739832057924) (lf 3219847) (lf 3219847))) (node (node (lf 828759099802173576) (lf 963877534318641198) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1053955576194228418) (lf 141302814277668) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 136905372803273) (lf 9529802766) (lf 136905372803273) (lf 136905372803273)) (lf 3457327)) (node (node (lf 3691421747) (lf 954875282128011340) (lf 3691421747) (lf 3691421747)) (node (lf 14027448525) (lf 1157560357721391178) (lf 14027448525) (lf 14027448525)) (node (lf 16846332147) (lf 13288128548) (lf 16846332147) (lf 16846332147)) (lf 3228003)))) (node (node (node (node (lf 110512261243017) (lf 3252619) (lf 110512261243017) (lf 110512261243017)) (node (lf 16443220149) (lf 1080980469741125716) (lf 16443220149) (lf 16443220149)) (node (lf 12470512453668972429395) (lf 630578717978099720) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 1135043461982863572) (lf 1044926379994791974) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14295670941) (lf 918823944382414872) (lf 14295670941) (lf 14295670941)) (node (lf 12685058221) (lf 9150485875051465343020) (lf 12685058221) (lf 12685058221)) (node (lf 14564368537) (lf 8560199052099731406856) (lf 14564368537) (lf 14564368537)) (node (lf 68727732084845) (lf 1126034055449444394) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 270367) (lf 927833893154439208) (lf 270367) (lf 270367)) (node (lf 179226167328839) (lf 2105377) (lf 179226167328839) (lf 179226167328839)) (node (lf 17114587351) (lf 9002893890470824935436) (lf 17114587351) (lf 17114587351)) (node (lf 3326223) (lf 129755660517446) (lf 3326223) (lf 3326223))) (node (node (lf 90673421238059478307602444) (lf 1135006073083625524) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306960629963) (lf 141303082745898) (lf 130306960629963) (lf 130306960629963)) (node (lf 68727060930637) (lf 9224281842053018107918) (lf 68727060930637) (lf 68727060930637)) (lf 3227973))) (node (node (node (lf 112711552966797) (lf 3506557) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107989974287311014) (lf 1144046257687216240) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14832804051) (lf 78074452492296) (lf 14832804051) (lf 14832804051)) (node (lf 136905775308983) (lf 9002956955159259398182) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1261038684137005064) (lf 878297595318222876) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 8523341855) (lf 8043681238323460374586) (lf 8523341855) (lf 8523341855)) (node (lf 138003676356819) (lf 137448081276936) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445872513899808129212) (lf 1044946171204288562) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1324087980348211239) (lf 819749701120606252) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 114912455614661) (lf 909804095509110796) (lf 114912455614661) (lf 114912455614661)) (node (lf 1827037) (lf 9076743917160580661260) (lf 1827037) (lf 1827037)) (node (lf 3473693) (lf 137452510462026) (lf 3473693) (lf 3473693))) (node (node (lf 855780697969049742) (lf 900822190994817082) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 44535523139655) (lf 1056818) (lf 44535523139655) (lf 44535523139655)) (node (lf 1135037413930401964) (lf 909818389160312868) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3440973))) (node (node (node (lf 113810124972175) (lf 783715955024183312) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416622761) (lf 8855419023669752184856) (lf 12416622761) (lf 12416622761)) (node (lf 12618104422856315822150) (lf 7231871349203642138632) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 136905775456473) (lf 137447141163050) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14698373279) (lf 1116982328255512604) (lf 14698373279) (lf 14698373279)) (node (lf 96718788214909369626001440) (lf 9372062984415078187066) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369941) (lf 1107962482066227212) (lf 8389369941) (lf 8389369941)) (node (lf 1153061709118423230) (lf 16375513138) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 57727112241161) (lf 1135014320024813612) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560226109437932765320) (lf 141298384551972) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1990851) (lf 9529753614) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 137455463252086) (lf 3211559) (lf 3211559))) (node (node (lf 11879702701) (lf 954873085252239432) (lf 11879702701) (lf 11879702701)) (node (lf 999912930287337614) (lf 1157554859894734918) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1990771) (lf 111055640870948) (lf 1990771) (lf 1990771)) (lf 3440987))) (node (node (node (lf 97316511015049) (lf 1135014318145765392) (lf 97316511015049) (lf 97316511015049)) (node (lf 137451705696443) (lf 9150422822457658785832) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973401685) (lf 882780298319118344) (lf 5973401685) (lf 5973401685)) (node (lf 68727732068443) (lf 1098989367538040874) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 12684861581) (lf 963859941058854942) (lf 12684861581) (lf 12684861581)) (node (lf 1613893) (lf 9150666036628746534988) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 1098955282677317644) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 9002956971651933814852) (lf 3449251) (lf 3449251))) (node (node (lf 1044936280432255112) (lf 1135002774548742190) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 44535388921925) (lf 141303753916452) (lf 44535388921925) (lf 44535388921925)) (node (lf 136355549880520) (lf 909805195020877838) (lf 136355549880520) (lf 136355549880520)) (lf 3424565)) (node (node (lf 3959873587) (lf 1117004868713644108) (lf 3959873587) (lf 3959873587)) (node (lf 14027432137) (lf 17248698450) (lf 14027432137) (lf 14027432137)) (node (lf 16846315731) (lf 1044950569250865188) (lf 16846315731) (lf 16846315731)) (lf 3178857)))) (node (node (node (node (lf 109962438312073) (lf 3449251) (lf 109962438312073) (lf 109962438312073)) (node (lf 65424767508519) (lf 1080981569252753494) (lf 65424767508519) (lf 65424767508519)) (node (lf 1089988771796639938) (lf 8559919828922833928200) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 2023543) (lf 7453367402570055188518) (lf 2023543) (lf 2023543))) (node (node (lf 14228553880) (lf 981874339165716504) (lf 14228553880) (lf 14228553880)) (node (lf 16980091053) (lf 9298077842039919706156) (lf 16980091053) (lf 16980091053)) (node (lf 9150562459341049888920) (lf 8707809033486695284744) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 114852675792889672658419804) (lf 1044942872669356082) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319071) (lf 963862690173468712) (lf 1319071) (lf 1319071)) (node (lf 117661167575234) (lf 1157516372826439688) (lf 117661167575234) (lf 117661167575234)) (node (lf 17114587295) (lf 8707754992490189996044) (lf 17114587295) (lf 17114587295)) (node (lf 3457297) (lf 8560235117180634153034) (lf 3457297) (lf 3457297))) (node (node (lf 129754989985965) (lf 900827140072210486) (lf 129754989985965) (lf 129754989985965)) (node (lf 130306155323533) (lf 141303619682346) (lf 130306155323533) (lf 130306155323533)) (node (lf 13429788193594314408012) (lf 9224317870850037137422) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3211591))) (node (node (node (lf 112161730035853) (lf 3408255) (lf 112161730035853) (lf 112161730035853)) (node (lf 3825655833) (lf 1144050655733727352) (lf 3825655833) (lf 3825655833)) (node (lf 134704738771141) (lf 74769609555976) (lf 134704738771141) (lf 134704738771141)) (node (lf 1117028513516011702) (lf 129753513033766) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 10330573028833030774792) (lf 900809546141335580) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 17114325179) (lf 9371846811632964010042) (lf 17114325179) (lf 17114325179)) (node (lf 16846151899) (lf 7748272099076415275020) (lf 16846151899) (lf 16846151899)) (node (lf 69827243728959) (lf 1107996566926999602) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 100617059377319) (lf 918828892922937388) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455614601) (lf 1157560353560641548) (lf 114912455614601) (lf 114912455614601)) (node (lf 1810649) (lf 9076842996352382992396) (lf 1810649) (lf 1810649)) (node (lf 3408159) (lf 129756465823826) (lf 3408159) (lf 3408159))) (node (node (lf 104465350049934) (lf 954865386523361338) (lf 104465350049934) (lf 104465350049934)) (node (lf 12322848423588720623686) (lf 141304022384690) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 13577380161132188794928) (lf 11140382756) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3457359))) (node (node (node (lf 113260302041231) (lf 900809545336029200) (lf 113260302041231) (lf 113260302041231)) (node (lf 16711622825) (lf 9298077833243826683932) (lf 16711622825) (lf 16711622825)) (node (lf 16577667287) (lf 8560036922513145774088) (lf 16577667287) (lf 16577667287)) (node (lf 136905641238713) (lf 1044942872669356074) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14631256222) (lf 1144021518205829148) (lf 14631256222) (lf 14631256222)) (node (lf 2105535) (lf 9298122893429356281928) (lf 2105535) (lf 2105535)) (node (lf 8389369885) (lf 7748380185467472363532) (lf 8389369885) (lf 8389369885)) (node (lf 1056893) (lf 1126034055449444402) (lf 1056893) (lf 1056893))) (node (node (lf 89464347826477860678565896) (lf 837765199141748782) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1663051) (lf 3355738145) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 91268994875406) (lf 1908841) (lf 1908841)) (lf 3424553)) (node (node (lf 11879686313) (lf 1080973872671359048) (lf 11879686313) (lf 11879686313)) (node (lf 7583965263) (lf 1157562556476244038) (lf 7583965263) (lf 7583965263)) (node (lf 7852679219) (lf 409636) (lf 7852679219) (lf 7852679219)) (lf 3408225))) (node (node (node (lf 114908697043081) (lf 734173610880778264) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094124061) (lf 9371927866530652176424) (lf 4094124061) (lf 4094124061)) (node (lf 5973385289) (lf 1044909887320375304) (lf 5973385289) (lf 5973385289)) (node (lf 114248065300118170422165562) (lf 14093533226) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 1288081172622204942) (lf 1134996726899245086) (lf 1288081172622204942) (lf 1288081172622204942)) (node (lf 178126521434181) (lf 9298276022413756923988) (lf 178126521434181) (lf 178126521434181)) (node (lf 6376087583) (lf 909804095509250060) (lf 6376087583) (lf 6376087583)) (node (lf 3383707) (lf 127556503011396) (lf 3383707) (lf 3383707))) (node (node (lf 1342130966965370923) (lf 900818892459933748) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 59929625469003) (lf 1157552658723962918) (lf 59929625469003) (lf 59929625469003)) (node (lf 1925227) (lf 1098956382189010958) (lf 1925227) (lf 1925227)) (lf 3391803)) (node (node (lf 11289920815357227335731) (lf 954876381639639118) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 14027399313) (lf 17248911468) (lf 14027399313) (lf 14027399313)) (node (lf 68727597867093) (lf 15570108452) (lf 68727597867093) (lf 68727597867093)) (lf 3244397))))))
set_option maxRecDepth 524288 in
private def p34844 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13ac35a50ad851a1a8a855c48d0a2a0fc42a550a98ade15c400e50a785f20f8c1c7506b822e0f6c02587d98a6a41ac0814747820212a43ec8746a14b11f405d40e9823a009426e80e8a1470464144802301d1428636f84d70c0a1a9238fc5350e3e02ea84fc5f30d1542760d58fcca1371d7409d5041a0820bfa84cc19d075616e284bc3392079057e125815e9f07030400c47a98bea3e0a391c7230f221ea284ac80d0e431f9c390509383aa0fb4035472d90461f9c39680bd823602f2521c6e70dca29045218000a12317b42ae508f8aa2186219dc2f106760c1a846c4250c2d41de08d824d091202ec83b864e81cb137c14686a501ca422e41b87398fce1ce237ec6fd0e8d422637586e70b653f2e7e585c294f728e437486e515ae158c53d47938f260c02843c28d09be1a84817864aa10b04640725083851a137c840c11901d13fde37486e51fed41fe37486e7087241f62f88616a0f70b5c05e87890e53207c39450798f120b5a51cc6eb0dca28dc51c8000a077046c81d50578e52207c38e46fb8236208c37d90568ef720f43bd40bf849a192c05f9077904641d63f3872ca0e707242e1507197b20ca45fe506f851a03a2818c601206141b637586e90dce185c2a885b2a0d71cf43ee471f8e52207c3f046f98df21c7a3ecc6fd0fb141a6401873d907a1cf237fc5350fba1bfc39e8100a0cf06742d9430b85de0c2a40ac8291029419637486e508e218ea831c0c1016141661779058a0c32f5c5f984531805409681282fea0bf2f441bd8beea0bb025c30b505b8dd61ba42a4854706aa15da82cc44b0615415e39680baa0ab1bac3748578a0a7412c17e5051811e2fca827c34d060d4136180904ba04a04ba824c6eb0dd205a42bc50479eea153a7b9c54f04ca3dca7b2c54f1eca0d92822c2eb05ca0672821c2fd2083409409647338e6620c439340e78232137c14686a5106e1bec39c80e690131be440449fd8dca27f44fd80008f4f202c3d3503f85d60b940cf46f782361bdc40347618dfa1d8281ec6eb0dd215da81dc06f0e3a1bde37b8729017940e618a903785fe40d67c2879ca06707541f685c2a0630a1c352502f903620be418882ea05b3da40be502ba0520c02376c6ed0e9204c2814c79b0ea604c27cec5f11f39409e7df813aa04b1d443ccc7db0f311cbe37e872ea047005c04f50218896185a80fc2fd203b153c3c9901b904e1faa5b8cb97167606245b850158bee405280cc27701bd405e0478bb08e03209c38050158dce1b947dac4c50d111d763ae8fb50629404e2338320a0231b9428d854aa01f15c43354ffb9ff23fea806c1df02dd0c861788320a00b0fdc8024fed9fda03a27f5c5351fd610ba804c53520121b12805c5350d9240263ba87dca00704842739002907720ec41e882ca00f048414982b905d93d7e17382db1ebd40161818354a007143c2a545d58dd60ff42ea5001860613a41d54fff8dd617527fec4e109c60c2a3c3c78705ad3d9e2a78f6702f53fee0a3816e86130bbc1844fe59fca0b5a7fcc12702dd3fde2f6863c9feb0bc40004ff38b2615727f8c5f30c75296636e86e114b13fbe37e87e895031b743708a80903b1bdc40e4fed8a6a1ccc41887de8edb20c43b6420d854a08327f5c7df0f8b20c43e247e58df61f9429a4fe98a720f3a3ddc7e70f753f9e16b86c91fcb1e143bac83d1075083613d823b03da0b5c3ba820c8427084c16b87758eea20c43c34fe3893219a27f0c58d0b6d3f7e2ba866a9fbb077c14b819c8eef207c3bb4fdb8be615727ecc29704313f5e14b81df05d93f561fb830306b92e1e2c6855c96f72e245c382ec96f32de45bd82ec9f930bbc7e44fd386ca3e5e7cb817c9f4f153c7d381388e27014c38987a09fa30a347e8475980a61d64389c8170e251df641e877c86370bc418d46c98dba1b227e8c6df09be0b5c07487871f9f20c43994fcd8dc617047e5c2d71012202c3c54fc988761082415c81710551f2e41e87ca8f7b200c41e87bc8ffb209c3fe4a779f2e0d9a53ac2eb05be06e2538c6eb0dd229dc538856114e93e8e2fa8fa28f471f6c3d14fc7889e02ca7b9c7ef0de31bc47b94fc5835a05fa7e1c1391f8304bc7dfcfa10ea91dae060809a8deb1bd43b54fbd8b160da47cb817e9f773e3c1894fb98dea1d727dbc75d062e3ed637a87a48e2320a43884fb187763ec27d9c6eb0dd215dc2bc832302920c4c09c87a30fb61d6a7d8c5831f373e6c2a747af902e1eba3a9c6f50ea53ebe0988fad9f421d8a3e1c7db0f853eae2a787f10f8320043e04137826e3ea62a78fa78eae20a43f64fa58bd62fe27d1c6e90dca3dfa7d0c8270e911c2641387089f3f160c379c6f306cd3d967b287ae9f3b1ba4373843d0c2d3e6e3f98f999f2a0da27c3cf8705f93e5e3b48f958fb61ec2379c7b10a9e1bcc3f94f9386d23e4618b8f8f8f3e1eb27c6c37b1f170d9c7c4c3011f0f1eac7c2c8270f253e0e37486e508ca18ea7c0c07100c13dfe234863a8ddf1d94377875702713df62aa855300013dee0c58b749ef30dec1804f779ec605fa7bac7ed0f3f20a43cf4f738ece05f27b8c54f1ece05fa7b7c8170ecd3db63f7854e9ed7154c2a8846708453da62a78f678ece3d9640b87ee9ec71d947b0c8290ead3d7e09381b69ebb0fa40e985650b813d6e17582e9027e05c27acc31906a5) (ReplayFast.packedGroup 6 0xa7c35c50a5828e05140d381492149429e1da831ca14b05ec7d6cfad025942862f786a90d21424e1bd8f879f0e0d92843c7970fee169283bc6f520e704b40bd906f8292069c0a1506b811e3862827c2b320d540ce3f28844a063434c87881a704ca05fa807c18f07061692806c3b506c940161888365064640061ba83069ffb03ac06e4fef811e386a7efc3bb062d3f5e07580a09fa316fc40487e0907b004c0454747822e1d1a418c1191fd920a636f9086817f1b8405f40e582320392413c1191fa1207e37190b0902f1b8483b481382364292408c4d5214d202e36f90ac90031b8481847ff8dc641ca3f3c11920dd1f6e374900e8fa3095c7eb47918dd23f7a327c6e10c9d1936370864c8c931b8432446478dc2191a071c11901c51b1636e86c48d8f1b7436346c18dba1b02361c6dd0d8501a608e80688c971b84325406f823a01ba035c11d00d516f637185bc8b871b8c2e140b9823602e205dc11b017502de08d80b68d431b7c35046a58dbe1a9234fc6df0d3d1a8e36f86a28b7f1b8c2df473b8f221cea3c1c7e70fa11d163f387448ee31e0c3b8470f8f061c3a383c7830e0d1c363ed870c8e0b1f6c38247bf90161efa3dcc80b0f711dbe405876e8f9f207c3e747c7903e1f1a3eac8310fa91ed641887b48eff20c43bf47d3907a1f4a3fcc80110251fde40b87fe8e17205c38547f390521fe2381c8290e051fa641388108fc7209c3fb454f8fe6153a29ac7e90a691f863f185348fbf1f8429a47dd8fbe14d23c6c7dd0a690b5e3c682d68f171e2c16b4fe385de000207fc11701fd040608b810080db04740364103822e040a7b3c3e9217d3d7637290bc9e931b9c8574f398dd23f8a770c6e7216d049609290b29be30a1c8504db9823a424a5d6c6e320651fbe1778ffc8fdb124c80247eb84ae40323c7c3f720010236092808c810f04940434085824a0212045c12501150c1e177830681130494044436f85e60dba2e9c6eb0ba5174637585d08b9f1bac2e745cd8dd6173220fc2f5083d1e262c583668ecf1b8c7ae430585de0c1218fc2f1063d0c76178831c88430bd4210437385e60dca0a0c1270281050e093814286e30bcc1b846b98dce1ae2335c6e90cd505160938144828f049c0a346d98dca1b62334c6e90cd1199e37486668ccb1ba433246638dd2198a36bc6e50dad1b5637286d48da71b9436946b78dce1ada35ac6e70d691ace37386b286b304941ac475f85de413a3abc15d05ae1e2440f875e8e931a54348422585ae14d47f7878e843f36e40478db2826f04dc10f8eb71bae089475c421f843e023c7908f1f0316442c7a4421f811e37c209bc137043e3b4a112c151031643f210fc749043e062c7b3421f96be2d842a787ef102e1d9c0bd817f030a06348688225043e1e123a4cddf0316153c3f687ef0fd620a440b88270eae1d9c3a4817d175a2ebe09a812c975b062c0d581a9220604ec5d68baf029a04c413d878585ae09bc3be87848f631e1416b413784461ec46fb808f1e723b8409b8179221707cc56e413782a204da882c2d70f221e3a6fbc08f1bf11ec611191051bee153c3f688290eae023c7a487b102794426082805e8f6309942a787f30fb61ec43f688290eae06b46a89109094243c2884c1ad1aa2069c1b3836907060ed4667813b02ae3e04624510780e200f26fbd105011e37da882c18b0a9e1fbc3f58817104e1d9c3a4817d03e604c2881c15102753e4e2c385890b0239ca7a4c2231dc3153c3f687ef1052205c3ab8767027604f40be8fc502ae05440d38d511bf231240c78105199e01c402e43d187a23e4c77085eb1e913e4e2f385e91d950f5e2c38453094e3e4a1e8c5e30bca178476641bf87ae14ec1e841bb83760b740df505b86f60bf2824d04920b544063cf874aa1ff2fbc2298be4a1fb2b3409650fb8fd6153a7bfc5f51efd108e17a84229f1f3e3c1b450f98bce17a45d547938f3a209c3c95037a06e0c4a87bd03505f943d62c38beaa13f1b9c372909ea1e7023c5d450f1820a037a877c42b05fd1c5e3c187168eb31d6409e47158fb61c527bdcf7b173518be321862ea1db130c1b950e78dce1b94260868895c32b8460450dfa1ce2e82538c6e921be29c256fcadf17b13da67b48fc4a1d7185c60350e9970606b45cd50e7972a114c5c750e5862e1e7c3b250e3831605f27cfc37b1f3d406e3ab88290e9604c2570cbd908a62fda56fc3bb17d52b760988acd8a9e406c3a44a7f8dd21b9451c8b0b0ac629fa565c6eb0dce28e4583867515992b2637386e515c22b743398ade958b1b9c3728ac50cfa2b2c3398ac8960340741804ac58dce1b945808ac4a1c3054409650df8ac62aea86ec08f1771436e3d18316a1b3041405947f18fe2153a86bcbbf011e2fea86acfa90275434e082806297f33edc09e4b03981a2fe483f8bd096032c0433a8b02a1a33ea409e47f58fea153a867c7ed0a9d43362278316a19717842f48bbc8cfb19f433c8a42a1930dd41b34fd38b163f4a863c32905f9431659e838317fd29de53b817e95372bd4579859915353dd62a78f750625430e1d285b0a1832b6c54a859915b142fe37181d30aca170a85ec5110db142ee28b8472a173033404f4359880207a4045435786ae15141ac50b785421ada85ac3f709c6152a2e0c6e30b8142ce1ff8088a16307242df50af8c2a)) (q (ReplayFast.packedGroup 6 0x2dfc84787511f421e6487d82ff0bae4232847c6eb0dd21b9c096812f0302080484785b28bfb17f43cc854f0bbe2ee22fec6eb0dce0bf417f8375084a10ac2dc85b117ee06042a8841f089e42bc3a8854f0bfa04c284cc6eb0dce15242a182eb05ca42625bfc1510292050c5c14b6f8b1e1bac37382eb05ca16cc2d8839b03392d5e0c490fc963f0ca458f4b29a06a0c4a58fd0f706252c6e0388143163e2c6c5ab815716dd2c7e5bf8b2902a22c7a5bfc14f02b62dfa8c0c2550cd145fe0ee85d0a17b17dc85e45698c8615a28bec2c122f7094c11b517980c6017c8bbc1db011945d628d83cca2e7042c0da8062a2e320bc3c3516f809201b28b6c1ad1c493dae2628f6aa2d713148aa5145898a45128b4c2f500011ef614b81d705d90f0e1e187bd0b8118263218608a2cf0e0c1bd8cfaa2c7078c2e8516187760d9289fc0c1003541ce22983149fcb0fcc18e4e1d9fca1b1a318c08f1c3910c689f87b2826f41cc31885f7086204dc6f4443186f63db42a787af0f3210c43c4515f869a0c2209bc13722b3049c7f144b788ce404c18f83f1063e45541a084b6a0e741cc09b51358d221a2c1628f5ca25f0a6c35c4def84aa199a5b9d167007518c609b863120e637ea3a4c3230292410a385c6f10e9910c6250837b22bd04de89a8f6d0f5e04dc1bd83670942153c3cc9162826f04dc89a8de9086215547f14431826e44bc8ac8def0a9e1e8c3858d5716ea2dcc2fb90cf1ec23db43fb87af1ede1d2466a8ddf044604f40d38431087645a2218c5f70646458418a83b5089e018420f915500ea10c425b516988420c1425083750f11459e14e819ea26b04dc89a5165889e0c528b0c32322c20c428b1c5f722bf10842128300a2b304dc89a8f6d0f5e404c1da83690942403418c91548e8f13fc3a3514588ce455289ac6311bf544be09b8dbea17b1314210500f876a404a806c467063d3ec621b8420826f19b40c58fb1026d3f2619190bc9f630dec7b6854f21f61ebc3fb87991f420d9c2d285a305fa0c04098812d099a0a1c302912e8e170eec7d89145062d04de5668631226a04dc7e4818b0c3e40347b6854f0e163dbc3d787f70f4605f40bd81a7054e06b40d4900f22be456468a8d871dce3e041da831722c30da48a2c44f2289457e0c585f721c20dd41b385a3094216ec2108303086210e42bd857704be199a870c43b0615403631881371f9238942fb843b1eda1ebc21084a10f120dd418550018ffa43ea7e4cef503163db47b7817d02f60a9c0d390fb1f421fdc3d7870b1c6a45240d681a91942366c807834d1a6a40048068f80826f04dc87d8fa121c213147e4500f83160e0c017802d201e04b41b285a302320a341f08151029a3f327e4c5f71f9145761fe849306a5456e0a88c1e896f12b425b854aa28b12848aa5135a26a18c48ad84671dea0ce418e8f6d076a1ebc8a2515ba26a119c09b513583160c7c8ae913522b5457619083b51eda1ebc1b484a122aa04da8adc34522b338946478acd229143860c58e2521c23bfa8abc439083d04de318859506be19b409b8e34a2ab17dc211440d9eda153c3d787990819454e0398038a2a3085430d50db8a9e0eec86d514f82ce08a40a2514d81e20362868c57707e61742859c1df007942be3d18314a063023c6634631a1a218c27f7c16302852ebe38a87688d1b3db485790fa8c633fbc318868d1bd20dec899854f1eda0ed47ca8f6f06ce12845d7817b02fe063c1328ffd19a92ebe0d690311aad1a367f7818b219e153c7b690fb102a3e547b787f71f4205ec0be8265229a0d9c2d284a10d2a1a3435d8baf0a9e3e548a68365076a1e64318844f08a642cc1908ee6a29b062c7f78f6d1ede05ec0d681a721f63e848a4863107060dec68a8d87191e01c488c514b84f608928a3c2fd005a1c3c3cd46318c623fba8a1c1db037144fe37a817a8d1f0cdc18e468d8d1e154434646318c62451c6f78453219e153c3cf8f950f860c54191913f082e1e242128375060944fe22990cf0f3e0c5c1dd8d57076a3db47b784a1206118c6202866d0316433c2a78f6d21f61e7c40a8f951ede1fdc7d0817b02fa069c0d681ab0352451c8a4914b2286157c89f8315062e0c8c1ee83b92002168c2d285c10502200c3ba877d0d8e09bc1118630a27f44fc6c7514b831643ec7d09149228e3db47b7817b035a069c2a78f95080a114c6c79143227f324c3af8375227e0d928a4c14f0259451e2a78f95080a450c19c831d076a45168008364a28716541af866d026d45063a282d6a27f0ed4869513d89420da289dc10122731d143c05137835a04f25d7cbaf0c6144d619c831ea2670dec7b2505ba03a416a898c48f0ccd336e0478cdaa25f1d9c350912d905e2012895c207026144a611b912784a602b2892cf6d035a3dbc0bd5123829e3e9a890c32906291036180840d06cd1d260c783830e9212841b3511f835a05ea88ed0330d8d446e060801e8e9305f42d282650e91182e321860a9f230eec7c88364a233041402e511584e6445288bc3fb0115445613a82eca227127404f5111903620bc35043a387460c2a887c08f1a054436033802ca217062c85b50d1a0e6023c6ef5073a1f63e847b68f6f031641ca85fc32b062942f6806831ca16f056c09650b386f60c042038366a163113c1da8320a15f3dbc7d09072a15b) (ReplayFast.packedGroup 6 0x1ba437385490a860b9416f868d211e2f141d4831f14e22be417c8aff14f32bb4584867d04ee2b52538c43117d21ba42cc8597207e2a72346c43117d20c8c3468a7108622fa42c0856106461fc43fc8309084a181c2258bec94e3179c2ed8a788d1b1a5c5f685fd88960c22218c68d16de2ea45b7868d08622fc42fe85f7159d17f63468b6f08622fc42c685fd05de430c2ae45fd8d1a2dbc55b8a710bfa29f4847443195762dbc55b868d17ce17842ed8bef08622fb255dcb6f0d1a2aec5c84a7f8bb62eea53ac15102711a3653f85fd034e1a345c7858b14ea42345ef4a758d1a2e3c5bc8ab717aa176c2f08bdb08622f72346ca75156e29c41918bfd06522e6c5e6858b060e0e9459e8b7f0b1a302c5ba81890d1a2ae42ed8431180d2ade5388323207929c637586e705d60b945388ab70b6616c41d2819c956f2dbc5f586e90dca15443758a71160615e42fe82eb05be06e409f863d05ee467455c8ab694e329c45fe85fd05d60b7c53f904903712c0e5fe8a7194e22c0c5858b6f011e3e8c5f24b0b94e22e245818b0b213e2efc2f48fa317412efe0478fa317f52e860478b7917292c2e5b786e70dca0b9416f82770be61a24262808f16162f92581c2e505be2e8413b8b6f05d60ba417282df17522c0c5bd4ba1971229c45b785fd0dd21b9417582e905ca0b7c84f8bbf174206e409f863d17522dec2eb8b789743427c5b786e90dca150c29e8a731efe13225c4ca710bfa1ba437282eb05be154431e8235037110c65b785fd0dd21b9c37282eb05ca0b7c2f68ff70c76185c218858d037204fc13b8aed14e6302a576c5430a7a29de20c84c888631b9c7fb855f16de17f40d386eb0a8614f47ce85b106ea2b5c7ad8aed0942132484f82650862023c5d4858b14ed10c65b7843117c92bb637385ed0dca0b9416f868904ee29cc86b4ad797122e52538cad715da29c45818b89811e2e2217dd01d05f52afe2c58abe973f05440968fbf027129c65388c0a95db29c46058ad715da2c2e5ca8b038bfa069c2c5908c886316342fe81a70dd61b9c37285ef211216c4344818106ea12845ca87890b1610c2576c6e50dce16342fb8fb495af2dbc5388bf10b1a2b5c80a8be495af2dbc8794acf811e2f92538cb9b14e20bdc55c8aba957f10c41b24a7997ca41fc5f64a71957e29c2539ca7314f12afe2a385490abe0d4c53fc5fd14fb29ec7fa4a7594ea17f253dc2eb05be049c0dc4a7994f619f453f4a738dd61ba43738a730cfa19cc5698ad50ac629e2539c6e715962af42b18a7d0cea29ca55ec6e90dce2c2433a8ace9573176c5814ab58dd21b94585867d15ad29c655a85db14e22ade5bc8b9a94e329c455a82f116de1ba45f7864313c6000255acb6f156a2fb460685e116f22e7a55acf9d0cda2dbc2a1853d05ca0b7c2648ab504ee2ada55ac66d05ca0b7c13b867d0dce1b9455a4ab78dce1b9455b8ae50cea2b8a55acabf0ce62af2538cab516de19b42fe86e90dce1b9417282df1572176c5e98b911742161c3218aeb15da19d413b8a7097a72ad455c85db15772dbc5bc8bea95730bdc5b7866d0a8e150c29e8ab916062de45f6907f099211cc55d8ac8960717842f38b0296f316242a787f51f2a1bd48644abba1fe2f4a55cc66d0a8e150c29e8b9f20fe132423990df15912ad63369165181217848368b9f05ca0b7c13b8b6f0a8614f484c8f9d09923ff2538c1a70dd61ba437282eb05d20b9416f8abb157e2ae4867862514e23d8409e8ab5027e2de2836c58916de17f40d390fb0a9e1fd47c28f950dea43245e28bed230a1bac37385b920da0dd421282faa19316242fe81a70dd61b9c0bd817f030219f486485b8a2cb302433686e90dce1b9417282df0c862bac576867504ee2aea873d1650c753dd61948f748c5b190c31650678bee439a822c467084540a681482fc977717a45dd4b7fa08a42222fecb7f0b1e46542fe82f10dd61b9c2ae85b10736419a317c5d90c5d462620c844ca0ab1774215841696ff41548ca86e70dca2fac5cd8c0b0b1a1a2c1328b750b162dfc84490f583023eb67d6817ca0ab17f417886eb0dce43d45f58b9b23120ed45ba8b7f20aa060400085550b654156096875123361d325bfc14916fe41528c4c66d0bfa462419085430a7a46a40a3866d05ca0b7c0549018a31346248749190a353404c264518997362fac87a91950bfa419460485e123521bac373854f0fea3e5437a8789231205ea8d4cc090bc219f47b851a79f2a0d9a8c4c1812311469641787dca3472eb484a8db8a34310948cfd01d05fd3e667cc8768a33b1634605519b9f2a3dbc1b4867d02f946661b584c8a32f11c419051958bfa15647fa5055a0aa2ff28c9d0270259463e7b0813a8bfb152429e8b6f079a17f45ec918f1706462c8c8d0d316a1462e56f918aa31f17f48c6d15920913eee7dd8364a31743a47d95185830205ea2fec5fd230a430e37586e70aaa430c833518986ea16e28c3c809108546167f185fca0cf1bac37382eb05ca1554833518380da0934244871d21ef1ca405e50af8cde19cc7cd508d8dd61b9c2c685b10b660dd40c0908d02f5423e5f38bd306522f12846c6e70dca1da47b78f951eda1e242eb84a10d1119ee3d7866f1ed917f65fe85fd16e919de33b867b148517f65e68bd906522e6c5b78beb0b161ba437385fd180e))) (q (q (ReplayFast.packedGroup 6 0x1a7454b8037006a296c5298db90e363f3c3f345fb8abe15242a3835b0dce190c60485fb13ca3f8a2fdc5830dd21b9434b85fb1816433c2f9879f21cd1a6e37586e90dce1b6c51c8ae915ce191634b869d0c86191481986c08d331a6c5ec82eb05be1a6421886e705d60b9435e859b0b2e067c55046bd8b061bac37486e70dca2bec57e86430d2e17ec6048c0b1eda433c2f987af0f3e18ec22790048d372f642c182eb05be0c4434cc3bb16a23e048ac81b886231ba43728f6506ca175c2ec87ad18121e7c31d844f0621106e20d8c068cef2fac34683310a92150c21883a90a8e157c1a9841d08620bac172869b0ced106e218841b0d322ec4218907f20a11a665f5843108362e5c2c583310abe15242a383531f3a10c45e586e90dce2fcc34c8617084a2ec42f5919e8d3310c42a385430a7a17b42f7847320c230142648ac888372fac198855f086215242a3854305d60b9420d86990d7a0ea45c6835306f619da35ec6e90dce41fc35e90208d33106c2af85490a8e1a641a9907f15ad1af62a385430a7a0b9416f85ed0bde11cc86f8ba3099209dc562469988362fac19885fd086215242a183a9171a0dec34d441b8662157c21886eb0dce15242a3854308361a6483f83a906a61a6c2cd859d15d11a6e37586e715b2166456d46998836062c5b5808f16c5106e2a385430a7a0b9416f841b0bda17bc2f88473099209dc5708ac51815106e37486e70c2e157c2a48547083619f6225835288370cc45f5867d0dd6106c53e8ad88cfb0cc4373843105d60b9433e819f153119f621882eb05ca165c20d8677833e2a5220dc6e90dce185c21885490a86112c1d443318a92106c29e83cd06620c8c2af84310a862f648388bff17d62e6c5e68bb9065e160c595830706ea0ebc33b8c090bca04da33bc43117fe160c37486e505d60b7c2f9863b0c7a113c7c88b511f0201c40dc813f00390cc61988c0a883719dc5fb8beb0d1a106c191867d214e3d94899837514e119f62f58bb88cef0c8c80645a1a1d22d422cfcb710b3e2d740c78b2e8b3f062c0ca8b3089fb0a340128fec883b0dec5e6441b8b062faa198c32308621bac37486e70a92150c29e866d066228e4346858109fa19d4339866f0d321a6c34b841d0b3e16841d48af30992106c379907d17d9106e37585490a8610c41d490fb1f0a14f457984c914721ba4372842508362bb431d8af10c460c045e845a18612112c3798bec8b3f28e421886eb0dd215242a18b0515a22bdc06a80d7075e299c5368021056e142c84085938f761cc220ec4fd066228e433a866d0dd61ba420e8a7915a11076191833106ea13f434683070d2e160451c86e90dce107428386bd20be167c1bd85930fd22fb22cfca39215e2f122c9c68d066213f42ce8a390cde16041bd8add16cd1076346832306ea13f4183859f090a0f8c34c86db0fba10747e785928b3f2c441bd8b128b27150c336853d06460cc43468a3909fa19cc34c869b0b26132434b855f0dd21b9c2cf837b211e2fb42f8861715da0c7a2cfc5430a7a132451c86eb0dd21b9c3728bc5179e0e0c2f8861721022bb431d8a630c46417a2c9c3750dd62994183908107160e0c5e2441d8d1a13f434c84850db60f8c3c6873d0fca0dd434b8331147219cc33a866d06461bac2a1853d0b2610742648acb060e034482f8a6b0d7e040220ec4fd066228e433986eb083a034406a8a6b056e040220ec3750d1a13f434b8331147219cc33a866d06461bac37486e715960c1c82f8623158e1074576861715860be45e74593904619b421886eb0a8614f430f864b049a091c2c984c901aa0bd42fa89c51fe5164e3758a5701222aca27ec68d0b020cc451c866d0dd61ba437386db0a8614f458684850b26132458386770cfa13f487d8ad30ffa167c2d083e3099e2adc53480d1156a29ba55bc119051200a47f64ab5822e0adc37f47bb8e7a04022c9c6e70dd21bac1988b0d146a0c8c519868d0b021eec2c9855d0bae17c487d87fd0b3e0dd4183905f0c862fb41bd8bce8b27154437386eb066228d4519855d0cda10c42c947bb8dce1bac51a8a330f7529e617282df04ed1fa610085ed0c310cc6198843117fe158434b85970fd219d43398c070cda0b9416f82770cda10c437485490a8614f45608abd075241fc26447e98cda10c42a485430a7a0b9416f89fd0752301c83f827709922ad2346c43117fd181e21885e70bc22fcc3d48c0286631a342b0866d064610c437486e70a92150c29e8ab70662166c57c83a90612181c2648b09094e2fda303c4250a92150c21886e70dd22be41d482f70b0e41fc53c8ab921f61fa43038c0694f319b437486e70dca0b9416f85f514f218ea198c6e90dce158451e8a3b0d1a10c455d833118061eee2fa8f7d0ab90cc619185610d1a2b3c0108abb156e073c37486e70dca2c3c2c383e9086215242a185e10d7a1fc42df87f9101a0cc457c83a9061241fc212860718010cc63dd8431162a1b6c4088607180241fc5e5833106f21f92567c4310dd21b9c2a48543075e2cec57c837d060e2f2a55bc431156e2ffa55dc66d08621ba437385430a7a2fcc26484a716112ade37486e70b0e19b421886e50a92150c55b8af90b4a0ea43fb82f706123db42eb867715722c24576863a956f0dd453ec37b14e30c1c5e6468d8ac219b4191855f0862) (ReplayFast.packedGroup 6 0x2b9e1be914695cb007c00c848d07fe0db2571c1d507da1702570c2f105e60fcc1e64adf817a415c0364adb891a11ca56cc04515af0acc0814ad585de0bc429d853906a52b4e1bb83790fbd2b46126864a959f124c245831e959714dc2a083d295930b1428b86390db12b1e14d8f48958b2a742e9840100392b0e353868a958308bc0a34abd9afa2aee75d83bb1d592ae627286b6956f0fd40464ab583b601640444ab38a221a1c36a4aad85922a3a555c2c50da92a860ee8ffe94fb143453e4a9f86fa0bf254ec3fd0ba52a6e755832b1d3d2a66274836c87630fbc1e943ad876215041d64a97a2ce33fa54ac63d0c82123c3354a938a361b5a548c32b05f92a3e28d86d8951b09740554a8b8982455253fc169028529f6246854894f70eac2da4a7983be0a441764a7394e20fcc2e983cd037e07a428e805c94e30fcc0ee85d28ff70ca42b583130f461fea537c3fd0b9929b62458a6b8a2a0db2534c4c106e1299e31b8dee94cb123c3344a6388d217d420f479184be1e4252dc2a504761e1a52bc4df005216743e8d08121161a8a3dec2470c02192a3d4c1cf0b7d1cce28b82c50c721b52379c58502f51bae0f4808c8dcf123424d80b08dcb03dc04c469d8e6602ea33dc49d0cd519be27184e90841168601f803b03c2022a2cfc167045605120d1c1a30f7912de0d184b68a97068c88a4549834642d22a1c1a3215514f60d190028863068c3e8441d8346401a1b6c1a30a950bb60d182ec85bf032433f41a3a1ba068c16f859120ce2fda16fd0dd05bd0bae1ba83b506dd0b7e16f843117ee17c46038bff1736302c5dc826d0d2e107216fc43105be2ffa172c70b02610b7e60581a305e610c437386e505d60b9416f82771ef60db42ae819f1272256433a895486db302c17282df04ee3dec21886eb05d62ee45cd826d06da067c547436d8346302c29e8b9b177209b417282df04ee3dec37285970cde2a4c545867306da2a3229ecb9b18162ee4136841d85ca0b7c13b8f7b08621b9c175819f15210bee82582fe85d30ed418941a383460bec60541a3883a068c5f5843105d60b9417485a10ab21ea40cf90650de600fc262859f0d3a24fc1c18beb083a160c5988137167d0ba60d185490a8610c41d49097075e107437586e705d60ba429e867b0cde049c53d87a902e21bcc01c8b1b0bf724b44938599120514f60d185490a8610c41d48beb083a160c29e83d3063a0c845cd830308e217ec09b8c0894a7142c15b900893fb0adc363482b8a160adc11247e98eea1b1a3f3c4c501b51ea637386e50aaa156434446f38dce1b942aa85590dd3035434546bd8aaa1564346c68901ae1a2a33fc071003519ee21885490a863f8c1d4466f886240fa303d0811b72151e37c8736883b10c417d8c0503461fa45f98f6b2029101625386f285f715242a1843103460bec84b83a90dd61ba42bb83230af205243368beb0a7a1a3420e860706f62dd42a39043080a129c0c084c914a5181e17d81a3212e2f3220ec2fb0346425c5e682fb17d61a342f086eb0dd215dc191858720b50cee12684890c9a0cc62e0880910410bee2188bff03460cec20285470bc2107419d8bfd06622fac2c386e90dce301c83f85f10c2e2f34212837b05f5107634b85db03460cec5fe840517d6161c2a387f10ff218245dc820716e90cee19d8431172e0cec5f58587172a179c25381a317d619fc21286f306ea0dec1858b8c86772ff419d84a1083a16867fa81a2883b19b417582e905ca0b7c093827702e229ca19dcbfd17d6161c33681a30a8614f420e84c90f52168419d85e11eda1ebc3f3433b86ea2fac2c381a30862300c1bd905f15720cec87d8b2d1f42442c5bb45a183461ea45f5858721961bca20ecbeb0b0e10c437385490a8616841d4841d06ce27f433d8af4883b2fac2d0841d0d191686303837521c21682303c60713e63f8a303cbfd0d7a19bc18186068cdf0cc45f5858703461b9c18e8ae3076a19ba303cbeb0b0e1bcc37486e70c0d1af65fe833117d6161c37486e70dca27f457283030de6181e2eb861714fd16865f58587034610c41ba85a10d7a181c5f9830b1eda153c21287af0f860da485884168b431a345f58587105643e42d08f6c90571b9c33a8a2d1fc519fe7d58417089e0c841da8f9a8b4320ac7b7817d0b3a19fa0d1c1a314c604cc2a4853d05d60b7c1e683cf8372434a0d1ca6302662fac2a4853d079e068c53285a114b62e3a2d0c13305d60b7c0db84310dd61b9c2d08fb315562ab45eb859914ad299656f8b5094c7068c8c68b8294b7462c5a24a57957e165c55541a383462ff2529c6eb0dce2a6a337c66f1ec9290e0c78abe8e471c8c19a4a39959a04ba3fec37d1ec91fa621890168fcf403c1b446db81d600fa35fd0010b49168e3fb85a28d7b28e42cb8a428d3b1a742f28fa48d3b2ef42f18baa8d37053c84d469989860dc20bfc17f175e014a33bc43d083d1916003903a8bf71ba437385d721d617642ee854798121ea45fb441b87763eea188c3751f75068e20d868d17d60cc421885490a86151c1d78bd905d60b9421881a30b061ba437386db167a43145cd8b170622063c4fe83b707722a7c3228a9c8a8f152429e83cd083619dc5f5868d0b060cc42af86e90dce151c010869906b60c1c1ba8bd9162e0c441db83bb07721a6c2fd8aeb0b32)) (q (ReplayFast.packedGroup 6 0x1a9c7f05195844644da16fc35105bd464635385b2a0f7164483d50158b2240527d9c2011f65463e0b68262a31b1df4138518b891618fa8c2c231036a051a8b2c3f922a9455e2be915583ce17428a3c5ed0ca2185a78ecf1d0b1239ba8a0c6a70b6144ee2c38edaa273079404551338a2e1b4a88bc3ff06b944562c58e52a1ff162c73f50f984a208da879c2cb0db143b600f801b03ca05c2852c6a7214a2c2a875c6a70c3943a60a4813a9d0b43a473885871d0943a62c4858b1e493d4e79685871ea5439e2c4858b1e6102fe24480bea1c70df40c48af6a1c31f2c22b50df83c23f2a86ec5170dad1e0e3c1845697bf081c5ef505fa0be18ea79ec2011e79435e21484270449314e1368c52a197129c864c26d15ed42d62f690b48d931b24862c10321871bf442350b58ca2186a858c42b1dad42be224861ca157194431d4bc58c362f1430c50a79d0a17a47264f578bca17a47ab50a58d12428615f86d8a13f096c5324ecb9d96176476450999db2178476d4f8d8b063e3284bc2c9152505961148164a11f1b5c32043a7873e0e9a846c18b02f53f261bd85831f9141962c190648f931cec3e443cb87960f241b64fc98f323e547e482fca1130b740cf507f8b163a2a83ed08b101541ee26383709d67179c75945a38b460c02838c5e3026d41b6038803aa0cf1a848459082a0cb161473a5061858206da82fc63f058a2a4a82dc2550cd53e3e1dd8f8f1fbd41463dc87e08e5b1cb45be504b8f8e10b2824c70d0ea10ba61748f80a07f0624852503d846a4292810d0210d45407680e90fa979707945e550358032049400f472f8e5e20e2819c767101f05743b0880ea04320b43e984aa82573e8409547138e260c4a80ecf85218d405e8c787949e8f177c2f48f46a02b131c1b94a9186562a4279ec6950e993b0e76185e91e793c0e78185851cc52ca6038803895232ca4548500f8652312a6d9cddb02ae36ca806c32b06251d263a48018a01310ac82050078a6e15041e645a38b461e5a802c32b206d400e0ed82ec874f0e9c1b6456b975e15aa800c0eb01353fde1f783a89fe7150427485a09fdb078c0f4803c9fa300e488b803e9f970a5c0cf4fbf8432365e14c809a97cf2f9c6cb85891acd3dee14c82971ef60b8c14c8297011600e27ddc7050ea13ed614782189f6705240974faf9afa3eae0478d9a9f4b086412c809a9057045c4154fa381f2026a3a6c1310b4a1fdc3a64f9d873e01fc01e4f97874e03e401f4f7f9eba1a2a7bec3a9007d3dee01f83fb00713dae15c82ec97b30e545ec4f5b867e006a5fdcbfb1b2929ae1b98b0d14d53d261148a8d02893b8615d814682cb05940a24def80760a7401e4db981f202826b8cd7d181b081c6d44c0b846a0512604c1db0115301e1f7831c80830a440204c058f360c02378cf790de21e5a601c2c90dad30060cd819905d92ffe07c844c97fb124400f4bfb8b1635ba5fbc32b05fd0d061a0845d063d2fce226849701312fc627084e906e12fbe2c58368886b116421a841e94db02d40074a6985fe40d483944c1898229a4536837297db125420f4beb88e20c7a5f4c151040e04ba5f3c5870b1635c25f2c329233d2f7e1368b1497bb09b40be4bdb82a20ca417d4b1583163ebc58a4bd987320db25ebc1dd036d2f560c0803e90571b744154b2f82362cba5cac11b17292e3608e8b8c96eb04745ba4a53822e294a5e9c58322652e861528ba094b709ec52d46098bb21822305c5d90c1504de2c18136817f046c05f4bbb8be2455a5d7c1d51775295e1458a5681cb1b7c0724ba98c222eba5cdc25f17512df62448b9a95e30fb45be417589be2bc20b9c17505ce05ca568c48915a129a62c88a6897a3162c1b24bcf85ea43b2405c4df10151f6e12f87da95c3146c5704b0785962c1a3c8c4990f2119ee130867a94cf123c53346eb88021baa559c2bf15652f362798ee097970fd40444bc5853e13ac35b4bbf85e2049c2ae4bbd89aa0e325ddc3ed00d642545be4bb9846a051a5d8c4850ac219325d7c29b04b61ad429f866a9757075c0db4ba9892a1f6a5d1c1c90b812e8613d823b0f1504fe0ec82c1027e06da5cdc24d0c992e5e05e842f0f8a1c9a5cac489049a41ea5c8c13f03712e3e26f86a4971b07541f68fca9713134434f4b83a27609c25bfc74502012df60ea85be96f320242df4b77a11642025bac1d507da3f425b8c58f07360dc25b7c5e715b910e621c85f108412dae2a3806e96cf134433c84aa96c719442bb4b5d8ca215e25a8c2d7168b1ce484249fd8a1627f259fc6330db12cf63ef8b3b8f9e1152598c6f90f152cbe11f914102052cb627190a0964b06240964b1d965a2c940a88b1c965b053c0ad8b7c965712042ff864a9637007c0454b1783c20232222c497089910fe21f844506d92c562c290e296270c7c1f8832085cb15341724b11853e075c0ce4b0f8be616343494b0d86e20fbc1b94b0b8b1a17bc35386909613068449f4b078a3e1b52536c3ef0bee19bc2fb915514da10821b1c2fd06c60c4a582c50f06e12c0e15482712272040a57fc19502592bf619181490af92bee195814f20852be6328861895ef1e242c58f968b27164c8424af581761ca483c4af38a160adc0814af1851a1a82576c6510af92bae15382d695d31ca405d4ab587ea2ad20d2c345063906860d082e30349) (q (ReplayFast.packedGroup 6 0x3412568c45d159e049c18f8343093605cc481809f0dce0c7c24d88850932254c126834306422b3c4a384750a8a049c12780ad058608dc30f923710aa001405e907510462cac56889550bf246fa91bc0572002021a91acc5f195a088c63f4b558abe049c02a8b1d16aa055c58c464d8496158c3264aeb83922baa919c495013948c60ea806c887710ec8e2522f86422c4c287836ca45b0414056522b831204c2914c0db052609da913c0c101593cbe79782071be532ae6558c4b040e31fa912c3ef068e0c1a911c515060e0fbc54c50e785ea17dc5c34f93894e3e6a7a9d0e71f263d4c2c18e78a44306b40bf4887910e487e4498817138d221e8f8888702f2205c4a951f19112205c4ba51eba39e0dc4019809aa3cb0cfc8f28f5aa38b471420f4c079f6e04e24e7c9cd139e157208fc11f180d471608f91c4a007047c8014a99823e2a62220c11f08811de608f8778a3d3047c8f851cf823e47aa8bcc11f239d29ae08f8a6aa21b047c8f44f6b823e3daa58fc11f163d0e9e08f83a68797047c1e544c1823e13025ecc11f17b1300608f8c00887f047c21f4ae5823e2b9253ec11f14f929e608f8a788347047c0d144b7823e12da2a5c11f0a95152608f85488a87047c2a15011823e4042218c11f08610db608f836c85db047c1764b17806a2c5a83fc10d22f14126824910c964b419483f4367894e0d9a385c1890e162c92376c6ed0f5548761be8788a43706b449952198f662f42906c14f025d2ed621290368ebb1d7409e411f823e2ed25fac6a70c31048e0c482e4824348347e2411f823e048c5fa411f823e048406d52178912485612686fb0c95484e2b1881697eb023c5fa4a43870606b4521417b8b1605ea908c37515ed483e88f920d9ec644da7cccf9902f5482e0b7857aa41306b45cf4123823e048409180ad0832026a8c3c09b040210948265113835a04e2817c0c50886026a220c441088e0db27f3c49522252fb63348a6517d93d660a281d9028d292e2c69134948f05840d981429103124424b841e90fb0c2c1a9484b891a3d6241dc1e501191de624584eb06d91c8e28386dd03aa3f9a108c23b03da0842299c5030cea1b1441d86a0866b121400485670e4601b2168c361099e1f743ea84aa84530c3c19a41158a660b54168852b0b82461c36340558182046408d805510f621f40004055948e046c08e8881024e0154425800080ab08a408a829300a908a608a829305c6292c5238779023608a409f888a8453291c114903491032204082902e80ab292c52388810ef2046c02a888aa05f292c523877902360454171829320c2222a08ac881205e292c52382c30ef2046c08a80d105da224c44381db03b20062817ca47045222041738251020a40d2445c893110f221c44580009497291c11488810586045414e8b1f05ce0672523c0a3110105760ae87618ec22092114c8810146046c08e822900e2212c4248000845322041618115148e01f411480f105d908a63bc8881148e01f406880310586046c4498a4b0002221c11481b694973d7c445c88502f22222443c88702f2222a449c89111260002523c88105861de408d8115023a40bc00c8a45027e291c0bc80d11495481e191801ea40b0a740ce4881822e046c0608880a0070b04801520387f60eaa900c1e1033947f620384a89103220443f800091db23ac4768000a3e7076c0de502f8032094458f4b9da05e193a5c9c6d70c752e1620091f296b30b0c87c4b1f853a0bb40ef8b1e8ef31de45c9808f17092c7e0f080188ef32c7c3bc8b850182027c21e8b9d040e2d6258fc77905ea046c060888d00011fee234916a8ef30bd408d811901821de404b887b00011de6060824f0236045c5319169024e474c43f424182a20ca458f87fb23fa0c4c81b83e50f3a1e947d087e31f7204bc2b6813b02720a0c120860303de084440f8778a3ff103c867481f9012207a8fecb1f0b361fea7b5c24f1ed547ee3828799001e0bfc05a8fc3884a027a717c14f1f8533767178e1f071633728f5cbf123d547e612c80aaa3eb09ec8fa51f78802174a8fac2430f6147ce0f48088a3e30b040ee82eca3df17bc30e86170932096c33451ed8b6a16c414f84eb0d6947ae2458a6aa3d31384245850d06d9479e7ee857aa3cb0fd418e51c5a38a0c228f1c9f9161216644fa51e1891e194c8ea51df86fa0d9a8eec0eb0075476e1fe85b0a3b303e427a51d78afa15dc0f38ff8a3ab198424e80b1015a474e1618236a3a3110c30d51cf961a40441b951cd849e095430c51cb84ee0af406d4c07891e145c319836d180e11ca8e4c0eb01b5471e28b8692a38b0c2c53e8420a387095c12d857ca38325fc4c3830f131d46fe14d821895330c24183848b153146f60938e10a377036428980dc9c13383c0478e08a37306b471a51b792e624cc2cc8976a36b06b4729509981d63f4234dc32b0d352cbe1578b2ea09f14248274b758dc62dd25c6c6e31719294e36e8a52a0ff41fc7964f57824e42422c8cf57213113062c884c08c5b176431640e78dbe039a873c58521cd41fe2c1907e9e8f17ac7a34ba3824e45a2109c3df17450556038801c82a705540a98212a36703ac06c51b184b208628d7c5850e9946b625e8372a3571a9c34451a982a2464a86bc16902890dde1bb90d6a33b049c8cdc2f300012be62f68af89fc3) (ReplayFast.packedGroup 6 0x150440587ef249a24fa3f7c5410b3a16642e889f487473e8c777869d0136096410c828f04f20b8c425831909963c1c3f783a306160e84516894f1386493c43780232146419439c8cd9106e33e2783c69d0136096410c828f1e0e494627180dca49f15049234f079f461a7404d825904320a3c13c884b063213d401f8f07249e494c9288029032a063c4fc8dcf0d2e3742928c4cb2102336439c883724a1494e4e4859d137549462658cf913f209ac684c18b04da331a135cceb06f612cc677426984d609a46744cf98d2e342266cccd9031633e2684c6a119ee09b4684524f9e0e155418c884b0b6e1a7404d825904320b8c2a0893f12aa49362cb85d112a13c1e2aa8319109616dc01f8fa30d3a026c12c8219051e0b8c2a0924d127e251c49c9065004a2154046801312760be4730cf071cc209b4750524d8aaa0c6442585b7007e1a747d1809b04b2086414782e30a7e49344dd89bf0052350c6898e230856199c5318d32a49b15048328023249700a44319247818202328ecc10501b141966a38d0504da33ca7d1ceef0d3a212c18c85551162234446484e30fde00fc2db88c3246e12bc2598fa29f4b1fbc25684b11f4748e46a18d13085634ca777c69d0136096410c828f09420372711c9c9138e17fc4df484b8d3a0a6c2798fa509ca13cc42580db057a03725bcc8af117604d445a484b8536139427986a9248d1ede00b8ff88733008c012893e86330e6418c84ef09e61abc7774399852e1a747ec82e704b23e8c0ce4319852e1a743db84a1063247649224319852e14fc29b83191f960e9c0ce43199c46493434e82970ab2185c12d83750f6e17e45bc81810402150429f853705ba07040f081d703be49441d38399249e212c18c857b0cd22fac92583cd20c9492e84187370e721be441b81750cda19e413b890d138a26dc1f6800900dd212e43a90830e7220dc0ba866d0cf209dc42e43198d3a2de414b87b7249a388c0f081d703be494429b853f074e493c1cc82dd023213c41ba84a10bf2060418c90830e7220dc925817486331a741d18559094210842fc82010a8214fc29b84cb143628cc37183ed2492288c832884b06322d74239506592ee2834030906500921d346ab524f874604642ac84a1084217e426580e7143628cc43a89770dc60fb49248a2324a6493c50680610092369a929c92d10ea28cc4f2801d0af600242b28ca6a4a3077c0eb81e10232156425084210bf2132c0d085950742039c50d8a3310ea25dc49686e307da49245119251249e279400e857b0012159460f524f8a82493c425525192ee21d450680610092330a927ca330a7e14dc2af8b5d234611cc02483191419388e92684f10f6e12842fc82970a7e14dc9278595074e48040ce82dd0382388a927c4f1249a235446c86df0d3a232404d87b7094217e426581a1006a213408e83ed2492233405280daa49b078c2d68fca8f6f49343db84f109c623423dbc2970ab21a7430b85f916f2132c2aa830b248a03e4790803b0136232446185950b62493c3db88bea49b0a5c2ac869d0c2e17e45bc84cb0aaa038404d924d145a286c27187ef13f24914790803b0b2a16c492789e50f6f11fc17c8811085e1f1c3db524f8a8214fc009856f06b949162aa9245034149360708b79052e039c84185950e7206847e588371e420b740ba84e3249719b49234b79852e132c2aa8021034248040ce859505ba070417381e3043217e435785b109e2138c711924b145228b4437828d07da2de4352524b852e008490081a10b2a067416e81c103c60b9c10c85f90d5e15542d884f109c6388c08c869d0136132c0728a1b10ea28cc1f686e301b649240528a22a49313e4203847720961f7a711c8d111b2213446a8fb107da2e245bccb7910691a762aa84e909d6396c34e80211c46068414b92458b6234560f1819c8d3b3454224869c9a2b13b427485951a2a3bbe79081a08d3b025427084ed09d613a42aa8bf11dde16dc2d882971fb2078c16d823904b6067401d924524921a7444f88a521061ce441b880b0cda19e413b8892a49328ac51d90830e7220dc405866d0cf209dc4e3469d8232150429b86e109121a744fc8a2d248e19b406d907d21be2832923c27701b91a7634e9082a48b150429b88d111b2230c43d88d70dbe046c2448fb101b641f446290df80ae0f4a83ec4fb20630f6c1684fb18cda19e413b88bc9ddf13b42748eef1e4300ec86f803e9ddf13848df85591f61396e2a085370881388e81884ed116213a449f802510aa3454270894f0aaa13ac2db803f024e396c1be83611c4639844a18ab5126606b46c2805701b5396e2aa8bf109d613a42db8d151d7210dc0478f209a2b13b481884eb12aa1384274893f007e15545f882010a8214dc2248441086e396c777837b1a293bbe693808f19fd396e2ac855507160e0c6f18eed1cb62c5434b82650d223bba818c4ed09d200fc27084eb0aaa2fc42a085370996110421b907d2062063c0ca92439b8e023c6e05031a48640c46675243831633c4920c08f19d141f62aa85b7007e41f4461923fa37e48e66f381891be739cc1be8e609bcf379c1be8df2a0fb15542db803f051248e48df802913e648fc6fc8df3094e41f4842523f831248f673e923b811e394291cc9f9005246fa747c1891d1d48de46c859d118546fe6998b2b811e))))) (q (q (q (ReplayFast.packedGroup 6 0x42040738735103a174c879861f0cb2192451d4a978aaa16c42a08537099623643518833103a174c879861f0cb2192446b48278996049c41388d90dbe0a1c351882f037222d40d58bb30f0d209e08c828521021ce47e788371016049c0dc897703562edc3c34191925a22bc14388270322272414891cb0cda1f424e4c5550b6e00fc6824191804206240c88902904f081c64f46318546209a1d1c12703ae06e2134c0731306265c14684cb0cda09cc52b880b126a20dc92287390042420210fc21f04d20e8c31892450522212e337869d89c20372337c073014118c60398318874701cc09385550746062449a8955040e181470c894709d216da1d1c073024e155467185b7063313a4050426980e6049c01083191c323f5c13484e917a90c66039853f0a6e15541d3803f0b62066c0f18fd70132138406d80dd057a030c176426980e6132c103899711720a348408739106e202c136858902fa1d8c7d0912a843f01cc09380a1089210dc3188e3683230a4492240738a7e14dc2ac81270aaa1a7418c884b074617e430b825b01de064433784e304d227245968689051e0afc1768a97043e2d140c580730b660e9c2e381e7193e2cac66d8cde965705448878d3080e7087c1348b4503162a5c077819109c615541d189c9165a0a3c42585590d120afc34e861704b60bb4337831900e62cac18c80ef0ab20644337855507462724596828f10961a7430b825b09c61a2415f82ed152e087c5a28269031601cc2fc81270072079403e8c9f20d6053c0478c80993f24b407288ae80e7049c7198d33007201cc0ed81e500fa366464f8b79835a053c4824b45843e2a5c0c8855507462724596828f0ab2212c34e861704b6138c34482bf05da09a433780ef063214fc29b91bd16f233c41d380391cfa07a40f2807d168a053c6374b798aaa212c18c8b79198a16cc91d4cc5952e06442aa83a313922cb4147855910961a7430b825b09c61a2415f82ed01de0c640f4803924812de654b9241237a087c34e80ef0ab2212c1d1861704b606442aa89c9165a0a3c2718689057e0bb41348319007207a40f2807d168a053c0478c6a968b24b42cc8926843f06442ac866f24862a5c0c8855507462724596828f0ab2212c34e861704b6138c34482bf05da19bc07783190a7e14dc10f8b79199e0e9c01c80731bf207a40ed8b451aa12de6047821f152e06442aa83a313922cb4147855910961a7430b825b09c61a2415f82ed01de0c6429f8537198e0e9c01c80731bba07a40ed8d4f168b06b48db421f832215643378127043d2a5e34e80ef0ab2212c1d1861704b606442aa89c9165a0a3c2718689057e0bb4134866f063214dc0938b45031e062410f8a971bee37725a2c5590c2e490c8de8195247a2a5e2aa85590d1217e42d981e903ba079c852863516f2008c0728874939303bc0c884e306ee037227ac2cb0dad09a60c884e301de0c6427a82688fdf422c0ba44f58632212c4aa80ef11620a341d185f9099619b40ba84b1968a20da134c26912720dde14791ca84d3099406e419181de212c18c869d0a82155418584f50b6e0ddc0c8893f12aa22c449c8269004a2154258859712a212ce0f485d0896312d4730837d096212cc73944b1896212cc75c44b184da12cc798426b9d420df475c42698632212c0c8895501de22c4146837712721a7449f85550b6e00fc27a830b074617e426582690cda419a134c28d0996419413584b321021ce441b86a104da2a5a0c8c3770aaa0c6442585b701de00fc34e84f50616064446c89f9139200a413484b3095f12b40c58ceb06f633ba256ccc906f63332134c4b520c9064607783a30bf212b446180e50fde0ddc25680ef1186132c34e884b074617e418c803f0aaa16dc257828b0dbe156430b85410a6e16644fa81910732218c0f48b851ffe194406c810b0da906464dd8cd91a1226ec66c8269118604648de8cc519d2064484080d90e722c1c16b8635043a2682256c5550632212c2db80ef007e1a7427a830b0b3a33e425684b1247d33e626583a30bf20a2c2ce86a5106e1ce434e884b01de0c6401f85550b6e13d41bb830b19f241942599238895f0a2c2ac85550d162bcc2ce86a5106e1ce42578e0511ba272c01490649c0b0a2c33a8cf9917a00a484044af895e351c01488bc95e726ec4fd8675095e33640ca818f1ba112be8328e8f1c090dde2aa8319109616dc077803f0d3a13d41858127051e1fbc13b84af0966035c15182bf05720aec67c8af311b2232446188dd117622ac45a92370dbe0a2c2858117038648e46898d0519c634ac699821d06ed2bce67c828f0fde09dc15d82bf05ba212c34e80ef09ea035c1d18319007e17e42a084cb05124214398873d1dde3c1c52088ff12ee2bcc0218045011221d2783c59d01c93bbe4fd88f112ca2bcc02180450112218a67cc28f0fde09dc15f82a310961a7407784f501ae0c64265895511622564471828d0a16164a3f7c84b0d3a03bc25a84f4874703bc42583190d3a15042ac85550136096410c82e3051e0e8c34884e3007e16dc3f78955143627e47d2859b0ba228ca3f7c3190aaa1a7404d825904320a3c2ac884b07461a44271803f1f460b8c2a087ef106e1ce484183992496150492388548fdf155418c884b0d3a026c12c8219051e15641d1869109c616dc3368fa305c6) (ReplayFast.packedGroup 6 0x392c0c5893487cb01cc4c180fb804a16544cb85970b3a264c07d8934819b00942ca8073019a18c4337898307ca0e0c49a8ce90b3a03e44cb466f80e60c62318c0cd004a01cc0c5893507ca0c66278831887cb16540d08073130603e44cb8597132603ee0f1819f053a0a4406e84e1014103360128595019a03ec1048ce903162c248b38447061508262ca819507062c2207dc0cd004a165402b80f989e600fc01d829f07c903362778057804a01cc2ac855500ae187405080f901f613c4273924506160dc406691671d360e2c67f40cd93f227bc49f86050316395202bc0570cda138427684e90aaa2fc401285410a6e11242208437019a1a5c4fc8a2d0412392c0c58955103e0372104c37b094e3a72066cea51d7a3b241bd84a713e5015e2aa8bf100ae03342248ebc819b396c2708425004a15642aa8583089239547528edf031618c202bc20b0412009402b85850316138427684e90aaa2fc421285410a6e132c2ac8441086e03347668eb51d3a18c634882650de103362c2818b0ab215542ee80cd1d823dcc34845a380760f960f0819e819b3a8c2c2818b06f63de42d188c30f2e1b8c08c90851ede1ce40be8aeb02f5015e2aa8bf1084a00942a085371c96110421b85831c8e39341bd85dd1601009603985410a6e155401291bd07ca19bc5f884e909d613b42708449088210dc04c87b7040e39447258e471c9a16c42db81e30c62129c72b80dd01b6152c034825d019a00ec2d08c6b00ae053c48b8361122518c62aa85b70b62078c1048207237a234451689f30c020df45158ce9173609840cd892316f6052c31847b79cee399474087b71d2e129c4f9837d10351ede2aa8e8d0b6e16c40f191bd0ab21a44344829100d20afc3db82ed019a31d40a78c9e903723440738a2c8cdf00941f280730ab2155405080f901f613c427992450c3a16dc72882071d190f96039855507ca028407c80fb09e2139c279924513060c2c1b885b71be633ca1f2c0730aaa13a427584ed09c2260c45c80dd04d224d42db803f032300a4679402581de01cc05083e5032201cc0128997051a14dc26584e909c2264406e8269126a06248408739106e202c33686732396266416c86d684d30a4413444a583be01a6148819c804b01cc04c819100e615648578025032201a403985410a6e155433780a117e213a422087b7094a081c7978f051a8606241be8b088f6f097401f803b03be00447fc466f80e6155418c85b0894b34140c4826b161100961f2819100d2049c0f3866f104e09743db8ff902e22794008855f0ae221d451d83eb090a091c43a828509960094327881b1f9e420407490a3004227e44aa85ad034100963708875050a132c2aa82070c06286c5f884e909c227e401d8a2d004a33fc4188437094a3402413c073013119be03481e700e6049c337855f104d19be03481e700e6049c337882782e2097404c466f80d2079c1f2819100e615c42b9866f13c6209c4258833106e1ca44e4831913ed272639c82850a82132c8408021004a21cc41d80030022228c45ec2450179212e14284cb0aaa37c440586a5143219b41038bf109d2138418389f7145619e44e391cb052216dc13589c8904f0f94142819100d21504265847908fe121c5108a1911464434274825d145627dc7fc801110e60094400880b0d4a19b433c8207138e272440fc291239520060128b768cdf0a1426588010ffe20dc242848909021ce444a89d504ba13a47fc89cd002203a442f43e580d201cc26588b907ca064446c866f0abe15c42b988d7117e12143ff466f80d20f940c8881f09c2234403988b911b20a1c33781e70996049c0b8817305b608e412f825d00063ec446b887b0d46122487b8832903f23640f38073117214fc2658559024e187446487db1be2235c419824709021ca43ff855f02e205cc12e8003017a21ea337c1e700e622e4265812705c205c42af85710ae6235c45f84850ffe19bc46c47ff848e20043008b9c87cb01a429f85370aaa06441f285b10b66138c1d381df033a1cd614880dc87cb01cc45c819111b20a1c46a80690996049c2aa80a117e213a427088c30e6a23441f282d905c60b847fc81710ebe157c3ff8805105e1a8c3528679040e22f4135829113911ffe09387ff037222d239ac0731172064446c828711aa01a426580990142112412e84e111a21cd48e588bd0cf23b541038f548e6b230c1f288d90ab2155433686910d121a8c15f883505da076440f88b480d301cc034866f89d60282324c29f0b56087e0f1819e832313ac337406980e6132c2aa821f0cde2fc427484e1109609940c88997117224244c18991051a04640a5814d029e192439a91cb01b60a4407e85b7007e24d47a981891a5642041b087372442261c37c80691982015c42c473580e6265c36f84cb0ab2049c2aa866d0d121a8c15f8839220a06ac0dc895a8c9301cc45c82e304d309a48e54191909619bc27084e90aaa087c2658191029605340a881290c9216dc4aa88b1127e1b7c1438119104e1cd417191cb0cda1a8c41b88390e72441484081ab004a24cc0ed8854904f253c4aa85590aaa256434486731daa081c0724735850e150415f81270ba206e44a8893307ca4272324c5410a6e132c2ac8555052249148e58021007619b434481e1057e067c17685b101b6209c1038205152e)) (q (ReplayFast.packedGroup 6 0x192448d8277124e120c26a890d0dc607545b3438f8b2a0dd42aa85b1071e24b205bc0b718a633dc5bb865f0cc217e42aa825b04aa098411c82e105ce0b6c002885b10b221942ea80210f1e218c01e83db033e165466e860f10ea16c41c7c28709b60ff4352835d106a0bdc3dc838e99bb216408d85590c3a21a435386490906135413b887110ba1b8c0e98b67854a452a3c7c3f706b62cac19045d590b200942ac8127033a21540948db303da217413b90150baa218c1fb878f21d60eba2eac855024e0dd47f085d510e2166c6fe81571b7902de6298cf716ee195432f86610ab2155412f825b04aa098411c82e105ce0b6c04f80990896183c1ae853b07ee0ff41b785b10156067c05b803d0e4a034c3e980d10d221b545b38cc51baa2bcc66e89a3130e07b44de4af3927e2bcc4fc4cdd86c233726eac9ab132207b44e14cdd824e337464b8dd182a2311a5b3c917125a244c491890d06c22d9a629c5fd18a531060a88c409b9f001c4284c7798ee0ca463c4db9824e48d262cc15118ae0ca462c4c45988a403c6214cc5998a3102629cb770caa197c330825f04b6095413082e105ce0b6c04f860f19f2314a106c20d03da3312629c02506da026418e8db90ab21554075819d18a6372e25f86909b73026406880aa9b3303544914cf9813e10f418e8cf89a5f245c487830f123d3426002800b10bd33de5bb86550cbe198412d825504c20b9c04f8099087a112c88b831d19ee33e629d8473016133de075808c99bf145c3444c5384ee337c4bd890912fa25fc0058c53198a31a40a88223195931a609391bd04da31a2662c1271989337e663890b121e24340f68cdb953631dc63c832918fd2a6e54d832f06663a6266ccc411baa0cbc6ed4cc7824e331c49c899b136e04a40058c41199331441118c3c998f049c6638bf1001607b449d81291b65331e0938c53025224dc0f68cc598aa054463f4c53987e314c6204c75920a04a44994bf19216002c4ce4b2b804a2cac1b64bd58a3211ca5cec943061e252a5cdc8bf119a0c3c4624b7b910604d44444b7784c2097c3308255004a007c00c83ff06da2d160588b2b8a3202aa575c12721f12a5e08090c30d89272637181d30f61212e282850b144d192e30182470c9520c60c58abe904f02cc05682b922f5207e15d92288fa3207c3e8846d1e35207e3e883211e351f463e8881b824e06ea3e8ce930fa206b46d547d192ce0eec6d547b7825e07d4867475f818a0db239ac025063e11741e5471b84a60b1411b46f193520c3c4ce469d824e02b48be80b28d2f156420f850d084119ce0938003000e00144bf89090cdf15d40b9463187ce136c03586a3105e1c6a2d1d025026112b6753808f1e15111e1fa803a886f28ec50d8603132d0f961fb83f90aed033e067809a86330d5c13483e518863114194831887cb049c13481571b6a0ccc18cc9e30ac6277a134c9271256158448740fb83be3fe207cc559024e03e43f5861881f315f443a8a3b13ca24b4004856718950336505830f13c501ce14a8276804b155401280f909d213ac2768bf101f609a401f85b7019a01cc4fc89550052334c18c84ac819b155407c84eb09d203ec13485b709da00fc5f88025118622c491b8cd3088e379a039c55501f213ac27480fb04d216dc276803f17e20334012807307ca0e6431884371b8a372c6e783830c021a5c584886313ee37442cc809913ea09840f4854a886f0f942aa80f909d613a407d82690b6e00942d18ddd086e37da2d1c0f9088e168a318c44901f1168e07d82690aaa03e45f884e9004a063c49f838b0706378a1f2c02501f213a427680fb04d200fc6638437011e333a18cc44701f109a62aa80f917e213b427584e909c203342a085370996015c14891cb0b2a491433680210076036c13490df0632231446c88c306c213ec1439020863309a407c84eb09d20334265828521021cdc39c87b9106e202c4fc8a0d06c20f6c1c6426981f213b427584e1019a132c51688d1050e1f4207dc69d01f301cc07780a0819b033407780730142138427680dd00e613b445c84e909c2265c2aa80f90b2a09a42db40f980e613b445c84e91306009402b8935007e16740148cd280af068414885a2804b03ec02b80250b2a01cc2aa84ef09ca13ac07c898306e20c2c0d08935032a12ba07dc05700e603ec18c898281f701cc07d805780ae00940398559040e18c41f280cd0cde1bc430e8673041233da378c63100ae081c2248437011e3a021f2c07307ca18c402b820700e61554337873517e21bc239ac0730ab242bc73b463180e60c64318469d89da1a72318c0250b2a18c43af84e109da00fc01d81e10e6a067a3afc6310ce701cc6dc4631804a062c02b82070b2a01cc2ac855503422c2406689550b2e25443188673061618743af838b0de23bb23afc0730aaa34bc378c37109ce0282339c595161215545f886730716112469746738b2a068427688b10aaa2fc42a08673073221540f486eb1ffe1d7c2248eec8ce734bc2258d0e8c6300942ca81a103162c2402b80cd12aa08141038073099608241bd863109c213b44a788b106c242044a18739106e05d4336826d0ce624e44ac82bf152518c62ac830b0c3a345a066c07307c9015e03980cd00ae0f9627584f30141033633780cd004a1654039855507ca139407c83710342) (ReplayFast.packedGroup 6 0x118e2fa8463084537761f7853c9bb70b8c0b74d5b9ab646e47074dd5851e0aec17644058bce10126dec5e71f2536ce09782ff04023f0a6b8c5e3208e41ca41dc13d1ec605ea339c3f5107502de12a8261168a02da331c62b12d914a624c83f106d902de33980b7004a097c12d825504c214a41b683f107de198c1838025013e113423480b099f3223445088950aca32aa415cd091056212267bcbf102a23d3c1038ece97e339041038e1a95bf074c0e58950940b15541b98a051baa2af235dc9a3026a259a339c6730d752a3e23583208dab41a408146738daa096c1308a8f17e22234339800b10b20ffc4bf4a8f84c2097c65985450daa02dc012855504b62a3c4c38cf7063a25fc56f840107f6264c2bd836f060e260c2b28c8b1922325c17c91c106c2262c8c4899095bf098412d825f19662a3c4468cf712fe121c12a897b07b21b5411c885919ba07447af804315bd33de130825b04be32cc547825512f61b5409382e705b60ffc0dc8cdd90b2261c093895b00c204d40248c2699b3049c664c2e7198f0b6c0dc4cb380320ffc00f4bf184c2095412f86d516f6049c5f881ef0f1d319644c800b13a1314e444800510ad311e71d815b1b7d2fc6130825f0daa0b9c16d8127037209545bd8b770aaa311c19183ff07ee0cf4030836f17e2224c0f78abc97e3049c002889917e22222623c1270af610046848061113222244248bf18092357a5bdc88f17e200141ff885a96ef2dec09a800b000a25841ff885696cf26b48d1885a95d32ba462a4b2b820a02aa574cc65040e30f2547c0b710711b5605b802504be096c12a826112121b5435d853b01622b9441ccc4f1072320a331c54507e20fcc2bd86629073081c65946d584be0984441825b1212095405b82e105ce0b6c35d86550daa196441c83ff151d2ace13b86870cda41f44914a8f90a2245c09381b9120a01840248d711aad20e64418655122e046c485831d121e121c003885108020fec4938913060e1b8c54d81ed121a09dc336907d1246035c05546d584be098444186bb0caa14a412a890b016e049c17382db0cc606e436a857b121e10046e746d5920a245c093855507fe0fdc19e885100c20dbc0248abd1abe088c6d546bb84c20954058852904c20954595452984c209540acc48f016102de012825f04aa098433080b702b2220c29486d50cab0fd41f888510bab001c487452984be09840ac8883016e198401282550baa0db41ec83f50a520fc4243890e8a53056412f885104c2220c05b8b7704720b8417383f307de249c0ea8a8f0a4b244c49388510aaa00f448185b5004e166c610415982b21aec05b8b770caa197c33085590aaa097c12d825504c20b84173852910720fc41f983ef0a4a02ac04f80990c1e16c40cf80d301a21a246634a8fa07600840ce4529804a25ec44686d507ea0fc41f98d0912fe14a44c94159816e198412a826102b220e601286d586da175628e80aa82b30b6c12a825f0cbe19545bb80b702b214ec1fa83f107e6149468486d913d228dc4da85298aca36e2292c0b707de0fd41ec82610baa225a0acca8f126102de5bb86550cbe17e412f825b04aa098411c82db016e13dc291852502b214a448489170a0e13ec49889230daa2acc340866d121a24b413d86a115d220ca294c661004a02dc27b836d0a5614a429186550bf2156412d825504720b6c5b3897b130e141c28084fb1332263c4c886d515661a04336897d0c3a265c152828108321a842398839063a44141ff81d110b12d9e16d823904c2095412d825f0bf2197c32a8b77016e0564330802509ee0db46298c470a0e2d9a623ccc5134607b44de809901aa034450284ff11e52d9e32f8b7704aa097c32a80b70cc2009427b836d05b608e4130825b0bf205646298cc50a4e14942aa82e105ce13ec66483ff07ee2d9c1b781d1207602f4010872b033a1be40368043077a01247af8c75188d332605b82550caa198401284f706da098412d8cf898a7049c00580050f1e224c28384fb16ce0ffc5f889e913ba07b455989b696cf216c43c886f03da2acc42e489393a20ffc432478f9b66053c0ad8e1682b314ac294852309ee049c447888d1106226428384fb1152227c36a8ab30d0219b444988a503da0a9413d8cc50d4236cc41c8159220902de12d826105c20b9c67b80b7109222641f085d5112e1e3c442819d006e0262415c00911291e3e13080b719ee226442483e10baa225c12f888304b6223412a888f16ee195432f86610ab2049c094878f0c3a3f5418e88950012332466c478f84c2096c35245d584c2097c441825b111a095444785f90baa1a96307809e8bab21240e8811d04720b8417388a50dbe0a1c26d838f110a067c0ce859500421a9441a88390df2441403582ad00863d7c444438f86ea15540c08129004e167401e85b719a502de67b8b770caa197c33085f9024e097c12d825504c208e417082e718a602dc4858909122e21441f085d5033a240c14181cd0f1e244c013809f0c1e24b41c7859d19c634141118d448f1f00941fb836d06ba0d6c1818321123629f428c85170906248c4708931099a20aa2eac25f016e245c67b885107c209546298b770cbe198413085d50f1e244a2eac02104be214412d890904aa242c08d8b770cbe19842fc823905c20b9c16d8375007a067c1c7860f0d4e))) (q (q (ReplayFast.packedGroup 6 0x95617782f119b5083e04e82f105de40641a981971372260412a899f03da083c33d87db204e24440a2878f19563104574420f813a0bc4177901906a6065c4c089b904aa267c0f6827b0c1e275c55785f905e20bbc1a98981133e08ec17a85570aa60bcc48881450f1e14f47ff85a90b561abc4e7893d06da04a427b8dd316be083c6ec8dd716c2109c3bb8ad28a7b24440ee81e912c6007409a8c5484ab027417882ef20320d4c0cb8981137209548c0866b0d62244429e81e303ba07a449e814312c6007409481791dda36c40ab8c3e8a7b095429e46b184aa079c35882310f7140660cb8fe69ce70bbc17886d18cca2d92308c6dd2015027604e81978536184204ec09d016e00942ac8fe70cd239541b6809f01421b440cb8519014619020cbc0b71fce19a472a81970cd538762d483a89b6b049c4ea8c19128d14f611986b0832f00941b680a10da20a8427b861f024e2db432485d30b9a0b740e081dd03d216542d486a7061609dc06f853d0a1a0c8443e8c43032e24c448b88e10d922412621c999130e239c364895a832f00741908559024e15541218c1b16ca24ec4f489d510be273c4b086dd056a065a60dcc750252238c4ac86c912851b4615086cb0a22147c3689018983304a45b24bbf816a02aa54ac0b7004a15645a28a950ca60db25b6c1e702e11ac67ff86b105d92d965268c4506660cac6f548bd890622f258cc1c5000a45ba526cc431bca055c6da4a499822307c60c81510652304c5df8c1a948b047408d8a49148a29340948b6d16320cbc18f8b6495631b7470e4a5588fe121c52a4aaf83ce174a554c49d04c219a23dcc25f02e10e361f184d51ce5065e08e84d507ce009c919838d08ee2ac41418196871b009c1f3811d0fc21f9437c87b905ae01ac1c68aa9008601241af81bf155d48ce26a847f0fc21ee440846c9856a1b22695c14f02a231c2332c60d188e318a306c14f02a232a22d3c67b0ba60b9c335849505c6184404f409d8cca02742f985d305c60b9c306866b0a7e169c35c4ba98d4e173204ec6651752497c2f6867b013a0b8415092330cd5027633d8ba90d6a13ac279809c8b4f169c2ae4ccd99de34ac0c58ccc8ccb4974332860d8c1a497e2ae85a70b99497617385d28fd31b7415587e923e92ae63428ab88c23096c30882188fdf0adc36241f98fde420a0f8c1f103f20b9292dc36f097614a292cc5172355495e1fc836c98db31b417b8c3f237a049c638817306ae0544194890ea1d717bc87552558bce43ea8d5c5ef0b1a46aa86ec63f0c7a0afc86e525381d6026238fc1cd0e3d2e5e2418b96a49f0b6c1708276a49b0fc41ff805ea497117c923c46f06d9490e1e3836ea2970c7c18e922522954906060867e9cb7030405544b98972118a6dec5871b79302624b836c8ec30fd460444ed89da11320afc567090a396c3b0815ea47f3dec10c4f59a30a3d641764ac1836a2b026eacdd5058e036291dc08f18fd48de2c1841aa46b0d64045923187f616d2914c3831f213fa62a28fe89f8f03f47e3514d85da152c8a64a5b84f607b452d91a58efe09ba16bc1cb05060b5a8c5c23f017546260e684df0e3d45f615d8a789ed70a3c7b544fd8dbe0f6c27e51678d023fc28a8c50f07de0db28a5c515153144ae32885ed216a13ac30c5117892a462a887c5d9026d43e61dd8312a1ef17bc330844322a1302602c8c08a1d306240bd50df849e08dc861c2d9043142be0f280849e8b17942ef8f449f773eec0064fc1a15e29d40fa8fc0a01f07ec0fa900ea15f0544833d0cf21f63d847d090670275427605b822d0c7d3e1e1be8f86a1170c1c18483ef08811ede3a587b686bb0c7c91380ad018a0d72839c21b21d141a6560822f058e02aa812c09f013605b4812506783de04ba829c0c1204d1a6e111869aa0970d3c00d5027803e00641ff83529f7f3efc04f502585320862810c1510446403a3a6c38b032a1d3280ec18917b9403e813812e9fd70b8c17382189fab093c0554fc38656053c8294fb1811e3c8a7d2c58306f6407220dc37b08353e8e22e8343063d37ee0478dfa9f270dd483d4f738f461e6418982eb85d60bf27b1cf41011e081c6fd4f55811e3bd27a7c08f1e813cc621e90bc9e17124404d4eef86422c4c8084eed82f23722707c5031c1d2dae0f3825105d91c7e851802316d5089e11e8135044d193608d84d90e3d05762b1815d0c99203e7b380090aca203a364c50b00961b2275cc25d02dd1b56109804b05661b521e1c3df07853a861578e978a12040a747c007047e121c05e4b118b622c442da4e8d857229e25f9c2f505de2fcc0504e818a22132251ac6e30dbe28d2571cae3212a1e1a33bc51d0a2a02b22f8c5f10ced2e3e1468b8e9cef046426f91a5101515ce0f38573153939ce23f82f91fd539b62b78f389cb7091c3274e558c1e19aa71bc2e305b21b5c35685d09c3319741b64e1785420262707c6230d89381630786669bb70b846ed464b808a071c03644818902192a6fbc11707c2011c6fb4b3d880e13e459e4df78a121f626f9c4e91bdb0fdc1b64b1787f62c5a020c2930081378e24e82610ccd332e31991308f0f0fb4918476d8f0e1db4736819519d91e1e6f68ccb031e370a3b6c18b0312347a2dcc49106d90c161ba859d05f216e41828d128beb1a848258832832f04a43c3876d032d) (ReplayFast.packedGroup 6 0x43ac2ca85f9023e1a443458b2d0a22454431986350a92157418d80610f8e287c4b689d9140621ac48f85650092368a3e3c0b10122327c3bd80e51436283443a8a3308ee13642808b748ef723545cd88bf0aca3c4a29bc4770a6d047e0b181d703c2077c0cc85ef0d4e185c30f858d0b62050c87585950bf21dec3e380fd0aba00941d590bd07de0fdc4338637023e02ac048886090cf03f402e8a1f12da2764435891f0aca20b60228da28f8f1dec353858d0b62058c0cc81430bde1a9c30b858d0b2a17e42ae8025075642f41fb87c701ca20b431988f701a22332416c6a70b2a17e48d58a5101aa20b23e3c0250d4e288c47f811f14a11dee0b181e103be17bc35386170ca616342d881430b2a17e4336844f10ce1a1c36586350aba0094777836d0ef60fbc7e387c71436283443a8a2d146611dc28084cd16e91f1e072887708ee135c34f8833106a1f1c404842d080e28a44ee8f67124521de47a80d1119121b6266924890cf058c2f786a70c2e075c32981430b1a187c2d885950bf246ac52884b501aa45442ae882d10c3214c0728a0d14821b244bb485391ba22d436488c4905b23fc07288aa8d3f135c34f45378dbe135c29b48058a7e15141d547dd83c6174a3bdca6107ee476a3bbc50b071917d636f83e309b614de3ee882f0d3d132e08e84790eed089e29b84e32149050e17782f321d6058c14b85ef0d4e185c12d858d084e16c42fa8853044e1dec0a184cb228e30041d585370db11dee14b84cb0861089e16481a2828717bc353861721d6096c0b182970b1a109c2d885f510a60bc417a8aaf0bf20bc41778a6109963004900801d146a0bcc8ba886d05e20bbc53085950cda2c5c43081431402246450484d71ece44b434f414387ba050c17782f30b2a19b42658c01044e0eac4b784f108f2140473b88b689970b7415f82cb033a00dc06c422787ba0bbc17985950cda300417683ab0382132c29b84b50d3e1b64402882d0c3e18d44d789290ef60ab4113485385de0bcc2c686a70bde1a2c8d5827509c630041d545f58d4e16342f7861721d6096c0b18297084e16c42ca85f90a8a0fbc1fd839f07ee17d434591ab14a209d406a8fdd034615ec00e866910da039430f88df115a22dc36488c68beb16342d883f7073e0fec1f785450a820bd414b825b0b2a047c2fa843103460bb42bd801d038219a431a886d10c2214c4d289691232219c504880f847a04d440748058b7e39cc4028925105e2e22430c9db13ae274c43089e10a0211dc43b4853828639cc4908929123a214c23c850110ef135c5ba486d8286279c739892e8beb096c36691e70cd1109e2c686a70bde078c2a582ed0d221a2c36786cd096a109c2a285c50cd1109e70c85d282c717bc35386170b1a3f842d983f902c6294428f82cb084e1a44596836d0ca63d72213c1631fc2109c17a8a510596147c2c686a70b662b842f7861707f20bc455782ef21d6096c2ca85f90cda0a3c34382ed0b8e079c0f48a6121e6194c1b680d1099621b443b88d3119622cc46d88c1080e11fc14585f490ef03944f38a0f12ae24bc43b83e100121c7a436c94d144a21b44cf88ce94a3163435385ef0d16035c8d541638bde1a9c30b8fe10b1a16cc1fc842705e20bd455790eb07f202cc056849d02c646ac2718a5082c7096c16286351cda058c36c4aaf891e2a0c8d5863321752a0e271850d06d9298624c835294bf46d44b44a5d8a1a02ca4cfc02301cd109e7f084272356138c353858d0bde1a2c2d983f914ba185a213cfe10b1a1a9c2d983f90bde185c875842709c614441b6848f0ca6157409391d4884f3f842c686a70b660fe412d85ef16160a3c15f82ed0b8e109c8528653133d109e29c842694bb12fc06a836d093a026a528c4bf06d926e61ee8e76933f0db4012855c82c712fc12d853923562c2c16286cb1ed6460411b85c702c615ea37dca4d1916054462b423196fa122437d422b846208ac176498d9972063c6aa498586160c1c1f884409303159481946ef835a1bbc88f496383b20b045c8494981d600e2354cd63011e35a21d7c6a70d520eba05ac7011f423e1400780b51b650ce619c914a927b0c4c81b879f23fd24560c5817a917b21043e784568fb70a2c143828115051ee629c853f23311dde1f587dc877f0c3c1ee83be8e5f051c0b846b1917a1cbc6f846af87d6169a2d5c60501c9169e281861089e713cc2d384d709b2297a2d3c4f314ba137c57744f389aa136c26e8a6089cb0f8c1f38a50841f0ae4770409d832e3f9c1078295013a0bbc0cb82f509d61394279809f155211bc05080d1016608cc13b44f3975213ca29ec11d0fc913ce04e82ef05ea1aba272c09d05de0db427982f509d6065c050420fa032083c1b684e509e60372107d019155e027417882ef06a6083c00e825583d247da107d0190b4e17e404e82f305de13bc17a84eb0b562abc10782f104aa1ac43bb853d18891dde27b82f505de1ddc3c7c08f19111dde17782f102b60cbc48e891517822f0c1c646b1811e3bc2357c4eb032e19ec04f44eb8c1e13ac22644ef89de38722d5d019155e083c04e82f105de0d4c0cb85ab0d5e1ac42e981dd03d2050c00e8b648b57078c2d58ffe8d631abc3588129131a0be44c246b192920be44a046af923a0be448a453d85de0bc419783331bc1109e365925d0cd1)) (q (ReplayFast.packedGroup 6 0x4fc4e58a1111ba0a8417681df03b225644bc80630096149a09fc84b0ab2190405b861f004a049c15b87ef1086211440487450206010c09f885305420bb45b59227038207940b9855f0ca21ae42ca85bd10e2011c50341159fe20cb40cb80b70ab2190430f866d11da23dc48088ab11e6239c155850305421b141768775022a23840ef81d903ca238c03188e5109e0124293c1791add04560e086dd055647d408e8b55022a213c0f488fa8a47049c33744e5865a1a14291866d0c3e149c28184e5064220cc476827f05561b1441f8fcf244e421426e84d911e21fb447a4523865a1a14513890113961414154827f0a4614b42c945238d0a272c154866d04fe289c28281010e7e1dfc13787410f9e187c047845489cb13945138901139628444f4850505520c3c23c810108ae1f3c3a044e589ca149c291883311dd149e41988f68a4711e441988ed11e60aac18788bd0d890cb67f885590c3e00942aa866d0d161a24056849d065a454445680d511661394291852713ca288c47f8a0d08f20c3c45e87ee8a4722ac46684e5173622fc3f784791179139629184e48a4f22b401285550ab21a247f880ad093a0cb48a8861f0cda137c45988cb09cb149c281850709ca2762465cff10aaa156434480ad093a0cb401291511166137c08c88ad0dba187c3368833118323dc479886711dd22ce25f8548915b15542ac86891fe21a2c056849d065a187c51389011482141408b88ac90cf11e418783dd10cd22b636f802522a2284425f80d50a920db446e89e907b2137c23c830f10cf43843c6483591e227ec419c84b056e2a5a2cec59b0b3a28ca1c7c38f12c91846093892713be254460c899289cb280c4798a1108f2294a196c5550ab21a24262832c871f24144ad893310ae0e3c4bb44299b4e330c1c58d8687cf01941fa83ff112623bc4f486c912c10cb62aa8ff1016e156434480ad093a0cb4183830b20b219ac1a384bf08810cb63368ff10aaa15643458641057202dc34484e5065a10a4056849d004a0f9c2fc90ab097e03541b68b13244e0d5c49d89e51e0e22fa1f3cff10aaa15643458689015a1274012844d07ce0a3c14980a087cf02dc10c8832865b3fc42ac8641016e155434582b90d12187c3368835065a0f9c214c8f1109618421f3c5f90aaa13942db80d5007e0efc1f3842911c623fc52b88aa906b0c8c18385551fe2156434480ad093a009441a84c5089920d67f88559016e155434586890a963fac419c0d501411abe22680a08b4f11fc23c8a12865b3fc405b85550ab21a2c344864105721394056861f21560cb2272c29101aa49146008056865b17e4191831f060e19b47f084e5109618442d384791446252c2ce8ee5065a3bf2308c9fb056e17d64fe8b7f1089169e21484d509b60efc0498a1a89cb0c8c18388e311fe23dc48088f10b3a11e42818bc90be910a61f181171096294c4ac8a410b3a17d21f3c323063e0c9c23c876d12950efe26d84dd11b10de630f80b304360c2c2f7841f015e19b430883790c6a185c8b383878d06037a1bcc31f07ce169c2148a1311ea27bc2728a1d08f214143f7838714a6210c2e683f306f21efc1df89fe88530be423f842911e227c443189fb022e1aba2d3cf3b06523c321c3c3e305f2284c43488f5142e287423c811d0a0a1fbc2d38843070e20245784611824e3c0c77a8ea31dfe37a471285eb1f52440a1f3c9cd13aa217c47789d913d2135408e83e70a0a11dc30846cf93f224fc8c488c28d3f1b8c3708a308cbb049c5b2865d02b6053c710465d824e058c645455d8aaa0f5458281be8a6f47841b642d585920aec345416398b23112057c163015e43ac14b85ef0d4e185c12d84268287145c85040af8bde16340a180af0ab9089e0248ae3023f357c0a78d56815f1a9c2c685b10bde185c057865d0286451c11388b321d6058c36782d50abe0a5c12d85950bf2049c456857b07ee0db427b8dcb023e1a7c03088670a6e283443a89b312ee0124409c1351abd1a7e01a92008a6f19b434f8835101214dc4328bad140d14de336869f106a20244198729102614dc0e988c08a6f235450f8871142e04641f08536902702442a581c11182228450f8249102523061ef85c28d3f2e2434f8b8f142a035446446cf8cba157c353858d0b62096c2ca85ef0bf210c42ae8fdd004200d41d380370d9e1a2c08f88cb01ce22d442688c511822352465ca0d146621d44bb88c18092468a459c3ef22a240448d542d58bde1a9c30b80af0cba16340a182d50aba22b6353858d0b6200942bd83f714fa49641b642d5815e157c0a185ef0d4e16342ca85f90cda157448b891f125a246c49383df0a0214dc34f82d5106a20242e14877822e047452742278b1a17bc1134867a26a0c6e15c8236823f0aec0d140af8d4e43ac2f7861704b6047c3348aa9213e14e418d90f30db20b140574861a4763272407c2cb00c51f1e1598df68d9b14044dc431b8bde43ac353861704b616342d8811f0cd247bc8d586a70b1a17bc34590eb02c6185c12d84c70a9617f40cc8804823f1a9c2c685b121d6058c14b85ef0c2e096c329831b023e0bb436682750d150e860ea880e86370e4c1cb836d09761b2c8d5411f8bde1a9c30b86530b1a16c408f83a1073a0db436584bf2355047e0b181d703c2077c2f786a70c2e194c2c685b10286) (q (ReplayFast.packedGroup 6 0x128434584530d4e067c29e855d1c9a3944545841f1776392c2128f8d1c8d15762ae85f11d8915760c585f11bb114f64ac862312a513962aa85590d16114c093866d093a378c0cb8e050d4e107c762819f1c9a376470a818b0b0a256449c8933126a18a40d487e921a913663118627136910be51f862b13610e1607485590aaa0e12196c0e90ab215541968385816602b412982450d260aac756432d81d215642aa832d016602b41298245098e1a4a196c32d06f30314056432d81d21a7407f832d12da0c341bc804b037e280a1bcca27056e212c33690c513f90cb607480250ab2155434e80b3015a018c02e825307ea09142ae836c8637095c7da42f7816603a417b80ff0cda049c0568253046e0a8c122884b1066040406c89cb0e7e02443bf899904f609ba17bc0e902a603fc336883301b2272c05681f301222662155c31f09360aaa16bc09301b5080e101820515610aae012922e81ff03fc47a890111ee140c07485590aaa19b434e80b3015a23941298497056a09143458e0511fa188c23d8e0f10821f3c22a827f811e3b6207fc0e90ab2155413f80ff02a61a4a13fc0e90ab215540a9868a848b049c18d4153824e209a07fc8f708ee240436e85030cda1a1447682ab01fe23f43118e0f107e21044228fcf0f8a207424088e7015a0a6c01282590122086445585f90d4e046413f84d90fca420421783d900420e1417b83b311e103fe480868511da0aac36e88f701d2049c05b819711ce09ec07f862b11d208dc34e80ad05b20b744728de30bf21a9c0cf88e302f22e6406091bd016e049c0b788e1025204560a98c3e81ff02cc336890111ee140c34288ed05561b144218809108a065c47380b708ee1b740748127046e1a7405682d905ba23946f1849d0d4e0de40cf88f311c613940bc88e118363732074c66d0c3e3fc4196811501fe23dc48085030dba03a447a8477048a1a1447682ab0d8a211416b83798a1e00948a8836d11e20f641fa84d50a7a213a122c4771202140c33688f9099a101c2548b3b0fad03a607f890111ee140c08a832d1fe2187c07480db012602b2074c4950dba065c47380250cda1a14287915111da0db447882ab04f60fcc1fa86c511f6213c41f884703aa04747e7910501d20914455809310fd03fe08a832d1fe202dc2ac86410c3e009433680ff015a1274337859306f2143c294836d07e61b244198a1c8d9302b424e80b71caa15ec91381d91ff10de630f85590c823fc405b832d022a03fc056849d0cde164c33680db10660de2337c0250ab2155433683d906da143c3498295200647a44198a3707da21e22c9c5590c823fc405b80ff022e0cb430f85550cda164c349829523d220cc5138a2f146e16f623b84cd0dc62cf22c9cff1015a12744258117022a0cb430f80250cda1a14287915106da0fcc4198835144e272c51b84d508ee0aa437186fe87cf049c1e381ba81ff04547f8832d0ab20094093855501fe1aac14a8693015a143c24e867b0a520db41f9857b0182376a07fc84b022a0cb47f880b70ab2190430f866d01fe164c34282b905da036c05683e7106628bc4bc893105660794080805d0e7e06fc3ea835f095613341bc45939fe2045401285590aaa1a4c2878529063e0b5c1b683f500ba149e26381be823f11dc2d389d881ff3fc41968115032e02dc2ac86410c3e00942aa866d07ce047c021805d07ea149c8558653013a0db407f855d8a1e1a4a293c11507ce3fc4196811f00ba0fd40218197016e1564320861f004a19b435c852701fe2c3c287836d05af127405640ff9096045c15c82ed03c220cc07f899912f228dc4ac874504860acc37182d68a4f0fd404e81e90cae0bb41b682b90a1e2c3a1f3c84b022a3fc430f80250cda0c3418f85290a1e036c0568833144e25e415981010e821f3c22b847706f3024c50e411f9fe20cb408a811f029202dc0128555037e0f9c1b8855d24b615141fa857b003a19ac72a8527056e0de2293c30713f627a450e852185f219721f3c84b022e04547f8832d032e187c336836b01b620cc4cc8979146e090c15986e302021d1416b8959027f16bc01b81a0823f00941f9809d0ca215bc35c831f0b52157208acff1065a065c05b85590c82187c01285550cda0c8408a86930a420dcc14a80ad093a0db41f38063023e310c08b884b106628444bc8abd0566012c080873d0e8a04fc49882430a4e19244ac8c1b16820b5a293c243142225e402582b30a4e08146ab413f85720bb40e08e8d12b20a0c5a7813f1aad047e031855505720bb41b9832111f223dc48088f311ce13e4472811f157a0ad44708e8d16d6079447188fb109e0a0c08e80490e46080c6ab43e7824e400c02f81ba823f23cc48083d90382049c03188e5056a1b1442186f910120f9c4278049023e01b2296c14f1abd0f9e0f483e70ece23ea08ac5590c8208cc08a44e5816e049c0b8855f0ae2084c47d413f84061ec208ac32d0d0a3fc40cb80b70ab2190430f81270cda139408a8117109604fc29686dd056e1fbc42287750e8a040c02181bb10a6310c15082ed0382164c36489bd23ea245a2c9c95f23ea2412296c61f139628444cc88dd12620aa413d82a10486149c32491e912b225e40318c1b009605e46a645279422045c0938a3713921cf40818043009606ec4bc413f822a0cb47f880b70cda) (ReplayFast.packedGroup 6 0x8440f687730efa09ba297c52f0a621c6a398c9a3140e26f44c387238dc61c6e1528a5a89fb140427e43c183aa04d411e83c08dff35142298d328dfb03040b943c1801226021c1c6f90f7e202403583c107062bc236ec22116611b560a78ae28d97041407044b182ea137c258468583b206e21c3c38711ca0124427453587ee0dba1c3c04b008e215a167cbbf1105057605b812702b9091e20080b7024e03fc8548b6c82bb15c45b6411582a2355a07fc40107fa0072074c05d07ea018a070c68502ba0f6408a80e90ab2049c33680b3015a0b1412982370c6a03842118387059e03fc36f853511f228ac4c881170a0a11ec3de82470c02208c41487e511a2135c0498a148a6b0f6409384f909a21b2c29a847b08ee120436a924d07fe1cc40dd88730e7a2b644ba4535822e134427c86df0a6a1f7c59e873b103a1b543de898b012622e414690848dab134450c8995050e024c84288d68d9723f4473847b050e1ef430091108d93009c362c009149115260248d94890311ec23c89e285a71dec45742cf8a8a14ec1ec8559145a28ec07f84f90dc211ec30c82cf07de0fdc1fc81db05a50b3e47f8117004a27e42678b3d143611344c281db141a413c4bb40e181d202cc09382c5015a094c11b86350d0a057408a866d0d021a1c3628481059e038406c44818dba151429d83d90a920fbc1fc83fb03b61b2c34f82d30dfa045c36a848114321b2450546fd91ea213c26b811d1181120608b86d50902285c3648a068dab27544b089d110be135c3e34481822e1584240896b12ce1b2626b88668903045c15986d513fe219426b80450fb10b4e47f8a3b13ca283451989770ac21b52167c6dd016602b412983d9059e23fc50d88d9147627e408b850509aa0aac37087df132e207424042cf8dba02cc05682530d920b3c28286cb11fa22ac47883f307e20aac47d88ef11ce165c2b087fe859f02cc056825307b20b3c15580d8859f1b24167811705a623f447a88e70f7a17fc88846dd88f611dc50c46cb8a0a140447942cf8dbe1b2429a87df0fca1bf440e8837059e23f43de88e6859f040416782a91c461a82364c4d709b627ba362c09301b11a1607481270c3e02cc38d80ac8c9715541f783f30b6105760ae80b289cb0cac48741db824e06e40dd81db00bd0de609390ec868700941a18eee82bb449c07482c5004a049c11b80ad0d961d7a08ac0e9004a049c05980ad058a094c11b86cb022a0de41b6411581d202cc09382c5015a094c11b86351442187c913815d022a0e1431484e51ff10e168de812702e6247c19acd2b187e055c6e4411591ee0b1409382370c3e18d4510815d12da0acc1ec86e1022e0e14176816f04f2247c12581150f16441437c88250c52192c50f8335176219bc92689d88c9747dc54e886b13b2002432546298afa0ff42bc438592da0e14272891f0c5219bc2e585788cdf049c2ae81ad188d1576093855d02ae056c6a5462980f601722fac1ad1c7515760938d53029e3572272c2e312da23dc093855516d607940ef8173143e21ac02e894b07ca01144f885b5007a166c0138cc0870b0b8c4b68b13043623dc093838502922dac0f2817310d601742bb80450646309c84d8c2c870b25b458988f7024e247c19a85cb0b9229bc1f983f913b2280c031830702c6012c6194335923e288450f85790ac632a20aec3d90436049c0d381bb12c606e40ed81dd0086493402f891f038221ac50f89d9076a092c19a848500122fe40ae432d9afa049c0d68e1a85ef46f48da8d628557156414c905d0431045609381c5037225b207fc09101b503a607f80e9144e0adc425866d0be903a617b832d01fe212c0748559024e1554336838501661a740568253048a08dc345869305460b6416e82ab09ca15746f181970bf21a9c0cf81150c5219bc4ad8c75244e3fe2337c66f12fa24d413e8b828cdf19bc0f989388cdf045c0e182028c53370c2298dc6822b46f408b812712b22664141922702de24c40948b5b02291576056884b0aba0364048862704f62e0a2c9c9790c4625d22aec9cb0c46271a272c5f109c914f68c687b089cb03a409380b30d3a0bdc29e862312f202b4129824513961b842ac841f0aaa1a2c4408e05046e0b74151838501fe045c33690df244e189c0b7827b09ca24c229ec0e90ab2107c0598127015a094c2aa82450d162204702823705ba0a8c34e82f7070a03fc08b866d138e28fc4ba86dd0be2437c913862702de09ec49584e5838a46348fa438581fe212c0748559024e1554336869d016602b41298245046e1a2c15182d905ba0e14353819f0bea272c4bc817912b10e1609380e9016602b4129823705ba0a8c122869d05ee03fc42581171bc6437c313922702de139436e8623138e25d41c2892a89cb045c4e58979147e24c43708385838a1eec8fa432d85ee03fc425811701d2049c336832d070a114c34e80b3015a086c1298245046e0b6416e84e50a7a437c2ae916b244e164a313c9990c4626522c9c1271c2a37640b78c7d0b26053c49845938c46271c4ba892b132a06a43f4455d824e03a407f82f7065a0e1405980ad04a608dc16c8245022e212c34e821b05ba13948de8dc1244e05bc635814f1262188c495453d81d203fc08b884b05ee0cb41c2869d015a02cc10d8253048a049c11b82d905ba13942aa85590d26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19ac30883990bf21b8c1e08db513150f06093886d080e2c745b443bf816e1514012860f1caa13ac35c9225068e0e7420143a18616218c42f852110d10e6618589f113b21484509411981c2046413dc5590aaa1dfa123cf110656329a08cc5590f8a18fc05b80090c3e038458985450cda091c0a483a1078209ec0d0802100760ffc1fa857b0ef619ac08c85f903f2288c51989f9141a279437183bf0f9d09ee33680e10f8a00242ac863f048e0f041d08149007e09ec1f883f50af6149c36283990ee7132c43146c5829200742bd83070ab21554364859d21821b14431459d8b3a1dca364c12719c6334c0a78c208a4f052400e8307007e15642aa884d1162230c36488be84f719b407087c50012156431f8247078200fc1d08b130aaa0dbc13d83ff0f161f6c42688b1118a23643b68027051633341dd85268fb71e2c01f84cb0fb61e2c3368a570f1600fc336860710a91ce61b0894e89970e64014885484f719b407085590f8a18fc05b8009048e0f0458983a1007e14c42d38545029215ec13d43c18742052405b8b130a8a0fbc1fb83fb0af619ac2fc83c100721d142d385310dbe137c0ba8837105e1ce485184519296132c4a143c1829215ec16583a303421dec01081f90e7628cc4f289b3078225da1d0c149016e0b2c58985450aaa165432585b10b660fdc1fd83a30af619ac3bd85f901ca28cc43a89e513660e844bb42478ab21f1431f80b70012038416585450aaa19b412384510b6216cc1fb8a79096111462aa82470d0e2c342ac87c50c7e02dc004861f0a8a19b422883ef07ee0fec2a581c10e6e00e40ef84b08e6f2c4c1ec81a10b4e1d1408c85310dbe137c39b894b128624ec3e7c50110cd1cde3b680230e6e3332298c1a10a62283239bc02321061cdc39c86f9106e01ac40583bb0b32281a228c559084602dc58983d900ae00fc03d87cf10c627d44f889f9118627cc58486e30b320e6427c876d1a66114473b47cf816e00fc03d8555161a2c4c3f287e9037e010c3e788b111b207342ce8027051618c23e7c3990f9e25444aa81d50b2e0a3431847e9816e00fc03d8555161a100c00b8917115e240c49183610732333200bc523002e02c203dcb1307fe0fd403d87d70162004485747e590ea213452b8854848f002407082cb024e1554336824707fe0fc41fb85b100761e2c30388510d0a0642303c5550b62068430388b10b3a1f7e0138d408c0f15542d881a10732181c3edc9550f9f16746a046078aaa16c40d081270c0e010c0dd8a5712860124499478b8aaa16c401d81a110c627d44fc88c3161216641cc8d408c0f06841cc83bf051a181c293c1cd0b3a18c20c8c1a110e2215c43a885d109a21540bc85970321091e0708247162615642aa8691020a149a303c95111620e6430342478ab21f1431f80b70012187c12383fb01621c7c493891f1226245c48788af0dc614041df811910cd1c7e09381e5002205ba03dcb1300f601e403a8ff903421f5a123c0e116260b2c00484fd0162030412344cb9276140426545a791622e6c3b644fd824e15540dc81bb074607648a985b30fad091e2ac87c50c7e02dc00480e105962c4c2a283d9024e1554336824705da0704258817303be157c32889490b663fac3a2811d0e6214c43ed84fd0f1622c2298ca2312aa1d044f244fd89be421439b87390df2202441b86a3236e0124109806b00462542258c0b70af622bc496827b8cd609be146820c848f02dc17182791ff215ec457892d0cd608362fc84b080131f1407082cb0ab20fcc1fc840107fa1f1c2e586cf05da152c106863f02ba03b406e86810012247c4288913122e243c457892d08f204741df84fc8013038420083f305961f143e385cb0d9e152c1768559041a18fc12380ed01ba1a0425083f9007609e41fe83070aaa0dbc33685a7052e06842e28008841b0b2c31a80a30f9d00263678b130a8a156431f866b0bf209bc13d8009136e14c44bf400983a204742ac81270aaa002432e8b6518b229245938c9718e2337410690e28d9f156484e45a781c20b2c3e385cb22d60fe41fe83070a8a00942aa85a71fc216dc22686ad0f760bb22d3c3f9080200f40a487c501c20b2c3e385cb07e645ac1fe8307162615141ec80250cda173c3a28629023a02dc32882ed0a96113407680dd0d0213cc37f80090b4e1b3c38f894b1286255427e88b08e3f0ff41f98b1307b21db438f8b9a8dff15642aa893b139e22fc52b89e48b9710041f9806107f20ff4183855506de2c4c2ac8fed03c617240f385cb0e8a03fc3eb86d11276273c4e886ff12c11b4609386d08fb3049c2b38b65194e062c63847d7923e240c48b8741121d1f3e20083fd00360fe42aa82ed1ff218a42e786ad0b6e0a5c14e80988f8f049c0ee81b88f8b038429d90f28f7f009c2cd8bae8f77030c058824f013d1df6093877c8f17038401285590aaa1ae43b68b9b0eff034c06886908efb097400d81728ee725442cb89548dff009c02484af198118862aa836f0dfe24ec4a9894312662e740248d911b1a35943108d888dff0c1c2aa836f0ab21db437f89cf061e27aa37fc027095e1bfa3a2c86b10aa219442f8741861e1db2198c3310c9d188631081368e7721340fc887484f7216c42c885d042309ec1084723934227d44dd8723130514c6108826f917612c44d94211854a) (ReplayFast.packedGroup 6 0xffc18385770ab218ec589852b063201e403f85491ea23c9c7678e891dfe3c4c6d18d3d0b160eec2f287fc8a5715dc2ac863b0b2503962ac80090c762c4c07080e507fe0fec2bb83070a5632cc18c8593926224ac48f82690b2514c609382c722850c660938665063237fa072c559001218ec07080e50a57149c05844d989b2289c31289a88a4f0b0c57541d3824e0b1c34240e58ab2002431d8b1307b215543368cb301ca0fc41fb836f0a4e074c4988851124e247c48b89130a06075431186c11e363cd442183bb0705074e0048cb30a4e15e42ac863b024e074c51b8a1f10e2228431181d1000a14ac628815118cd074e0048cb30a4e15e42ac863b03a6158c2e1852b0a623d42295c0050a55170e43c886b0b27188c7a845278af221cc451892b000a0462072ccb30012149c07285498a9228c42b289e28a93158c2b389de81cb00246598527105615e42ac863b195a0394298c89d1152188c45140e59896049c62f814b18e21564004863b195a36e41ec80e10a56288443989b1058608dc0728cd9035a164a295ccad001214ac43c862310d514ae638812718be32b46dc83d901c214ac4d482c3046e33648c181ad12d914ae5898c9108a645ac64e45278af2156431d89311256214448f888304d2243c3118007195908c61268230890320ac08c42d1824e325c6e88c5a8233049c627860d18c5039612481d100da460c38e8a210e52120405e400981c2041400440bb87de1954292407b80161f6200bc89d112a1d04442400981ca038413d82a10aaa034c58680090f8a005c31a869f0c3e0b2c58983d9024e19b40dd80a3037e1b3c176811903c204fc0ef85270a4202ec44e88a31092227c44b847b00f502ee34f811b017628844fb8a2b08fa140416840bb8492122411880bb0ac61cac43889730df22c62293ca0b1132281c48b824b0ac608c2290c92b10a2220c4898923091201ea08cc0e501d60394070827b05420b2c3e286cf05da005c05180d101a645ac31a80090c3e151401285550cda14842da8b0b073a0462290c555161a2c4c0df812703761a7c01286b90bf213ec11384cb0abe32cc0f583ff060e09a418c815102b6318a27dc3f70bfa0eb2265c127044e157c0b9800300aa083444e88a31132227c2658896841b02fc5108a0b041a27da113c8871732089c4fb8817112d089e113889d1146226444f84cb88f641f2113c8171442282c106ca2b08fa41f2072c7c5002e18d410d8009024e1554336820d044e03941f286290aee0d3c128896307e20d1c07d836f00c216d459283bf0f1606442ce82d304ca09bc671812119e5039611380090aaa039426581a1073a0efc2d844cb81ca089c106801700121f140708b13024e132c1f783f707220e74051801b02e61f5c56f84fa89fb2e7449d44fb8f8a083411380090c3e19b439b83bf8d020efa265c2cb024e155433683070b6a0fc41a4822d099606e42a580dd0d020642265c12702e607ac08281ba88a3249c2cd890281cb089c10687c5002e00240708b130a8a009409380e507ee0d5c11680a3196605c40ef916b02320264211c5550b6a049c100809b084a18543c5859d05a634ec6718cd31a262f6c68f42d3823e132c458426f9b2636141be8cc083231e2c303819081cb45ac07241758da22732072c01701c2151401280e5089a028412780a31f7d039600b80e101ca03e6051809881cb17e4113820d00121f1400b86350d3e03841658b1307b2049c2aa866d049e028c00d817301ca085c17681eb013606ec02d86150b6613f43a285a70a6220ac8c484df02ea20bc22840e5824e083400b80e10146006c0b985f9044e1f1431a8009162606842ca86a70c960b4c64f80e50cca03e2113c20d0f8a005c31a800901c20b2c58981270cda008401c803b07460fbc1fb83e500c208b4051801b02e60b4c13785f903f2494c04d86150e7628cc51d8a0d12ee24b42b1822684df3f64929420d8f8a005c31a820d0d0219b4070800904de0fec1ff830722d613ea137c55507f60fd42d88b1307fe15dc1278f210a62068405185a706f20414042826f1fd5083600487c5002e18d41ff83fb060e0fd458985590aaa19b421183bf0b621a4402b803f0b4e14c414684fb1ed608347f544fb8a8a00942ac86190d5d0efe34180dc823311347df401782321a04341801701b9047e08f80230ee5047e42680271185005e2aa81190d022c342ac84230f8a18fc0cb8683016e002407082cb1626049c33682a105da070436581bb037e28141cc86e3002e07841df83c1157a04fc08f84eb023a1c8c83e83610a9225b423b896a89d7216c0f6885c823f263c42c8983131611dc03dc11d20f9005e58987c50012046434185590c7e065c2aa8681161a1b2c0df8a0501c20b2c0588127037602dc15082ed084601ec0f28017077e100c184811f0b2a25241d6411f8cda002408c86830ab21f1431f8197016e038416582a105da07042aa8681161a2c4c36581bf0846049c0dd80b1140a01ec0f283bf002e0e641ec811f0abe1bf21e0c865023a1cc21ccc1bf140e26b44e2899303da2af208fc6e30b86200c40487d3023e0e644c5411f899a047c1e0811d0a5647f443543c18e6213ec3f0439990d226fc4d3811d174101ee05b82cb05420bb40cb8b130a8a0f642aa81eb07fe0fec04080830af616d4183807b0126)) (q (ReplayFast.packedGroup 6 0x17d40588127002e0b2c11b86350d3e06ec30f90150642002401285ab06da156433685f908f6127c057861722ce1a0c7fe83af03420c2c26582270af20d5c0018055041a228c4418563114111ee012844306d908a609385f5002e038416580b1046e18d400480250b560db42ac91d1001200942d5836d02be03842fa80b1024e005c16582370c6a405400480250b560db423a866d093e494c04c84410756034c13d80ed05da1ae41148b850c922dac2e3801908f624ac48b86e10a4108a62aa85770b6a0de40f081df045117d600480250b560db4070860d0bea3fc424e8621892a026a2fac0e1001200942d5836d002e173c2eac0c50161173e09391d28b5704240704599824e390c3e88f34802f005c00480e1004a032c29ac10906d90f0e41588510baa220a0e9c08f1939005e0e9801700120384012810906da057e249809e819b223444d887b0b56229200bc0b7019a02c4127815f001203841738017020a15f42e983c288f7057c0708a45105611ec29a827b013114d618f8559024e155433685a90d020c1c0b189d913c6273c4ee89d10a021b84818447b863e324465591c087870b9c58d80b70afa007c114c4810afa007c4418909121e09a442880071955057e2ac8bf481f31b8436640cd81f20f0c00b8009016e0b9c0668fff0afa0384012851f06da124c3dd40cd81f20b840708025019a1ae413d40cd802e074c05b85790bf20b84173819f0ab2186c29a83210b32007c2e5854915be02dc11c80cd08f6057c3278a1f13be281c450882100160f743d3822888f711ec24289d8819b0c8451089e3114603340058c9082bf173c4e8898712863194094815e8b9f08e4327882110121e9c17382db024e0f7c10981b912c225b4444800b0451172e05b82391106245c481892b124e09a41ef81cf09120cc22ccc009092619f229ac00901c2009428e90f706d90b0e45088850b32229210fc451122503e6058824f0131039601c8935117224244c9899710b2008c2cc86c8802f0944058400981c2002407283f307f210041fe80f90586005c17080b7043e00f4306811f0a6a15c612b80988a6b006c58981270c521f5c41582d39826456c608401781ca10041fe82c30036136407c83f907e6002458980e11ff20b4c324803d002e18343eb8d09023e308a169c0e509b2155400485590ae10b0e07284d901f20fe41fe830708020fcc0048b130a8a03840128559024e14d416182d30c921ae401e82d905421d1408f81b900c2028c320916b0cce1134310842f13b227c450982f91a310b0e29a80e509b215540048559058615c62a5868a858714d407284d901f2002407086ab0c1a0b0a26cc1dd0b950b0e20083f30ab20bb416182c70c82173c2fa8571085e13622fac629032e183c050453581f203941fe840107f20fcc0048b1301c2156409382e705c202dc129825d033e18ec2178629007a1f5c306811f19ae339c0a88d3e81f303e4061800901ca171407083f308021af435380f90cf6156431d8535085e1ab42e482ed058e136207cc0e100121af435686a701f208640e9c24f016103e607283fd07f20c1c004854501c20094353916b0c1a1aba072c00901c2039405b80f907fe0b4c0cb81d30af61c7c27ec60d0131005e00b889883a70b4c00480e101ca03e41fa83ff016e2c4c2a28559024e19a4335864103a61aac16180a305da0de40f0808103ca055c3eb42d380121af407041578cca04646df81571bfd03e607080090a8a039405b80f90abe1564334864101461af40cb8e55013d074e2aa86550b26464207cc0e10012039405b85450ab2155416981d309fa164c2d981970d4e199c07c86408b2715642aa85af0d19074e16983f707de0dd400480e5016e2c4c0e9839509fa00e40c085030b4e0e8c2bd80610b25169e2ac855514f2077c345829f05d9164e0938da31e4e3a2478983bb0bea2afa281c2d9211113f600483c38c1a03820e9c2d307ee0fbc070800901ca02dc58985450ab206841e181d30af600743eb86690c82028c4158ca887870384589800905a60fbc1fb84fd03421d141e180230c1a169a1e1c959129625444a1893b1266140c0ea8b9d00920f0a27ec1a11a4218ac27e42d381c2002407280b70a8a15642c986410cce195434281a10c1a047c169862b99aa33d40c58d4085a715643208959129624dc3158d48823f047c169893e8d0b183401d46558aaa45022c9c0e1001203942c980a30aaa183401d81a10b6218460cb80988c1b15642aa80d301a21a4a2c9c0e1020a15542c9836f080616d401e860d069e3c9c7a58dff041234f2306c0e10586002409380e5037602dc05185590aaa148c0f582ed0a961a2c0cb8e168b272c4c365907b037d14ae1f8801b0aaa16d401e812702e602ec415852b05a1016e093805a8a57312c60f8209194d02ee1f883f5003a02ec44140e5801203842ac863b01ca14d4217852b0b25181e5058563140d016e02d81ba8b272c4c0938e071e36390c2c984d9076a0fbc1f883070aee3c247a883290482054418985c3a20204b22c9c1271c86381c16381bb0746074c02185791ea20544428892704d2240c1fb87bf1225136603084d88a6b049c161917a89b32c4c09385551b563a4c78d8e43035a25b44b3830f0776258429a8f34885f13642178a208a5714ac12e871e8a5715541fd83f506de) (ReplayFast.packedGroup 6 0x305a146c5950c9216b4496891309b60a34400880a81af018400d81490afa120202dc06100360d0c093857701ae016c2ca82d31056152466282d118be31c4625814d03120f041b08f670676201c451888f103a088c5d84361824e317c1a1899d127604d42c9836112c10f060938c5f068626b44a881350b2625cc1b0c2cb07450cee24386f71ecd0b4e093801b0aee05cc485890f110621441348927175a203483a8e8e80b7049c00d857702e6068402d890f1106240c4288269115e001c0118c1e80b706842bb801b024e20ac56f8cc505a2016c2a48c5f18e2329c0c789531276254449b83e904460cea168c12705a5035e093801b0aee05cc2ac855520f60c1c06b81a10b56047c168882b0d9229246088c15031624ea168c90f1b9e149206bc5550b6219542da86ad033a3fac04c406180c2002406b80a50131018600480a501ae108c2658519004a12341b683fd00c2150c1fb83430cda041c082820d0c1a0344168869f045215541b781270db206ec238853d140a0e6424f8723078241f4244888f111a14bc44842d18d3e08a42aa836f0cda16d4588819d03820b9c0ef8361163e18a422a82d116f6314c5bb866f2379132e06b8009014a034c04c43618e460f041b089ab13221c6c4e1449f8392075442b442380121464012848d06da0fdc8ee4061804a002428c848d06da0fdc030803b007a108c2818b3f0c19108e05b81071801018605b80d7001202940128519091a0db41fb83fd00c2195466584fc80c3035c00480a509fa018416e80090837146459f40618012146403082cb167d01860d080090a320094246836d07ee150c1e480610692183408f43498342049c6618cf50c56486c67240d78012035c0528337832e02dc00486bd093e332a0c8c6150135035e00480a50aaa00942a18519091a0db41fb836f07fa0c8c0938107020a035c0018ae506920d3c7ad8257086205c42da803d1fd607642fc8f3117aa108c30f80d1032214f405f8885112e009c4244191964a350419b819119d50cde44580bf0c56254a0c8ccef19da106c65d40d780121464012848d06da0fdc1fe8555066e3fac06b85b10b6a0a6c8ee819c81af002428c8025091a0db41fe8543020a041c09383371fd606dc34f80a507ee19b47e584cb225e09ec35e811f01361b64234844d03221e2c1a380d70b3a05cc3648454866f041c1008009014a155401285430a3212341b683f706de0ff409385f9042a085c32a8f3105da132c0d084df15b60cdc19e81730b5618d432385f510e6214490988708c8f254c481921312a118d64fb89f52426244a2fac12702e6068422b8451004e35146698ce31a0a408469d45ab83422214441889708ae212226fc1a1020a00240528555004a150c28c848d06da0fdc1b783fd06861564093861f0c7a06ec0f581730abe137c069853d04622264442889f112e21240138361199914f60d0895313ee21cc290c0270c55137e336811f077e0d2c1188406899703ac79044ab845200f42aa836f08aa132c255845710e621244378865091241f2255c953110a12ac42a44cb93ee225c43184ab800a02fa24fc613032e11ee13d809a88af009c25786c888ab148448b4407914a07e443d43c9824e0b1c0dc4343815200221a0c91715021482113c3c9063904fe0938ff902e6079c2bb40e1892a01563298fbe802f0cbc487400981c20414070822704f6005c09f907b00aa00242d583d2844f002401285ab06da101c2498227013509c608283d4844f002401285ab0ebd005e2d580e1020a002402a83d5002e002401285ab06da0c7c567849b0135016e43d88850046212200bc009004a16ac3af80e10c1a0b2c00b820d05da070406880d300aa002401285ab06da11d4093866d080e126424986cb044e02c4186834106862b4411b81730c3e016c1e9835f08aa127c22b827d02f20a9c23d8271070a28ac3c084f90f05115e4e089bf08ae270a23dc27d054e11ea24fc96d12e225ac22bc4f9099a115c25587d50f9911ee12686e10236070423a8af488ab228c44488911106222c37082a704fa092c5cc853c84530474114440781c2015418f8105044d08a608d8848844f16ac00483d480ab03840828054841b0a8413d40f983c2075c0304055801200942d5836d018a03842fa82cb202a00242d58017024e19b405882370c3e18d4114805501f2089c2af820c869728ec0fc88d6844f002401285ab06da173422180ae841b19b400480170b5640542fa80e1024e0b2c05882370c3e18d4114805501f200941b6820d0886127a106c0e10bea02c40938017059608dc31a866d001216ac80a861f0452015407c8455141628840dd820d0bf245ac012836d0ab2124c0578617143229bc2e8916322ce1a0c1a581e9145613bc4398407044e01245a544558bf2187c00480250b560db423a85590c8e08c440c889d11321f2c280845508ae0c3c44a84930c2e226c8b38407113d03e6012836d08ea15547f582191fb2174c2e882791c6e0a647df84410abe16542db8493100a3f44001847b113a228c44c887b112a03e4452447b817208c43938a3b11ae20bc26f86a2841b25d4118888880ab08a409385f5002e038416580b1046e06ec31a9015001200942d5836d0aaa19b402a8feb04323ed47ec829905363efc22085b309260ea42bb8f2103220de4046405581c2))) (q (q (ReplayFast.packedGroup 6 0xdcc00e80a70b5a15ec01480250cda0db41ce864b0422036c343824702ae12c21b9c1a100b616bc2d680090ab2049c2aa825d094a077c6e5868b033a05c416c8b3f0aed0d2e0d0805b0b5e00942ac855503c20fec0348dcb06d90d0e00480250ab215541fb8a7d19be0db219dc0090916028202dc05b03c601a490282118052036202dc1a1005200242aa866d0b621954588829f0676067402e81df00b6145428680db0422024c34b8faf066f0e1c4798865008a259a108c21114ce02aa108c0190d3e15e40ab845480b706842aa85b1053e067417386550012009402d811586da1de4040c4911f7d016e2a283d9034219542aa85b1053e06747f581df05ce07040148b11067601740c08009004a049c336907b00b608342a1821101022b941a7867b04f60e1c6d181151abd09ee09389870c0e33dc6ff4081804a150c191805d024e055c1a386290102299c1188387130e1aec5f842318a5a30da108c8e110a2245c48289311226249c28589fd00960e0c4214157824e055a106c57b0cd6038a08cc55d1865038e2bd801d024e038c2a486651bfd038e2bd805d11c221444828269105902066278df51bd233546ab806715cd016e01486830d02037a014c009004a155428c805b020a02045c280bf07f600a4041c1a1067616c2014c11900b600940048519020a020405f83fb07fe0c745c280830cda034c05280e3077e08c437f85770051038e02d81050012020c08c8081004a146405f854507fe0c742628473014a034c1a185590d7a184431e40818106016c0048519004a038c1b683fb0102034c01f408180b600c408c80090a320094071836d07fe0c740408083068615642628473020e0834340829f0c7a02dc176420d8012038c28c805b004a0db4052840107f615542d88f210131038e041800909161244069809a819b13cc06680b90e4e3f3c3da80e3117e230c40888c882330094004851900b604141fa836d0106131c08c408380b6002428c802501060fd41b6848b0922026c01280090a32016c082808307ea02fc1b6855500660dc408cc45d1fd102fe1b684910901020e02d80090a3200942ac85550cda020c13d86bd0d220b2c05280bf06da0ffc1fd8401063a16c459f80570aee00fc37f802980522b942b88378817f020c1e08008810715541b9805b00121464012847b077e020c1fd803306da1de4901848d0611020e082847b00b61a0c0418ffd1709020e23d83bf041a016c1658009014a1a0c2aa83730a3200948798b3f0c3e117c238836d07fe0c1c2bb8119067616d435c85f9017e020c0f28319069502fe2fc81050012029402d83430cda0cdc042821500060e6410880bf080e158444a42119362271c10889948233002428c847b0596016c0828555167e0094879845f06da0ffc2bb8471077e08340528127010201fc0188337246a05cc08c447b8aaa016c1a180090a3200942ac869308f60db41ff83fb08020c1c255808100fe152c05b82468957016c082840107f6155400480a5052a18341a18519004a0cec2da86b90956152c042857115c912ae20083fb07fe0c1c0418247093f065c35244818112021c0f28ae488f7183400480a50916026a1e0c491091611ea19dc29f24010b46248848b013d0b0e12b90b8848f156431e831d024e15dc0b983191262242c49582690c4a3d4208cc6b90bf20c642e5402988020fec2aa85b5024e0ffc2bb8173060e0b4408c8247115e244c0148902848f15dc2a482470cb9046609383ff080215dc0b982c30bf6002c08c42d1824e15dc0b9833b058617ec00582d08677049c2bb81730d9209a469d433785da152c10680dc80b70024052805a8323334c68282071a85018642c91a31325016e02d8191012e0cdc02d806105961832030c05b0c1a0184093801b0322108c0b983c30782120418480090a3200941b6849f024e05cc1a1890f1236295419d83f912260be4647449f824e05cc6628c7f121e09a47f28c768847470c8eb441b98e2312c6458ca70b0a1d340758c1e8677049c0b98883121624ac134824d0676317a1e0c0090a32117c36c42d380360b4c41585491b722d9a0c8c191013d098e2bb877c84630b2c20d419180b618341658191054201841a180090a3200943bc83c10d7208c405b8cca8463165400d82630aee0b4c4158549195608c44ca4263824e17242e2826305d908c600d81270aee0b4c4158cc519f232ac62f823112f5101e90f8817111e084444643c18012155402d80d3239e14640c8877909160344030801b0686049c33685f90d4e183c07581a11e6217f427d840707e60c7423981050c3e06ec21181730abe47c4443921f05ee127c40b83c1111d127e4d881ed1329108e18e81a1003615f4255834b0da21b844f144078036049c2bb840302e602ec2a4852a878307b4446434b9106485c495419184f6016e04c805b007200ec012834b0b5e0644856434b8042002428c866d066e1af404d848b074e3f2c7f585f921e6101c1a5861f242d0d861f983f906dd098e0b98262851b049c05b848f241619aa06bc009004a155435380af1fc216cc245925680b7016c19b809880b7018400d83430cda016c06b828d0ae204fa118c22304610cee111872c851b006c114892b1216243c4418851115e1b84126800707d60cec481828d03410cee0938289039a008c0378c130dba) (ReplayFast.packedGroup 6 0x18c01a801111ca259c4af82af04e60a2c13d8143047208ec7da803684f724cc141827b063600da145c035126607040e581cf0a9624144b9835902da47da13dc933066e018c012855505160a241418977116a00dc8978feb236248d40759034828700a44728509022e0024012866d156225e428b81430d061a1c319838712ee25c44ba89610dbe13441ee84850449004601480cf066e405401a8009004a049c33682ad0746004447988e3038609ec4708135047a46f45c08e311b7e0eec1de81871c562ac418e89010a2e0e1a13dc0350052238c19b80090cda07942a58239016e097412b88fd10fe00dc370811b09120a0c3d890790eea207413d890102861a0c30f87bd11fd004601480cf066e018c01a81270096250c15983c10a9602dc1f68011011605cc1ff857687db049c48b8579026a181c71d43c1866e049c0f28feb122e00dc09a81291b7d0ace014840106b207a42e9854b016e05b4159857c874723ac02589bc873b46c40554011802202aa1c3c48d07fe0db21a5c0090ab2155428691c686870db402dc491015500de4ad89870096239a01ac0290012009402d8037006200d424683ff06850ace00980aa819f23a44d1804b12b900d6014834b006a007c06782b306f10d2e02d8037006200d403f802900120094248834386da0cb628680da819f016c01b803500fe00c40048025019e15ec2bb8011091e0db4308833a859b2af40308966819f016c01b8035001201fc012864906760db4018848b019d00d602d8037006a206c03a8031001215642aa83a305b6140c15d82c905aa1a9c3498fd9221a028201ac05b006e07840148009089e0b341ac808b006a0aac2bd83f505ef0b4c0ab890485a7055c168c91700962382166c05b006e00c40148009004a03a4031851506da0afe2458f0a806b00d418381e10302049c04583f5063a0742155c12702e603ec05b857683a330dc6ab8d5f1b0e363c0a7812d220242fa01bc029001200dc2a2848f0922123400d81d1055615f407d82b384a202aa155c1a7024e05cc3ee80e284d331c40d68c3283a3002401b848d0922006c2a2848f091611d402d8021024e07440ef817301f61fac2bb82db0c9217443e389770b2a215c4b0896b1112256c00386b083a31564093857d03a2075c1d181bb0ba6140c16082c90086165431e82d28497152413441d18786215c4b08975111224140e883eb049640ea14fc96112ea159c48241f98b163e62030c32d05ed00de00480370c9207e401282ab0a8615dc14f857b03be067c3538a67016e332c2ca805b0a2a0db4600819702920ed42af80210052113c2ac81270aaa0acc02180e907960f1c0308b67034e45f434984a1057e2fc41668c071d590b3610381ed1d223ef479942bf9bea37346ef81ed1f790ace0148127037609d416642ab83f2157c01b829f0c9200a4012812700be06ec19b8d571abe35f41558503033e42b417381df16ba08dc6d5822310b626b436a890a855700dc02d85af23b907e6014812703f2077c0b88251151907e60fc8f8302ad0a1e42c889309d62af213dc9fd0d8623f431288e883f300dc14f864900b60084428827b03ae07e40cf427b924e0fb40ea802911c219b4482804500d61c643ba873d04f61a0449184ff15ad09ee4fe893083f300dc324892710a200a4470805b0042002401281270b2a1a9c0fc8905074606ec16d804300be19ac8d1854304d107e64938851008a2eba01bc05b004200a401281270cda0cec1b6803707f23fb41f983fd0076017c14e819f0b2a17140dd81f904f60b6c3be8373158a055c43b892d122624ac4878917050e1b7c2428ab2850f23844288905125a244c48681c7008a0a04318427b806e016c012833b06da0fe401d829d03f2049c01483f300be3fb40cf81bb0b8a1654010866d055605c4562815711c22144482892d122624240e38045050e18c20fcc02506760db402d83f91fda067c2e280b7084e19aa01bc02506760db402d802100520024093866d057e140c13d803706860fbc02f8bab056602dc59f85a7003a15ec0ab866b125a22bc2fc81f88567049c1f280e303be1df40b8427b80b60cec15f8503004a0db41ec802100520024336803b053a067c0e082e703be075c1b98b3f05560d2c02e85590af2186413d838705660b444fb89830ac60e72159c69f11f628c443889931466045c159824b00d60a1c59842d18ab218641688997132a165c2b18da085a30e742b1887305a228ea1cecd7b1aa6081c6d2438792b625cc4bb885705a2259213dc5590c320e1c2bc802501c6150c13d434b91c22144482892d1226249c484804505a30a1c2cb8630857f15541d385b084230b44004405b80b606842d783430012084415f8b1717fa0d2a15fc21100b606842d78343067600a400480250ab2155420383ef073a0dac3448691057e1b641d1805d078108460d0805b0b5e15642aa84a51fba08443484407824e00a402f81bb00b606842d783430b5a00242ac85550af6038c05b848f0cd619a405786330c2608443444343801212341a143c187de0f5422d836c873b2a641d542118012068402d85af067608441ce920505ba2cfc014829d2402075c0ef85ad14fa038a1dfc54902310e760d0805b0b5e0dce2ac85550dd21a2219dc0090ab215542868cde8423002419d809900b606842d783430696)) (q (ReplayFast.packedGroup 6 0x1c644ae873d1d410206014825911ca00d44998011001219b413d853b09ee1454286851712ce46ac4bc82b722aa25cc0e783df0d8e210c37c88090b82157c04087a90b362592040c12702e6000c19d853b00220ebc010806f10ae00cc040427b806a09644998011005200941b680d701d209ec1ff83fb08020fd44b2897312ce0c742cd831b86363c5c1dd8f2c86370acc6aa427b81d224cc13d83b105ab0cdc161cd570567369c0c58d6e84f7215c499803d0a42259212cc029004a049c0dd81d904f606e415d834b06da493403c913e8473030475c4117822e046c43f4115822a10dc2ff8994842302dc89841918136028412c8fb482f303041bc41438ab2167421d819104d6379c797820706fa3c1208ac605086d0206014832d00110046004801101022b2408a825302f208e408a82e7024e0b6c0dc801104a60944170800914ce00d401480250aaa1ae40a182110b6a174c2be854300c61b6c0444211824e06e401480090422018c0448b1b00660a6e53e80da842300942a18515003e2c6c046839b0e6a0f320a1c11505c2009435c823905ce049c16d81b90022094c12880090102299c01a802900320a6c2d4857902861454108836c8287017419b81570286355c6d4820712110a6e014811505ce049c16d81b900ba00441288253003208e40048ac914ce00d401285550cda16d42e9857d0a86123419b836d0a1a0d0414cc2311aad08e608a82e7024e0b6c0dc801104a6094417080810012299c01a8029004a1554659862901d208e435c8023053216d41fe83f307860cdc0ab8c2512120ab448242998b520fdc071428b873e00f211cc115001200441298ac904710456004801115920204533803500520094093811505ba0b8c11b846f014e117c1b6828b0d7205e2145c2dd024e15542e480230b6a0fdc1f2801b07de05cc0ed80e2822b004401a8009004a15642aa828b05da0ae41a5868b0d261ae408a829b05320acc18e83ef07e616d2159ca7d07fa16d214dc0090832029c7df42998a8a08cc239428b8022020400480a71c2e004400480a7047302040bcc373013102060048559024e15547f5824f21be3dac10c863905361a2a008c081004a00240088515006a05e401e83f506da124401480aa80b3049c02c81ba8103009400480110a86049c14580811fd608e40dc91c321850206004801102f202040128543060e00a404c80a109221f9c226428b81020094004801102f2145401a8029068615541fa83f301d2047c0d8c5b5069102060bc8025001200442a180350052049c2aa8081036219cc0b9827b00ba0a2c09f8ff91996057417183730b6a1ae2145c0090a2a00942a180b70aee41ec1f983d284f7049c0ec8cc702dd09ce6e681ad1b7d08760ca81891d1507b6471804510a906c60408025001200442a181b107ea44fa0d8c5150a860db424584910036079455a902505861cba040c0090022145401285430102007457283f50b71020600480110a2a00942a181ed0102123c335836d07e615ea040c025001200440f680810a8615f410e823902f200240088515004a150c014907b036108e60bc8011006a00942ac81270aaa29c40dc85b505b21ae416a421d804a002400885430afa07b40408179060e145401a8029024e1554171907b036206ec53885b504961ae41b98aad043a089c295809304721b141d086d1139a009c49d4239921e240c48d8851122624b40138304843b14541b6845b0799020628a83f506da122c04041ed82f200240088515004a150c014812705b60b9c05b81b920f62adc0d8c05d07a60fcc0714179805200240088515004a0fbc1a14011806a00a400480250ab2049c2aa80110376076c02f82d905760b541a586b90686008e2009230802300d40148063002206c40bc893311ca259c4ae8857022e0abc28483e1039a040c3a1873d0df201ac01188b5015607b44ad828304761ec45a98b49040e2d020bcc1b1002200a403180350cda01846ab82ad02f209cc05591b1130e239c4bd893510b2045c157850903860f8456b87430e7a1be40358189032646f45a1821d0f6105e60318d57055a03640bc81ed015505e64be898711ce05e449a41ed853246c20d8c011202a00a403180350012009433681b101b20d2c1c3831d059a07b411c8d5683db00941c3895d12be07b44ad8feb0532086412b91c3012202dc572890523ee0efa11cc1271b520ab42ef82391abe2fec09a8a38847323a449b89a3133605e6284827d02f22c0a0d8c029002209cc13d8239016e0a2c1ce81b0851700a403180111aae09ec05b80110052018c01a82ad126623944b3895d051625d463a82830a121b8412e8b2f11110ab66068060836300a4031803512b6261c473897b126a26546ab8117055e14240e186e115ae1d0c39e876f0f62061c0d8427b802200a40318035024e3ed42a581e503d2050c13d8da91aae081c4bd8813121109ee49988e512ce25744ad890512e6045c157850904760a0c4e4873d0205050e6a7806118ea256a008d0150052018c01a8009004a0cdc067801100c20b344728967063a0abc1c3833b06960a54145827b055a3ed401b823b02850ab6014806300c200240128337070e0d2c47282af12ce08e40a140118052033c19b8063002209940f680d9006e3fac14c91b1043203ac12b90350109004601480cf066e) (q (ReplayFast.packedGroup 6 0x100407f83fd007a0c7418382b70eda04640239239199a1b241dd8916808f27ac478804710c504663b6855506de0acc0ca818f0232371215bc8e31286011c42a42b38aaa0dbc3b684af199a0eec4f54273802200d41018fe1009605d40408043005200941b6834b03da12cc19b41ed824e07b2101c04b02ea02040218045002200a40048025024e15541fc8a8306da29ac28b833b069646ac27785cd02060d640f683368207457c1a6860f0af9012e0ba80810086012c02280350052002401281270cda040c1b6851703762414472896712e60cdc4bc8adf07be27f442188090ece17044b0855f0ac6055c4ba8013016e299431b8a94820705d429d810282eb0204021804b008a004401a8009004a049c2a1851506da035c1fa83f307de00f400e81bb120a24cc4b2897310ae166c01386c88233160c91440818096011400880350012009404085430a2a0db406b83f30af60fd400e812702ea06ec482897312c2159408c417587de0c1c1f9857b07ea007401283c7079605d448186d1127505d62bd801d007a1db41018175124e243c42889130a4a0cbc01391a282eb0c1c364923902e9080e183857b003a00f410f817508ae166c4384175860e05d2040c04b002200d401480090102040c2868517069646ac101822780c60aec0ed4203824e06ec16189328207012c0228011006a00a40048025024e0db406b810307ee0fec00e857b00be055c0dd89048207040c02f924d044e01e403a857b0406055c48142038aaa0dbc2bd83070406055c48942038af60704228859b095e277c1c5865c838348e46a041038aaa0dbc0128127037624cc4b3896512e6166c18d868f063a0cfc1c380ce8103012c0228011006a00a401281270aaa02041b680d7080203fc1fe83f900be0c1c1b781bb019d02060258011006a00a400480250aaa14ec27b850d0a2e0cec53591ab22fe174449988e500c6259c4bc81c103d20adc42b83e102061d0c37c806b00420ebc0e8808083db0aec5eb41d1931a06240c58cc08257049c481893b023215740b140cf807a2414499896508ae215a025c029034e033c031804b002200d400480250aaa355c095836d0a1a145c19d8a6b235607446ca8da71ade062c4a18739127d074634a8011235600a40d38063004a0dd41d48439164a355c0308da71ade366c0c585eb0d7d04ae01481a7019e018c0258d57008a004401a8009089e14ec06b812b07f20fdc1fd857b003a055c15989028257355c093855506de072401e807f07fe0c741838da71ade062c0e840cf8096069c008803500520024012851506da035c07483f507de00f403081c909823eaa040cd4d1ace35b41048cba8097010c0088035001200940938555010206b402585150a1a145c53591ab1c6206a471f846b08c2166483891b8809702040d68259002200d40148025024e0db406b8e3f0316238c0f6804b07ea250a040c2590086069c0228011006a00a4012808106da035c06783f507de00f40f6821d0691033e8de8259034e0cdc16883ff080205442bd8e88810346f412c81a7002200d401480090a2a143428b834b23560b4409a814f019e31cc04088e30096250a040c337008608741a48129006e01f47b54045802200d40148009089e00942aa866d029202040d380450a7613dc28a850d0a2e0d2c0318a6b23560994592915502560cdc0f2808b002a0c740d48e751d1639bc1dd8a071286166c7c841a984b2049c0d68e3f1c6238ac0c583bb128504ae5928061024e355c6d38d6f1abe2d340c581ab035205f44ac8763040604aa022c081034e00a4012836d01d2018402284c11f561304030812704e60b560478e7e84e7023c8dc4259824e09ca022c0290102069c012836d01d2004401a80d7008a0fd41f7803d039207b4315821d1c06063c6e641c9834e07220e7c189032a35b2022c0290102069c012836d01d2004401a80d7001201141c383f7066e00f40e4cd571b4e36541048348808b01140148081034e00941b680e9002200d406b831d04b2072418d859b0586069c19b804b07f623c20e4c029006a0044040802506da035c0228259034e049c0e4833707f627ac2cd8e8b035a38fa0e4c029006a0044040802506da035c0228259034e03a40e483fb13d6166c6d341c9805202040d3802506da03a418e8009002200d406b80450bfa07242dd83d9080621941d6802100d61c8440681cf05aa07242af85c085ab27442ac877d1b461584505846917d9073e09381ce84b30c740d380e911c624ec4a1804b1b2a369c6c7825907f6215413d85fd1b0d09ee195832915c50966183893f06f6361a022c0290102069c012836d01d2004401a80d7008a096413d857307e610041838337007a355c1598429127d09ee0d380e911f625444fa827b07ea00f4290887084f7281c02582c284b3069c07483b107f20fec16a8950808b004401a80d7004a0db404080290012049c2aa84c114d601141fc915107ee0fec18e81cf88e62d8c89f8172808b069c07480250aaa0dbc2a183f507e60c1c01e88fb10e227d402284288103004401a8029001200942aa82590102130453584bb06da035c0e7836112e5073e012836d0aaa29ac49981cf12ce45441fa896510ae00f42cd87de839f16ec012836d11ca049c2aa83b506de0fdc1fd831d10ae0cdc2398b6302e6000c00d8787014e) (ReplayFast.packedGroup 6 0x4fa020c15300120094093815f0a2a0db41f983ef07ea15dc02080ab094605c4255c2dd05c609da251c57700121564125801d0946024406a8093103e186c10644a3801200ec2518291094b01a416e8276894700ec0938555023e16d460f8ce119a234ec0a7821e808315dc00480a70572006c13b83bd05260a44020824b0786047c60f415f80121564059905f0489054e01285590a860fc40af901106da18ec08481530909057e0128543093602b408386e700121564093815f049e417c11b4489801210de147827682bf126c0af42a7822a10dc3008a188417263c4be898b12b6189c4cc8997022a0a9c26b820a866b0cd48de4263816e0fcc1fa8262868309b41a044858a1e147406f4283a472050c49a423b9342260c58489f510c608ec1418b8c890715542da859d23c512061e284c8800f2584444800710ad11f6004924e88f7117c31d4055816201542e7447780121b5c601880e88d7146c3694461824e44a21efc3df00c5116e17c89be868317a41a044579f6e04ea22ac45f046d0f0609383c088a302b439980aa88770cdc61b44398de2268a213c577024e006c0b9824b078631fa20dc55524860182159c5770b520aca203c96512d60be44b0440592ce25b41878960825304a486a43ed861e48cc20b43e9937a284433a8a0c87c30094184830b091a37b21efc2c103b50f6e0c486ee87af18ec82d864087a7317464e815118910ece1d98698878346e46cd43bf87ee0d4a1d9c5510841063e0c78d33031237e20c7c18f0766333a1dec12702e50e5e0c586ee8727163c1cb8393150629aa154c00921cd09f63998b07015504862c581ad107644dc090875904fa1d6c1548f9517de2f4427f84cf02021d1c39f808f23490ec637d8a4d0762056c71042b78bd60ada1d9c195031633c2161c18905850ec60a78a4c83a331ac61581ad18a9073e0e88cbb039e35321d7c31d064211b46f643a39c8e023c72e43a1a0d638ca1cfc1890ea641da1cec3291ee50e1e85a8f3d228d0cc62b084850661093612680bc82b3199c6f1815886e717bc355861886d7114c7ef40b5816a1d521b1c42b14d10c4e3cd87a506520c4c18a90c706c60bfc28083db177a135423b905086c3109481c434b8b063de41bd908686870eec1eb43418b123da219fc32b21dd0cee483890500010cb6441800086370e2c0ca904915fd0c667d4913685a300e401d818124210b3658380d901be139c74042c385860b345518605154d0b36301860115490b0e5448a870bfe2a1215bc5dd0bce3b7a159c57d22ca15da158c5fd1bc50ab66c3916d1cc509ce103827285030ff42b7809c845706cc1158f5884e7056c09742438906193211fc2dd1ba9082e140853284130ab46ab4203837e0b3205dc3f301750736194893c831b161c20241858a7641fa08ac425022905d62c2908c8257008410441198f72020208bc47d231503fe2f58f4481af0a5455c408189c6454202cc4931be5011e2ec862f0c16190c2b486090c5a15b41f484d7056211fc18b90fb0a0e19c488e40458c7e145c31e40358342077c5b9401587fe005489c402983161d443b4812d026205f43798243038a081c10582a70f0900461bd818b1f163de425187970f363dbc3fb875302fa1bcc2d2812d02620a9c0e282810d42090c8b8400b891e0db2004c00b005200442ac8009008a123c24586170d2a186c01a853901ae12342a28a99092243dc15f80590ec204fc1e1804680b3016400d40478402108c09f8aa10496106a005c02900220024022848f006a14e406b848d0a8a2a642488475004a1554023893312ea22244b0824d001625941d483b306d600848f5885707d60734322400b80120114245804712d61354246896105f21244444848f12ea093400885f921ee2e5c001800b027e2412023c029002215640048045091e122c248861b006a14e406b848d008e095c09f801b06f20794868407b822e21fc44a889b14b222a43bb8896809708fc12689b0808f0024022845d00120114247848d0afa124400880350a72035c23a85450bf2173412580471206243c4958883124e070c12683e90661011e02285450a720024247848d0afa004401a80d70b9a12440128ae515320c62014c0110012011424780350a72035c2468545153212440148025063a012c04080470afa2b94169857d126625d4444896100f62412023c009005200d402280110a72035c24785590916186c30b8695008e12342a2812704ae07940b891550aed02060048045005200d4008853901ae123c2ac848b0c36185c34a86ab008e012c0218f5f2006016a025c009005200d402280110a72035c24785590916186c30b8695008e12342a284910096455c2bb404b84022a64227802500962b9412b837880970c7409381730096018c0d38aa10d3e092c0408ca71c7238bc6fe4081824e05cc18e8081120624ec4a388850cba2d9417c800b235e31b2040c31d024e02046f58c4b1b7637246f2818d030a0cac47789d1112a1d742848b2e8103062c8de8e2f18e1012e093817306b204ac1258d6b1b42062c6a94047891a0c7429c854515321244247812700be006c21181730786011c19b812b186a30a40c58c24808f049c246848f084605cc10085390a8a2a64550824b08360afa022c011006a00a4004844f0aaa011404081750096080c1b78fe104e6))))) (q (q (q (ReplayFast.packedGroup 6 0x15c911800901d6035c04b815f179a068424180cd01c20844234844c81c310f457c847281af03ac02b8017004a02e428a8041091e0db41fa801b07de0fcc05b8559024e3efc04f8197248a192c24180cd0af62d8c7fc847305ba108411b80d30155033602b801707ea006c09383bd078602ec6308c4d02a2329a05cc057002e010405b80250aaa02b4058810901a6173c05c8b0d01c20db205cc057002e48b418f81be80af0104012854303a614a200bc041093a0024012855501721454052836d07e60fbc1fa80170076036402b864b0b6a0a5425240578172029400b80db01b20094020849d0a2a0db41f783f500760fcc05380b70012015c06b811f09061b1406080cd0832120412e40cd8142064424485f905ba08fc7fd8c9e802f03b40758009002e2f3402080b7012202e40528239004a127428a836d07de0fcc9118559024e068424180c10126187433d828d199615ec0ec8af3019a03a474581531c7d005e0208025093a02e428a836d07de0fcc0529223024e15542da815f01d62c440ce80c101d2077c2bd8aa917d605e4156826f04e231b411d801684e30ccc1958f1284df15ec0ab890e80df42540374239804a010424e80b90a2a0db41f980a5016e002409385550526035413b8a6b103e0b7407481bf17d6299411c857a83a712140e9829304d102e606080b8804f216449a8027130502e618f8041093a00942ac825d083e02e40cb809104d20db41f983ef07ea192c79081a1023e120c8df425d80821274012809304ba0db4134c1090a1e036a12ec42500820ed400480250a760fcc1f783f5211600ec0af81a1023e0974241860f0d6509766108d13200a347a126c0fd020a4884660415f87de0fcc02080090aaa192c30791ec8173010424e8009004a15642aa8fd7014203b405c861d0d6e074c1b683f307de0fd40af8b112231074e0048109090a02cc15c827682bf009402080a101da00242ac80b90c3a1adc2fc8fd7016e15541ec83f307de0fd42da8b1101f615ec554861f03a62e641c28335121e246c493891302be1b8c1c680d30a0a23820e9c31f07de0fcc2bd81790612074c11dc1ad03d1057e0af892283d3049c156815704c630dc199890e83a70c7c1f9801682f30c244b0833b080e19720afc91b10a2249c48f811d0b79005e2bd812702ae38ec715801718c502e602080a101da3f5c2ac841f093a00240128de30d6a02e4059823304ee121406f836d023213241f9864b248a0f1c1f38483019a106c745808f0781054e0d684288173010433d855f004a028407680090d6a378c7eb8559083e0c2424e8555020a042405180d101a60db4320917907e60fbc1fa864b212e15ec01a8483019a04fc05c923c827f049c1d040cd861200244af84071cc102e60d581ad04de08ea020c17902be04fc0f4804108ea14e42a28153001200942ac81d30006007c7d180b905c2094412b816d015602c47ff8105091602fc2ca8fe90c3600841cd8b710d6a034c06640b98082074c0a9801f02be04fc0f480090172041c0828a9305da2f2c0788101057e02c208ac115054e262a080c559015218ec29340b9824e057c09f81e902a6074c00f81710abe01040018475001202b4055848b08be11643998aeb048a0a8c06f8119013e049c86f85f900f602e440b8725147e23f439e850b0201074e09f815f00820d643758193a45a122c800413f8082054c09381d30922122c00d819302e604fc8e1809e832701040e9845f001211640af85390da6054c248801b08ba122c9118475024e15f41e18a71013e365c0c983d3011e33120c9c3c30afa006c487892b1106214448289311502311412683eb038e0ad43958b950df201bc01081931a2a240a0e9c0410a7215140a9831f02f2074691683d482c715f44308127053e07440b18c25187a06b461f41638afa0c7c004812703a6058c0a88c69136d074e48f892b1106242449882070c4648520bcc0c50081057e02080c502be09740a983b5245a02b407e817882bf054c0af825d003a092c2bb80410922116421383c303a50976020800904ba09a4248845f04f909a612e80410a7200241348aab160e02ca134c0090ab2417a12ec0410ab211ec0a9815f049615dc020825d0e6a031400f922d2446098e0ab8ca91dfe1394789425d808214e42a2815304ba124418f83d484bb054c020815f019614e42a2812716360b7411b83d508ba02c2065c54505ce032c58d415f82a615dc02085390a8a049c0b980c91f460de41288271015501060a983b5001200942ac804101fa041c082810906da0fcc1f783f5060e05e405280a3063e1b5c31f842f02fe09740a98025008204241b683f30aee0ed407e810507ea05e41f78307014a0c7c2ac80a30c7e041c00486d7085e057c0bfc577024e092c00e8e011c7a3c0478a8cad029e13920bcc5770012049c00d8427077a092c1e18c5f195e31c461982690b1209b40bf404182a60094020847d090a036406f836d1bba0fcc1fa826301860b0a020c153004a010424280d901be0db46ee83f307ea15dc0af82c301da05e2161c01d049615dc18380df001202b421383c3195e31c4645808f04da32744db89bb0832116a0bcc153004a0104242836d01b20fcc2bb815f0496037c6ee80090ab202448d980930c361ad4325924509063d3469d8dfd05863a1a0afc15302f2) (ReplayFast.packedGroup 6 0x2a406f80250a6a02a4025848f092a037c05b80548153012c01280a901a6144c06640a9804a012c046c0ad00171434005403780960094054849506da042405c85f9001200dc02580b7004a02a424a836d0cce042405f8099002e2a3c0af80d5103e018c0478202806f012c05b8025015212541b685f90cce042405f809901da494c25c8017151e057c0048037011a037c40f827700c60b74065408d804a012c054849506da042404640cb8406022410383371aa102fe04b8fb5237500de012804b015212541b685f9016e199c04c8037021202e604680de806f005c00480d101aa207c2318063006e366a054c5f9009602dc7df4057853a00c4900404b80261564025805701a602a430b809f1faa3efa054c04b00ae034c046d10d0159021e00481271852303c6158c251876309c619818902a2162403dc26d1f5901ce00b808722ee018a02bc00900e6015c06f851f09e901ce02b80df020e012c07580250ab20424878836d103611d421a807301f2040405482e70f76093c81a80890882124c0b14073802e00941b6804b01d6004c2ac80b10dce122c05f8a990c2e027c00d8fbf23863fac2e9824680af012c076800901a209dc15c80aa80970024012809900960db48dd848906ee043c05c404b8136026409382bf0886012c86f85d4809714e400485590c76445c16286d68027015c009804b00121b5a02dc91b121e0be4489404b8a3e144403d40138ab2004c065863d02a6009402d851906da124402b80e1091a041440d83e108b201cc025827f1e85012e0048127011a0184156804b0206088c8de826d1c89012e00b8009004a268c44789b1136a269c4ce83dd00961b84283824305f222ec4d082a1179a16bc2d486b5126e26b42fc81c30661054e065805b004a04242ea836c81c3032c02d802502a6042460480b08197016c02b80730026002401280f905c20944129824f01c21ad40a98109020a206c1b6843f08ea124c219801f0196058e1e1816282a714643bc40f98ab2049c11b80a90c75038600480250ab20b84127861b0d69016e02b8073002600240128559024e036415086b501f20db407087790c36016c127845480b7016c0704103938e18944e540e18ab2038207cc05700f6004c2ac850d01c318ec23080b280e70024039407b8012036c06f82a104ed015e0128057020e01ec1b680ad0a1a037c05ec2b91689027649b8cc3031235ba046c97912ea18944ae407b820e015c03d848b015901ee23a810700ae009400482d90d6a0b7400985590c36400404e807b0112006c211812705b60b7400d816f01560b042e980e280f7015c16c82db0026009400486b52002041c2fc82dd0546005c021805f00c6023416082c900060de42af82b300f6012c05e872520ea1cf4411864f14163a5c47e409d891a02b202bc107004a002416c86b5002600943af82dd0ab2010430d809301b2036c28682b90165010604880d901b63dac52e4013802e00240128127016e065c020860f00ae1adc04e849905020db434b815f01f23ce40098fd7030a021c08480bb05ba06440dd833906160cdc1018375198635bc6ab8dad1b3636540c490ca81770424004812702a5004e04e80b701f23ce40cb80410c1e015c01280090d6e03841408103013e02dc79c83450006009424c836d0026042405d855f02be02dc00b8009004a049c2aa8fd70756064458882dd04060cdc13b823707322b8c275885882a709dc11b8a5d01bd03e60cb80410c1e015c01280090d6e0274070849906da057c34b8281016e005c0938a8f0ca20d6c43e83750b5e027c00980bb037607ac176810f066e36b46cd818d1b2903868118522813b009400480570d6e01043078197016e049c2aa830901c212741b6815f02a6194404e80f902e2077c2da8fd7075503e6012849d06da005c0af8309063a15547eb83ab03222c442da80f9240200740bc810905a607a20a9c0e10182054a0c8c0250aaa067453d415f802e15548d641538082183c01280e1093a0db40048aa90612015c35b8197016e005c093855502123f5c0c2808702a63ae40ae80fb05ba16d413b83ab097a037a0a9c017030a042418e802500121adc09385550af616a40dd836f04060cdc074844f1b1e005c2aa836f030a049c2cc8d5f186e355c09fc69b1b0d03a60938017063a363c14c8d2e81c3127c02040d787be02aa05dc017021a017a05cc50d0159015e0208025024e0a8414a80d901ba144c29b4041832e002401286b505420a5406c80dd0a263f9c1b6401780ae005c05c80410c2202e41348057002e010401280bb01ae192c06640d7817209a402b8017008200940d080d706da123c18f81d081af02e41f784468177035c32580ba81af02e41348057002e010401280cd8c420db205dc0b900ae005c02080b7076a002409383f307de0fd401e801b023e120c3628d4720ca33cc67180bb0b1209347fc80ad01560b7431b8aea8173015c00b8041016e002401281270aaa02e428a9223091e0db41f983ef07ea006c06680d701d60f141e58beb08ce299423581bb0af63fe407d82dd0b6a09dc5e6848315e603840038e8b02a604fa070cc21191a0df464c40cd80ae005c01280b90a2a0104247836d07ea006c1f783f3016e049c2aa82e301e20a74150816f0b6a120c2bd80cc81af009405c85150082123c1b683ef07e6)) (q (ReplayFast.packedGroup 6 0x4fc6d540558016005c1ff8247016e2aa438f857a8097004c005853b002e002401285590aaa434c884924d08ee076c02583fb00ea0b6406f80d906de0c1c58881a10d6e024404984c9090618745798143050625fc4c58997060a24d201bc013016600dc00583fd07ee0ffc92682530a7600242ac812700aa3ae429182dd172608da02ac017024e06ec19b8d570462005c19b800b07b20cec4898851124e245c470891f038e14041c1874315ad00de00980b3006e005c005812709b2100475c805f20c20cdc0744037802602cc129821b002e002409383df037600dc6af8d571b5a35bc6be82310b1217a486a4037802e0cdc38f857b05ed004e00580170012049c07e81050146041c0528321018201cc17384d9010e2c1c0dd80370026390c6d58e931e3606b420240138012049c0dd8591085e01546f18aa9056201842f8857b055a052438f80fb1292004c6af8d5704460272009c127002e0c8400482590112004c8de8c631c8a38d4046c32b0b1235c2044c0091e3a39bc5ab8d20806f049c0dd80170642002c004855507ee0dbc044842f1bc6148c2f880371abe38ac7228e31068638d2044c0170aaa002c1fb836f0646049c7218dab1d263c6c79a81ad07761c4a043c00b0a7600242ac908e80e7029408380a3001614ec0048559211e041405180a50182049c75c8107036e002458380371c86386c2178de30be201060478e34806f00dc0208055236a06b412c822318e6053c485405592f2198c4ae4041996a3a4c5bc8e06806f30dc6d58d571afa053c111890a8027005c21c8405044646d2005c00b0182021c00b8055064200dc0058013001200942ac86cf01120104046836d02be04248dd80b32366037c04880ed046601cc25085110c3a0bb431d881b07ae0cdc101809506120c2c3c8856f06ea07ac6d68d6f1b2a06048644095806e004c0128555075649142db81cf039224ca046c0c50015010600580250ebe01dc0448055010e1b3c00581090166010420e80a0811301540438017064200dc0058013001200942ac81270aaa125c04a836d0126057c08484b92376036c05980770a220ae48308eb90116080c31d8277066e0a446ab808906aa0d6c3f6856f08960e3c2db820901c90226093800b1d72021c00b8055064200dc0448c75041219442fe81e88113005c02a8321006e47040478d8a810f01540058025010e125c1b681090166094c12280932375021e02a8559083e00dc0058013002e002401281270112126c1b6815f02121a740598253048a11848d991bb059a0b6416e8073033a021c0488eb9066e185c08a820b1ab2082463a40898016009404482dd05c60b9c05d875e81130c2401b800b002600942ac81271d72022c044849d1bc60db430e8109008102262be801700aa0c8401b800b0012049c0dd85d301c605fc58380a3085d021e00580130ab2378c048861c80ab002c0098009004a1564093849106da146428680df01b611f403b881f083a024402a8087011a18740448eb9041a11bc0ac857d0ba50236012800b09220db4286851905ad0226012800b09220db4286851901be01dc23e80db083a396a043c025001612441b680370a1a146406f80772392022202ac025001612441b6850d0a32002406f881f00ee00dc00b8055107a0cda02ac025001612441b6815f006e143428c800901be207c236820300aa11f406d809100ee10740098559024e355c8e4809300d2027430e8de3022a35841118dae80ab00940058491248d00de00580170012009401b849106da14642868063103e037a01bc00b002e009401b8055093a0db408680df00c6144434e80170ab20f7c3204055806e002c00b80250ab2015431f863b04a643c408290d32212144406c900306da03c4064807280ab005c02a80870216018a043c0550582436202ac00b21b2094c2e78460809701dc00b82bb0792076a01bc037002e002c00480250ab20414869869d103e18ec288875e806f002c012849d017e0db2005c0250096015400580bf06da123c916400b809602dc02a8077004a00dc247800b06da146406d841d168900de01b804b024e02dc02a807702e215d40438055057a02b2043c05500ee049c02580b7006e05bc00d8089001209dc24486e480ef0024255403780aa012c012803706da123c24a80ad01a2026a01bc055009602dc05c80550096005c0048025021200dc031808d103d00de02581090972057c03b801f00aa099401b80170012049c05481ed06b20f0c19b8c39185e30ec6148c25184e30c432884a71866021c0a88d9905a102a6084807700aa00242bd80a904ee12241498098815301dc00f80550572055c167407780aa00dc025801700120094093849906da01dc05480bf017a194408481bb01960a4c13b82dd01160cdc6d440cb809602dc02a8fb5013102fe00b810d044d02f6012804b09320db402a80b7017309145a240a9804a12641b680b7002e19a4547835a80ef0094025849906da015405b8013002e006405486690cd62a3c5308077017a00242ac827709120b8c14982910c3a0494181803e80ef012c012849906da042402a8017024e01da054c025009612641b68055002e049c1a680a9021a01de0318077057606e2054c04b0ade009424c836d02be015400480a9017a09da054c013004a15541718293052204942d98f7c80ab) (q (ReplayFast.packedGroup 6 0x29e3cf900c813b2b341394095894e0242049c409062902462a787990f8643bc7cd830f20a9022620782fe800b00147ed4087800a2e1a042c00522d1020e002909080f700147f140299ef21e640144079a496418a03bc241173d01ce1bd8583070e10941a5902b0d2a080457c406f8e0629b2034c5870fe21f0425384531ae2105c17c818c80cf08048fd406186f6062c7cf86bf0cf240b202dc12903fd015e0968fc90ea101560a4911a8053160c014404b884a02ba024c0b1029229b2023c453217d00de097874b0e9e3e843cf87f3102a1fe4023403586560d8a013c79f1ec20c5457e813a804b44049064017800a3fd2009c23521ad002e002919a801316148924007892e124c00d40018002001600b800b000e1004884855507f20dbc1fe831d024e06ec101804b0026006c1838009004a156401a803d000a05740f383bd1ff2094412b85c505c211f41a486b715e6009c30c842909d6019c41c4005802e002c00384012212049c0dd855507f20dbc00983fd00360c741e18c371926326c00283bb10c900d600b800b000e10048848127037615541fc836f00260ff400d831d0302078c024803505c237bc0b781a1000a17140ab8850806b002c0038401002e442409381bb00260ff400d831d07f215541b7818100920cdc08381e3033e0bb42e2877d02ae001442840078026002c2a283d9002e156c09385550096001c1ff83fb063a0c1c1b7805500c2434c02d8057006a01fc0b9815704c609bc01b832d115e244c49389171262092c243811b09ba1b8c28382b5016e19a430f900a80b7005c03090d30026001c02a855500160fec1b783ff063a0024093802300b600fc03f8bcd02e6055c2fd80371b4e06a47454061800e004c00b8127037614c406b405b8016001c2aa80230026015400b83fb06de0ffc183805b1966055c4898903043e070202dc00b000e155401180130096015400b83fb06de0ffc183831d0a8a00240128559024e07941de817100f20b8405b847d04a2095c7af86b70c322bcc05880ab0c7a0d24241828317a9015600b855500160fec1b783ff024e15ec2bb814903ca02dc0b7807900fe06ec01a8023069201546d38d570256365202ac009002e15541b78f53024e06ec1a480550906065c5e6809880ab049c7018e3f07b63a2a01ac00b07f6155404140078096004c00583d9002e00240938555045244240dd8007030200d42af805507ee0cf41a7836f0406016c0248337000a041c432885110ae21e442488710426071428382b50492200c7e6877504f21b1c13b826710b9012609381bb040600246d68d6f17ce17a4136902c800b005c0028967120a314c64983bb1935001600b81270092226448b800518c606b4639405b802e44240058013000e00d402a834f01f6016c21881df05c2494c0ce405580360aac2bd4035824e06ec00b8035003605cc0ab83c310a2245c19d8049186d00d60c081270376002c00b80090aaa0fdc1b7803502e6055c4288917067601240308d571b5a35bc5f3807a806b005c2aa800b07ee0dbc19183d9024e000c65991e500b610c40ef803502e21654170847d04a206741cc82870042075403785be800f005c09391090376012c009800b0012155402a800700d20ef400d83f7007a16d41a4811f179a120c6d38e031c7e3d2c745821d241101a609381bb001201a400d8577186e318c6418c73196e02dc0d6826d02de01dc4af40698016005c2aa832307ee0cf41a3834f06de16d46498c8f186e326c91b8cb080b7002c09382db05ba3fe482581708097002c29d80090dae0b2c025400780aa052400b91090012001c6d68d6f1aae35f42c4826d12921c2c6614007802e049c8848055000605cc0a48013001615140048025000e016c1d783e5016e05bc171807700d20a2c1ca86b703523a547378e7507760fa2034c00704b20024012855500d216cc0cb86a50d6901a609381bb06920874033885480b7096409381bb0016005c2aa836f080600f42da833d068e0d240d482ad06363a2a003c1270376002c2aa800710ae0fdc033803d036101560938017221206ec009800b0aaa016c1e1805507ee00f42da81cf0c560874033825910ad016e009800b1966049c00b91090376016c083843a80b7049c0dd8009186e318c6278c8318e632dc13681ad12be31d4244895a80ab221442a80051205012e009800908a1004e0608012806f049c0dd857b002e0c744b3897312c224142b28da31e4e0eec78940138026002c29d8017001200940938555006e012c1fe840107f20c1c02f836f00aa01cc23484c901be036c03b81ed01223ae419b8fd700d2016c2e2808680b7005c02f8307063a049c0ab817900b60ab2039c00b07f210041fe80170aaa0dbc02f8307063a113c09381bb00e6080a02ac00b0a7600240128a7705ad012e009800b010a0fdc02583090722015416b404b824e012c0dd8013002e002c04283fb066e151401283af07ee00dc29d808901be01545ec83930342073c499893b10aa25446c7827b0559022609380771d7215ec1378c3704e2361a042c127009606ec00980170aaa0dbc02a80df01b601dc75c80eb01260214902830b066e16d4043c1c9019d0156093804b0376002c01b80a7089e004c29d8017001200942ac84c9202610642348203238a44cc02a8073866e355c6af8c371b1e) (ReplayFast.packedGroup 6 0x12e74d818920864024820838b04d6012c75e402580f6003400280251d5a11c4589810506b900960068133004a000c0a78173002e000c54d804386ae2444000402b8b1602f2012c0e5000a009400b8c7919fa030408280eb020e19fc14d922c804b003407f858b002e3aac05f815116ad0036042807b0019003e8079066801b0014005802b010e01d47aa814f000a010c0058fb1011e01bc2c580171e1a0cac01287b70f3e1c0c7b0900d217e003c006813b02720edc08b81c720ae01aa037c14f002e39a419580b919e202d41ba8fc305fa08043ca806f24a502e6195814f06fa3f0c17e81ef202d01d63c780b9011e31bc0128c1d01d6038c08291b301b6099425084b505a201d41b682bf018a48b205cc08f1929021e0438ea28157162c08291b3015609940d38f770271021e0158ec701720394043832b0046162c066837506fa341c05ac14f01d61b6c01d818100ca3eec8a44023800a02d4674837d15222bec06683b5030206542bf910921a639440119176816b053c05a81a7015703ac071810521a6017406d83b500ea12d4055836c810f021c07f40fb86ea03ea043c58b029e0014066837506fa005c67e81050db6021c8d940ff802e392205cc005017231ac2c580cd06ea0dec1be81051902305c8d980eb0db609d4071803b01b6300403a84b50186064c1b640bd86fa033205cc00b18f5015e227821b21b100ae0158ef5011e3a8c015c02b000a000400580ff020604340128057017a063c05c8d3280af040469a402580ae0092086c08f020502e61bd80b882073b1c01580ff0b160014066837506f60df408381031a09041e075906c8207341c080c0eb05be01c407183a7007503fe73f80f9811e394a015c00b005603c6775808f1d35038e25f810d01b500ae0718005001603c407c808f005602f4693402b97c22f8c01540f981f233fc05ec0eb00e2252401d818106ea030405e40f9974e2e94015c189020a03049138e5b089e086c8c98149029a052c88d80190646019418a875d0f3a06ac3848fa1005a00ac0988389050a2d42078c00b0195038e00b800b0959035e8678f9b0f3e104418b40cd881a103c20a8f8a8197392c0478e70817b01c43a4867e81730eb40d08940816f03fc765408784ca43d2004c44f06460332002c07b0012001404780851b35015e0c481fd03ea0b92012c58b0fea153c38787530f323e5405b4005800a002c0048025001219b40438009006f021400b808f1e19009604780851e4500160048005011e021472e4005801600240028037011e021473d80e3002e39a2002c0050012015c04780b9077600941008fd7084a40dc19580bc804b009405ec085017a31ba012c025201902f607580c10ed6494c21280f9206e0dd41bd8323007e39f488d819902da10c42a58107236502e600b80851cd1015e0058009006f023c0428e70800b00240058037000a015c05c858b035a34f40a88fc0817306b405e90e9011e1d943b487631ec21c343cc8f951f42465405b8f010ff63bc202bc1ad00ae343c59c8b371a5205440658a751ec23ee404787b71a4e0c4c2fb84c5208a346a02bc0bd0312023c78f916b1e6211a479481011e55001601b8009001619b40028d2d00ae021e1dd81210b1606b40fd81f71ee1015e0058009006e0014696808f00ae3444686916b1e6211941548d171a32443c68940578b1606b400480b9096e0bc42c580f1183a053c043818f00ae34ca043c0870bae448a05ccd1d22d63cc42348d231a4a177c05c4005806e06b4004866d0312023c002858b02f61d943b487630e223d8438687991f2a3e848ca80b701ae0eec8b0813d17de014c1c082210e8d035e06b916b096e11a477440d79df23b8c2f9919705e2021c1da8a431de5001600481890016035c2bf8fb105ea3cc40028f331e6a0406103901b232903c60d28345227e2f2c88d403799ea0024005808f1cea00245cc80f102022e2c72f8e5d02a245ac798846708d2113c7328e591cce081c01b410186fa04041dd80e3152239ec63890bd084a03e2080c37d1cfe45ac85e8f31084a0c043cd875308ce39ac5f48f1881e3398c1be80f1077604048b590bd089e10943c98fde82030df4548800918de030407c8425013e04047df8feb02da40d2080c0af1cfa06545e980730bca3a0a07cc301180a40dc3ca8fb906461e7c86680cc81e339bc8a28e7e819b446c8399062816f06241be921d026200bc18082fd099a081c102908508fe1f24216400981f2039400580f1061a2af46be866d236a00247298ed3019a062c4188765107607e41bf8711016e014a004ce5300123b4a07cc0e5001603e207dcf8917a103e66be80f1061a06fc07c83bb0b1a04cc07d80050376297a07dce530b1603a476c40f985523b1a078c0171d5903a61b585e3208d00260d6800902ea104c87240e580163aea071c15107760ca412085c321f103862f185dd1db9037e04c84ed013d035e90781fb224902ae062922d0156113c10d845681ab0cac7b940b5829e0cac05a813881a7177475240d18292481a067c39d0ea100260c58008819b06b40ba40cb82a216141cb40bf8bc617ac75840bd8312482205dc58b0a9e1e8c87d87e31f421c040ad832f221600345ab90f90ad502e61118318816f0abc3a340b38776112c2fe830b06460c42056c1b31fdd02a621087af2279)))) (q (q (ReplayFast.packedGroup 6 0x8c05680b3011a031608b8ec681273ad42f38ec0811b320c0468ec71d460cac2a7919f0f46024a059c07b004602b4186805119063aec75180c520f502ae15b81068123178c763408d81f6395c2c08e5080e731f42f38c8680a30ed480a8aba8053062467f402397463eac5d180ad05aa0484047858b07760d7c1868023005201442f4858b0205014677d808d015634e2014c0ad00e60b540598120804702b403982d50242023c1dd866d0166024402881f503fa048c1728181004600a41ac89491a210246059866d00a207d40fe8b151e7d01462c583bb1eca1fd42a790db1f361c5c3d184f9099e43e4254805108f20f8c3e9811d01221e348068bc68167162c0594121811e002c79141038a9e1e8c650900d1de90406195854f0f461c14024c315089e0122039c0851f564674056807b011e04041dd8f4f040e177c73f858b1dea3dd403980ad061a06fc79d8001229e48fc4c440738776162c0398d348203023c8ce8f2280a3014402781af0e8d029e1da80a681ff0cac2618bf705fa10941ba83b2814f029c3ca40ed9d4603b475d40fb8b12161476a40479d463b1c0238ed881db0eec195909281af3af475a833f1d35033e0c48d06819b0cac3d2879b05d6403205fc589203902ee2f585df1e8102b600b8037806e3ab2055c0eb01563ff48dd84c90a82138c2d040ab841e09dc14882e3213102767eb849724a501d610b86e480df02140084069865645ac07f90bc809712d42a5806e8023005c0084025a22a3aea008c011004a3b1a014c0af1fc2109407d4025804a004403a804b00d2177c0148f4080e70e7c1be9218805300a40124069a1fe00a47b18c0b029228e2025d19d00223c8a014c07300d100960088ec700223c340088e7f002201d48ce80691e4643fc01480250fea1d4c0258d3502023d0479d809d02063282048cb2116461e32025c1891ec604c2014d159233a004403a80291e4643fc0558069015e1094090854f00960244056879917ca2fdc0818c9c815b3bc405d8103191102466888be51a61012e7b68f6f0d4e17bc0438b5721d209940a481a714960502014c0111d8e00448ce8e7f1e4602ac0348f43026e3cfa008c08f00d200a488a804b00223abc8ac8e9908561774580919f06fa33f40818c7901da2a6a008c029011e012c88a8011233a01a48ac8e9900e602bc212858d017e2c041ba8121228229cc12a91088097023c014807500224564729804b222a01a404891151d463b5c2ee842b17ca3b3c0808235207e341a048c66d004a2edc5d98ed91d463b5c0488363064e033483e80d6809701a40258073825602b4067404ba2b2445403480af084a04847518ed90bc62f947674029811e467475d4011811e467475d80750022394c034866d22b22edc5d98ea31da63b5c21580288023023c756808f00ea01a48ce8ebb00e6394c2fc8b2500d219b48ac8bb717663a8c769801106f6102c8d3804a80e7394c75d91591d463b4c09b8fa503163b640398ece815b4614056859f0ca20bb410b837281db02b4082914f1582152c17680ed01b1048635385ef0b1a02b40908147028a06d40b3854b1efe2c2a090c6a70bde47342a58a4a8207291c082816515824532080c0ad020a453c2a591b2819f041409240b7819e42da046cf0f1e4a32941958f8680d3005c080807b02420414046800b1d0a040c8b9806901d602dc8d983d104ee0a3c1488fd7007e10941ba8b011de901a60938068811b005c046810182560402046c08d025e02de05b8120825f02340478d071bbe3b6c72981890b1240f2046c08f00f63ab476d8c831d463b640468e528257041411a8e5a820300041798105020102de000855701d604147a48bb9046a46cc092822b21ba0a3c328812880d313242a080b680c301840344129814213845f94103a00e040a093c50f030904060908101244d04965dc8c0b1e9206cc0bb4121820a43c406d8293041e09da08fc0710031020e1798082822f17ac2f38eda822b17ac2f38e56821b17ac75941079e8e3b342ed8ec88207143c26440b7816e434a080c50d099214fc23940ff889e0d8207ac0c121ae05a453f822f23e60062072c0c1046a2ee4605816120d2396c08281bc8107163c04140e19f260bf2024c2350092302a062c375152102f6823900c81030fec04091088173021403a40b7a2ee4422026c0fd009902d62f48ca4815717947a14089811e021471a4087831205f203bc5831da5009601280b680eb37ec6ef406f81ea0372034cf370b1239d2030c58b0b0e3a5202bced70bb63b6a025c18b0ea21da4096906f1229010e2f1806880570b6c11f40258bd60382011c58d232100462c18010801b162c0304005810a008c002800d1e75008e042800500163c8c0428023000a054487f800e804702147638005811e01ec0128043009600ac0118e4719f6054405580048047012c0218025000a0ca4011858b00d61e7c7b0912100ae440a035c7950112433a011c0250086012c015800519d201ac0118c6a80573a8c0158e528097010c012800d000a393c74f858b0056340c0258c7f029e02aa025c005020a0034186800b000201c4884805d076a069c02581491f4e104c603404b82aa2b5492683cc80870094186800d000a002c0998e4b1d6e3a6c0a88329009633fc0358173008501ae0828071221201741da81a700ed) (ReplayFast.packedGroup 6 0xbd4008801d05b60b740b8823305de155c178911720a500f600e823305b2024c2ab803d0ca22be485a912b00ce18fc02287790b8a1ada01ec01d0466008e17a82ef0aae030404f8099222e2ffa00ec01d007a028c01e801d0126008c17682970149008e0498557045a031c0598257016201142278ae501e6008c01f843724a1008e12b801f064606041008093017204c400982f505e21d2c7d0879f21f60c5401140a581820bd4177855705c201d407b8fbf007e13a422685390cae117c5c940a381821b94176822d0166463a01ec093007a0bd400882ef05e2154c17980c124a640044a486db158e01fc27483a900d216cc1168b6d22ba007a01ec03d0302007404982f500220bbc2ab82f105e602ac1768171053a0a4406c91bb01ba132429f866b204e028c052863e81570bbc04982f50156155c178822d018e02cc31f845f204e052400990fd017100f600e82ef0aae0bc401e82ed045a031c059863f08be0314813403d803a024c17a801105de155c17882e1052e066c0b88bc500734784829401d80fa00740ef8f82803b01f417180af012600f401c84f101a603240b580b50039034e17a82f30a72033e26480a8819301f401e82ef05e20efc89f40b585de0bc417981eb007a00e41fe84f1077e171c1d440af81260bbc178855305e602d4171807d03ae07640ee8019003a00f401c80c9077e13c41fb8b5d015e0ea205ac2f5002206da011c0b50045031612b925281670bbc178825f04c2196c32c9026814f004c17a82f31ce22dbc73c4051812a3f4c705902900a102566db90291c3d020e009854e80ef004c80f405b8026433a029c1e12231004e005801300a6016c03b405380a6024c0098e1080ef162c71840418082386a036c24f23f101ae0428eea80cf17b432890b515f22d8c022863f069e1de2030c08f1c4d016e049805380160182028c0111b61013603d8efa805b162401687f5044609b437a877100b62f72016c589001900a600580710182047c33f802900ba3e041f88113079900a60ec807103720b64163819f00be441c8038ff6801b005c0068eac80470434754400d804602e402980850016019c014802121f63e842a787c31f2a0014075804d005e35dc6c18b47169235e4615800d094e36f404183b90ed601dc8d04029805a44940288028805b35dc0168cbc80cf019c0358181012a43ec7d0854f1f2a001436d802f06ea31f463d80d3190d01ae816826501d64762033c0cf000a02ca029c0b9000a031405c8053000a10f4531859080af179c76840538016008c05c80570a9e43ec3cc8fa100a6019c75e804d1aee021475a90ef005e0c8c9208c7a80cf008c05c805700a6021400290fb1f42153c017806701d601340368d791b0601ac6bf406da1f63e847b68f6f01ae2ca40c0812d026a05ea033cc7d190e01ac64240539eda3dbc002805319fe0624043912504ca35dc04280a680a701440168d0680a3433c7b08f6d1ede153c7ca87150f4606b489283bb00a243e48b08fc5226e444c87481870306014c26784ff064e0c94152823d166a2ccc11240578172001402b404d81d63db47b7854f0e2a06b48928fc50302099401c91b300ca0132017c14f0656019c906402da1f63e842a78f950e1a06245ab87fd06fa00b401791df229204c40a583b700da134c14285472109035e86790d50f3e3d840a4813d02aa069c19182e881ab17ac76140d38b0e0d9a013c44f004d02d62f580b4819b33c41be8e70817b342c2f38d00816f0eec77340b59d5217a478740b38fea1bd40be8265014d02be35a85b2815303ac8e58ffc814f43c408291d901de13242869227024d024605380911db1029e2f285eb1e85012602480d31d39025603889488013433c7b0854f0f46436c00490f88127001405c4047812617ac023408d8222396a041c4a70f1101ae2c3806a80970b8402540818a8a0202037c115214d004e037801280230044009407989c6002c264407787c60fb2035c5e7012901a67cb8f9d00f101461dd8f9a8027004c05c40258bd617a469c40139746004c6be8fab00272e8c009402380f63a8a009c051015a01ec011800b00263a8c763854d061a2af420a8413039a3e3c034401380a202b4005807b00463a8c763830d157a00947ba801300d303d475b40519746008c02885e5011e03947a14051815a008c0058fb10776023c02890ff1eea03d479d405180f63d52024c5eb0bbe3bda009c0e91db2004c76740478bd23c9201ac5eb0169008e0118d7d015a00d41dd807b0046320c0238ea300d244ec195900d206e02f43d084250bae02a2023c0ad004601ec03b803519063a8c023913b06560eec02440478656014419583bb008d0126806879f00d63b1a023d03721623b1a01ac03500ee01ec056802319063a8c75d858f01fe029c5e7403580ee01ec01180ad19060124751832b006a0144023808301260402023c3d10a9e1e8c0234035811a02ac0808034809302b42bf8ea30656012475d82f301aa3d5c3a880af06ea0bf43ca879f008d02be186836f06e212f41ea83f107e616d40c080b7025a05242bd8ece80a30c34057805117690126195857f1d7603343838ec71dae00d419f87950f3e012201acec71dae00d476c408d86560c34028900d0f3a3e1407080d680ef01ec0568023011a01dc6418ed306be03b2046cba300f6)) (q (ReplayFast.packedGroup 6 0x5c060801b00b634c401b8011197d0096047800d801a001a008cb2b245a086c31b8026800b02e407c807b015a02140088029000a01bc00e875301063974012802f18dd00960058085002200a4726800500de3974000802500ee0c8c02a800e8053022470d4025810a0332006c00d1ca5008e3a986f5245607cc01840218bc200b200fc0250179006e1a0800c803300d40394015829e003a009cec301aa015a000c0eb010a00044a486db008a002400a8013000646cc06d81190956022c00c82bb00c5006600a80010db6000c4a480eb0026036c0228009236612ac0458085023200441e740158032002400080450db6252404280eb002a138c08c836d0a2646cc21b82dd0056000c031808a8033021400480010db614e404e8079002b00247fe828f0151004e00080450db63f5c04e84e90a6900260498007810a0044020400180260b640008ffd04ea02a2000c00b0302021425080010a2612fc8d98265002a0dd405c80190402002457b806f000d00260238008803302140c0800b0942000428991b304ca00541ba801305b20b740cf83a5097e3f5c2128019008e0084078401995ee01bc01083a2802b004c000851323660aec287853b00290006250801301d600642a084e109c612d47eb802b0002005600180eb21a61682004c029019500067eb8201002600640058181010a0ed4565810b000246cc1328009008e00a40538dc4801300543d986f5001201bc00f40198016004c16c82dd033e014413a858d23660b2c03d80190bde2b0a00cc2db05b2021410c803e8027004c05c8181010a00440758003002e010c07e810900320b8c17082911ef600cc0b78ffd013a10947f984a106da01ec00584c9012638c46af8039077600543d687ab0e223e84027812d00ca00ec1ba83f90fda008c2bd83b08033000c00980b903020214075804b040200640618215200201ec2128ff3089a15142d08375205601240034019809608040218013030203ac10c82ed205e00f40848bd9002e0214008801906da138c0548093008100661ba80b9010a00442a08051012638c46af80190dda006a028c085019d012e021810900060214008801301d63f5c7f9800b0082024c0674043802e02140088013030203ac8d980db04ca0a4413b84a1098e024c71880431c11004e0098297020a01b417681a300a5004e7eb80130892027492980eb23b20414061829104ee036c2a580e3007a02041b64013820a004a021c0431abd01164a483fb0db5010e00487691f2a006400a403f9fae1114929403d81d600ec0f086da807303dc0508e130072390421e806080731b947098e0d033638a407b80a1092e0b8c2fc8bdf1c5a0214025807b089900ce07b876b1ef60282009c00101d604a48e4400d80260032018c013010d003e009800e8053004c816402380263e2a010c0131601007e0098f9a803b004c3fa401b80260d9200ac01306d10026009817c800f004c56e40038002030400482f500220bc4179801d002a01f40388d5f0006007c0a48007003338ac1dd8e30800f02e400382f105e606fc4e9801906ea0be450092530042025c01f8fd91f9617e430a8595004500664f68033230e0262003c1bb05e20bcc0df8d5f05de387c15680b712d1000e17882f3002a01c40df800905ea00446af80b900fa01fc003801d05de0084001832306a6157c00c86db06ea00cc04c809b0402109427483a9089a16542fc80750c26185417682a30036389417d81cb00462aec01488a7147a236c08d82490dc20a243ab402983760bd407388b7011e356a011c8c701ce283a00dc2f105e606fc6af80b905de251404a9029016d00660c080310132026c100842500510056003801d05ea004417782f10036006400a8171077e42ca00ad1dd0032006c0b5801d000e400421281490646002417a801105de0bc4179837500b213a4226807505da494c0758949021e080401591bb03020174132809500a202e46af9041016d001e00a800720010056038803906a20054011403985ea004400480b9003a0bbc00f814920021094221925304023f6436d8375209a389200ec01d24a6095c12786e7003d007601c82f505de096c00e80de807300e4062801e80730c8c062800905ea004405c82e705de0bc400c902700fe15e42e892532002080410a8425089a3e5c0c080298b46389200ec2ef05e2097c130865f0cc2409a004c00900e20bd400882ef05e20bcc00e802900723e0402e851d079a0fc492040398072258c060811e8073023417a801119923004034401d801201c417a801105e2030408f867f007212345ea84730cee017a004c2f50172024c00e83d1018200f40479001084a00246ce8d9f005a1aa2004c01305ea0f440608045011e0bbc178804300123b8a021c0130182010a022c013011e0bbc179806b0087467c068800e807b004c06082f501260f4417882f3007a010c0228ea71d6a3b046b892550646494c7d08fb3003d0116009800d05e20024724404380260bc41798eb100123afa01ec2f505de0bc41798d771aea35e46b98d830086360201cd06316b2489a011c0c105de0bc4829801f0926400200ec2f500220bbc2ab82f1003a0b6416d82dd0466008c10c90631cb6117c165863d0ca205c48294023803a08cc01182f50022007416d82dd007a05c4177855705e2011401c861a808b) (q (ReplayFast.packedGroup 2 0x34e2005c001010a0242000c0b9000e003400a8009001a001405c8085004a002c00c8ca5003a1bd400080bf1839002e00180050172001c006808500120094008879b003a02ec2f4801f031207c4007804d235205240098aed00160c8c54f80468023003400480b9000a021400380250046003c69c801f02a2) (ReplayFast.packedGroup 1 0xb001a02e40038005010a000400e808f001e008c0a780090042328c0018d36801302140048ca50006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34844 : (runProg 6 (evenMask 217) (s34844,get4 s34844 0) p34844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [63] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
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
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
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
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h66 h67 h69 h74 h75 h77 h82 h85 h89 h114 h115 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34844 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z3823,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,⟨Z1307,Z4624,Z1307,Z1307⟩,⟨(R u112 Z2076 112),Z6680,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2959,(R Z7555 u82 82),Z2959,Z2959⟩⟩,⟨⟨Z395,Z4056,Z395,Z395⟩,⟨(R u32 Z1523 32),Z5416,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2254 48),(R Z6834 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3134,(R Z7670 u85 85),Z3134,Z3134⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z4250,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5855,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2406 48),(R Z6985 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3351,Z7757,Z3351,Z3351⟩⟩,⟨⟨Z1095,Z4432,Z1095,Z1095⟩,⟨Z1933,(R (R Z6433 u55 55) u119 119),Z1933,Z1933⟩,⟨(R u49 Z2686 49),(R Z7126 u89 89),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3595⟩⟩,⟨⟨⟨Z247,Z3862,Z247,Z247⟩,⟨Z1371,Z4682,Z1371,Z1371⟩,⟨(R Z2134 u73 73),Z6726,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3002,Z7591,Z3002,Z3002⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4106,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1561 96),Z5486,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2295,(R (R Z6865 u55 55) u119 119),Z2295,Z2295⟩,⟨Z3181,(R Z7692 u89 89),Z3181,Z3181⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4292,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6001,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2453,(R (R Z7005 u55 55) u119 119),Z2453,Z2453⟩,⟨Z3397,Z7798,Z3397,Z3397⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z4478,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1967,(R Z6488 u85 85),Z1967,Z1967⟩,⟨(R Z2756 u50 50),Z7158,(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3645⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3883,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1420 32),Z4730,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2177 74),(R (R Z6795 u82 82) u89 89),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R Z3051 u115 115),(R (R Z7627 u55 55) u119 119),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z4152,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u96 Z1603 96),Z5722,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2338,Z6896,Z2338,Z2338⟩,⟨(R Z3232 u55 55),(R Z7711 u89 89),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R Z983 u67 67),Z4336,(R Z983 u67 67),(R Z983 u67 67)⟩,⟨Z1852,(R Z6115 u82 82),Z1852,Z1852⟩,⟨(R u112 Z2478 112),(R (R Z7027 u55 55) u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3463,(R (R Z7827 u55 55) u119 119),Z3463,Z3463⟩⟩,⟨⟨Z1201,Z4530,Z1201,Z1201⟩,⟨(R Z2001 u55 55),Z6533,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R Z2865 u55 55),(R (R (R Z7501 u82 82) u85 85) u89 89),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3703⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4012,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1458 96),Z5176,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2226,Z6813,Z2226,Z2226⟩,⟨Z3094,(R Z7647 u85 85),Z3094,Z3094⟩⟩,⟨⟨Z671,Z4190,Z671,Z671⟩,⟨(R u96 Z1648 96),Z5778,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2375 112),Z6965,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7732 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1021,Z4382,Z1021,Z1021⟩,⟨Z1873,(R (R Z6359 u82 82) u89 89),Z1873,Z1873⟩,⟨Z2645,Z7104,Z2645,Z2645⟩,Z3515⟩,⟨⟨(R u96 Z1241 96),Z4576,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2039 48),Z6601,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u49 Z2904 49),(R Z7522 u82 82),(R u49 Z2904 49),(R u49 Z2904 49)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨Z160,Z3829,Z160,Z160⟩,⟨Z1322,Z4636,Z1322,Z1322⟩,⟨(R u9 Z2087 9),(R (R Z6696 u55 55) u119 119),(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R Z2968 u50 50),(R (R Z7567 u85 85) u89 89),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z403,Z4066,Z403,Z403⟩,⟨(R u32 Z1533 32),Z5441,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2261 48),Z6841,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3152,(R (R (R Z7674 u55 55) u85 85) u119 119),Z3152,Z3152⟩⟩,⟨⟨(R u77 (R u75 Z763 75) 77),Z4262,(R u77 (R u75 Z763 75) 77),(R u77 (R u75 Z763 75) 77)⟩,⟨(R (R Z1762 u66 66) u114 114),Z5866,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2410 48),(R Z6989 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3372,(R (R Z7764 u55 55) u119 119),Z3372,Z3372⟩⟩,⟨⟨Z1101,Z4440,Z1101,Z1101⟩,⟨Z1942,(R (R Z6452 u85 85) u89 89),Z1942,Z1942⟩,⟨(R u49 Z2699 49),Z7137,(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3616⟩⟩,⟨⟨⟨Z267,Z3868,Z267,Z267⟩,⟨(R u75 Z1394 75),Z4694,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2141,(R Z6736 u85 85),Z2141,Z2141⟩,⟨Z3011,Z7600,Z3011,Z3011⟩⟩,⟨⟨(R u75 Z557 75),Z4118,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1575 32),Z5511,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2318 u13 13),(R (R Z6870 u55 55) u119 119),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3190,(R Z7698 u89 89),Z3190,Z3190⟩⟩,⟨⟨Z894,Z4300,Z894,Z894⟩,⟨Z1821,Z6008,Z1821,Z1821⟩,⟨(R u48 Z2459 48),Z7010,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3434,Z7805,Z3434,Z3434⟩⟩,⟨⟨Z1149,Z4490,Z1149,Z1149⟩,⟨Z1971,(R Z6504 u89 89),Z1971,Z1971⟩,⟨Z2774,(R (R Z7167 u55 55) u119 119),Z2774,Z2774⟩,Z3660⟩⟩,⟨⟨⟨Z310,Z3974,Z310,Z310⟩,⟨(R u32 Z1430 32),Z4738,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2181 74),(R Z6799 u82 82),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3074,(R (R Z7634 u85 85) u89 89),Z3074,Z3074⟩⟩,⟨⟨(R u75 Z600 75),Z4162,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1607 96),Z5741,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2342,(R Z6949 u82 82),Z2342,Z2342⟩,⟨(R Z3236 u55 55),(R Z7715 u89 89),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z989,Z4344,Z989,Z989⟩,⟨Z1857,(R Z6127 u89 89),Z1857,Z1857⟩,⟨(R u112 Z2484 112),(R (R Z7032 u55 55) u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3488,Z7832,Z3488,Z3488⟩⟩,⟨⟨(R u32 Z1210 32),Z4546,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2010,Z6549,Z2010,Z2010⟩,⟨Z2882,(R (R Z7506 u82 82) u85 85),Z2882,Z2882⟩,Z3715⟩⟩,⟨⟨⟨Z374,Z4022,Z374,Z374⟩,⟨Z1479,Z5188,Z1479,Z1479⟩,⟨(R u75 Z2231 75),Z6817,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3103,(R Z7653 u85 85),Z3103,Z3103⟩⟩,⟨⟨(R Z697 u10 10),Z4206,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1654 96),Z5784,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2385 112),(R (R Z6971 u85 85) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7739,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1025,Z4392,Z1025,Z1025⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6373 u82 82),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7111 u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3524⟩,⟨⟨(R u96 Z1247 96),Z4586,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2047 48),Z6612,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u49 Z2911 49),(R (R (R Z7527 u55 55) u82 82) u119 119),(R u49 Z2911 49),(R u49 Z2911 49)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨Z184,Z3842,Z184,Z184⟩,⟨(R Z1330 u10 10),Z4646,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u9 Z2096 9),(R Z6717 u82 82),(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z2985,(R (R (R Z7574 u55 55) u85 85) u119 119),Z2985,Z2985⟩⟩,⟨⟨(R u74 Z497 74),Z4078,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1547 96),Z5462,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2275 112),Z6850,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3156,(R (R (R Z7682 u55 55) u85 85) u119 119),Z3156,Z3156⟩⟩,⟨⟨(R u75 Z767 75),Z4276,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5914,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2430 112),Z6994,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3384,Z7782,Z3384,Z3384⟩⟩,⟨⟨Z1108,Z4450,Z1108,Z1108⟩,⟨Z1951,(R Z6464 u85 85),Z1951,Z1951⟩,⟨(R u113 Z2724 113),Z7143,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3620⟩⟩,⟨⟨⟨Z287,Z3875,Z287,Z287⟩,⟨Z1404,Z4710,Z1404,Z1404⟩,⟨Z2164,Z6741,Z2164,Z2164⟩,⟨(R Z3025 u51 51),(R (R Z7608 u55 55) u119 119),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4130,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1579 32),Z5611,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2329,(R (R Z6874 u55 55) u119 119),Z2329,Z2329⟩,⟨Z3202,(R Z7703 u89 89),Z3202,Z3202⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4310,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1832,(R Z6056 u85 85),Z1832,Z1832⟩,⟨(R u48 Z2467 48),Z7016,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3451,Z7811,Z3451,Z3451⟩⟩,⟨⟨(R Z1172 u55 55),Z4502,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z1975,(R Z6516 u89 89),Z1975,Z1975⟩,⟨(R Z2781 u114 114),(R (R Z7489 u82 82) u85 85),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3668⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3986,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1444 96),Z4861,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2191,(R Z6804 u82 82),Z2191,Z2191⟩,⟨Z3080,(R (R Z7638 u85 85) u89 89),Z3080,Z3080⟩⟩,⟨⟨(R u77 Z647 77),Z4170,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u32 Z1630 32),Z5747,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2351 48),(R Z6953 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3256,(R Z7722 u89 89),Z3256,Z3256⟩⟩,⟨⟨Z993,Z4354,Z993,Z993⟩,⟨Z1864,(R (R Z6156 u55 55) u119 119),Z1864,Z1864⟩,⟨(R u113 Z2515 113),(R Z7088 u82 82),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3495,(R (R Z7838 u55 55) u119 119),Z3495,Z3495⟩⟩,⟨⟨(R u32 Z1218 32),Z4558,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2026 u119 119),Z6564,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R Z2890 u119 119),(R (R Z7511 u82 82) u85 85),(R Z2890 u119 119),(R Z2890 u119 119)⟩,Z3722⟩⟩,⟨⟨⟨Z380,Z4034,Z380,Z380⟩,⟨(R Z1490 u13 13),Z5363,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u75 Z2235 75),(R Z6823 u85 85),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3107,(R Z7660 u85 85),Z3107,Z3107⟩⟩,⟨⟨(R u77 Z705 77),Z4218,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5803,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2389 112),(R Z6975 u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3322,Z7748,Z3322,Z3322⟩⟩,⟨⟨(R Z1037 u82 82),Z4402,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R Z1922 u69 69),(R Z6384 u82 82),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2672,(R Z7117 u85 85),Z2672,Z2672⟩,Z3561⟩,⟨⟨Z1258,Z4598,Z1258,Z1258⟩,⟨(R u112 Z2061 112),Z6628,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2927 113),(R Z7539 u82 82),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3858,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1355 u82 82) u89 89),Z4662,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2110,Z6721,Z2110,Z2110⟩,⟨(R Z2994 u114 114),(R Z7583 u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4090,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1557 96),Z5471,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2285 112),Z6858,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3166,(R Z7688 u89 89),Z3166,Z3166⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4284,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1796,(R Z5973 u82 82),Z1796,Z1796⟩,⟨(R u112 Z2434 112),Z6999,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3392,(R (R Z7791 u55 55) u119 119),Z3392,Z3392⟩⟩,⟨⟨Z1137,Z4466,Z1137,Z1137⟩,⟨Z1959,(R (R (R Z6477 u55 55) u85 85) u119 119),Z1959,Z1959⟩,⟨Z2749,Z7153,Z2749,Z2749⟩,Z3639⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3879,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1413,Z4720,Z1413,Z1413⟩,⟨Z2170,Z6745,Z2170,Z2170⟩,⟨Z3044,Z7618,Z3044,Z3044⟩⟩,⟨⟨(R (R Z587 u10 10) u11 11),Z4138,(R (R Z587 u10 10) u11 11),(R (R Z587 u10 10) u11 11)⟩,⟨(R u96 Z1599 96),Z5713,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u77 Z2334 77),(R Z6887 u82 82),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3210,(R Z7707 u89 89),Z3210,Z3210⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4326,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1847,Z6071,Z1847,Z1847⟩,⟨(R u112 Z2473 112),Z7021,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3456,Z7818,Z3456,Z3456⟩⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z4516,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1988,(R (R (R Z6520 u55 55) u89 89) u119 119),Z1988,Z1988⟩,⟨(R Z2786 u114 114),(R Z7494 u82 82),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3675⟩⟩,⟨⟨⟨Z336,Z3998,Z336,Z336⟩,⟨(R u96 Z1451 96),Z5055,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u75 Z2219 75),Z6809,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3087,(R Z7643 u85 85),Z3087,Z3087⟩⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),Z4182,(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨(R u96 Z1643 96),Z5757,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2361 48),(R Z6958 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3262 u119 119),(R (R (R Z7728 u55 55) u89 89) u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z1001,Z4366,Z1001,Z1001⟩,⟨Z1868,(R (R Z6353 u82 82) u85 85),Z1868,Z1868⟩,⟨(R u113 Z2519 113),(R Z7092 u82 82),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3501⟩,⟨⟨(R u96 Z1232 96),Z4566,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2030,(R (R Z6588 u55 55) u119 119),Z2030,Z2030⟩,⟨(R u49 Z2895 49),(R (R Z7515 u82 82) u89 89),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3741⟩⟩,⟨⟨⟨Z386,Z4046,Z386,Z386⟩,⟨Z1519,Z5371,Z1519,Z1519⟩,⟨(R u48 Z2247 48),(R Z6830 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3115,(R Z7666 u85 85),Z3115,Z3115⟩⟩,⟨⟨(R u74 Z715 74),Z4234,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1723,Z5814,Z1723,Z1723⟩,⟨(R u48 Z2402 48),(R Z6981 u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3335,Z7752,Z3335,Z3335⟩⟩,⟨⟨Z1044,Z4418,Z1044,Z1044⟩,⟨Z1929,(R Z6402 u85 85),Z1929,Z1929⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7121 u89 89),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3568⟩,⟨⟨Z1267,Z4614,Z1267,Z1267⟩,⟨(R u112 Z2070 112),Z6648,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2946,(R Z7547 u82 82),Z2946,Z2946⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3826,Z141,Z141⟩,⟨Z1309,Z4626,Z1309,Z1309⟩,⟨Z2079,Z6684,Z2079,Z2079⟩,⟨Z2962,(R (R (R Z7557 u55 55) u82 82) u119 119),Z2962,Z2962⟩⟩,⟨⟨Z398,Z4058,Z398,Z398⟩,⟨(R u32 Z1530 32),Z5432,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2255 48),(R (R (R Z6835 u55 55) u89 89) u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3135,(R Z7671 u85 85),Z3135,Z3135⟩⟩,⟨⟨(R Z749 u11 11),Z4254,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1749,Z5856,Z1749,Z1749⟩,⟨(R u48 Z2407 48),(R Z6986 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3352,(R (R Z7759 u55 55) u119 119),Z3352,Z3352⟩⟩,⟨⟨Z1096,Z4434,Z1096,Z1096⟩,⟨Z1934,(R (R Z6436 u55 55) u119 119),Z1934,Z1934⟩,⟨(R u49 Z2687 49),(R Z7127 u89 89),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3613⟩⟩,⟨⟨⟨Z261,Z3863,Z261,Z261⟩,⟨Z1375,Z4686,Z1375,Z1375⟩,⟨(R Z2135 u73 73),(R (R Z6727 u55 55) u119 119),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3005,Z7592,Z3005,Z3005⟩⟩,⟨⟨(R u75 Z544 75),Z4110,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1572,Z5491,Z1572,Z1572⟩,⟨Z2300,Z6867,Z2300,Z2300⟩,⟨Z3182,(R (R (R Z7693 u55 55) u89 89) u119 119),Z3182,Z3182⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4294,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1818,Z6003,Z1818,Z1818⟩,⟨(R u48 Z2456 48),Z7006,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3399,(R (R Z7799 u55 55) u119 119),Z3399,Z3399⟩⟩,⟨⟨(R Z1145 u85 85),Z4482,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1968,(R Z6492 u85 85),Z1968,Z1968⟩,⟨(R Z2757 u50 50),(R (R Z7159 u55 55) u119 119),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3649⟩⟩,⟨⟨⟨Z300,Z3884,Z300,Z300⟩,⟨(R u32 Z1424 32),Z4732,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2178 74),(R Z6796 u82 82),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3054,(R (R Z7628 u55 55) u119 119),Z3054,Z3054⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4154,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1604 96),Z5734,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u77 Z2339 77),(R (R Z6897 u55 55) u119 119),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨(R Z3233 u55 55),(R Z7712 u89 89),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4338,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1853,(R Z6123 u85 85),Z1853,Z1853⟩,⟨(R u112 Z2479 112),Z7028,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3464,(R (R Z7828 u55 55) u119 119),Z3464,Z3464⟩⟩,⟨⟨(R u32 Z1203 32),Z4534,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2002 u55 55),Z6535,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2866,(R (R Z7503 u82 82) u85 85),Z2866,Z2866⟩,Z3704⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4014,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1463,Z5179,Z1463,Z1463⟩,⟨Z2227,(R (R Z6814 u55 55) u119 119),Z2227,Z2227⟩,⟨Z3099,(R (R (R Z7648 u55 55) u85 85) u119 119),Z3099,Z3099⟩⟩,⟨⟨(R (R Z693 u10 10) u13 13),Z4194,(R (R Z693 u10 10) u13 13),(R (R Z693 u10 10) u13 13)⟩,⟨(R u96 Z1649 96),Z5781,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2376 112),Z6966,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7734,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1022,Z4384,Z1022,Z1022⟩,⟨Z1874,(R (R Z6360 u82 82) u89 89),Z1874,Z1874⟩,⟨Z2646,(R (R Z7107 u85 85) u89 89),Z2646,Z2646⟩,Z3517⟩,⟨⟨(R u96 Z1242 96),Z4578,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2041 48),Z6603,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u49 Z2907 49),(R Z7523 u82 82),(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨Z161,Z3830,Z161,Z161⟩,⟨Z1325,Z4638,Z1325,Z1325⟩,⟨Z2089,(R (R Z6700 u55 55) u119 119),Z2089,Z2089⟩,⟨(R Z2970 u50 50),(R Z7568 u85 85),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z404,Z4068,Z404,Z404⟩,⟨(R u32 Z1534 32),Z5455,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2269 112),Z6842,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3153,(R (R (R Z7678 u55 55) u85 85) u119 119),Z3153,Z3153⟩⟩,⟨⟨(R u77 Z764 77),Z4266,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R (R Z1763 u66 66) u114 114),Z5867,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2411 48),(R Z6991 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3375,Z7769,Z3375,Z3375⟩⟩,⟨⟨Z1102,Z4442,Z1102,Z1102⟩,⟨Z1943,(R Z6455 u85 85),Z1943,Z1943⟩,⟨(R u49 Z2700 49),Z7138,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3617⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3869,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1395,Z4698,Z1395,Z1395⟩,⟨Z2144,(R Z6737 u89 89),Z2144,Z2144⟩,⟨Z3018,(R (R Z7601 u55 55) u119 119),Z3018,Z3018⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4122,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1576 32),Z5562,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2319 u13 13),Z6871,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3191,(R Z7699 u89 89),Z3191,Z3191⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4302,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1822,(R (R Z6016 u55 55) u119 119),Z1822,Z1822⟩,⟨(R u48 Z2460 48),Z7011,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3436,Z7806,Z3436,Z3436⟩⟩,⟨⟨Z1159,Z4494,Z1159,Z1159⟩,⟨Z1972,(R Z6508 u89 89),Z1972,Z1972⟩,⟨Z2775,(R (R Z7168 u55 55) u119 119),Z2775,Z2775⟩,Z3661⟩⟩,⟨⟨⟨Z320,Z3976,Z320,Z320⟩,⟨(R u32 Z1431 32),Z4740,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2182 74),(R Z6800 u82 82),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3075,(R (R Z7635 u85 85) u89 89),Z3075,Z3075⟩⟩,⟨⟨(R u75 Z601 75),Z4164,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1608 96),Z5742,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2348,(R Z6950 u82 82),Z2348,Z2348⟩,⟨Z3249,(R Z7716 u89 89),Z3249,Z3249⟩⟩,⟨⟨Z990,Z4346,Z990,Z990⟩,⟨Z1858,Z6143,Z1858,Z1858⟩,⟨(R u112 Z2487 112),(R Z7082 u82 82),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3489,(R (R Z7833 u55 55) u119 119),Z3489,Z3489⟩⟩,⟨⟨(R u32 Z1212 32),Z4550,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2021,Z6552,Z2021,Z2021⟩,⟨Z2885,(R (R Z7507 u82 82) u85 85),Z2885,Z2885⟩,Z3716⟩⟩,⟨⟨⟨Z377,Z4026,Z377,Z377⟩,⟨Z1481,Z5303,Z1481,Z1481⟩,⟨Z2232,(R (R Z6818 u85 85) u89 89),Z2232,Z2232⟩,⟨Z3104,(R Z7654 u85 85),Z3104,Z3104⟩⟩,⟨⟨(R u77 (R u74 Z702 74) 77),Z4210,(R u77 (R u74 Z702 74) 77),(R u77 (R u74 Z702 74) 77)⟩,⟨(R u96 Z1656 96),Z5786,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2386 112),(R Z6972 u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7741,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1034,Z4394,Z1034,Z1034⟩,⟨Z1899,(R Z6376 u82 82),Z1899,Z1899⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7112 u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3525⟩,⟨⟨Z1250,Z4590,Z1250,Z1250⟩,⟨(R u48 Z2048 48),(R (R Z6616 u55 55) u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u49 Z2913 49),(R Z7533 u82 82),(R u49 Z2913 49),(R u49 Z2913 49)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨Z185,Z3847,Z185,Z185⟩,⟨(R Z1333 u10 10),Z4650,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u9 Z2099 9),Z6718,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z2988,(R Z7579 u89 89),Z2988,Z2988⟩⟩,⟨⟨(R u74 Z498 74),Z4080,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1548 96),Z5463,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2279 112),(R (R Z6852 u55 55) u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3157,(R (R (R Z7683 u55 55) u85 85) u119 119),Z3157,Z3157⟩⟩,⟨⟨(R u75 Z768 75),Z4278,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5922,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2431 112),Z6996,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3385,(R (R Z7783 u55 55) u119 119),Z3385,Z3385⟩⟩,⟨⟨Z1112,Z4454,Z1112,Z1112⟩,⟨Z1953,(R Z6465 u85 85),Z1953,Z1953⟩,⟨(R (R Z2731 u85 85) u119 119),Z7147,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,Z3632⟩⟩,⟨⟨⟨Z288,Z3876,Z288,Z288⟩,⟨(R u75 Z1405 75),Z4714,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2165,Z6742,Z2165,Z2165⟩,⟨Z3031,Z7613,Z3031,Z3031⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4132,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1580 32),Z5643,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u77 Z2330 77),(R (R Z6878 u55 55) u119 119),(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3205,(R Z7704 u89 89),Z3205,Z3205⟩⟩,⟨⟨Z936,Z4314,Z936,Z936⟩,⟨Z1834,(R Z6057 u89 89),Z1834,Z1834⟩,⟨(R u48 Z2469 48),Z7017,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3452,(R (R Z7812 u55 55) u119 119),Z3452,Z3452⟩⟩,⟨⟨Z1180,Z4506,Z1180,Z1180⟩,⟨Z1976,(R (R (R Z6517 u55 55) u89 89) u119 119),Z1976,Z1976⟩,⟨(R Z2782 u114 114),(R (R Z7490 u82 82) u89 89),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3988,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1445 96),Z4865,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2203,(R Z6805 u82 82),Z2203,Z2203⟩,⟨Z3081,(R (R (R (R Z7639 u55 55) u85 85) u89 89) u119 119),Z3081,Z3081⟩⟩,⟨⟨(R u77 Z648 77),Z4172,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u32 Z1634 32),Z5748,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2352 48),(R Z6954 u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3258 u119 119),(R (R (R Z7723 u55 55) u89 89) u119 119),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z995,Z4358,Z995,Z995⟩,⟨Z1865,Z6159,Z1865,Z1865⟩,⟨(R u113 Z2516 113),(R Z7089 u82 82),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3496,(R (R Z7845 u55 55) u119 119),Z3496,Z3496⟩⟩,⟨⟨(R u32 Z1219 32),Z4560,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2027 u119 119),Z6572,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R Z2891 u119 119),(R (R Z7512 u82 82) u89 89),(R Z2891 u119 119),(R Z2891 u119 119)⟩,Z3733⟩⟩,⟨⟨⟨Z382,Z4038,Z382,Z382⟩,⟨(R u77 Z1502 77),Z5368,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2236,(R (R (R Z6825 u55 55) u85 85) u119 119),Z2236,Z2236⟩,⟨Z3108,(R Z7662 u85 85),Z3108,Z3108⟩⟩,⟨⟨(R u77 Z706 77),Z4222,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5807,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2390 112),(R Z6977 u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3326,Z7749,Z3326,Z3326⟩⟩,⟨⟨(R Z1038 u82 82),Z4406,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R Z1923 u69 69),(R (R (R Z6386 u55 55) u82 82) u119 119),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2673,(R Z7118 u89 89),Z2673,Z2673⟩,Z3563⟩,⟨⟨(R u9 Z1260 9),Z4602,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u112 Z2064 112),Z6636,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2930 113),(R Z7541 u82 82),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3859,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1360,Z4666,Z1360,Z1360⟩,⟨Z2115,Z6722,Z2115,Z2115⟩,⟨(R Z2996 u114 114),(R (R (R Z7584 u55 55) u89 89) u119 119),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4094,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1558 96),Z5476,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2286 112),(R (R Z6859 u55 55) u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3167,(R Z7689 u89 89),Z3167,Z3167⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4286,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1812 u115 115),(R Z5976 u82 82),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2435 112),Z7001,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3393,(R (R Z7792 u55 55) u119 119),Z3393,Z3393⟩⟩,⟨⟨Z1141,Z4470,Z1141,Z1141⟩,⟨Z1960,(R (R (R Z6480 u55 55) u85 85) u119 119),Z1960,Z1960⟩,⟨Z2750,(R (R Z7154 u55 55) u119 119),Z2750,Z2750⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3880,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1414 32),Z4722,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u74 Z2171 74),Z6747,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R Z3046 u115 115),(R (R Z7619 u55 55) u119 119),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4142,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1600 96),Z5714,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2335,(R Z6889 u85 85),Z2335,Z2335⟩,⟨Z3211,(R (R (R Z7708 u55 55) u89 89) u119 119),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4330,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1848,Z6084,Z1848,Z1848⟩,⟨(R u112 Z2474 112),Z7022,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3458,(R (R Z7819 u55 55) u119 119),Z3458,Z3458⟩⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z4518,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z1990,(R Z6524 u89 89),Z1990,Z1990⟩,⟨Z2840,(R Z7495 u82 82),Z2840,Z2840⟩,Z3677⟩⟩,⟨⟨⟨Z346,Z4002,Z346,Z346⟩,⟨(R u96 Z1452 96),Z5154,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2223,Z6810,Z2223,Z2223⟩,⟨Z3088,(R Z7644 u85 85),Z3088,Z3088⟩⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z4184,(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨(R u96 Z1644 96),Z5759,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2362 48),(R Z6960 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3264,(R (R (R Z7729 u55 55) u89 89) u119 119),Z3264,Z3264⟩⟩,⟨⟨Z1005,Z4370,Z1005,Z1005⟩,⟨Z1869,(R (R Z6355 u82 82) u85 85),Z1869,Z1869⟩,⟨(R u113 Z2520 113),Z7100,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3505⟩,⟨⟨(R u96 Z1235 96),Z4568,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2032 48),Z6592,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u49 Z2898 49),(R (R Z7516 u82 82) u89 89),(R u49 Z2898 49),(R u49 Z2898 49)⟩,Z3756⟩⟩,⟨⟨⟨Z389,Z4050,Z389,Z389⟩,⟨(R u32 Z1520 32),Z5372,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2248 48),(R Z6831 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3117,(R Z7667 u85 85),Z3117,Z3117⟩⟩,⟨⟨(R u74 Z716 74),Z4238,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5832,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2403 48),(R Z6982 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3337,Z7753,Z3337,Z3337⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4422,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1930,(R Z6404 u85 85),Z1930,Z1930⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z7122 u89 89),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3572⟩,⟨⟨(R u9 Z1270 9),Z4618,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨(R u112 Z2071 112),Z6652,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2947,(R (R (R Z7548 u55 55) u82 82) u119 119),Z2947,Z2947⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3827,Z158,Z158⟩,⟨Z1312,Z4630,Z1312,Z1312⟩,⟨Z2083,Z6688,Z2083,Z2083⟩,⟨Z2965,(R Z7560 u82 82),Z2965,Z2965⟩⟩,⟨⟨Z400,Z4062,Z400,Z400⟩,⟨(R u32 Z1531 32),Z5436,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2259 48),(R Z6836 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3141,(R Z7672 u85 85),Z3141,Z3141⟩⟩,⟨⟨(R u77 (R u75 Z761 75) 77),Z4258,(R u77 (R u75 Z761 75) 77),(R u77 (R u75 Z761 75) 77)⟩,⟨(R Z1759 u114 114),Z5863,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2408 48),(R Z6987 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3357,Z7760,Z3357,Z3357⟩⟩,⟨⟨Z1099,Z4436,Z1099,Z1099⟩,⟨Z1937,(R (R Z6449 u85 85) u89 89),Z1937,Z1937⟩,⟨(R u49 Z2688 49),Z7132,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3614⟩⟩,⟨⟨⟨Z262,Z3864,Z262,Z262⟩,⟨Z1378,Z4688,Z1378,Z1378⟩,⟨Z2136,(R Z6734 u82 82),Z2136,Z2136⟩,⟨Z3006,(R (R Z7593 u55 55) u119 119),Z3006,Z3006⟩⟩,⟨⟨(R u75 Z545 75),Z4114,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1573 32),Z5492,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2306,Z6868,Z2306,Z2306⟩,⟨Z3184,(R Z7694 u89 89),Z3184,Z3184⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4296,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1819,Z6005,Z1819,Z1819⟩,⟨(R u48 Z2457 48),Z7007,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3432,Z7802,Z3432,Z3432⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z4484,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1969,(R Z6501 u89 89),Z1969,Z1969⟩,⟨(R Z2759 u50 50),Z7160,(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3651⟩⟩,⟨⟨⟨Z308,Z3885,Z308,Z308⟩,⟨(R u32 Z1425 32),Z4736,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2179,(R Z6797 u82 82),Z2179,Z2179⟩,⟨Z3066,(R (R Z7629 u55 55) u119 119),Z3066,Z3066⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4158,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1605 96),Z5738,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u77 Z2340 77),(R (R Z6947 u82 82) u85 85),(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3234,(R Z7713 u89 89),Z3234,Z3234⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4340,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1854,(R Z6124 u85 85),Z1854,Z1854⟩,⟨(R u112 Z2481 112),Z7029,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3465,Z7830,Z3465,Z3465⟩⟩,⟨⟨(R u32 Z1206 32),Z4538,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2004,Z6540,Z2004,Z2004⟩,⟨Z2878,(R (R Z7504 u82 82) u85 85),Z2878,Z2878⟩,Z3708⟩⟩,⟨⟨⟨Z353,Z4018,Z353,Z353⟩,⟨Z1466,Z5183,Z1466,Z1466⟩,⟨Z2229,Z6815,Z2229,Z2229⟩,⟨Z3100,(R Z7649 u85 85),Z3100,Z3100⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z4198,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨(R u96 Z1651 96),Z5782,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2377 112),(R (R Z6967 u55 55) u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7736,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1023,Z4386,Z1023,Z1023⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6365 u82 82),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2647,(R Z7109 u85 85),Z2647,Z2647⟩,Z3519⟩,⟨⟨(R u96 Z1244 96),Z4582,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2044 48),Z6604,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u49 Z2908 49),(R Z7525 u82 82),(R u49 Z2908 49),(R u49 Z2908 49)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3831,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1328 u10 10),Z4642,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u9 Z2090 9),Z6704,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z2973,(R Z7569 u85 85),Z2973,Z2973⟩⟩,⟨⟨Z405,Z4070,Z405,Z405⟩,⟨(R u32 Z1535 32),Z5459,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2273 112),Z6843,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3154,(R Z7679 u85 85),Z3154,Z3154⟩⟩,⟨⟨(R u77 Z765 77),Z4270,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1765,Z5869,Z1765,Z1765⟩,⟨(R u112 Z2428 112),Z6992,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3378,(R (R Z7778 u55 55) u119 119),Z3378,Z3378⟩⟩,⟨⟨Z1104,Z4444,Z1104,Z1104⟩,⟨Z1948,(R Z6456 u85 85),Z1948,Z1948⟩,⟨(R u113 Z2712 113),Z7140,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3618⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3873,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u75 Z1396 75),Z4702,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R Z2159 u10 10),Z6739,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z3020 u51 51),Z7604,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4124,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1577 32),Z5564,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2327,Z6872,Z2327,Z2327⟩,⟨Z3193,(R (R (R Z7701 u55 55) u89 89) u119 119),Z3193,Z3193⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4306,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1826,Z6024,Z1826,Z1826⟩,⟨(R u48 Z2461 48),(R (R Z7012 u55 55) u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3437,(R (R Z7808 u55 55) u119 119),Z3437,Z3437⟩⟩,⟨⟨Z1160,Z4498,Z1160,Z1160⟩,⟨Z1973,(R Z6509 u89 89),Z1973,Z1973⟩,⟨Z2776,(R (R Z7169 u55 55) u119 119),Z2776,Z2776⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3978,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1432 32),Z4741,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2183,(R Z6801 u82 82),Z2183,Z2183⟩,⟨Z3077,(R (R Z7636 u85 85) u89 89),Z3077,Z3077⟩⟩,⟨⟨(R u74 Z605 74),Z4166,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1624,Z5743,Z1624,Z1624⟩,⟨(R u48 Z2349 48),(R Z6951 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3250,(R Z7717 u89 89),Z3250,Z3250⟩⟩,⟨⟨Z991,Z4348,Z991,Z991⟩,⟨Z1860,(R (R Z6153 u55 55) u119 119),Z1860,Z1860⟩,⟨(R u49 Z2499 49),(R (R Z7083 u82 82) u85 85),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3491,Z7834,Z3491,Z3491⟩⟩,⟨⟨(R u32 Z1215 32),Z4554,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2024 u119 119),(R (R Z6556 u55 55) u119 119),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R Z2887 u119 119),(R (R (R (R Z7508 u55 55) u82 82) u85 85) u119 119),(R Z2887 u119 119),(R Z2887 u119 119)⟩,Z3718⟩⟩,⟨⟨⟨Z378,Z4028,Z378,Z378⟩,⟨Z1484,Z5307,Z1484,Z1484⟩,⟨(R u75 Z2233 75),(R Z6820 u85 85),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3105,(R Z7655 u85 85),Z3105,Z3105⟩⟩,⟨⟨(R u77 (R u74 Z703 74) 77),Z4212,(R u77 (R u74 Z703 74) 77),(R u77 (R u74 Z703 74) 77)⟩,⟨(R u96 Z1658 96),Z5787,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2387 112),(R Z6973 u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3318,Z7745,Z3318,Z3318⟩⟩,⟨⟨Z1035,Z4398,Z1035,Z1035⟩,⟨Z1905,(R Z6377 u82 82),Z1905,Z1905⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7113 u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3528⟩,⟨⟨Z1255,Z4592,Z1255,Z1255⟩,⟨(R u48 Z2050 48),Z6620,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2921 113),(R Z7534 u82 82),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨Z186,Z3852,Z186,Z186⟩,⟨(R u74 Z1349 74),Z4654,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u9 Z2102 9),(R Z6719 u85 85),(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z2991,(R Z7581 u89 89),Z2991,Z2991⟩⟩,⟨⟨(R u74 Z501 74),Z4082,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1549 96),Z5464,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2280 112),Z6856,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3158,(R (R (R Z7684 u55 55) u85 85) u119 119),Z3158,Z3158⟩⟩,⟨⟨Z777,Z4280,Z777,Z777⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5934,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2432 112),(R (R Z6997 u55 55) u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3388,Z7785,Z3388,Z3388⟩⟩,⟨⟨Z1114,Z4458,Z1114,Z1114⟩,⟨Z1954,(R Z6468 u85 85),Z1954,Z1954⟩,⟨Z2734,(R (R Z7148 u55 55) u119 119),Z2734,Z2734⟩,Z3633⟩⟩,⟨⟨⟨Z289,Z3877,Z289,Z289⟩,⟨(R u75 Z1406 75),Z4716,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u74 Z2166 74),Z6743,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3032,(R (R Z7614 u55 55) u119 119),Z3032,Z3032⟩⟩,⟨⟨Z565,Z4134,Z565,Z565⟩,⟨(R u32 Z1581 32),Z5653,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u77 Z2331 77),(R (R Z6879 u55 55) u119 119),(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3207,(R Z7705 u89 89),Z3207,Z3207⟩⟩,⟨⟨Z941,Z4318,Z941,Z941⟩,⟨Z1843,(R Z6059 u89 89),Z1843,Z1843⟩,⟨(R u48 Z2471 48),(R (R Z7018 u55 55) u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3454,(R (R Z7813 u55 55) u119 119),Z3454,Z3454⟩⟩,⟨⟨Z1191,Z4510,Z1191,Z1191⟩,⟨Z1977,(R (R (R Z6518 u55 55) u89 89) u119 119),Z1977,Z1977⟩,⟨(R Z2783 u114 114),(R Z7491 u82 82),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3672⟩⟩,⟨⟨⟨Z334,Z3990,Z334,Z334⟩,⟨(R u96 Z1446 96),Z4945,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2212 u11 11),(R Z6807 u89 89),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3082,(R (R Z7640 u85 85) u89 89),Z3082,Z3082⟩⟩,⟨⟨(R u77 Z654 77),Z4174,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u32 Z1639 32),Z5750,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2359 48),(R (R (R Z6955 u55 55) u82 82) u119 119),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3260,(R Z7726 u89 89),Z3260,Z3260⟩⟩,⟨⟨Z997,Z4362,Z997,Z997⟩,⟨Z1866,(R Z6349 u82 82),Z1866,Z1866⟩,⟨(R u113 Z2517 113),(R Z7090 u82 82),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3498,Z7847,Z3498,Z3498⟩⟩,⟨⟨(R u32 Z1221 32),Z4562,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2028 u119 119),Z6580,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2892,(R (R Z7513 u82 82) u89 89),Z2892,Z2892⟩,Z3735⟩⟩,⟨⟨⟨Z383,Z4042,Z383,Z383⟩,⟨(R u77 Z1508 77),Z5369,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2242,(R Z6826 u85 85),Z2242,Z2242⟩,⟨Z3109,(R (R (R Z7663 u55 55) u85 85) u119 119),Z3109,Z3109⟩⟩,⟨⟨(R u77 Z707 77),Z4226,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5809,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2399,(R (R (R Z6978 u55 55) u85 85) u119 119),Z2399,Z2399⟩,⟨Z3328,(R (R Z7750 u55 55) u119 119),Z3328,Z3328⟩⟩,⟨⟨(R Z1039 u82 82),Z4410,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1924,(R (R (R Z6388 u55 55) u82 82) u119 119),Z1924,Z1924⟩,⟨Z2674,(R Z7119 u89 89),Z2674,Z2674⟩,Z3564⟩,⟨⟨(R u9 Z1264 9),Z4606,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R u112 Z2065 112),(R (R Z6638 u55 55) u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2933 113),(R (R (R Z7542 u55 55) u82 82) u119 119),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3860,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1362,Z4670,Z1362,Z1362⟩,⟨Z2121,Z6724,Z2121,Z2121⟩,⟨(R Z2997 u114 114),(R Z7585 u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4098,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1559 96),Z5478,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2287 112),Z6863,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3175,(R Z7690 u89 89),Z3175,Z3175⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4288,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5977,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2436 112),Z7002,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3394,(R (R Z7793 u55 55) u119 119),Z3394,Z3394⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4474,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1962,(R Z6481 u85 85),Z1962,Z1962⟩,⟨Z2754,Z7156,Z2754,Z2754⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3881,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1418 32),Z4724,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u74 Z2172 74),(R Z6793 u82 82),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R Z3047 u115 115),Z7621,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R Z590 u11 11),Z4146,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1601 96),Z5715,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u77 Z2336 77),(R Z6890 u89 89),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3223,(R Z7709 u89 89),Z3223,Z3223⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4332,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1850,(R (R Z6088 u55 55) u119 119),Z1850,Z1850⟩,⟨(R u112 Z2475 112),(R (R Z7023 u55 55) u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3460,Z7822,Z3460,Z3460⟩⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z4522,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1992,(R Z6528 u89 89),Z1992,Z1992⟩,⟨(R Z2862 u55 55),(R Z7496 u82 82),(R Z2862 u55 55),(R Z2862 u55 55)⟩,Z3680⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4006,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1456 96),Z5158,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u75 Z2224 75),Z6811,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3092,(R Z7645 u85 85),Z3092,Z3092⟩⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),Z4186,(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨(R u96 Z1645 96),Z5774,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2363 48),Z6963,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7730 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1014,Z4374,Z1014,Z1014⟩,⟨Z1870,(R (R Z6356 u82 82) u85 85),Z1870,Z1870⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),Z7101,(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,Z3506⟩,⟨⟨(R u96 Z1236 96),Z4570,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2035 48),Z6596,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u49 Z2901 49),(R (R Z7517 u82 82) u89 89),(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z3758⟩⟩,⟨⟨⟨Z391,Z4052,Z391,Z391⟩,⟨(R u32 Z1521 32),Z5410,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2249 48),(R Z6832 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3121,(R Z7668 u85 85),Z3121,Z3121⟩⟩,⟨⟨Z724,Z4242,Z724,Z724⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5833,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2404 48),(R Z6983 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3339,Z7754,Z3339,Z3339⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4426,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1931,Z6425,Z1931,Z1931⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R (R Z7124 u55 55) u89 89) u119 119),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3589⟩,⟨⟨(R u9 Z1273 9),Z4620,(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨(R u112 Z2073 112),(R (R Z6660 u55 55) u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2956,(R Z7552 u82 82),Z2956,Z2956⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z3828,Z159,Z159⟩,⟨Z1316,Z4634,Z1316,Z1316⟩,⟨Z2084,(R (R Z6692 u55 55) u119 119),Z2084,Z2084⟩,⟨(R Z2967 u50 50),(R (R (R Z7562 u55 55) u82 82) u119 119),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z401,Z4064,Z401,Z401⟩,⟨(R u32 Z1532 32),Z5440,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2260 48),(R Z6838 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3147,(R Z7673 u85 85),Z3147,Z3147⟩⟩,⟨⟨(R u77 (R u75 Z762 75) 77),Z4260,(R u77 (R u75 Z762 75) 77),(R u77 (R u75 Z762 75) 77)⟩,⟨(R (R Z1761 u66 66) u114 114),Z5864,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2409 48),(R (R (R Z6988 u55 55) u89 89) u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3359,Z7762,Z3359,Z3359⟩⟩,⟨⟨Z1100,Z4438,Z1100,Z1100⟩,⟨Z1941,(R (R Z6450 u85 85) u89 89),Z1941,Z1941⟩,⟨(R u49 Z2698 49),(R (R Z7133 u55 55) u119 119),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3615⟩⟩,⟨⟨⟨Z263,Z3866,Z263,Z263⟩,⟨(R Z1385 u11 11),Z4690,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2138,Z6735,Z2138,Z2138⟩,⟨Z3009,Z7598,Z3009,Z3009⟩⟩,⟨⟨(R u75 Z548 75),Z4116,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1574 32),Z5506,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2312,Z6869,Z2312,Z2312⟩,⟨Z3189,(R Z7697 u89 89),Z3189,Z3189⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4298,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1820,Z6007,Z1820,Z1820⟩,⟨(R u48 Z2458 48),Z7009,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3433,(R (R Z7804 u55 55) u119 119),Z3433,Z3433⟩⟩,⟨⟨Z1148,Z4486,Z1148,Z1148⟩,⟨Z1970,(R Z6503 u89 89),Z1970,Z1970⟩,⟨Z2762,(R (R Z7163 u55 55) u119 119),Z2762,Z2762⟩,Z3656⟩⟩,⟨⟨⟨Z309,Z3886,Z309,Z309⟩,⟨(R u32 Z1426 32),Z4737,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2180 74),(R Z6798 u82 82),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3073,(R (R Z7633 u85 85) u89 89),Z3073,Z3073⟩⟩,⟨⟨(R u75 Z599 75),Z4160,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u96 Z1606 96),Z5739,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u77 Z2341 77),(R (R Z6948 u82 82) u89 89),(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨(R Z3235 u55 55),(R (R (R Z7714 u55 55) u89 89) u119 119),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4342,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1856,(R Z6125 u89 89),Z1856,Z1856⟩,⟨(R u112 Z2482 112),Z7030,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3467,Z7831,Z3467,Z3467⟩⟩,⟨⟨(R u32 Z1209 32),Z4542,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2007,Z6543,Z2007,Z2007⟩,⟨Z2879,(R (R Z7505 u82 82) u85 85),Z2879,Z2879⟩,Z3710⟩⟩,⟨⟨⟨Z354,Z4020,Z354,Z354⟩,⟨Z1473,Z5187,Z1473,Z1473⟩,⟨(R u75 Z2230 75),Z6816,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3101,(R Z7650 u85 85),Z3101,Z3101⟩⟩,⟨⟨(R Z695 u13 13),Z4202,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1652 96),Z5783,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2378 112),Z6969,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7737 u55 55) u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1024,Z4390,Z1024,Z1024⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z6372 u82 82),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2648,(R Z7110 u85 85),Z2648,Z2648⟩,Z3521⟩,⟨⟨(R u96 Z1245 96),Z4584,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2045 48),Z6608,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u49 Z2910 49),(R Z7526 u82 82),(R u49 Z2910 49),(R u49 Z2910 49)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3832,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1329,Z4644,Z1329,Z1329⟩,⟨(R u9 Z2093 9),Z6713,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z2984,(R Z7571 u85 85),Z2984,Z2984⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z4074,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u96 Z1546 96),Z5460,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2274 112),(R (R Z6844 u55 55) u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3155,(R Z7681 u85 85),Z3155,Z3155⟩⟩,⟨⟨(R u77 Z766 77),Z4274,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨Z1770,Z5872,Z1770,Z1770⟩,⟨(R u112 Z2429 112),Z6993,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3380,Z7781,Z3380,Z3380⟩⟩,⟨⟨Z1105,Z4446,Z1105,Z1105⟩,⟨Z1950,(R Z6460 u85 85),Z1950,Z1950⟩,⟨(R u113 Z2713 113),(R (R Z7141 u55 55) u119 119),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3619⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3874,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u75 Z1403 75),Z4706,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R Z2162 u10 10),Z6740,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z3023 u51 51),Z7607,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4126,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1578 32),Z5609,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u77 Z2328 77),Z6873,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3201,(R Z7702 u89 89),Z3201,Z3201⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4308,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1828,(R Z6048 u82 82),Z1828,Z1828⟩,⟨(R u48 Z2466 48),Z7013,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3439,Z7809,Z3439,Z3439⟩⟩,⟨⟨Z1162,Z4500,Z1162,Z1162⟩,⟨Z1974,(R Z6511 u89 89),Z1974,Z1974⟩,⟨Z2780,Z7170,Z2780,Z2780⟩,Z3665⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3982,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1440 96),Z4768,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2189,(R (R (R Z6802 u55 55) u82 82) u119 119),Z2189,Z2189⟩,⟨Z3078,(R (R Z7637 u85 85) u89 89),Z3078,Z3078⟩⟩,⟨⟨(R u74 Z606 74),Z4168,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1627 32),Z5744,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2350 48),(R Z6952 u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3253,(R (R (R Z7719 u55 55) u89 89) u119 119),Z3253,Z3253⟩⟩,⟨⟨Z992,Z4350,Z992,Z992⟩,⟨Z1863,(R (R Z6155 u55 55) u119 119),Z1863,Z1863⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R Z7084 u82 82) u89 89),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,⟨Z3493,(R (R Z7837 u55 55) u119 119),Z3493,Z3493⟩⟩,⟨⟨(R u32 Z1216 32),Z4556,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2025,Z6560,Z2025,Z2025⟩,⟨(R Z2888 u119 119),(R (R Z7509 u82 82) u85 85),(R Z2888 u119 119),(R Z2888 u119 119)⟩,Z3719⟩⟩,⟨⟨⟨Z379,Z4030,Z379,Z379⟩,⟨(R Z1489 u13 13),Z5308,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u75 Z2234 75),(R Z6822 u85 85),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3106,(R (R (R Z7656 u55 55) u85 85) u119 119),Z3106,Z3106⟩⟩,⟨⟨(R u77 (R u74 Z704 74) 77),Z4214,(R u77 (R u74 Z704 74) 77),(R u77 (R u74 Z704 74) 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5800,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2388 112),(R Z6974 u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3320,Z7747,Z3320,Z3320⟩⟩,⟨⟨(R Z1036 u82 82),Z4400,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R Z1920 u69 69),(R Z6380 u82 82),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2671,(R (R (R Z7114 u55 55) u85 85) u119 119),Z2671,Z2671⟩,Z3540⟩,⟨⟨(R u9 Z1257 9),Z4594,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u112 Z2058 112),Z6624,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2924 113),(R (R (R Z7535 u55 55) u82 82) u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨Z187,Z3854,Z187,Z187⟩,⟨(R u74 Z1352 74),Z4658,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2104 u33 33),(R Z6720 u89 89),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z2993 u114 114),(R Z7582 u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u74 Z504 74),Z4086,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1556 96),Z5470,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2281 112),Z6857,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3163,(R Z7686 u85 85),Z3163,Z3163⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4282,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z5938 u55 55) u119 119),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2433 112),Z6998,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3390,(R (R Z7787 u55 55) u119 119),Z3390,Z3390⟩⟩,⟨⟨Z1121,Z4462,Z1121,Z1121⟩,⟨Z1958,(R Z6476 u85 85),Z1958,Z1958⟩,⟨Z2748,Z7151,Z2748,Z2748⟩,Z3635⟩⟩,⟨⟨⟨Z293,Z3878,Z293,Z293⟩,⟨(R Z1408 u89 89),Z4718,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u74 Z2169 74),(R (R Z6744 u55 55) u119 119),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3035,Z7615,Z3035,Z3035⟩⟩,⟨⟨(R (R Z586 u10 10) u11 11),Z4136,(R (R Z586 u10 10) u11 11),(R (R Z586 u10 10) u11 11)⟩,⟨(R u32 Z1582 32),Z5712,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2333,(R (R Z6880 u55 55) u119 119),Z2333,Z2333⟩,⟨Z3208,(R Z7706 u89 89),Z3208,Z3208⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4322,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1845,Z6069,Z1845,Z1845⟩,⟨(R u112 Z2472 112),Z7020,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3455,(R (R Z7814 u55 55) u119 119),Z3455,Z3455⟩⟩,⟨⟨(R Z1195 u85 85),Z4514,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1978,(R (R (R Z6519 u55 55) u89 89) u119 119),Z1978,Z1978⟩,⟨(R Z2785 u114 114),(R Z7493 u82 82),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3674⟩⟩,⟨⟨⟨Z335,Z3994,Z335,Z335⟩,⟨(R u96 Z1450 96),Z5047,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2214 u11 11),Z6808,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3086,(R (R Z7642 u85 85) u89 89),Z3086,Z3086⟩⟩,⟨⟨(R u77 Z660 77),Z4178,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u32 Z1642 32),Z5751,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2360 48),(R Z6957 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3261 u119 119),(R (R (R Z7727 u55 55) u89 89) u119 119),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z999,Z4364,Z999,Z999⟩,⟨Z1867,(R Z6352 u82 82),Z1867,Z1867⟩,⟨(R u113 Z2518 113),(R (R (R Z7091 u55 55) u82 82) u119 119),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3500,(R (R Z7851 u55 55) u119 119),Z3500,Z3500⟩⟩,⟨⟨(R u96 Z1229 96),Z4564,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2029 u119 119),Z6584,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2893,(R (R Z7514 u82 82) u89 89),Z2893,Z2893⟩,Z3737⟩⟩,⟨⟨⟨Z385,Z4044,Z385,Z385⟩,⟨(R (R Z1514 u85 85) u89 89),Z5370,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2243 48),(R Z6829 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3111,(R Z7664 u85 85),Z3111,Z3111⟩⟩,⟨⟨(R u74 Z714 74),Z4230,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1712,Z5811,Z1712,Z1712⟩,⟨Z2401,(R Z6979 u85 85),Z2401,Z2401⟩,⟨Z3333,Z7751,Z3333,Z3333⟩⟩,⟨⟨(R Z1041 u82 82),Z4414,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1925,(R Z6396 u82 82),Z1925,Z1925⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7120 u89 89),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3566⟩,⟨⟨(R u9 Z1266 9),Z4610,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R u112 Z2067 112),(R (R Z6640 u55 55) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2936 113),(R Z7546 u82 82),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3861,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1369,Z4678,Z1369,Z1369⟩,⟨(R Z2133 u73 73),Z6725,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2999,Z7589,Z2999,Z2999⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4102,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1560 96),Z5479,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2292,Z6864,Z2292,Z2292⟩,⟨Z3179,(R Z7691 u89 89),Z3179,Z3179⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4290,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5980,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2437 112),Z7004,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3395,Z7797,Z3395,Z3395⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4476,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1966,(R Z6484 u85 85),Z1966,Z1966⟩,⟨(R Z2755 u50 50),Z7157,(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3882,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1419 32),Z4726,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2176,(R (R Z6794 u82 82) u85 85),Z2176,Z2176⟩,⟨(R Z3049 u115 115),(R (R Z7623 u55 55) u119 119),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z591 u10 10),Z4150,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1602 96),Z5716,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u77 Z2337 77),Z6894,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3224,(R Z7710 u89 89),Z3224,Z3224⟩⟩,⟨⟨Z967,Z4334,Z967,Z967⟩,⟨Z1851,Z6096,Z1851,Z1851⟩,⟨(R u112 Z2477 112),Z7025,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3462,(R (R Z7823 u55 55) u119 119),Z3462,Z3462⟩⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z4526,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R Z1998 u55 55),(R Z6532 u89 89),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R Z2864 u55 55),(R (R (R Z7497 u55 55) u82 82) u119 119),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3684⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4010,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1457 96),Z5163,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u75 Z2225 75),Z6812,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3093,(R Z7646 u85 85),Z3093,Z3093⟩⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),Z4188,(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨(R u96 Z1647 96),Z5777,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2364 48),Z6964,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7731 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1015,Z4378,Z1015,Z1015⟩,⟨Z1871,(R (R Z6357 u82 82) u89 89),Z1871,Z1871⟩,⟨Z2628,(R (R Z7103 u55 55) u119 119),Z2628,Z2628⟩,Z3510⟩,⟨⟨(R u96 Z1238 96),Z4574,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2038 48),Z6600,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u49 Z2902 49),(R (R (R (R Z7518 u55 55) u82 82) u89 89) u119 119),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z3759⟩⟩,⟨⟨⟨Z392,Z4054,Z392,Z392⟩,⟨(R u32 Z1522 32),Z5411,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2253 48),(R Z6833 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3130,(R (R (R Z7669 u55 55) u85 85) u119 119),Z3130,Z3130⟩⟩,⟨⟨(R (R Z746 u11 11) u13 13),Z4246,(R (R Z746 u11 11) u13 13),(R (R Z746 u11 11) u13 13)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5850,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2405 48),(R Z6984 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3341,(R (R Z7755 u55 55) u119 119),Z3341,Z3341⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z4430,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1932,Z6428,Z1932,Z1932⟩,⟨Z2681,(R Z7125 u89 89),Z2681,Z2681⟩,Z3591⟩,⟨⟨(R Z1276 u17 17),Z4622,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R u112 Z2074 112),(R (R Z6676 u55 55) u119 119),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2958,(R (R (R Z7553 u55 55) u82 82) u119 119),Z2958,Z2958⟩,Z3813⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34844 ok34844)
