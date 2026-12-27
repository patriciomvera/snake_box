import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s17020 : Store4 := (node (node (node (node (node (node (lf 1204359) (lf 8707556834106585333772) (lf 1204359) (lf 1204359)) (node (lf 1531963) (lf 1126029657402867748) (lf 1531963) (lf 1531963)) (lf 68727060930637) (lf 900809545872900120)) (node (node (lf 14161240211) (lf 127550328438804) (lf 14161240211) (lf 14161240211)) (node (lf 1663171) (lf 1062964968028782642) (lf 1663171) (lf 1663171)) (lf 66528440295481) (lf 981884785264377910)) (node (node (lf 270365) (lf 82470754353174) (lf 270365) (lf 270365)) (lf 113813078204559) (lf 3277079) (lf 7895990173451506008088)) (node (node (lf 3288719405) (lf 9076680874462378754074) (lf 3288719405) (lf 3288719405)) (lf 14698504347) (lf 3359067) (lf 78067875823624))) (node (node (node (lf 565285) (lf 1062926485121482764) (lf 565285) (lf 565285)) (node (lf 137451705688218) (lf 945866977925742630) (lf 137451705688218) (lf 137451705688218)) (lf 13503584177088541573166) (lf 954852741669879836)) (node (node (lf 100615985504407) (lf 135247849373716) (lf 100615985504407) (lf 100615985504407)) (node (lf 113812943986823) (lf 1107993268392411204) (lf 113812943986823) (lf 113812943986823)) (lf 13946297033705294348346) (lf 1144026466477916236)) (node (node (lf 57727112241189) (lf 1098960780235456534) (lf 57727112241189) (lf 57727112241189)) (lf 185823505596499) (lf 3211559) (lf 9371765728147973521432)) (node (node (lf 1378133375436881971) (lf 108856349081636) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 6376087639) (lf 3211625) (lf 137447140917256))) (node (node (node (lf 42333143965709) (lf 78067876003854) (lf 42333143965709) (lf 42333143965709)) (node (lf 16980091061) (lf 945863679390810154) (lf 16980091061) (lf 16980091061)) (lf 16846315731) (lf 981877088682983464)) (node (node (lf 1270064576834273307) (lf 7382384660) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 120410416455883) (lf 16980599021) (lf 6420169582758764707864)) (node (node (lf 1342130966160048171) (lf 945840589646364698) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 16443416773) (lf 3326259) (lf 134148203487252)) (node (node (lf 134153036562613) (lf 107756703334436) (lf 134153036562613) (lf 134153036562613)) (lf 1990819) (lf 3506553) (lf 129749620129800))) (node (node (node (lf 96217938927759) (lf 84665214124052) (lf 96217938927759) (lf 96217938927759)) (node (lf 12819292335) (lf 1099008059235991594) (lf 12819292335) (lf 12819292335)) (lf 69826975031351) (lf 1135002774548742190)) (node (node (lf 10537361549) (lf 1099005860212703252) (lf 10537361549) (lf 10537361549)) (lf 15906480331) (lf 1056881) (lf 6862945483724127797272)) (node (node (lf 129754989985965) (lf 1044919782924959770) (lf 129754989985965) (lf 129754989985965)) (lf 8120901705) (lf 3375433) (lf 137447141097505)) (node (node (lf 3825655861) (lf 945864778902454308) (lf 3825655861) (lf 3825655861)) (lf 1080992019110232232) (lf 734172510832263184) (lf 135247849472008)))) (node (node (node (node (lf 1335443) (lf 76969169682444) (lf 1335443) (lf 1335443)) (node (lf 34638576050203) (lf 1126034055449444388) (lf 34638576050203) (lf 34638576050203)) (lf 13429788193594314408012) (lf 981874339165716504)) (node (node (lf 3556974613) (lf 135247849357332) (lf 3556974613) (lf 3556974613)) (node (lf 117111747322053) (lf 1099008059235991602) (lf 117111747322053) (lf 117111747322053)) (lf 136905775554793) (lf 963872585778118714)) (node (node (lf 3020234789) (lf 882787994900414486) (lf 3020234789) (lf 3020234789)) (lf 5436465229) (lf 3490073) (lf 9371729699350954491928)) (node (node (lf 7583703057) (lf 9002956948562189631514) (lf 7583703057) (lf 7583703057)) (lf 138003407790235) (lf 3408225) (lf 84664140333064))) (node (node (node (lf 1677860873) (lf 1062926485121548300) (lf 1677860873) (lf 1677860873)) (node (lf 8389107771) (lf 1126015363751493670) (lf 8389107771) (lf 8389107771)) (lf 62129856946281) (lf 1134996726765027356)) (node (node (lf 7896026205551422750854) (lf 115454224187412) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8486466157489704943750) (lf 9224434997425697816650) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9372081034555501134010) (lf 1117009266760155220)) (node (node (lf 57727112241161) (lf 7305793441184017317910) (lf 57727112241161) (lf 57727112241161)) (lf 8929206032956583854226) (lf 3424553) (lf 7822320290746845429784)) (node (node (lf 1482805) (lf 134148203528228) (lf 1482805) (lf 1482805)) (lf 8523604055) (lf 3244399) (lf 84664811470856))) (node (node (node (lf 95118293082253) (lf 78072707842062) (lf 95118293082253) (lf 95118293082253)) (node (lf 1564735) (lf 1107993268392067114) (lf 1564735) (lf 1564735)) (lf 66528305913909) (lf 837764099630121004)) (node (node (lf 6862900449933387776138) (lf 1062957271447273492) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 8634058123378647646346) (lf 1139548161054703804) (lf 6641539518842936737816)) (node (node (lf 59926672416811) (lf 1098962979258662938) (lf 59926672416811) (lf 59926672416811)) (lf 65426781003847) (lf 3359035) (lf 1125984577896005658)) (node (node (lf 31339772796951) (lf 127550328553508) (lf 31339772796951) (lf 31339772796951)) (lf 16577781959) (lf 3277179) (lf 137447141048328))) (node (node (node (lf 7600842271574514024582) (lf 945840589646282772) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 17114325167) (lf 1126035154961088554) (lf 17114325167) (lf 17114325167)) (lf 1684415537855774774) (lf 918833290969448500)) (node (node (lf 34636696838159) (lf 693636808403271702) (lf 34636696838159) (lf 34636696838159)) (lf 13758931085) (lf 3416479) (lf 7895963151853741735960)) (node (node (lf 26941189349415) (lf 1125984577425588250) (lf 26941189349415) (lf 26941189349415)) (lf 52232909905995) (lf 3244363) (lf 137447141163041)) (node (node (lf 3825541145) (lf 945866977925742628) (lf 3825541145) (lf 3825541145)) (lf 7315742795) (lf 918823943845543952) (lf 76968230027276)))) (node (node (node (node (lf 172041) (lf 1062926485121433612) (lf 172041) (lf 172041)) (node (lf 67623924949019) (lf 107756703334438) (lf 67623924949019) (lf 67623924949019)) (lf 139104396091565) (lf 756694358065217564)) (node (node (lf 46732801187861) (lf 107756703236116) (lf 46732801187861) (lf 46732801187861)) (node (lf 116561655931074) (lf 7748542345840383574084) (lf 116561655931074) (lf 116561655931074)) (lf 136905708339384) (lf 1144016570873266234)) (node (node (lf 1324087980348211239) (lf 82470754369558) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 7583965261) (lf 3375389) (lf 7896017195049270280216)) (node (node (lf 16174686383) (lf 9224434971037418749978) (lf 16174686383) (lf 16174686383)) (lf 1794205) (lf 3514795) (lf 3355607048))) (node (node (node (lf 9597722763) (lf 9002893890470824935436) (lf 9597722763) (lf 9597722763)) (node (lf 8389107757) (lf 107756703334442) (lf 8389107757) (lf 8389107757)) (lf 111225898279994892218925104) (lf 878304192522305566)) (node (node (lf 1253526) (lf 134148203560980) (lf 1253526) (lf 1253526)) (node (lf 128106595147973) (lf 9076861049233799479378) (lf 128106595147973) (lf 128106595147973)) (lf 2072701) (lf 1117012565295038554)) (node (node (lf 12349472937) (lf 1107967979624972310) (lf 12349472937) (lf 12349472937)) (lf 64327135158341) (lf 3260715) (lf 9150512885654113337368)) (node (node (lf 29140480991253) (lf 107756703268900) (lf 29140480991253) (lf 29140480991253)) (lf 12987084340326780502048) (lf 3482023) (lf 2550431752))) (node (node (node (lf 918828892453707914) (lf 7305793436785970806798) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8523341883) (lf 111058056986666) (lf 8523341883) (lf 8523341883)) (lf 136905641074869) (lf 1080958479508570156)) (node (node (lf 8043618171440365453450) (lf 945866977925742612) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 59928551710789) (lf 115457138711704186634616894) (lf 7600770210677578252312)) (node (node (lf 59926403964941) (lf 891797393312628762) (lf 59926403964941) (lf 59926403964941)) (lf 135804116164807) (lf 3375425) (lf 8657453092)) (node (node (lf 34638307680295) (lf 135247849472036) (lf 34638307680295) (lf 34638307680295)) (lf 1621361844068098088) (lf 3416479) (lf 134148203528200))) (node (node (node (lf 82208726765350394861289480) (lf 1125984577425457172) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1564857) (lf 107759522054194) (lf 1564857) (lf 1564857)) (lf 9372063017957968363734) (lf 981883685752750132)) (node (node (lf 87421577519247) (lf 9076491721079005593622) (lf 87421577519247) (lf 87421577519247)) (lf 61028331806795) (lf 3547567) (lf 9297915701458217795608)) (node (node (lf 61026049810471) (lf 1062934181702942746) (lf 61026049810471) (lf 61026049810471)) (lf 50033349713947) (lf 3457357) (lf 1098986069003108385)) (node (node (lf 12416639129) (lf 1126010965704917028) (lf 12416639129) (lf 12416639129)) (lf 7449960491) (lf 734172511369134104) (lf 882782497342128140)))) (node (node (node (node (lf 303117) (lf 1062926485121449996) (lf 303117) (lf 303117)) (node (lf 138001528610971) (lf 107759522054182) (lf 138001528610971) (lf 138001528610971)) (lf 1135037413930401964) (lf 837759151358033948)) (node (node (lf 47832447049751) (lf 127550328455188) (lf 47832447049751) (lf 47832447049751)) (node (lf 179225630408775) (lf 8707809066472044118084) (lf 179225630408775) (lf 179225630408775)) (lf 69827377979451) (lf 981896879892283468)) (node (node (lf 1384489) (lf 82466727870486) (lf 1384489) (lf 1384489)) (lf 1728595) (lf 3490077) (lf 7896026202248525037592)) (node (node (lf 11879653521) (lf 9224470999834437779482) (lf 11879653521) (lf 11879653521)) (lf 2072781) (lf 3228003) (lf 127550328307720))) (node (node (node (lf 13624270987) (lf 9224434963340837355532) (lf 13624270987) (lf 13624270987)) (node (lf 12685107357) (lf 129749620244522) (lf 12685107357) (lf 12685107357)) (lf 16846332147) (lf 774711505823563816)) (node (node (lf 32437673631771) (lf 111055640870932) (lf 32437673631771) (lf 32437673631771)) (node (lf 50033081294923) (lf 1126035154961088622) (lf 50033081294923) (lf 50033081294923)) (lf 14020102025499227553852) (lf 1135043456478969976)) (node (node (lf 127555698294953) (lf 84665751076890) (lf 127555698294953) (lf 127555698294953)) (lf 12544182333624451366932) (lf 3162419) (lf 2416189460)) (node (node (lf 93089501971846011145191444) (lf 7382319140) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1892547) (lf 3277175) (lf 108856349065224))) (node (node (node (lf 43433863553039) (lf 82466727706644) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819325111) (lf 1098993765584617514) (lf 12819325111) (lf 12819325111)) (lf 2023543) (lf 810743601377476654)) (node (node (lf 85835946946058649289785356) (lf 1126010965704917012) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 12249124497688531386380) (lf 17114775742) (lf 9150296712871999160344)) (node (node (lf 90673421238059478307651596) (lf 1125984577425555482) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 5973401685) (lf 3522881) (lf 108860308766756)) (node (node (lf 34638307581975) (lf 1062957271447273508) (lf 34638307581975) (lf 34638307581975)) (lf 136905372803241) (lf 3539325) (lf 7382319112))) (node (node (node (lf 11812348046) (lf 107756703219732) (lf 11812348046) (lf 11812348046)) (node (lf 1515697) (lf 945866977925742642) (lf 1515697) (lf 1515697)) (lf 9372058511608756486326) (lf 1144013272338382900)) (node (node (lf 104464276209814) (lf 891795194289356822) (lf 104464276209814) (lf 104464276209814)) (lf 61029271330891) (lf 3293455) (lf 6862972505321892069400)) (node (node (lf 91277957943850287122169870) (lf 7453367395972985421850) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 14698569931) (lf 3277139) (lf 76968632614920)) (node (node (lf 16711622837) (lf 127550731649060) (lf 16711622837) (lf 16711622837)) (lf 16846266603) (lf 878297595049787416) (lf 693631310845132812))))) (node (node (node (node (node (lf 1335431) (lf 9224065668171392303116) (lf 1335431) (lf 1335431)) (node (lf 33539064422427) (lf 134148204118052) (lf 33539064422427) (lf 33539064422427)) (lf 68727060930605) (lf 900827138058944536)) (node (node (lf 1946361877) (lf 129749620129812) (lf 1946361877) (lf 1946361877)) (node (lf 1728707) (lf 1098993765584617522) (lf 1728707) (lf 1728707)) (lf 113643749955258445950943288) (lf 1135007172595253302)) (node (node (lf 270361) (lf 1107967979624366102) (lf 270361) (lf 270361)) (lf 113813011087502) (lf 3375385) (lf 8043564126041450856472)) (node (node (lf 7583703087) (lf 9224254827052323602458) (lf 7583703087) (lf 7583703087)) (lf 16846119067) (lf 3391835) (lf 882783596853706760))) (node (node (node (lf 10134610055) (lf 1125976880844193804) (lf 10134610055) (lf 10134610055)) (node (lf 1548349) (lf 111058056986662) (lf 1548349) (lf 1548349)) (lf 13503521126143666798638) (lf 981874339434151964)) (node (node (lf 118208171548823) (lf 3355787284) (lf 118208171548823) (lf 118208171548823)) (node (lf 8486466157489772093634) (lf 9224471022924181962820) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 13946306040904549089338) (lf 1135020366734786638)) (node (node (lf 26940786663433) (lf 1107967979624415254) (lf 26940786663433) (lf 26940786663433)) (lf 8929206034056162730178) (lf 3227943) (lf 7379535382582227583000)) (node (node (lf 168228903354419) (lf 115454224154660) (lf 168228903354419) (lf 168228903354419)) (lf 6376087631) (lf 3178861) (lf 82465788182536))) (node (node (node (lf 3020136461) (lf 882783596853886990) (lf 3020136461) (lf 3020136461)) (node (lf 12684992669) (lf 1062957271447273514) (lf 12684992669) (lf 12684992669)) (lf 2007157) (lf 1134999476013858856)) (node (node (lf 1270064576834289691) (lf 134148203626516) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 129207314800843) (lf 16980549869) (lf 7600761203478323494936)) (node (node (lf 1342130966965354539) (lf 1044919782924910618) (lf 1342130966965354539) (lf 1342130966965354539)) (lf 1761367) (lf 3375413) (lf 84671052791834)) (node (node (lf 16376070325) (lf 108856349179940) (lf 16376070325) (lf 16376070325)) (lf 1089999768120737954) (lf 3187075) (lf 7382269960))) (node (node (node (lf 113810124972175) (lf 84665750994964) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819292319) (lf 1126029657402867754) (lf 12819292319) (lf 12819292319)) (lf 1684415537923154006) (lf 819754099167117364)) (node (node (lf 12684861581) (lf 1099008059235991572) (lf 12684861581) (lf 12684861581)) (lf 13758980237) (lf 3219847) (lf 7379454317788934766616)) (node (node (lf 129754184654988) (lf 1062934181702877210) (lf 129754184654988) (lf 129754184654988)) (lf 5973286937) (lf 3424585) (lf 7382384673)) (node (node (lf 3825639465) (lf 1062958370958917668) (lf 3825639465) (lf 3825639465)) (lf 1117020816129196200) (lf 774708755769425936) (lf 107759522054152)))) (node (node (node (node (lf 1597587) (lf 882782497342259212) (lf 1597587) (lf 1597587)) (node (lf 67624193450027) (lf 1126035154961088548) (lf 67624193450027) (lf 67624193450027)) (lf 13429788193594314407980) (lf 1116982327987077144)) (node (node (lf 5704458261) (lf 137447141048340) (lf 5704458261) (lf 5704458261)) (node (lf 954875284611965122) (lf 1126029657402867762) (lf 954875284611965122) (lf 954875284611965122)) (lf 136905775456441) (lf 981886984287633466)) (node (node (lf 3557105701) (lf 891795194289373206) (lf 3557105701) (lf 3557105701)) (lf 5436465225) (lf 3522841) (lf 6715425574329711493144)) (node (node (lf 11879702701) (lf 9224317877447106904090) (lf 11879702701) (lf 11879702701)) (lf 1794261) (lf 3440993) (lf 2416082952))) (node (node (node (lf 2751602697) (lf 1098955282677383180) (lf 2751602697) (lf 2751602697)) (node (lf 4094074909) (lf 1126029657402867750) (lf 4094074909) (lf 4094074909)) (lf 62129856946257) (lf 1144003926019784732)) (node (node (lf 84628054252200188107210772) (lf 127550328487956) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1646665) (lf 1107996566927294538) (lf 1646665) (lf 1646665)) (lf 9372081034555501002938) (lf 1135023665269669972)) (node (node (lf 57727112224777) (lf 9076680872263355498518) (lf 57727112224777) (lf 57727112224777)) (lf 8929206034056095482002) (lf 3162411) (lf 8043681219631762702360)) (node (node (lf 64325255864371) (lf 135247849373732) (lf 64325255864371) (lf 64325255864371)) (lf 6376054815) (lf 3285391) (lf 84664945688584))) (node (node (node (lf 112711552868493) (lf 1125977980355772430) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228341815) (lf 1126007667169984554) (lf 4228341815) (lf 4228341815)) (lf 68727329169461) (lf 918828892922937388)) (node (node (lf 8043492070650799079562) (lf 1098986069003108372) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 8634058124478159274122) (lf 2089087) (lf 6715326495137909162008)) (node (node (lf 24741897609229) (lf 1125984577425539098) (lf 24741897609229) (lf 24741897609229)) (lf 47834326425623) (lf 3506491) (lf 2550431777)) (node (node (lf 31339772698647) (lf 129749620244516) (lf 31339772698647) (lf 31339772698647)) (lf 1908841) (lf 3342715) (lf 3355754504))) (node (node (node (lf 1187857) (lf 1062934181702746132) (lf 1187857) (lf 1187857)) (node (lf 17114325151) (lf 909834881834975282) (lf 17114325151) (lf 17114325151)) (lf 140204444672215) (lf 927840490224205876)) (node (node (lf 52228882882575) (lf 693636808537489430) (lf 52228882882575) (lf 52228882882575)) (lf 130305886822541) (lf 3449251) (lf 8043537104443686584344)) (node (node (lf 61026184060971) (lf 882790193923768346) (lf 61026184060971) (lf 61026184060971)) (lf 67626341195859) (lf 3260747) (lf 891820483057057825)) (node (node (lf 8120639529) (lf 1062960569982205988) (lf 8120639529) (lf 8120639529)) (lf 7315742763) (lf 954852740864573456) (lf 76968364245004)))) (node (node (node (node (lf 303113) (lf 76973196214284) (lf 303113) (lf 303113)) (node (lf 67623924883483) (lf 108856349179942) (lf 67623924883483) (lf 67623924883483)) (lf 132507057627309) (lf 774708756574732316)) (node (node (lf 5704687637) (lf 108856349081620) (lf 5704687637) (lf 5704687637)) (node (lf 116561924366530) (lf 909834884250943556) (lf 116561924366530) (lf 116561924366530)) (lf 136905574121656) (lf 954873083104755784)) (node (node (lf 161631296618535) (lf 1098960780235423766) (lf 161631296618535) (lf 161631296618535)) (lf 5436448785) (lf 3391773) (lf 6863008534118911098904)) (node (node (lf 11879686313) (lf 1098962979259269146) (lf 11879686313) (lf 11879686313)) (lf 1745101) (lf 3539297) (lf 107756703088648))) (node (node (node (lf 10403029131) (lf 8707773006888699510796) (lf 10403029131) (lf 10403029131)) (node (lf 8389107741) (lf 111055640870954) (lf 8389107741) (lf 8389107741)) (lf 16175169712) (lf 918823944785068062)) (node (node (lf 12349284502) (lf 135247849406484) (lf 12349284502) (lf 12349284502)) (node (lf 13490503876) (lf 1126027458379628648) (lf 13490503876) (lf 13490503876)) (lf 68727732084845) (lf 1135026963804553306)) (node (node (lf 127555698294953) (lf 1125982378402889750) (lf 127555698294953) (lf 127555698294953)) (lf 46734814781461) (lf 3309867) (lf 9371873814539030609944)) (node (node (lf 64324987412517) (lf 108856349114404) (lf 64324987412517) (lf 64324987412517)) (lf 2900074) (lf 3178869) (lf 2818867208))) (node (node (node (lf 1171471) (lf 82465788182548) (lf 1171471) (lf 1171471)) (node (lf 4228309023) (lf 1098989367538040874) (lf 4228309023) (lf 4228309023)) (lf 1135043461982863572) (lf 1116987276527599660)) (node (node (lf 8043618172539877081226) (lf 1062960569982205972) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 42336231399437) (lf 115457138711704186097745982) (lf 7822131139562495524888)) (node (node (lf 26941055082509) (lf 909811792090546202) (lf 26941055082509) (lf 26941055082509)) (lf 118211661586583) (lf 3408193) (lf 107756703219745)) (node (node (lf 30239992635415) (lf 137447141163044) (lf 30239992635415) (lf 30239992635415)) (lf 1621357445551554600) (lf 3441021) (lf 135247849373704))) (node (node (node (lf 82209907429036952849072140) (lf 2550431764) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1564849) (lf 1098986069003108402) (lf 1564849) (lf 1564849)) (lf 9372063017957968232630) (lf 1080962877555081268)) (node (node (lf 105014032031887) (lf 82465922514966) (lf 105014032031887) (lf 105014032031887)) (lf 52232104534087) (lf 3383707) (lf 9371702677753190219800)) (node (node (lf 61027123585067) (lf 1098962979258777626) (lf 61027123585067) (lf 61027123585067)) (lf 67626072694811) (lf 3359055) (lf 1098993765584617505)) (node (node (lf 16711622839) (lf 115456103563300) (lf 16711622839) (lf 16711622839)) (lf 8255266891) (lf 878288798956634136) (lf 909804095509004300)))) (node (node (node (node (lf 565261) (lf 76969169731596) (lf 565261) (lf 565261)) (node (lf 104466222637210) (lf 1098986069003108390) (lf 104466222637210) (lf 104466222637210)) (lf 69826572574799) (lf 900809546141335580)) (node (node (lf 1252030385236410391) (lf 129749620146196) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 179226167279687) (lf 9224317900536851087428) (lf 179226167279687) (lf 179226167279687)) (lf 68727732002875) (lf 1080976071694614604)) (node (node (lf 26940786663461) (lf 882787994900447254) (lf 26940786663461) (lf 26940786663461)) (lf 50033618231379) (lf 3359007) (lf 8043600154838469885976)) (node (node (lf 16174686377) (lf 2818883620) (lf 16174686377) (lf 16174686377)) (lf 1679517) (lf 3260771) (lf 7382138888))) (node (node (node (lf 13624369291) (lf 78067741655054) (lf 13624369291) (lf 13624369291)) (node (lf 16980091067) (lf 7382384682) (lf 16980091067) (lf 16980091067)) (lf 16443662547) (lf 810740302842593320)) (node (node (lf 50029859676187) (lf 115454224252948) (lf 50029859676187) (lf 50029859676187)) (lf 1486246156383649867) (lf 14020102025498824900668) (lf 1144052854756982908)) (node (node (lf 127555698294953) (lf 882790193923653658) (lf 127555698294953) (lf 127555698294953)) (lf 14295916741) (lf 3195187) (lf 8657453076)) (node (node (lf 93091568025198314593337364) (lf 134148203560996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1892515) (lf 3408249) (lf 111055640756232))) (node (node (node (lf 43433863667727) (lf 1107967979624251412) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819325103) (lf 1126015363751493674) (lf 12819325103) (lf 12819325103)) (lf 69827109511255) (lf 837765199141748782)) (node (node (lf 10478020867438799962132) (lf 1044950569250865172) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 12249124497688531337228) (lf 1056895) (lf 9371657641756916432920)) (node (node (lf 90673421238059478307602444) (lf 882790193923702810) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 5973385289) (lf 3547567) (lf 127550328438817)) (node (node (lf 65425170161703) (lf 107759522054180) (lf 65425170161703) (lf 65425170161703)) (lf 132506789159081) (lf 3359103) (lf 135247849406472))) (node (node (node (lf 11812348044) (lf 108856349065236) (lf 11812348044) (lf 11812348044)) (node (lf 104466222612656) (lf 1062960569982206002) (lf 104466222612656) (lf 104466222612656)) (lf 2039929) (lf 837769597188259894)) (node (node (lf 104464276209806) (lf 945838390623109142) (lf 104464276209806) (lf 104464276209806)) (lf 61028197556239) (lf 3408145) (lf 7379481339386699038744)) (node (node (lf 104465417232526) (lf 7748515301152875118618) (lf 104465417232526) (lf 104465417232526)) (lf 16846119123) (lf 3293523) (lf 882782497342062600)) (node (node (lf 12416524441) (lf 1126027458379579428) (lf 12416524441) (lf 12416524441)) (lf 15906726091) (lf 810737553325326360) (lf 693631311247785996))))) (node (node (node (node (node (lf 1204363) (lf 76968364376076) (lf 1204363) (lf 1204363)) (node (lf 34638576115755) (lf 135247849963556) (lf 34638576115755) (lf 34638576115755)) (lf 62129722466349) (lf 918823944382414872)) (node (node (lf 29139004497941) (lf 7382269972) (lf 29139004497941) (lf 29139004497941)) (node (lf 1613893) (lf 1126015363751493682) (lf 1613893) (lf 1613893)) (lf 113643749955258445950812216) (lf 918836589504331834)) (node (node (lf 270353) (lf 1125982378402283542) (lf 270353) (lf 270353)) (lf 13893189774) (lf 3408153) (lf 9150368770466037219352)) (node (node (lf 3288703017) (lf 9002920919765170602010) (lf 3288703017) (lf 3288703017)) (lf 138003407855819) (lf 3318163) (lf 78072707661832))) (node (node (node (lf 13355835527) (lf 882782497342373900) (lf 13355835527) (lf 13355835527)) (node (lf 4094124085) (lf 1126010965704917030) (lf 4094124085) (lf 4094124085)) (lf 13503584176538449985582) (lf 1080953531236483100)) (node (node (lf 7895918115861830975622) (lf 107756703268884) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8486430125394151096454) (lf 9002956974950468698186) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 140204713140411) (lf 981901277938794580)) (node (node (lf 57727649128487) (lf 1125982378402332694) (lf 57727649128487) (lf 57727649128487)) (lf 8043744303020015894674) (lf 3260711) (lf 7600896311467144855576)) (node (node (lf 168229171789875) (lf 127550328455204) (lf 168229171789875) (lf 168229171789875)) (lf 8523604059) (lf 3244397) (lf 82465922400264))) (node (node (node (lf 5167620109) (lf 891790796242845710) (lf 5167620109) (lf 5167620109)) (node (lf 16980091053) (lf 107759522054186) (lf 16980091053) (lf 16980091053)) (lf 68727597867093) (lf 783720904101576748)) (node (node (lf 87421711769747) (lf 137447141163028) (lf 87421711769747) (lf 87421711769747)) (lf 8043708269824413548682) (lf 16980549821) (lf 6198817661073102192664)) (node (node (lf 1342130966965370923) (lf 1062934181702828058) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 65426915254355) (lf 3391797) (lf 84669777584154)) (node (node (lf 16376103093) (lf 111055640870948) (lf 16376103093) (lf 16376103093)) (lf 16577798375) (lf 3219847) (lf 134148203511816))) (node (node (node (lf 7600770206283894702214) (lf 882790193923571732) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 17114325175) (lf 137447141654570) (lf 17114325175) (lf 17114325175)) (lf 1684415537923153974) (lf 837768497676632116)) (node (node (lf 1302559) (lf 1126029657402867732) (lf 1302559) (lf 1302559)) (lf 130305886871693) (lf 3252619) (lf 7600815246673852039192)) (node (node (lf 129754989961356) (lf 1098962979258712090) (lf 129754989961356) (lf 129754989961356)) (lf 8120901657) (lf 3457353) (lf 8657944626)) (node (node (lf 3825639449) (lf 108859033698340) (lf 3825639449) (lf 3825639449)) (lf 7449976939) (lf 810737552788455440) (lf 108859033698312)))) (node (node (node (node (lf 873787397950750854) (lf 891789696731217932) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 32439015923739) (lf 108856349114406) (lf 32439015923739) (lf 32439015923739)) (lf 13429734148749316948012) (lf 1134996726496591896)) (node (node (lf 3557007381) (lf 2818883604) (lf 3557007381) (lf 3557007381)) (node (lf 954875284611965122) (lf 1126034055449444402) (lf 954875284611965122) (lf 954875284611965122)) (lf 136905641238713) (lf 1116994973108994106)) (node (node (lf 1315079681447624741) (lf 909809593067290646) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 7583965263) (lf 3195163) (lf 7379508360984463310872)) (node (node (lf 11879702697) (lf 1044919783328120858) (lf 11879702697) (lf 11879702697)) (lf 1794253) (lf 3473761) (lf 2550300680))) (node (node (node (lf 4899086345) (lf 1125976880844259340) (lf 4899086345) (lf 4899086345)) (node (lf 8389107765) (lf 135247849963558) (lf 8389107765) (lf 8389107765)) (lf 111225898279995991998988336) (lf 810737553727979550)) (node (node (lf 84628054252200188107194376) (lf 129749620178964) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 99135164195684672269221896) (lf 1126010965705211978) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 9372081034554964132026) (lf 981902377450422358)) (node (node (lf 57728185999369) (lf 909809595483504662) (lf 57728185999369) (lf 57728185999369)) (lf 1744981) (lf 3195179) (lf 9150485864056349065240)) (node (node (lf 33538661834789) (lf 137447141064740) (lf 33538661834789) (lf 33538661834789)) (lf 8523604047) (lf 3375473) (lf 909811792090447880))) (node (node (node (lf 774704907479523466) (lf 891790796242862094) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 4228341807) (lf 1044946171204288554) (lf 4228341807) (lf 4228341807)) (lf 1675405039931916340) (lf 954857689941966892)) (node (node (lf 8043618172539944263826) (lf 1107993268392067092) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 1679437) (lf 69827243729007) (lf 6862900447727854010392)) (node (node (lf 59926403964965) (lf 84665751093274) (lf 59926403964965) (lf 59926403964965)) (lf 65426781003799) (lf 3522875) (lf 8657354788)) (node (node (lf 65424767508519) (lf 7382384676) (lf 65424767508519) (lf 65424767508519)) (lf 66527500509225) (lf 3375485) (lf 107756703236104))) (node (node (node (lf 26939175854089) (lf 1098962979258581012) (lf 26939175854089) (lf 26939175854089)) (node (lf 96718788214909369626001440) (lf 945863679390810162) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 140204444672183) (lf 954862087988478004)) (node (node (lf 86441664369572614550798358) (lf 693636808805924886) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 15906480269) (lf 3482023) (lf 8855193843688383250456)) (node (node (lf 34637770743847) (lf 909811792090644506) (lf 34637770743847) (lf 34637770743847)) (lf 52232909840411) (lf 3293515) (lf 945863679390810145)) (node (node (lf 12416639157) (lf 111058056986660) (lf 12416639157) (lf 12416639157)) (lf 8255299691) (lf 981874338628845584) (lf 76968632680460)))) (node (node (node (node (lf 565257) (lf 1098955282677268492) (lf 565257) (lf 565257)) (node (lf 94905178124558541550665754) (lf 129749620244518) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1135039063399416012) (lf 783715955829489692)) (node (node (lf 1237015) (lf 111055640772628) (lf 1237015) (lf 1237015)) (node (lf 1630279) (lf 9002920942854914785348) (lf 1630279) (lf 1630279)) (lf 2056315) (lf 1117002669690388552)) (node (node (lf 161631833489447) (lf 1107967979624382486) (lf 161631833489447) (lf 161631833489447)) (lf 7583965257) (lf 3440925) (lf 7379517368183718068248)) (node (node (lf 11879686289) (lf 1107970178648227866) (lf 11879686289) (lf 11879686289)) (lf 2072789) (lf 3162467) (lf 111055640625160))) (node (node (node (lf 13624254603) (lf 8707809035685718540300) (lf 13624254603) (lf 13624254603)) (node (lf 12685107381) (lf 115454224252970) (lf 12685107381) (lf 12685107381)) (lf 16175136944) (lf 981874339568369694)) (node (node (lf 1507481) (lf 137447141097492) (lf 1507481) (lf 1507481)) (node (lf 15570903236) (lf 1126029657402884204) (lf 15570903236) (lf 15570903236)) (lf 14020102025499227619436) (lf 1144034163059310682)) (node (node (lf 15570698409) (lf 84664945770522) (lf 15570698409) (lf 15570698409)) (lf 64327135158293) (lf 3457325) (lf 9150548914451132366872)) (node (node (lf 64324987412501) (lf 111055640805412) (lf 64324987412501) (lf 64324987412501)) (lf 1925351) (lf 3211639) (lf 3355738120))) (node (node (node (lf 25840603766799) (lf 82465922400276) (lf 25840603766799) (lf 25840603766799)) (node (lf 4228243487) (lf 1126010965704917034) (lf 4228243487) (lf 4228243487)) (lf 1135043461982863540) (lf 1135001675037114412)) (node (node (lf 1286173) (lf 111058056986644) (lf 1286173) (lf 1286173)) (lf 59928551710733) (lf 140204511772862) (lf 7895918115857467949080)) (node (node (lf 59926672416805) (lf 945840589646381082) (lf 59926672416805) (lf 59926672416805)) (lf 118211594469526) (lf 3473729) (lf 107760797122596)) (node (node (lf 65424633258023) (lf 891820483057057828) (lf 65424633258023) (lf 65424633258023)) (lf 1621361843598065704) (lf 3473789) (lf 107756703268872))) (node (node (node (lf 82209907429036952849055752) (lf 2818867220) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1548473) (lf 1107993268392067122) (lf 1548473) (lf 1548473)) (lf 9150697582724241866934) (lf 1116991674574110772)) (node (node (lf 855771350710796430) (lf 82466727821334) (lf 855771350710796430) (lf 855771350710796430)) (lf 61028197556295) (lf 3211535) (lf 6641611576436974796824)) (node (node (lf 61026049810447) (lf 1125984577425653786) (lf 61026049810447) (lf 61026049810447)) (lf 67626072629275) (lf 3195219) (lf 76967156219912)) (node (node (lf 12416622761) (lf 1098993765584617508) (lf 12416622761) (lf 12416622761)) (lf 8255266859) (lf 756694357796782104) (lf 1062926485121302540)))) (node (node (node (node (lf 303125) (lf 882782497342308364) (lf 303125) (lf 303125)) (node (lf 137451705696443) (lf 1107993268392067110) (lf 137451705696443) (lf 137451705696443)) (lf 62129856700463) (lf 918823944650850332)) (node (node (lf 1252047977422454807) (lf 7382286356) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 179226167328839) (lf 9003074065242245660740) (lf 179226167328839) (lf 179226167328839)) (lf 68727731871803) (lf 1117004868713644108)) (node (node (lf 31338833174565) (lf 909809593067323414) (lf 31338833174565) (lf 31338833174565)) (lf 185823237144659) (lf 3490079) (lf 9150404799263056248856)) (node (node (lf 16174686353) (lf 3355754532) (lf 16174686353) (lf 16174686353)) (lf 2072733) (lf 3309923) (lf 134148203380744))) (node (node (node (lf 1155085) (lf 675618011847245838) (lf 1155085) (lf 1155085)) (node (lf 12685058221) (lf 134148203626538) (lf 12685058221) (lf 12685058221)) (lf 16846348531) (lf 837761900606865448)) (node (node (lf 50031738724379) (lf 127550328553492) (lf 50031738724379) (lf 50031738724379)) (lf 1486246157188956235) (lf 139105067245805) (lf 5829873772398985314328)) (node (node (lf 32438747504683) (lf 891797393312612378) (lf 32438747504683) (lf 32438747504683)) (lf 16443416787) (lf 3277107) (lf 107756703195156)) (node (node (lf 93091568025198314593222676) (lf 135247849406500) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1990891) (lf 3424633) (lf 115454224138248))) (node (node (node (lf 1216014783430656015) (lf 84664811470868) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12819325087) (lf 1126027458379579434) (lf 12819325087) (lf 12819325087)) (lf 69827109511223) (lf 918829992434565166)) (node (node (lf 10478020867438799962124) (lf 1062964968028782612) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 13758980293) (lf 1056893) (lf 6420223625954293252120)) (node (node (lf 130304812884109) (lf 909811792090578970) (lf 130304812884109) (lf 130304812884109)) (lf 8120901717) (lf 3211591) (lf 7382269985)) (node (node (lf 65424633159703) (lf 1098986069003108388) (lf 65424633159703) (lf 65424633159703)) (lf 136904835670185) (lf 3383707) (lf 127550328553480))) (node (node (node (lf 10403111059) (lf 111055640756244) (lf 10403111059) (lf 10403111059)) (node (lf 1614019) (lf 1098989367538040882) (lf 1614019) (lf 1614019)) (lf 66528440393833) (lf 918834390481076278)) (node (node (lf 104464276177038) (lf 1044917583901655062) (lf 104464276177038) (lf 104464276177038)) (lf 61028197523471) (lf 3457297) (lf 7600842268271616311320)) (node (node (lf 12752126127) (lf 8707745992987516633114) (lf 12752126127) (lf 12752126127)) (lf 14698569883) (lf 3391829) (lf 78066667864072)) (node (node (lf 16711622825) (lf 129749754937380) (lf 16711622825) (lf 16711622825)) (lf 16846250187) (lf 837759151089598488) (lf 693631311784656908))))) (node (node (node (node (node (lf 1335435) (lf 76968632811532) (lf 1335435) (lf 1335435)) (node (lf 67624193450035) (lf 137447141654564) (lf 67624193450035) (lf 67624193450035)) (lf 68726792233005) (lf 954852741401444376)) (node (node (lf 46731190542357) (lf 134148203511828) (lf 46731190542357) (lf 46731190542357)) (node (lf 46734412161093) (lf 1099005860212703282) (lf 46734412161093) (lf 46734412161093)) (lf 113643749955257345633878072) (lf 954865386523361338)) (node (node (lf 29140078370853) (lf 82466190966806) (lf 29140078370853) (lf 29140078370853)) (lf 13893157006) (lf 3424537) (lf 9297942723055982067736)) (node (node (lf 7583703085) (lf 9224281848650087874586) (lf 7583703085) (lf 7583703085)) (lf 138003407855771) (lf 3375457) (lf 82464848642056))) (node (node (node (lf 13355901063) (lf 909804095509250060) (lf 13355901063) (lf 13355901063)) (node (lf 4094124061) (lf 1098993765584617510) (lf 4094124061) (lf 4094124061)) (lf 1974385) (lf 1116982328255512604)) (node (node (lf 7896026202252887867526) (lf 111055640805396) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8486466154191170060422) (lf 1062960570116702282) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9372081034555501134042) (lf 1080980469741125716)) (node (node (lf 31338833174537) (lf 1044917583901769750) (lf 31338833174537) (lf 31338833174537)) (lf 8929188018558074372242) (lf 3309863) (lf 7896044216647034552344)) (node (node (lf 168229171806259) (lf 7382286372) (lf 168229171806259) (lf 168229171806259)) (lf 6376087583) (lf 3211631) (lf 82466727706632))) (node (node (node (lf 42334217805837) (lf 1044913185855143950) (lf 42334217805837) (lf 42334217805837)) (node (lf 16980091037) (lf 1098986069003108394) (lf 16980091037) (lf 16980091037)) (lf 68727597867061) (lf 810742501865848876)) (node (node (lf 87421711769739) (lf 909834881834975252) (lf 87421711769739) (lf 87421711769739)) (lf 8634004080183119200394) (lf 16980484285) (lf 6420178589958019465240)) (node (node (lf 1417261) (lf 84669777608730) (lf 1417261) (lf 1417261)) (lf 65427317907539) (lf 3424565) (lf 1125984577425514522)) (node (node (lf 31339772796967) (lf 115454224252964) (lf 31339772796967) (lf 31339772796967)) (lf 15638257863) (lf 3244411) (lf 135247849357320))) (node (node (node (lf 7600842263877932630150) (lf 909811792090447892) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12819226783) (lf 1126034055449444394) (lf 12819226783) (lf 12819226783)) (lf 1684412239320891446) (lf 900818892459933748)) (node (node (lf 17044242358287) (lf 1126034055449444372) (lf 17044242358287) (lf 17044242358287)) (lf 15906480325) (lf 3285391) (lf 7822176175558769311768)) (node (node (lf 1433647) (lf 1107970178647670810) (lf 1433647) (lf 1433647)) (lf 1794139) (lf 3195211) (lf 134148203626529)) (node (node (lf 8120639541) (lf 1098987168514752548) (lf 8120639541) (lf 8120639541)) (lf 8255283307) (lf 837759150552727568) (lf 8707502790911056789516)))) (node (node (node (node (lf 106505) (lf 909804095509135372) (lf 106505) (lf 106505)) (node (lf 67623924949035) (lf 7382319142) (lf 67623924949035) (lf 67623924949035)) (lf 13429788191944845393964) (lf 734173611149213724)) (node (node (lf 5704491029) (lf 3355754516) (lf 5704491029) (lf 5704491029)) (node (lf 112163609419970) (lf 891820485741428804) (lf 112163609419970) (lf 112163609419970)) (lf 136905708437688) (lf 1135009371618508858)) (node (node (lf 30239724216359) (lf 1062931982679588886) (lf 30239724216359) (lf 30239724216359)) (lf 5436448841) (lf 3293467) (lf 7600869289869380583448)) (node (node (lf 11879702673) (lf 9003074042152501477402) (lf 11879702673) (lf 11879702673)) (lf 2072795) (lf 3490145) (lf 2818736136))) (node (node (node (lf 40134926082057) (lf 8707745985290935238668) (lf 40134926082057) (lf 40134926082057)) (node (lf 4094009373) (lf 137447141654566) (lf 4094009373) (lf 4094009373)) (lf 111225898279995991730552880) (lf 837759151492251678)) (node (node (lf 12349284502) (lf 7382319124) (lf 12349284502) (lf 12349284502)) (node (lf 99135754527527676485861384) (lf 9003074072938827055186) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 9298289549712696230074) (lf 1135024764781297750)) (node (node (lf 89464347826477860678565896) (lf 9224281846451064619030) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 48933972369477) (lf 3244331) (lf 9371846792941266337816)) (node (node (lf 64325524299827) (lf 3355787300) (lf 64325524299827) (lf 64325524299827)) (lf 8523603999) (lf 3457393) (lf 84669777526792))) (node (node (node (lf 918820095555379338) (lf 78072707956750) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 4228341791) (lf 1062960569982205994) (lf 4228341791) (lf 4228341791)) (lf 139104933028053) (lf 981879287706239020)) (node (node (lf 8043618172539944263818) (lf 1126007667169984532) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 59928820162635) (lf 69826975227967) (lf 7379409281792660979736)) (node (node (lf 59927477723179) (lf 882790193923670042) (lf 59927477723179) (lf 59927477723179)) (lf 103367511432038939215151126) (lf 3350935) (lf 3355738145)) (node (node (lf 65424767508503) (lf 134148203626532) (lf 65424767508503) (lf 65424767508503)) (lf 1621361844068098120) (lf 3391869) (lf 127550328455176))) (node (node (node (lf 44531361898505) (lf 1107970178647539732) (lf 44531361898505) (lf 44531361898505)) (node (lf 1564861) (lf 1062957271447273522) (lf 1564861) (lf 1564861)) (lf 136905775308983) (lf 963869287243235380)) (node (node (lf 86441664369572614550765582) (lf 693636813369327638) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1695823) (lf 3514795) (lf 9150341748868272947224)) (node (node (lf 25841409253391) (lf 945840589646479386) (lf 25841409253391) (lf 25841409253391)) (lf 67626072694859) (lf 3391821) (lf 107759522054177)) (node (node (lf 12416639145) (lf 1098989367538040868) (lf 12416639145) (lf 12416639145)) (lf 7449960523) (lf 1116982327450206224) (lf 76969169551372)))) (node (node (node (node (lf 172045) (lf 1125976880844144652) (lf 172045) (lf 172045)) (node (lf 138001394393243) (lf 945863679390810150) (lf 138001394393243) (lf 138001394393243)) (lf 1135039063399415980) (lf 810737553593761820)) (node (node (lf 30238650343447) (lf 115454224154644) (lf 30238650343447) (lf 30238650343447)) (node (lf 1468220762757857351) (lf 9224281871739832057924) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 69827377979483) (lf 954875282128011340)) (node (node (lf 161631833538599) (lf 1125982378402299926) (lf 161631833538599) (lf 161631833538599)) (lf 7583965201) (lf 3473693) (lf 7600878297068635340824)) (node (node (lf 16174686381) (lf 1125984577426145306) (lf 16174686381) (lf 16174686381)) (lf 1745053) (lf 3195235) (lf 115454224007176))) (node (node (node (lf 10403045515) (lf 9003074034455920082956) (lf 10403045515) (lf 10403045515)) (node (lf 12685107373) (lf 127550328553514) (lf 12685107373) (lf 12685107373)) (lf 132506990739632) (lf 1134996726899245086)) (node (node (lf 1269787) (lf 107756703334420) (lf 1269787) (lf 1269787)) (node (lf 1663051) (lf 1126034055449444462) (lf 1663051) (lf 1663051)) (lf 14020102025499227619388) (lf 1135039058432458864)) (node (node (lf 15570763945) (lf 84665214205978) (lf 15570763945) (lf 15570763945)) (lf 64327135043605) (lf 3359023) (lf 2550407176)) (node (node (lf 64324987297813) (lf 115454224187428) (lf 64324987297813) (lf 64324987297813)) (lf 1990887) (lf 3252619) (lf 107756703219720))) (node (node (node (lf 43432789811215) (lf 82466190835732) (lf 43432789811215) (lf 43432789811215)) (node (lf 8523341855) (lf 1062964968028782634) (lf 8523341855) (lf 8523341855)) (lf 1135041812513849524) (lf 1144008874291871788)) (node (node (lf 15944730714125) (lf 1098989367538040852) (lf 15944730714125) (lf 15944730714125)) (lf 59928551661581) (lf 17114808510) (lf 8043492068447412797464)) (node (node (lf 59926403915789) (lf 84669777625114) (lf 59926403915789) (lf 59926403915789)) (lf 135254360342678) (lf 3506497) (lf 108856349065249)) (node (node (lf 65424633258007) (lf 945863679390810148) (lf 65424633258007) (lf 65424633258007)) (lf 136905372803273) (lf 3506557) (lf 127550328487944))) (node (node (node (lf 96766755192972) (lf 3355738132) (lf 96766755192972) (lf 96766755192972)) (node (lf 1548465) (lf 1126007667169984562) (lf 1548465) (lf 1548465)) (lf 9372063017957162926262) (lf 1135006073083625524)) (node (node (lf 87421510402190) (lf 882787994900398102) (lf 87421510402190) (lf 87421510402190)) (lf 43435743043599) (lf 3244303) (lf 6715398552731947221016)) (node (node (lf 61026049777679) (lf 7305793443383040573466) (lf 61026049777679) (lf 61026049777679)) (lf 12765696389844702937114) (lf 3227987) (lf 76968229961736)) (node (node (lf 12416622745) (lf 1126015363751493668) (lf 12416622745) (lf 12416622745)) (lf 7181262891) (lf 878294296514854936) (lf 1098955282677137420)))) (node (node (node (node (lf 565269) (lf 909804095509184524) (lf 565269) (lf 565269)) (node (lf 137451571470490) (lf 108859033698342) (lf 137451571470490) (lf 137451571470490)) (lf 69826438094895) (lf 927831143905607708)) (node (node (lf 1252047979033067543) (lf 134148203528212) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 118211393167559) (lf 1098986069003452484) (lf 118211393167559) (lf 118211393167559)) (lf 69827243499579) (lf 1135019267223158860)) (node (node (lf 22542605918217) (lf 82470754402326) (lf 22542605918217) (lf 22542605918217)) (lf 185823505580115) (lf 3178789) (lf 9297978751853001097240)) (node (node (lf 32439284441139) (lf 107756703236132) (lf 32439284441139) (lf 32439284441139)) (lf 1135026967093543068) (lf 3342691) (lf 135247849226248))) (node (node (node (lf 24740957921293) (lf 7231799294908138962958) (lf 24740957921293) (lf 24740957921293)) (node (lf 12685058205) (lf 137447141163050) (lf 12685058205) (lf 12685058205)) (lf 16577880275) (lf 954855490918711336)) (node (node (lf 1270046982769180699) (lf 129749620244500) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 1486246157188972619) (lf 16980599029) (lf 6198808653873847435288)) (node (node (lf 1342104577880981547) (lf 909811792090529818) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 134704470319301) (lf 3309875) (lf 115454224113684)) (node (node (lf 12617973941) (lf 137447141097508) (lf 12617973941) (lf 12617973941)) (lf 1925283) (lf 3449251) (lf 127550328438792))) (node (node (node (lf 1216014783430770703) (lf 84664945688596) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 17114325179) (lf 129749754937386) (lf 17114325179) (lf 17114325179)) (lf 66528440148023) (lf 954858789453594670)) (node (node (lf 10478020867438799912972) (lf 1098993765584617492) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 112713566560397) (lf 1056889) (lf 6715371531134182948888)) (node (node (lf 103365905588364) (lf 945840589646413850) (lf 103365905588364) (lf 103365905588364)) (lf 5973385241) (lf 3293511) (lf 108860308766758)) (node (node (lf 1515577) (lf 1107993268392067108) (lf 1515577) (lf 1515577)) (lf 1117024664621465800) (lf 3539327) (lf 7382384648))) (node (node (node (lf 14161207443) (lf 115454224138260) (lf 14161207443) (lf 14161207443)) (node (lf 1630403) (lf 1126010965704917042) (lf 1630403) (lf 1630403)) (lf 66528440295513) (lf 954863187500105782)) (node (node (lf 270367) (lf 1062931982679572502) (lf 270367) (lf 270367)) (lf 100949364644900102929432590) (lf 3211543) (lf 7822203197156533583896)) (node (node (lf 104465417232526) (lf 9002893898167406329882) (lf 104465417232526) (lf 104465417232526)) (lf 16846119115) (lf 3359063) (lf 78067741605896)) (node (node (lf 16711622809) (lf 1099008059235991588) (lf 16711622809) (lf 16711622809)) (lf 1941613) (lf 878304192119652376) (lf 7453178237092054122508))))))
set_option maxRecDepth 524288 in
private def p17020 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1bbc376806b87ae10d2005c00b013a004400a800f002621743f4806b006616f4027827904ea2cd202cc05900ae1b1a005c00b018a027404a8029005601ac0298011001e004c05986c500aa1b743f4801300222174019804f02fe096c1c680cc82ff16f40c5817e8017002c28681e184de06fa067c4eb09c503360678005019904e613e85468017080c05780c50052041403580530022005400780130272001400582590a1a096c13080cf0afa015c0f082c1009e151c3f8450d84b2004c007801100d604e42c780530a190786361870f0e4a078438b457d8d7a1b2c36681e10d9114360c9817e84b3004c0078015002201ac05782030272163c0058005018a0254014805309d6138c28685f50fe209642be45f580d604e4002804f00a602540628203015e002c009800f002a00442c7802909d6138c59b850d8326004400a800f0a1a1fc413d82370afb151c067450d8326013c28680cf05830b04182450d846e09ea275c05900ae2cba09cc13909d5096612c87ef0392074c3f544eb84060314008800f00261434275454787160e3414944eb80d6032427584f3846e064c13d42a184d2096c13082a089c71b4402a86fc88e7154c13643a187662b1c0a043558852108a181c18d02fd080e04e8011002621720e4c6cb00aa1bda0bdc27d0521031604a80530742031207ec4d101b32d2c13640c784f209c40bd40c589c6025401680290056014c07e826701b2072437185f50dba016437280f7018a031c101428d872e0e6c070828d0fe1080e1018306839303f409cc2730261036607e826b04c6097412484e3013a00a4015806d020a004400781390d7e1bcc37086df09b6089c06c85110a2613cc27485490aa609b40e48215093e1264375838f0de104e607e826f037e04e209dc3dd027504e607e826b04ce098c12e827309c60254016802900da041403580530022005400780130a8e0a8409c80f7053e0d540408302854315f4397413981ca04e2101c27f0542003209cc13907ba11cc10182b1060d080e014802b00220054448820311990c0e360803300761fc418182b102711b06068838d009e1fa22a3c105168e1be43608b4503c307842a340fd812a014c07e4477847e06fa239c473076e11da2dec0330099163e00284ea89e313c42c9457d89b61c54386819f0e45143601987e889d701343f444e3812a014c05783a184e203f2088cb0909fd03d627585bc817f2ccc06c409d812a00a4015806d00de04140298011002a004c05b80e7022215f413880f5167a1af436281f503de07f436486cb0db2137c0cf80bf0a1a138c27f809d06730e441cb86d70da6092e1d08338833f092c0cf457d8222039c0148011002a004c05789f10d7a17cc1cb839b052621e219cc35906360ec419c85890ba215f2277c4ef0b1e0ec236dc25b0d9a092413082690d961b6c5a6c4db033d2d2e2a88b498bba176a5a1c5c509fd27c605b809500a603da0dcc9f706e227c20cfc22503c2067c1368b4303712d1e37b80590e2d2d1637a80590e1d1b0636080590d852d0e2a285d10aa52d06108881a967f08445184b3d812a02c259dc3f908312ce61ee8492815f025405745478456151a59bc27304de2cd60b082eb10f1151e0cf8547037104460888011002621ca1e1c3f907851be639280590df12cce28c826d09de155a598c25904352cbe05986c68aeb15d427f45318b5614c2596c3f705762b96572814296570fac0a14b298ad215da2d1c2330b4513de02f85230b6e13da39dc5dd0a91080e0ee820289cb13dc272852302250a8e13f82a28b47137413680df0aa615fe2e885128a4b138421784e784da16bc2d885548223044407380290056139c0e982028a031374270840a89cf00444514203813614042738525022904fe2db85c6822300ac0b78b290222080c09f452d8bba15fa0ecc5dd0ae5072e2e185a2822300ac01480e702de04440ec81cb03a601b4008800f020a037c28984e90aa61cec136413f8a5a04fa594c02b0052039c0b7811103b2072c0e9806d020a0044007822f01be144c274855304da004439d4b27961e044a592c5970765151e2a384eb0a2a037a088c111013614942d585008abf16142af4ad18b3213945684b2387ee0afc572814489eb171427a4b2186a6009c0544b039606045a2aec55d0aeb17142ba45698b6e15a258fc33116292c7614082df05252c6e29784e50aee0c7a58cc1a5161a0c7a58bc5850af52c561d9831f0b3615e62d5857896270ac41ef4b11841a2bba587c3b30a4217142cb4b0d8af6161429f4b0b82ee045a584c5c50a752c1e0908114960b0754577c3b315de069a581c52109c614ec0d341a18342045c580cac10a752bfe0ea81a695fb166c1d94afb95ee2be657783b295ef06cc0d24af5958a15a2579c1b515e30ecc0d28aef8b362bb62d5853c95d72b240a140318062019a574c2cd15bd2b860188ae095cf0ecc17a859d15c60afa572c53315c716142b64adf95be0af2296c52d09c614840894ae1804a0032561c17115862af255dc3f115752b7e566856895bb2b4c2b34adb841a069a56cc02300192b5e018800c95ab165c569c5c50ab92b462978142959f16dc2974acd89ca2b2e2cc83b295772aec564c3b3158f14bc562c5b70b312b0e08b852d158317142904abf85ea0a7255ec17107e2051255dc1710289) (q (ReplayFast.packedGroup 6 0xd7c19c418389c2060a101c4dd0405031626f80c48473040411c448789be121a241c4df0905037608080dc81b7040406d40df8202037a268c4db09a1134e26d84d280e30414038448589be121203ac10500e910c62708430815b040c05640ab820602aa25bc4dd096d12ee26e84ba896b137425a44b989ba12e228ec5910a3915062a785408a1f161428745518b6215c229ac5b10a6915362df85628a9317442c145478ba215ba2a2c5dd0b01150e2db85a48a6f17142d0452f8b8616ca1d9c59d07650ec62c683b08a53162c1d845218b120ec228fc587076109b62ab826c89ff155413644f184fa2b5a076c0ff01d90ace14082b2858308b41604073820a01ca147c27d051d0b1e14082c6852709f4149432785060c9a192c28306490c8e141832288bf0fdc15e428b84fa0a2a153c27f054d0a9613f82a486530a0c194432b85060caa165c28105950b1614082c485930a0416443d58b7e14a218ac4b1095d06ee13683b109e21562086c10d0376271400e88b88377146c4f6410d89fe04344e5801d117d043608689c7003a22ea086c10d037605341d041bb8e9e1d441d9859d0b3216142db856d0af614bc0a081450292053c02c81db039a09b42a885590bba156c2a48593042a0dc419082bd068e0d1416783b0821b05b40b789cd029a0ecc2cb859d0b3216542e285850b6e170c29085a10b6a15b42bd852f0a3e050c29b81cd021e0434010801d002622f4112831506420da41b882150a9a15242ad85dd0bbe150c0dd847d07a2118c27084d2862b0d1c1a4834508be0f541e88315055a15842ee85730a920bfc10a853d86e20afa29bcb07022a047c3ee453185560a62292c55104d9146e0ea850a8a3309b42ad85588a27069c0a2850d8a6214f227fc1d50a1627cc1d985970b8a14840ea8b0509fe04f408b44ff960a083410081d5076616642db852f0b3a16142bd856d0b2e171427f850b0282059c0b78849128e14341b3806b12020d3404f831d01162212286c321057e0d34177844f120103c647c893d00d701f4078806a8a170ecc2cb859b0b8a16ac290853d022a042c0d143e787e60fd41f38a4e889f00dc227450987662b142d4450782ee05d450645038bba14da27ec1b3021913e62c284f889db16ac2dc44eb8b561722274c3ef15cd01b61d9806d0a3d139e2db85a889c7128c56685c6884b0fb426685b70b52109222ec07d15b1116e5878114889f008c0788068885f17142d3442d8b3e0eca1dcc3b9051d0f7626d85030a1617742ad85db0b02164c269837705e20ec219cc101010e07a4056430789c210ba0c1c1830859080e11984b881df0a1c18782da80b703fc184805b0762080c07743038202089c05e80da8583137422584ba856700d416242a982da1492019c081006501ce0c4831700e50a8611c829109750a7e11984bb01b60a462eb828d8b221462134c4e70861033e08080ad019e036a130c233096e02bc242425983ce04041b28085015506f608181bc849701f4019c0330019091e2df8506847f17042c88508847308cc06f40c5888e0312101c1c10b0d072627684fc8383177428d41bd815a033c06f419f8a7605fe2e285b48277084457740fd863a2c340d140eb95aa0eca074c3b304022b42069c3b315ea0aea067c5130ba21412066c4ed0b5d031e2d88564818b08b425d40af8b7602762e885ce80df15fc2dd406d8b861652035c03701a50166587811680af074c5814055810200dc006402d87b2124a015c193026100a613f82a8801700b4014802b00de04140088015018a002c0358b3d00aa1b1437180570dca033404e405580a6031c0f78b3d00a601640e484e300da015404c86fb060e1c02036cb3d00b2138c0fe81050d9e1b6426f83970da617cc10183910daa092c36b406b801603140168029005601bc0828011002a01b405786c500aa015c36e86e50dc601ac04ec3970dce17dc1c8809d0dd6092c374406b89be01ac377409d853e05fc159406b89c21bb40c8806a80db002c062809d005a00a4036806f020a014c0088015001e004c05780cf0d9e015407480eb0df604ec11f818d04f609a412d82610e5e1c8c38a819f0e5a11741cb872906ba03f41c8872a833f180c0cf828d052221920cfc23f08a2070209dc2a10605033e0058477019d03f626d849f076213445a48586819f004c00a801100de01b401480c5001602bc082805304b203a40758057019e06341ee813b05820c1c19c80fd0e321cd426f819f0e4e08e412d827a81fb026438e81bd04f609a412d87210e26116c07e83910e3506f60f384df0446091c136871f0aa6111c2748545037904ee0c683390e2e113c09d873109be067c392823904f5113e134825b0e662d3439243dd8e1e0c1c38880990e160ce613083028583063409d40cf80aa025406786f500aa041402982c10e0a137c183870107220e5c381824b0dfd03f60f384df01f90c1e14f8306858301542fc80eb01d204141ee8b390406124415a84430e02116404c813903921c0c236870909b6092c37f844f05821c1a12cc013002a0044037806d0052031400580af020a014c36482590db60c0a12cc095020a096406742c1845a125c26884b70bb617742e642598be6080c36a82590db2137c19c425987ba04da07ec225093e03f2101c29f05660e5c0bfc39b0525033613c84df09c2) (ReplayFast.packedGroup 6 0x2b415e840f06ce0dc42588229021a132c069846903aa073410a873b00421dbc29240d381160ecc57180ad05762b2c2a1814d081a0c341778acf028608040a0817102de140402d831906860d2401081d9151e03ac1e38028815b05340458acb159e05040b8801300b60b443f1408b80b6125404589a70e961d344cf82d101a62c941d98acb05f20bc40bf8ae3162e2b3c2a181bb11e60d3418e832f066214a427780f50bae02b4214841b08d2118c0e78486815b1034204814f096d022e02d814d01160ecc5658ae3159e150c0a083b705a21632045c0211431016e02d8111011602b409380c701e305c459283b315822b8c15d82f50a9603c2093c0ad02e20d241a6812701e30ecc5658ae3159e0aec15e814505f60d9c1b8820101e221120b5c429164a0ecc565842f15c62b3c2a18421057a051420484cb06ce0804258810c824f0d243ac8757068e0d140b887b902472c945658b2715822b3c0918141029e049a056c0ad02e22c941d98acb085e05fc5718b17159e150c2a981450402031c15d82bd05de0bec1b3812d0852106c23481dd0b3a01ac0b3c3c705620a92096c409084212c4265810d895a0ef4255406b928623f40358846818f05c45658acf02820ecc58b8b25085e10142ca8422815b12541a6834302e22c945658ac1085e2b3c0a081450292053c05683c705620ab4151859d05de094a056c347068a02b4270842908561d6c17f40ad8842118408b408b8222125406389e506920ecc58b832106922c94569829d05ee21241d98b170aa6251c177829b15962b3c0bf8ac116861d741b381671202077404f811708d2119c08a831d06be022c017816d03d602b2063c11106322c9456080c7004a009c424859b1201031e1d98ae3021a031a088c319092a053459283b315962b4c0bf8b17159e150c0a0814302e205b40b4812d002605ac075855307961f9414d829d05560c2c1798111081a103c18382290b5a2d2439d84d3042a0754234416b829a004c0968acb159e05040b883490fc904b60a68acb159e05040b8816f025a00940098784825b0ecc571831901d604361e382b1054a0bbc08882ba81d705345658acf028205c4063c3ff056e1254086405b80b6031c4d3851f025a26840758abe825b0094013884111e61ec417d8175164a13d4005805c818f05340638b2515962b4c5678141025a0ed42ad412d86920d3450f85071216008c42640c7804a0f745658013159e1e040ba814080b7016c4d380c713420d2417a8b2507662b4c5718557052d031e02d89a7059e0a5414283b3018e26941e383b8818f269c1d98ae306d22c5c5658543159e2c9421785370e9a1d2c2148173062a05ac0968149029e0aec17880c686d30da417c82be862b11fc1e7835b06390b3e14a874d0e960a141a18345069a0d1c47982ad134a2c941d98acb0a6e10bc5718acf0a8604b40dd42ad878e165a096c42902d605cc0a4814f025906ee15d82bd05de0bec1b383711082059c49a417382e6133c210416b8852050c0a0840b081a09340b58229025b0b3c063c1bb0762120406383cf07a204b4156405b80b62c94569855b062a0ed655f8554862b0d242aa405b80b60ed42cf8314852f0bd414b405b80b60c521dcc2b1054a0bbc2c24315829a2b2c56781410a860ecc571855b062a0ede15d841d08190c561d98b170b0d016e0a6827d06920d141a683470b420edc1dd83b31596143c5718acf0a86050418a83b9143e242c283884d08ba016c50943b9829a2b2c56781430a862c9429b83b90ab50c560a6831487730f1c0a68347068a125416682cf002614043e78737085214841dc840b013a0aac11484b708fa0f3a2d0c3490aaa167e1a68343029a00a42ad82ef07662b2c5718acf057e050c0a0836706e208040ba859f0b4201ac00987a48b43004c3d5459f80261e022cec025004e20f217fc2ff022d15c6013857083b30d241a2834d068e07640128027107d166e0b7854b83ba045a28fc349069a268401388f28a270754289451d8eaa1d4c292425387662b8c15f8371164a0ecc27a8ac115c6017c08b82bf04a607540ee8369042a03b428e854a824f0b3c17f8117022a05b409381ba85ff076c0e681ba83b321443b589290a3e076417f82bf06ce0dc403589768b33004c3c1459785620a9a2cac2b90641034e16880d28b2705ec1c9828e8b0b2b8c58b82bb059a1614145458f8b1e16463d88015133d163e010858d80261f322c5c2ab065a05ea18ac31506ce0af218ac143081e080418a4589859a0cb41494587859a1614149444d88fa11322aec55d06391616196831c8b070dc456f4219842e08622c0c1b50345086610c827a8afb16ec04e84b68af70ba41494573910a00443e145718f46005447b456f9382007c43b456d86620cd443c456593ba0ccc443456393aa007c43d456186e20a9415382ef06860afc5948552889f0dc42a98b2908bd0eb621c84bf095d095623e8b2502fe119a056c3ad0159016e4a8875f06e2083415e82bf0186051412a805a82cf113c0358167040205122adc3dd134d156656e82ba88bb00dc22e455785760aac088c2cd051d024e049808b0346044404f424b84fe092a2aac01d1125154e1b883208497009c12543dd803a22721d6c3ad07b902fe08080be84c3137413042a182020a8214fc101053d153e08085a28673))) (q (q (ReplayFast.packedGroup 6 0x642a24553836e2a22292c5250971151600b88788a8714fc00d8017119114fe417801f0fe914de00d801f0fd10d0e19983428a630ccc19888e28a5306cc0d888b08a4b17342a2837686870cc4458411586862c0408a40c38186143c29f446f836a11ba02bc16f00ad1476010851c8a3f06c4456451d803a22da289c3eb029a083457545099496260c1068a76822b048408a4507841a050a280c85300fa217208ac1d3022913e6480807d128d13d62a085ca89db0074009879489cf004442944d3866e2aba267c01d0f2d12b600887bc8957004c010801d0f251206009878684cf099c07c40eb81d61664421447f847a0582237c20d034911a61b8820d163111961b882bc813f15d404f446387160e4c164434383660d0a214c36f07e62c521dbc38d059503ae01080ea865f0fa41db429787de0a5a0c4c3e5065d0416082818881170f9404543b1806a10a20a0c3e902810a8611982a0853f08c41d8413789ba0a7a09ac13704f204d2205c035081502860f880a0805b07f4016431784d61352134c27904ee06fa0c4c189062e09a222fc03505910c2e1f8830a87f710fc1a8832a85cb0fec01a82e50591113e1b78ade868f0ebc1a3442b8afa121a15fc171057d10a616f813905910a5e17a817b05260aac1668559052d10861c683ac883b15b42b2441b847a06fa207c3f9087212f4257440d82c6192a205c2df05890f861e382b107c11026298828e87bb117c1fb8ae482cb08cc25b416382c609dc0b242bb87de0aea1e9c373063d0b1e01c8301058d0f4615a82a6879f09ac07d41918322105a063c36f018d0ee60b3882686330fd418c43b588de0a921d9c1fd16710ec602384070743037414884b8814302840594369833a01ea1aac2eb051d08861c68393065101e6028804f032a01e210fc20f0426218a0e2c21f04de08820e1c1c504ea070a1a6c20f15e10d2619a8b14868f095c269408b964a14dc045405b87d2016a039c0dd00e6072428b43458252044a1a1c1d303450cbe284835480d72c3c585405f828a01ac02f4321806a003214ec55d05390c661078aee862b11942768afc861b2be40d14285850a0084167430b82e20e82156c3f105590bfe0fd80b482830bec0ba814085ef0aac1f0414195962b3c2b484e702810bce0c7807a85770bd415d42f1803e215215fc20d0a250ab60b88b2682ff0274239414182fe050210aca71003e23020f5c8c100221f7a078c387010203c20eec1d7034d00ce141803280ab0a0c02a406981f201a20ecc7cb002a28420b5c1d50345059e16a82d1104904b6198889e8247253c00f885e81b30364269405b825a000417f812300b62b2c1d98b25159e15a4273855f1582059c15f81d9028205fc17d816b108a008c4d0854b11f105ae0b5854b0b3907660b88175134205ae012884082cf268c0b8830c825b05ac0918acb0ad204b417f816705760bd42b14167824605ac1d9855f159615a4096831505fe0b440b382bf13a905fe15d8405084505ae0918afd15da2c945608acb09ce15a4567812d062a0bfc0b5814102fe0aec22f82f506ce2684185808100fe0bdc10a417f880a108c17a89a1022e07544e1416b82460ecc2af8acb0ad204b418a82ff02e226840ec82be82cf020403f82f2825b0c5417f812315962c9456785690a86139c560817f02ce05ac15d845f06ce07ac0a28201025a106c2c8832f01e20d0c1a9846903ba075447a41eb82e216420b5c16702462c94560831505fe0b444cf81eb02e20bc42a588f682cf048c5928ac1159615a417f8321055a0aec0b582ef02ce269408b81d513910ab61908b2515820c5417f8319055a0cbe040807f0a960852156c31506760ab218cc1231596139c1908acf0282101421182fb062a0bfc42081d906310c860918acb0ad20c5422082ff02e205d442081d90632117c1b3830686330b5440284f106760a6a129cacb076615a4129431585fe016c4d182ff00b6048c0b88b2515820c3608b81d5138d0c2e220830786760ca215fc2f5057e0d9c0788343157d0bfe0918acb029a2b3c0a0817102910be6565856905ea0ecc129c55f04a50bc61a982f085ef24f44e181d715b50bce49d88f7039e2702178c37b01e10b3e1678015002221e2167c7b7003e1e2a156c44106f60ca2152c1f3091d0a8e28681a485371104004829585260e3419442538aae0a62114c20d15fd07ae040807f127623dc0f589c0842b23a447a81d5162107ae0ee8b1083b3020403f81d91269076e0eb8aee83b323cc4ce81cf83ae2c42091c1230ae5073619f817a83770cec14941738f8a0044443414f8f6200444394149802600743c641238026048a093c1fd091d048e00e879a822300743be410d867e0a4a078c441065503ae00a877e81a721ec00887b8818f0afc056cb29063d022e21483d280d713e4299405b818e016c04580ad092a034c0b8816b00d6113c59283b3159610bc0bf8ae3159e150c15e82bb028205141b38149029e080409684e1083611a40ea81db039a085439d851d0a4a007c39c406b869a0d0c0b883b3159603c45718acf0ae20af415d814506ce0dc417782fb040200a41e3806a818f022c02d80ad01a6031c16887530eaa05c41a2834702461eda069c9db003e2212056c08b00b612540a68b2507662b2c0bf8ae3159e150c0a081430a0205c40b681690402) (ReplayFast.packedGroup 6 0x298a2dcc04708fe037c047868689b308d40fa806f078213640e14477878207d403781c308a607e423b44df829a083c40444b5903a206c1688211103e0e043fd42078416081c40d4487902e05344114045808a192a23fc8391052083c410445183ee25121e6c0bd047a0cc415ac58312bd09064c8894b029a25a211ec0bd133225941078972847326144c4836f133107d60e1838f073201bc1ce8241012e130c25f81f5037d07de0fb81570296258a0fbc801029a1fea0fac00700a20efc164829307820024194827103ee087406881f50c9e182435286990c46021c02387f30fea089e16887f083eb0a4c2d68021037107b601f80410c95025e0e1809707320e742618226812f08f403783c109b1020e1df809702c501be1df8393072a020c01e806f02c608f404bc415032e057a041c239071616f42dd8397072a0e4c1df800708c616fc0e18419082a110c228841b047a065c13881df03ea07dc0f6815f009e020c31186290be2184431385c106ca12d42e980f5090e0f2c1e682b50c35020e221837708fe1ae4041809688ff110c04182a086ef002400180070c12183411984bb0bae0a3406e80b7017a086c2d94239872e0e4c1ff85b9044f11fc0b141bd8d621ae411c828d0bae080c24a849d043a1a3204bc1010782002400383bf09be0d9404b869f0d66190c0de8495095e086c05b80cb06ee170c35141bd8d660024003821d01a21a3c0dc8599044e047c0de40978012001c1198239037a145414682470bae02ac1018095092a087406880f90b8a1a0404b86348b8b125424e81b90b32047c31e45c380c60c121bbc3a306120dda2e0c495093a087430c45bf872e0e4c2df847f800e013c23f80508b7f16ec29f45bd8012060c0e145bb8682070a037c39300de192c1cb80450c2516e603783950caa0e4c32583bf083216de20086510b6b09a4219406f80de070a2a1c4f70296293c1698a4289ef276416989ea8857052c531406f80de114427b83bf072a0e4c20c8007072e1016028854280df09a422884f708860efc1ca83930832001c1cb80510b3a08bc215869f0d72011c20286b7086e0f2c2da8235037e09c40ef81f70436183405b836501ba01bc24345b587160e5435983930d3e0cf41cb83bf000e118c00483ad01a21a3c2d680bd05a21ffa215c393072a0e5c2ce822f04d20cf42288443077e106400380510716118c004840708061a6434e869b086e0f2c2158235075a034434281b9093a02f40ab8802885706fc13881df03ee18141b2842b092a127410e86848b3b18a4203861c89ef0f041a082930732114a1f2c0e709ed02a605283e5015101ae1f6806a86570e2c19544238986115a141c28308820f0a1f3c42307ce16741f48a548b07262c107896e80bf05bc02f4549832e10d229ec3ef0b050f960f880b4833f0f940cf44e587de14f202ec4e500b91486158817a899313241c781828333066403d4263842603de1078938814f098c05380f686ef0ae4290854906ed16ce2fe85ff001916c6121815e8b5f18bc318800c815f02bc24345758aea1db439f83370ee515d62ba873d066a1dc22bac33106661d020c1c33d0ae905660c38535019a05640b881828547083415185068b5b16b42d7837106e62a5a2d7ca9b06ea2a422d6c98312f60dbc4bc41b98372252c4a0836f127d06e60dc837506e627a22ccc599145225541ba8a208b3316641b9836f12a516662cc89588b5704b450b8a1b066a2242096c5ab025a225a2d5c3370666289a03bc19d00ed161e21d8001052915d621d83288ae30ccc326425d838a087412e80ca8a8b08d40df447b933600744464467866215d2232c16f02ee28ea082c4e10209067e0cf858685431374150442387d611920cfc3e90ae1006e00d8544807700ec0cf405982e20fc402c438984fe2b82163c039058d044e211811285ef12f459d411395a62b0414c82f70225068e1068aba833f0ff41c4410388ae114c0d4847b0346067c23340ff927a01f447c409b81fe040c04d43e387c6066c21945a9803e228a275c01f115d12c60da887489432bb427581a5096212822d3c37114a913d600f8856894713d425142f782320bda26cc1bf03f2114a135c26b09b116461f885908b4b118c22b4427833204ca211c4270845168e25384af04be086a2aec20d0ab9168625e8456857f0fc415f455d83aa15722c3c587149d167e52a83ed14a116762ce83f307de2ad22cecaa907da2a9a232c3f507ee2aa2056c371015a11922cdc1750289156e0e9855a883f107c251455b841e156a2ccc3711449165e2cb83f307da24b22cbc92f07de24ca2cac3f107ee24b223fc19508fd16465928ac102e2152a03cc39700f111d61fe82ca876f241403e894a858f0c041db82c6857b0dd415e426588ea0994238449188ae114c0fc84908a730ff42b444b1896214e22c6c20d042226fa29cc1a908ad14be10681d31585113629c852f0899161e1f88aa68b0b039c106817507e2017a2bec1b5061915d619b88a887cb0fa41f241a78186069a2b8c3ef07ee297a1c4c389059115a61bf85688adb083455e43e587d60f922b4c2e305911596587856383a62c2a2aec16f1605156e0b88b0284cb099426b41f383e6124a2acc559010201fc4744559928201f447d455791ee01f449d43e587ca29422aac50d15ed14de01085368a8b)) (q (ReplayFast.packedGroup 6 0x1c1df889f10be115c1c9838b08320344021c237010500fe1e083bf00de07d40e1845303f2010c09e803e808b190c09b8610807f010c1c6847700c2025404c803f093a188c02282110426035c451404580860e340378095013200fc24e86a508ee188c03080070012014c0688045078208840e18443056a025c1ff82e7026e0ccc4ad814b1275025e01e80ec807f026423b8043071a01140298061012a025c064803d000e002406883c104421a2c30c803f0bce02e405582e101db11440fb8151126d02ae0dc814b015502e634580090006001c1df837506e6035c05d85af079e018c16588d0813311dc021838d008a014c0308095012e0324003800901a20f041108003077e026405c868b0c3200fc06b80bb0bce16bc1e788b500c6052c16581b881730114003800908ee010c1c6805301a2018404c80b9003226fa064c0070012034431586b50d2202f424e8098812f025423b8043071a014c04b8499092e1a2a04bc045012a08c426e8061000e002423b8043071a014c06883c1044207d403781c308a607e42218097096e17342ec8b4901320324345861901ae22d40a8814b03720b8450040c9807a0f0422983bf04a202e423d8761147e26fc52d815302ae032428c83af0c46047420b803f0c8217b41ec8426819309441e083a5017a134431081d50636040a05cc14b041a274a04ac061000e002423b8043071a014c068804503ea18a434786b3017a025435d849f013325a40a5894a812b07d403786ab00860e343598007001211dc02980d1078208843478629017a0ad418d86af0386114c0fc846b03c21352030c007001211dc021838d00a6034402283c1044207d403781c308a6018431486ab0d1e1acc11780bd01ba0ad404c851106d60c6c24f81c10d5e1aec235835709aa0c5c04a824901da18da030c47700860e34029806f0172018434386a5017a127404c40b9800e002423b8043071a014c06880450782088430c8623093a026406482ed05c606e405c85a714b502e6106814d15150266003800908ee010c1c6805301a2011412082ed10050186022823100860e341e081f500de070c22981f902aa01840df826f01f2127424c86350d6a093c05c84d501ba11ac23685110d5a1a040e083ab013203b207cc3c103ea01bc0e1845303f2055403081bf04de0114118847700860e34029868b0c5e125c1d380bb0d22037426a851108b211ac236852d0d1219ec18d809906b20d3a055c95d06de257a030c155008a08c4003800908ee010c1c6805301a20f0411081f500de070c22981f90886000c13481bf04de03e404a817900c20b8c09880ab0a0a15fc06e80df03520602055c1a5093a18240558640835302f410882130c12021c45141a58012000c003868b0b6618f42e2833880c308c40048003000e069428a828d048e175c25d813107fe018406185b30c7a02ae043835f03d202aa0d2c0090006001c06e80df0186060604385b282f30f040fa806f0386114c0fc80b48187030c5a04155808a08c40e1844302ca175c146808f01bd03260648822808b010c1c684770386110c0fa80970caa184c327823302aa01140298649017a127406e829102c9014e004800700a505560fa8043078201bc0e1845303f20efc09ec545084101160048007008a1924029c23504b9011632786130012001c10080bd093a034400c894a808711dc04b80430c26011402940f394de0b4c53d4053812e07d4021865508ee184c11984d90c9201bc32583bf0832001c028839f0526070c2218053092a05942eb828d01ba16dc1a34053846611fc02980c9016e0e0406e828d0bae12dc10783b88193030c416820d1005030e109820f0ff9014e25a8822808713641df809703ea1064003847700a201bc1cf8293008618a434f868f008e014c03b838106fe01842438213096901de03b814d103a0b4440f407790160b44407406183ee1fe2029c47f068e0e0c228404389b20efc04b81f50832001c23b8051034a1874342805300c2010c23f406180a613640d2868508ee18740d4806f03ea070c2218007012e01441df8419073e0d9c061823109ba0f04229800908061a6c03081ed02ae05442f489af137e067403b8211086e24dc24480c901e61352030c685090e137c3428487040e18740808009000e11ec403881b02aa08440fb80dd01920a3418b826d08da071c33e405389b2069434284770c3a06a403781f50386110c003809700a20efc20c839f06ce030c24a837b06fe0e0c0b285cd0a06014c20185b50d35014e22880b90c660f3c029834703da17a4030865d027a06041268a4f14ae14f40bc43479052083441041a5877e025c0fa8419000e11dc028806f073e0a4c20381a506fe150c29f41a58386110c20381a900de07d423b8007012e01441df8419073e0d9c26c80c309960a4c2dc83470c32011c4148821034a0fd4251434788fe150c1c084510422084c51c40c384620f041df84a9068e039421584070976175c14685b9018618ac348804708fd030e20382310932186402380dd1052030c0d245b9875e20e4023861888571a143508499075e121c0ab8151137d0ebe23f842b14010d1e004800701920d1c30e86850d4218cc24c80b904810d1e0048007019208c42038451097617342eb8b49051a16e4315860f0c320ebc1288499068e13445158a8b057e) (ReplayFast.packedGroup 6 0x3d645f81b311c502661ca839905260efc003838f05920f0400483290132130c04e80e5043e02ac343868b04722194198886881cb23140d988e68157087c345837506e6234204ec1b1036e024453e8a8d12e60dd4352409980e206c40488a8b12e20256109868680e321ac46988e506ea087c3454053872a0e64149803f00120efc003838f05920f04194866d0ce2014c0688665017a017c2d680638b060f3419984c310d5017e25f84c1131e25f419b886a80a700fc1ca866d00120f041c783290732001c11d80db097e13040b080510c8e052c3fa8837066a20d2021c03f0012001c1df80530132118c1c9838b0156080402186770c2e18ec33486710466040408d811d023e025404e81c501b602dc065823701ca1064028864707ce052c41980dd0572145c02f866b039201c43f380630bc9027601f867709ba0f041df8495094e12e412f85d90a3205b40be8658812b00fc30b827304ee036c037c21b016e01ba021c0ab01320e2c1c983bf00a6010c08d811d0242041c04a84190caa184c32584dd045a040407a825f013a09dc06d821b092a02dc25c85d70bb20a3428c80dd02da0104322818f0bc503d6327865507820efc32b84a7092e071454580b7036206cc09b409d845a097c219817d0ca219141888171055102561e08009000e0efc11b808301b600f40278495094e065412f816104f6086c20a80b7019602540d881b3035a027406e82a10a2a03d421a826b08b2122c24186b8813b0efc20a86290972174c07a843504d6116424584830c4d025604a862909ba08b425c809d02fa18540b8816d0ec611ca04ac10104560374146857f0bae080c0be866102e205b43b2847280870f041df86430c2208b404a8043017208dc06d8495094e12e412f85d704360a3405b80dc81b70024003825c8173001c1df841900a220a2021c03d0296010c31c40ab81320e2c029803f0782002400383bf095e0344055863b0c86184431e8641017a12744ba8095836206cc04a40ab800e00241c580d1077e0f042578393007e046c08e80ab0832014405c81070caa184c324864f01f202f424e81b112e902e63328647029611fa055c11d02360e2c01f80ab021619dc30b86650466036c10280b881f3001c004838b01a20efc1e084af044a02e4106820f10e102e6003800901a20efc1e084af01da02e426e80db0c46127425c876902fd036e26e810108e602742bf82030426036a05cc6290d66040405e83030e862cca055c3930716046c08e80b9000e002406883bf078212bc231803f015619dc314868f0d6606c40db80bd12da25d411e836f067a25ba055c11d0236001c004838b01a200fc26e80bf020208cc05586650ce202f424e820312ea176410285188157137408e811b036206dc25d85d90a3205b407680ab0cb503b6104820b12e902fe0038009071603441df8463007e185c30c8623036206dc24e8a7f12ea2a341b8833d150902e61df83c1095e00fc124826f010600f405c80bf09ba03b430b86190c4608b40d881b7093a1da40bf84ba81db137401f8101046611cc04e857f0976080c06e81b70426199205fc0070012034401f86770c521a3c359822b0362040405e87431666037205cc007001203441df83c1095e00fc05c86770c521a3c359822b017a02fc3a4820f0e8502e6003800901a200fc26e854f0c2e1864311822d093a12e42ec85190ed208343a3409980a600fc04c801d017218fc33681070366035e18588c0819f2cc410d867f04b6043c32f40b9803a026401f8009078202e445f80c9116e0cc445d832906fa0dec0e288c5043e1a3c225866481930b9c14940b9803a026401f83c108ae014c00383bf036619dc30b863b09ba08cc222811b023a047c33a80b90cc60ed4152846d0cde19e41ac80c9016e08343328b31038a129c1c68139046e106420240c9820200fc06d80cf051a17ec13680a104ae18b205cc11d0236074400c854e8133014c01f8099017218ec30880910c7d02e601f811b023a02e4064867701221aaa064c101007e137411984bb0bb21464124816d0192035c0d881d1040a068206bc3c108ae0efc544817d01560642064c6590122197a05cc11d023600fc1e084570c2e18a43108107045a06c426e82c10c261d9c2ec8519049205b430a80ab831605f204cc03f0782115c02988c3012a047c3ce40958c86184402282a1016e083401e814b0c7a18e411b821b04e6057a037c03f0cd219dc1198495042e0a7c10186470bae020c146803d01b9014e00e805280c300fc1e0845705260e7c1be85aa80a700fc0298061012a01bc44740958782115c44f406f80c2226c00383bf065a118c1c98419028e227c44a833d07ee225c28383711635018644d83bf013210644478147007e08340d980610cca00f40214053807e0f040048007077e014c037809502c60264041823701560e2c25780d112b2253410781b30cc902ae221803f05260e7c42f888f11220df40d9812d0cd90266221803f078200241c9822105ce16ac44781b30cd9025601f83bf0fd6052c32386550366112c50a864d07261062037c89b007a001c1768051028e223c030c03f036619dc30b823301be0a342eb8203041e0fd42aa814280a7001c44d805305da01440a3803f0782002400383bf113e217c22b84630716225406883f701d1014e01f83c10012)))) (q (q (q (ReplayFast.packedGroup 6 0x2400383bf005603541cb839b07220e7422b829306520b2402184150832065c0a385b1007a0124070805f0cda19c403a8085013a0ccc46b837110d9027654a837112fd02165418aa513120fdc151407580560e6c01f80d5072e0e441ce83c108ae0efc0218419028e10540cb85b1007a0124070805f0cd21794189829300120ca433685ab0cee111433a802d0c76046c08f812100ea13ec2a380ef05b6199c198833707ae236a02fc3bf000e0b241e0800906520a4c02f81b7036622ec45b88b910c60dc419886a480bf0efc00382c907820024194806300da017c54181b111bd017e1b8805e80db21b40d8897280c7235c0d88a7c80bf1acc35286990bda08b425d83130baa154416c82db07ee0ccc461886d0a0e0834029c5330a1e0302021c02b07820e5c01f839d08ae03d4015839b07220f041cb800906520a4c01f839d08ae19b402181030a62134a021ca99153a0cd4464402b808600ac029819301660582029c03f00c601b433680090782017c0298457005619dc021864702960214110809d155e20dc47183330af62a7204ec66d088a19d41d9817b02060cdc19a8a98810b001c1498051105e20dc19b87f480db00ac02f8053007e018c33b823307260e2c338806d00de191c0a58085051a175c1018495092e036c33c826f09ad021600e80de80db19c433b83c10012001c1df8665095e034405e849d132100ae031805f00a6010c01f83c1077e00ac1c9838b082a10640cd806f00da11540fe83d9026501be1e083bf046e036c253825f00dd01b601f806300be014c1df802b0726010c20c8147071619c400384630cee04641e080090cca12bc06880bd093a08f44c3897507ee01b427e402b80be014c01f80630cee010c1e083bf08ae0324336809d032600ac0af808504de09d409980a3082a19a401683db0cea199c0be8445050e196450d8171153d028e01f83c1001208841c682e100e100ae01f866d0782115c33b83bf007a0bb420a802b005a028a04ec03f00c619b41e0805f00a6115c33b8043077e105c323809d005a052c051c5fb0cea021c22282a0810b064c042409d85fe010a042c23702bd01c633883c10012001c1df8665095e03441e685ac80c7017c0298043007e0f040048007077e018c0388415082e0e4c1c682ed05c2064c0af8457046e02bc25780d1013901c6004803f00be014c0218007077e028c07a846307260e2c1a0808500a2064c0b08237075a034400e8070810b02140d888c911a61fd40a582d3081900ae0fd800700560142057c3c10012001c1df8415082e0e4c110838d05da0b840c9815f046e12bc06880e5043e02ac34786870d16112c11c40859052052c079840c80c7010c0cd80630086066c098805f015e014c306808503ca00fc02183c103de07f434186b908aa0d9407a80b91186227c0e981d504b208fc24240b9810a0efc0d98449111e1aac1c98419028e035a057c0430336017c029803f07820efc05783cb026610dc138827503fa07ec22a80bf018a111c22586a907260e2c20c80b9037903161508137118600f40a580b7041a057c10d8648817f0efc0db80850122181c1c9838b08320ddc05cc03d010502be021819b00be014c01f83c1015e04cc0fe8455017206c40db8a86817323840d988bc815f1374021819b00be08ac029803f07b20f6c0578695017e02e42ea85d70aa20a34062869d0726028c35484130122194c0a580de818b0a341158101061e13bc06282d901ba03bc1b686a907161ac2062c03d008206642f740b98456001c1df82c1040612ec35484950366118c1c9838b051e1a74358849d0d1a036c11b841901e602e205fc04306c6018c30540af815e0d841b2860100c707ec098405f808600fc30b806300be18a405f83cb07b20f6c313861b06c202ba05fc135008502be0f380c5088e02ba031c03f0c2e010c1e08009000e0efc02f862900c6105420b839304420e3417082ed0326115c310862302be112c11b84af01a2186411c849d041a2a32031c03f0c2e017c02180a30726018c13b80b384ea04c2051c3c108ae03d2031c6250c3a0c4401f861700be18a411680430782001c1df80f50886115c22a84bb071607f42ea8063095e129c12f84f304f60144309818d029618540ac881880c70e2c1df800708c6002406d80d1017e01c202fc03f0c2e0f040048007077e0e3c1ca839906520b243118621052603e402f80f5098a036c06885ad00e206c41998a8080bf0e541cc829300120e3c31183bf000e0b241e08329098e036c06880210b59010e01f83c10012001c1df8043071e0e541cc832905920a4c02986170c42184430e862301f2041c0f18613048a036c06886190b32089408d812100be028c31284e1020a018c2f080cd032a13fc0b084c30ae9028e12284110133065c0b04063862210c202fc20501d9014e1ca8399052600fc00483c1071e0ca400383bb013219b4338805304e609dc13c8063097e130402f821b094a032c33c8103010e17ec05980a10146198c337847908c20c6c5584103919214c446e405f871e00fc33883950cda0e641498009000e034433280bd00bd018e1c7803f0ce20e543368399052600241df800705920f0419480db01a219942d680bd00c502661c780f9013208ec06d4099801203e41c7800701a2026207cc4bf098203d607a81b10aa5) (ReplayFast.packedGroup 6 0x6c401f83c10a52115c1a080211149018e0318031000606c401583ff0732011405f87ec80c700c400181b1000e0efc0318399071e0b2445340638062000c0d8803f0782001c1df88a708c6115c294403180060f040188399007e0e4c22b839b071a00ac1f5814d03660024003851300da03445648201165500c6015814d000606c40d983ff007e0f04018804500c60254149845711960b44051836707ba0834107806d07060392051c02b000606cc1e083ff008a00fc22b82930362232c1688009073e0ca434c80e111be0dc4036409580c600ac1ff8031008a0f0400383bf07160e5c028804f032a058411b84af0042001c00483970716034415b8003036202541a0833d119e02ac4324095800e00241cb838b01a20adc00181b10366025419d88e7015601b204acaa3017225fa031c02b07fe00c40228003036206cc1e08007077e02541c5839708c60144027819502c208dc2578063000e00241cb838b01a20efc231833d10ce02ac46c409580560ffc0188045000606c40d9803f07820efc22b88d708be0e04289806c806300ac0a68003036206cc1ff803f0782058c20680310caa1004328809501460a4c22b87f705ae232a051c3ff02c60e5c30983bf000e118c3f981ed06d2178a04ac02b07fe058c0a6840d000606c40188655035a06cc01f80bf05a202541c583970c9e184c06f828d0bae059424a820f092e192432b825f09ad02561e0829308ae20c2018c02b000e0efc1c7839505920a4c01880bf044d00c63f982d7118d000e01583ff000e0efc0018031012a0e641c78395073a01141648163146622e40a680ac8063000c01583ff007e0f040518399072600c422b866d029a191c0b182e305d229ac45c833714f9028e001802b07fe00fc00383bf01460e3c02282c902c628cc0a68646814700fc334800300560ffc1e086770802101c3398647032e058c0b08243046e02bc1c5813908ae19b400e88b9116e230c059837909660cc4542400380560ffc01f80a3000600c433480c105aa191c40d8407008a19da018c03f078200241108399072628d422b866d147a0cd44514003814600ac1ff803f07820024001814d0c8e058c06082cd071a08841cc839b0726012c17480af08ae19b410082370b562cac59681610a6614ac177818b15c6072c0188659065e119442740c187fe058c01f83c10cd201141688677080219cc0cb8161048608dc057838b0272115c33688b714e60cd42598a6d06f629da057c6650c2e19dc1e08009000e0efc33880d1095e02f424e8974814700ac1ff80af014602fc40d814d081a059c1498341105606dc3f740bf87fe055c16a840c814702bc01583ff008a028a05cc37501710116003839d00a2013c1228044815f0e64051c01d014502b632680910c25025605181b700560ffc01f83c1001202541c9822108ae2a0c51e8a7d029a0b741718a7302c615c204ac0a3036e00ac1ff803f0782002400383bf015a02bc0278051032a058411b809508ae0cf42d2838b14f228cc25780d114fe25b41b980b984261a2a04ac1b7000e0efc51e8a7d08c62c7405982c914e62a341bc8381150601b41998094815f00fc1e083bf072e0e4422b845f14f902b605181b700560ffc01f83c1000e0efc0568457068216945198a6b104e053416b840c815b00ac1ff8007077e28f453e882b029a118c206829305ae29ca051c03f0782028c22b802b07fe228c461814d015a112c32681630af602ba059c007077e15a2056c03f0782115c46183ff00121aac32a81630af622dc19888bb04420ca434f837905a222e2051c02b000e0efc231838b014622e401088b7067602b445d84b306de1aca051c0a3015a02be01088b6815b0d0446140a387160efc01583c10886228c0a683eb01ca03a42574075809e01160ca81608057028c1c58397072a0e4c1df800708c60cb4015804308f600fc1e0800900ea105420c8197015e06c40d98529114e11541a0833d114a22a40568083007a02cc1b8836f10c222d4068821903fa12340228121115502ce31182a10d6502b60048007077e08dc0ae83ad01a21fb445a886105a60fcc05640af877e028c1ca83930056010c03a84190716001c231832d0782228c51981b7147a0cf451a8429147e12bc11b83bf01460e2c1e083950056001c2318a33008606dc51e833d146a0cb401f8429147e12bc253825f08aa0e4c20c8415032e0e5c23d827b03fa07fc24680bf146e048430840a38056010c03a809d0a5228f40db88a2813b00fc1e0842280eb147c51c4043807e01d433683c1001202740218457098612fc1cc84c5115a13241498a570666290a04ec03f00ea19b41e08009013a0ca414a837b06fa071433280a3066e218445a82111145028e5188a4b0422256a04ec03f00ea19b404280c914ae0cd4456408588ce290419a88a480eb00fc00383bf07260e541cb838b0cd2185c024806f0c8e106402880471041012633886170cee0f040048007077e199425780d1017a12744b4404387820024530804314b2088402f8329072e012202fca3d007e0dec1be81c514ce25941088664809300fc30b83c10012001c1df839507161064338806f0cca12bc068823c8087298401f83c1000e0efc021846307260e541cb838b14a6106430b867106de01bc2578a66808700fc33680c90686291a015c03f0782)) (q (ReplayFast.packedGroup 6 0x193c345804700ee114406185b8805b010c001803f0782115c03a802d110e00bc02080ad009601bc2bd80c902c5012e021803f001201d41e08457000600b4443802f0122017c194837d06f607140388618808300bc016803f00120f0422b8003077e051c02089ff08320324110806e8083010c01f800900ea0f0422b8003005a221c017809100be05442ce8815044215ec037402f808600fc03a83c108ae000c0168887011a1882016c03f00ea0f0422b804300060214020803d0af601bc3558621045a028c1cf809505c600ac05580b701ba145c29a804b01b608dc326802d0d4e100c0c3815a805b0f0401f84570006021403a80410af601bc02186ab088e1aa40518095073e0b8c015804b01b609d424983cb046e19341168621007a02ac05b80dd0a2a0f5401683d70c7e1a4c0f18185025e00bc05a86068097010c0018085007e01d41e08457008215ec03786ab045a188401e80ab016e037414685d7014602541cf82e300560bb404b805f000e125410b84b900961a9c04c804d033a10ca025c03d0806193402581610bd6062c039816f0cbd02ae001808500ea010c051809500820e7c171802b05da00fc04b83c108ae15ec03786ab00be0efc0dc84a704be086c13b82370c9a10cc0be86a70cbe100c0b889fc814700fc00180850782115c020857b00de010c02f836701461a1c055807106fe02bc4e389c513820fdc58f40af836a083442e40ab8006021401f83c108ae01042bd806f01461a1c1c6869700be010c1c18381015602bc0da820f111502be4e289cb05a22702055c0430006021401f80750782115c020857b00de1aac1168621007a02dc06e828d0bae028c343836700be0ffc101849b041e271c1a488768147001c042804100ea0e34028803f012e000c1e084570af601bc02186ab088e1aa43108101045a137401e805f077e08dc0188415005a18fc0f180cf016e0e0c06e821d051a092412d826d02d2197a04bc043000626740da8872810b017c021800307820024194837d06f60714038868f08961a1a020c03f00ea025c1e0845700060efc051838d027201bc3108697010a010420a83690bd5028e02f803f00ea025c1e08457073e028c04282e70035021604b805f0086000c0b1864d010a05440da89ca8147010c001844b00de18a4173809102c6021432a40958d66112c3524075878200fc22b804300060e6c1498075138227740da887880eb0f04004839106520e6c149803f08ae000c04a806f0d2e1a9416980750143025c40a4075877e001c1c8839b0592000c1e080e301c201d204bc04300061fa40da8808812b0efc003839107360b241e0803f08ae021e021800300c327144f781b510f9017e1e0803f08ae010c0018049935e12c44dd4043800600fc00383bf010e0184021804907360e441cb866905260b244d882d1136901260438061008600fc33b80030782012422b866d137621d42598335012a26fc4db829b136101260438061007e0e2c02f8048812b021c0308003007e0f04196833708ae26ea043c003007e0f040048007077e0e641c78395073a0a4c1648671065219b403784bf098a018e0dc80db01a10186001803f0782002403084570cda018c1cd839105260ca403740758b4606e2031c03f00c219b41e084570006018c03a808702720dec037408780c2018c03a8495007e002430b866d0782115c33b8003000e19c4194839f00de0b9c17481630c8e021404385fb012a032c31680bb012e1fe204ac003007e028405a866303be07fc33a844506ba09844d481d5139d021644181510fd101d601f80090cda0f0422b86770006071403a86710652036c13780851116282419a89f6810b00fc24b84d70cf101d6001813906fa01ba031c03f00c219b41e0845700061994031813900de0dec1be807184c601b2037c41d13ae27d419b887e80db274c2c6894a80c700fc33286170cee000c1e08009000e0efc33880d1095e02f424e894a80c3000c01f83c10012001c1df838b072e017c33280af01a212bc106820f1295017e01f83970c2e0e4c1c58677077e017c1ff806f0831017e01f83970c2e0e4c3348003000e00c43238051080e011c4084031800e058c11b807480570f040048007077e034425781b8800700fc1e08009000e0efc01583ff000600c4031805f029a191c0b1806107160e4c1cb804f032a058411b866501a212bc106820f003a21c2030c02b07fe00c401f806300be05343238163007a19dc1e0800908ae19b42bd80610cd20e34110839b00960b8c2d586170bca08cc038823702c209cc0c581970436196433980b702de01ca030c02b07fe00c401f806300be053432381630af619b41e08457007a19dc00182cd080219cc0cb843702c20f2c1118243046e185c332820d041e037428a828d0a9a175c0b284450cea00b41eb863b0cce0a1c1ad830f055e047c030894e80c700c401583ff007e001c1df8399071e0e54022866905920a4c0b1864702ae01da02fc47b006200ac1ff803f0782002433b805f0cd208841c984570cda018c22280850cea0ba40bd83b302c618ec323811f02ae1de2031c01d1161017e01f80310cee00ac1ff83c10802101c3398647032e10dc0b08243046e01241c5813908ae19b40318343050e199c1eb8675088a017c52c4063948e12cc042837b149500c603180310006) (ReplayFast.packedGroup 6 0x1be256887e801f017c0378089001e21ec28081131109003e02f806f023e022400782850216275408989da801f003c07f80f709f1003e1b880d50126003c07d82f50ace15ac56985790532162c18f400f8796003c4fe80671406023419a84691371027e00883cb017a1f0c3e083ef00ce0d243e24093879602dc4f289e307de019c1a489e6811301bc142811f00be022443d8879110a0d2c07a408983a6017c044834b13ca017c02c89b28113024c07e831d0112027a037c11f00be21fc4f0801f13ae045c2ac89f300de14cc2b680d8822f017c43f801f13ae278408f81d313e601bc293811702e20362093c0bb10ed047e02f887700be02ea08ec01d0901019e1fc80668237074c2854103806e003202fc05f00260074081879a801b09fc012800c82330f1c08c410382060ab208cc2b10ac102b600980ac82270dc427440fb85ea1392054c02706a6001c05480b581f602d2087c8af01570bec05540d587d2035202fc01300bd039617e817701c9038621e83c901c1042e1428556821323fc29789fc820b0afc481400f801e204a01ac0350209041e09482ac820b041405ec00f017a1fa207dc27101f5041608083fd076212aa081c10906150406009801d00321dd207cc3fd058d019e17580668193032458240f785ea0fbc12940f585ea0a74196829680d301a404e40d581aa2c52079c01110bd03561968ae9052501361a8837b01aa06ea011c351087e01341fd40038006008a002c003000903be00183888067000c019405580060152076c00308b903a6001824a801b000c00640e5885e044a071c0e3015d026604c85890851038e009801d0f11033e1f08127162502be057885c813b027406740e1800609f41e140df884a148a067c0cf071a043204ec351067e027206ec7ad0022219a06dc021140901162c68044814b287401089aa800f001c05240d9915200744db40d788e207cc23c40b1816a02c40f8807f1641034604080d081ab10fc19182890b2503461c683930649021e2668086819f0cfc21d8322817f0b740dd4005800a02fa066c03906f20b1417182210102019204ec43b09220e64086407b878e0ac404e406985620732032c06500f60bcc13980688197000c1e3828280c70cfc031400f802e0064007878a819314240648213041e25aa064cb3f12b5015e1078056818f1e7c0098888818b21bc00f898081870dd427140c187d62c92055c177015502fe140832080f30bec0ba8b22808711f418a4005800a0b7c58e804305660c0403c404387620b0c02140bd80221dda05bc0b710f502ee00887b4817300443dd40b7802e2032059c0110f9102be00887a8815b00743c840ab87ca158a053c56d0a1a11ba051c1d300b1028600e88cc813b0f8c1ef4049866a012204cc3f3089d025e1f8859a80a708340298144811b06d4046409583aa075c488409193a2008453a408d8362280a045c9af003a228a03ac8f5003a2162018c013003a1e7a017c02f00ea00c2031c4bd0872114c03181f908360bdc1c684bd0872114c03181f90a8a103a043c4a303b90216155808a81070bc448440778562164a033c4bd05ee152420a406580ca099c0334075823e04ac44c407382521eca017c799005e1e2a038c4db01b101be17a855f15c60aec166840880db0d0458e406388721682030c177031100ee16e803a80bf00743c74023804613c2028c3f715dd013e29b804f0f26003c3f8404f802e00443bd404d87160c9a01ac0350a71012e15883c706a210fc153800106561482024c1b5089a05aa023c13905c901164a580f7126d010e58e838b0815010619f8586807f0dbc1fb820f018e0c7c2bb8acf027e107c0a2403d8f961f440d987b0806321cc0948880805f04843c6402d93a2004c3f040098012240a015ca49002a1f6a00dc9bd003a22ca004c0211255001e05380fa8007006c1df802d072a0e4c004802f0832001c1cb805108c6010c001861d0c2616744e5881109ee0d0401e401b8086000c00d8049003600ac1df802d072a0e4c004802f0832010c0018031139600f64ff81b5110500c6004802f077e001c01684630726010c00181510c960b54030401b805a00ac1a0801a805700b41c98009005e001c1cb80510086000c04687e8801300b41ca838b00060f041df84af005600c401e800901720dd44d7858d0d150026004802d0716060c1df800708c6021a01ec009005a0e2c015818307820efc1ca84af0086000c4e9888b036a2822018c009005a0e2c0158183000e0e5c0688043000624e44a481b510b900be1df8007005a118c1cb839507260e2c02183c1001200c411b80db07fe020c24a84a7007a013c12f821b016e032c01785c3007e187c314861d05720e8c1168524807f00bc01683950726010c11580dd0a2e0a342a885d704061a7c35182b906120b62017c02d072e0e541c580430d66188c11683a080570efc003802d08c60e5c1ca838b00060f0400480d1095e00ac345807100da26bc1088936805b000c1e08009000e0efc0168399071e0e7414982c9065200bc03786a5007e19341228041098201140b140418012001c031403f805a0e64001829300120e741e0838f065200bc03786970c42001c0a3804700a20282017c3c1001200b41c78329077e001c1cc82c905260e7400184bf013a131402280db02c603440dc86230d32))) (q (q (ReplayFast.packedGroup 6 0x10200fc28101da007400d814f008200142ad80251365001600c8029000a034a00ac7b10efe1eec3e080610f7d004e2998053162e023c1e94003803215cc001801301ee26d2009c0150025005e429852f10e500561f882f8802701f4001c00300da00a2001c009000600544e64003829e0024009801d0006011c0144003806a0fc40b980a31116280405381b501820c3400b81d303aa205c48283b71416000c1e280e51095004e093800900260056442808d006a00541a68a0680270fc4093801310e626a4579820f041a26b401d8934802700d4051801313f5006e059888a802b005450383f1137d00561fa83ed1371004e08387c880131ecc0088874800f00040378013099e000600a8001000e01fc0044015800e01fc0274009800600a2003c0070012012c00c40098002009400383c906a210fc00a8265001202741e84015879200040128351009a0f42004c0d7013e124a003c007001201dc0184009800e006c00a80770011005600d8015000e007c03b8001004a020402a8077016d007e00f802a80370004012805500460054003801b005a007c019802101260114582403381260322016c023002a001c00d8077005a037415f8088805b032c02f80e300b60422011c0070046007e034801e802b0054003401f85620cec03d828a803700040128301058e0ef4066401580ee163a003c00703d6001c00a83f1007a05c400d8927164a2b041a287a68037001c00a803d0b2200b200ac08b000f00040128055002a001c01c801b0066010c049801f12622ae40e98318803f025400f4043800e005400d803300be02745028039012a016424a805101ba1d144c680431325014602f8495045214ec5a1809b13da280c02189f8806722bc00887d88037005400d805f01c614bc082401b800e00e400a801b0142014401980ac80a302ac47640398002009401c8301000a0192019c0a10066293452e896104220212019c0a103aa076c22d81210089006e00a800700be006c4de800101f20754019891d12420fbc02b403380be000407c89b507de02a200dc00101f2018c0cf801b00be00cc45580110fad00ce0ea807308b50056000802500aa00545168a0f12ae025410680bd000203e40288a22802b001c00a88eb120e245410683f100ea244c21d833f01622434019891706ea1284086856b059a021a03ac20d15f623ca019c06300b6243a00ac47b00660fc40e780f30f55001e0038075000e08540418015000e16440484083800e16a4518401583b2001e0008025000e005448f89111262015402cc1d511de0c641068933160a02d42ca40158002009402a801480af15f442b4015800e005447889150346248a00ac08303aa016402b4007800200940528055000e00544ca8a2d041a074c577831907ee2ae405a8aaa802b02ec003809501720c6400a8ab7156604545034015816a0052021c3f7008502e605c80b5017b0c6451740bb8002009402a80810162001c04a80150171007e18c8b05041a265a00ac05f13b6005400f87af041a2c141fb88d48173255c511820d00a102d6000803906020e1423a40a5800200940118055016a029405bc52f018902d62c883f1039e048a058c43b000200e41808379067a0b141cc8490815b259c53481d30275024e1fb809280f70b9c03d40ab8142247448c8923124a084426680c28153075c216830d0a8214a443a8581137502861f78092809f0004077804e813f09c426b40938126167c1f88aac8003006405f800100fa006405f800109d9025e109809681270fd42cf406b83a601aa044c2851525020606d8aa0800f13ac52240018002001c0268018800f001c00ec01d0f22004c43b401d803a02ea003c0010126001c040801d00221e8a040c48110a500a608080bc800f000400c80710102038c0038029018d02062208081070e0c1a003c07101c6001c014c01d00221f0c05587b0800f001c2ae810e800f227444682fb0b09000615b8001000d008e142808880030d441e4802300020c14014401989560b3a003c019000e03ac00c80070032013c07480e30b1e00c404f80890aba0282044c0890fa9027e01080150f8e15743d94019803201c603881110efd01c600980111075015e27a891a807b1f2c008888e80671f4c00888a08033006403a8033007a010627387a2807b0adc2cb801d0a36216a019c11d11e5006600c8033007a27344e989d105f605dc06f854a807b02b4019c03300e200f42b28a06807b074c02b803d00221eca01ec06b110900ce04f811a803300644ce8019015900c628e856e8033053c2c78019002600743d04019803a0064009877500620fcc0eb80a901c600cc020803d061902a607382110151028605089de81530dd40d340a3841e2aea04fc3f707de0fcc532407187de0fcc5034007804e01fc1a98071000e02d4058409386a601fc07880a881130044452408787e60af203dc3c7019e01ec2198279091d02161ba808680e30d4c06881ba808707541868aef04aa010c22d81af035609441d4812500e1003e02f8035001e27b44da81070f7501f605c887c801f047c02f800f050a01f443c888507de021444481d5079600bc22d4085910a0f2c0708593005e0214441407d80be01f4167406185f6018203ec011023e022402f809306e2038c03e805f0f661f0c05187a28127035404f408980be) (ReplayFast.packedGroup 3 0x2400c83f1001a008c012800501f2038c003807d023208340078abb0f61003e014801701dd003600c80370046001400d87b100ee1efc007800c8037008c00280770206005e008814f001e2202002c003000a000600080d2800b0074002801f01c606e4015858d00fa004e0108008800b01bc0158023003e006c05780130006004443a8017004e0012009c7b30f16004c3bf402b8032008c003801b004600ac04c807c80570094001800480270dcc1f6809702ea004a011c00301a5007e001801f003a006400d802901a6001c004803f065a15ea010c07900e1007e001807d003e0074038801b0052053c06980e900d6)) (q (ReplayFast.packedGroup 2 0x400e8019001e003401180050012005c00380110016038c10683710025004600382b70f1600543d887bf01c21f1c024802900ce1f12005c029002201c40a780e9005e0bec0ba80410016017200bc0090562005c3bf81410f820d540144017856200a4008807106aa0504441400f800a00d403e400d803a) (ReplayFast.packedGroup 0 0x8149029d000602f85730006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17020 : (runProg 6 (evenMask 217) (s17020,get4 s17020 0) p17020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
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
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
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
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h57 h68 h74 h82 h83 h85 h89 h110 h111 h114 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s17020 := ⟨⟨⟨⟨⟨⟨(R u65 Z25 65),Z6941,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1466,(R Z7560 u82 82),Z1466,Z1466⟩,Z2748,Z4082⟩,⟨⟨(R u65 Z450 65),(R (R Z7209 u74 74) u82 82),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7713 u89 89),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3061,Z4494⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7316 u82 82) u119 119),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2016,Z3427,Z4973⟩,⟨⟨(R u32 Z1203 32),Z7451,(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u110 Z2330 110),Z3733,(R (R Z6735 u68 68) u83 83)⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),(R Z6977 u85 85),(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7605 u83 83),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R Z2809 u51 51),Z4162⟩,⟨⟨Z544,(R (R Z7225 u74 74) u83 83),Z544,Z544⟩,⟨Z1798,(R Z7764 u119 119),Z1798,Z1798⟩,(R Z3130 u57 57),Z4618⟩,⟨⟨Z993,(R Z7340 u85 85),Z993,Z993⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3500,Z5001⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R (R Z7492 u82 82) u83 83),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,(R u48 Z2402 48),Z3794,(R (R Z6763 u68 68) u74 74)⟩⟩,⟨⟨⟨Z262,(R (R Z7082 u82 82) u83 83),Z262,Z262⟩,⟨(R u96 Z1558 96),(R Z7645 u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u113 Z2936 113),Z4294⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R (R Z7244 u74 74) u89 89) u119 119),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,Z1899,(R u110 Z3192 110),Z4907⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z7404 u82 82),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,(R u110 Z2179 110),Z3561,(R Z6221 u74 74)⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R (R Z7512 u82 82) u89 89),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R u113 Z2519 113),Z3863,(R (R Z6801 u68 68) u82 82)⟩⟩,⟨⟨⟨Z334,(R (R Z7190 u74 74) u85 85),Z334,Z334⟩,⟨(R u96 Z1603 96),(R Z7679 u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z3018,Z4414⟩,⟨⟨(R u110 Z706 110),(R Z7280 u74 74),(R u110 Z706 110),(R u110 Z706 110)⟩,(R u110 Z1958 110),(R u48 (R u32 Z3284 32) 48),Z4941⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z7428 u85 85),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,(R u48 Z2259 48),Z3652,(R Z6489 u85 85)⟩,⟨⟨(R u32 Z1414 32),(R Z7532 u82 82),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R Z2677 u114 114),Z3978,(R (R Z6837 u68 68) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6948 u82 82) u89 89),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1480,(R Z7565 u82 82),Z1480,Z1480⟩,(R Z2755 u50 50),Z4102⟩,⟨⟨(R u2 Z473 2),(R (R Z7213 u74 74) u82 82),(R u2 Z473 2),(R u2 Z473 2)⟩,⟨Z1749,(R Z7724 u89 89),Z1749,Z1749⟩,Z3080,Z4530⟩,⟨⟨(R u2 Z895 2),(R Z7322 u83 83),(R u2 Z895 2),(R u2 Z895 2)⟩,(R u48 Z2032 48),Z3437,Z4978⟩,⟨⟨(R u32 Z1221 32),Z7471,(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2341,Z3759,(R (R Z6749 u68 68) u74 74)⟩⟩,⟨⟨⟨(R u2 Z152 2),(R Z6987 u89 89),(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R u32 Z1523 32),(R Z7617 u83 83),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2841,Z4182⟩,⟨⟨Z564,(R (R Z7231 u74 74) u85 85),Z564,Z564⟩,⟨Z1817,Z7811,Z1817,Z1817⟩,Z3153,Z4662⟩,⟨⟨Z999,Z7353,Z999,Z999⟩,Z2134,Z3510,Z5014⟩,⟨⟨Z1307,(R (R Z7498 u82 82) u83 83),Z1307,Z1307⟩,(R u48 Z2407 48),Z3821,(R (R Z6779 u68 68) u82 82)⟩⟩,⟨⟨⟨Z287,(R (R Z7091 u82 82) u119 119),Z287,Z287⟩,⟨Z1572,(R Z7650 u85 85),Z1572,Z1572⟩,Z2962,Z4326⟩,⟨⟨Z665,(R Z7252 u74 74),Z665,Z665⟩,Z1922,(R Z3206 u128 128),Z4924⟩,⟨⟨Z1099,(R Z7408 u82 82),Z1099,Z1099⟩,Z2203,Z3589,Z6347⟩,⟨⟨Z1363,(R (R Z7516 u82 82) u89 89),Z1363,Z1363⟩,(R u113 Z2615 113),Z3870,(R (R Z6805 u68 68) u82 82)⟩⟩,⟨⟨⟨Z352,(R Z7195 u74 74),Z352,Z352⟩,⟨(R u96 Z1607 96),(R Z7687 u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R Z3025 u51 51) u57 57),Z4434⟩,⟨⟨Z741,(R Z7293 u82 82),Z741,Z741⟩,(R u110 Z1968 110),Z3331,Z4946⟩,⟨⟨Z1149,(R Z7433 u85 85),Z1149,Z1149⟩,Z2306,Z3665,(R Z6529 u89 89)⟩,⟨⟨(R u32 Z1430 32),(R Z7539 u82 82),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u49 Z2687 49),Z4014,(R (R Z6903 u74 74) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),(R Z6954 u82 82),(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1485,(R (R Z7578 u83 83) u89 89),Z1485,Z1485⟩,Z2775,Z4126⟩,⟨⟨Z478,(R (R Z7217 u74 74) u83 83),Z478,Z478⟩,⟨(R (R Z1762 u66 66) u114 114),Z7741,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,(R (R Z3103 u108 108) u128 128),Z4550⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R (R Z7328 u83 83) u119 119),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,(R u48 Z2044 48),Z3451,Z4985⟩,⟨⟨(R u96 Z1236 96),Z7482,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 (R u110 Z2378 110) 112),Z3763,(R (R (R Z6753 u68 68) u74 74) u89 89)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6998,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1534 32),(R (R Z7633 u85 85) u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2866,Z4212⟩,⟨⟨(R (R (R (R Z613 u68 68) u74 74) u80 80) u108 108),(R (R Z7235 u74 74) u85 85),(R (R (R (R Z613 u68 68) u74 74) u80 80) u108 108),(R (R (R (R Z613 u68 68) u74 74) u80 80) u108 108)⟩,⟨Z1847,Z7825,Z1847,Z1847⟩,Z3158,Z4698⟩,⟨⟨(R (R (R Z1036 u68 68) u82 82) u83 83),(R Z7393 u119 119),(R (R (R Z1036 u68 68) u82 82) u83 83),(R (R (R Z1036 u68 68) u82 82) u83 83)⟩,Z2144,Z3522,Z5033⟩,⟨⟨Z1315,(R (R Z7502 u82 82) u85 85),Z1315,Z1315⟩,(R u48 (R Z2471 u46 46) 48),Z3830,(R (R (R Z6793 u68 68) u82 82) u83 83)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z7128,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1576 32),(R (R Z7663 u85 85) u119 119),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2988,Z4354⟩,⟨⟨Z669,(R Z7265 u74 74),Z669,Z669⟩,Z1930,Z3234,Z4929⟩,⟨⟨Z1105,(R Z7414 u83 83),Z1105,Z1105⟩,Z2229,Z3614,(R (R Z6359 u82 82) u89 89)⟩,⟨⟨Z1371,(R (R Z7520 u82 82) u89 89),Z1371,Z1371⟩,(R (R Z2650 u50 50) u51 51),Z3875,(R (R Z6815 u68 68) u83 83)⟩⟩,⟨⟨⟨Z374,(R Z7201 u74 74),Z374,Z374⟩,⟨(R u96 Z1644 96),(R (R Z7693 u89 89) u119 119),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z3046,Z4450⟩,⟨⟨Z761,Z7305,Z761,Z761⟩,Z1980,Z3339,Z4950⟩,⟨⟨Z1161,(R Z7439 u89 89),Z1161,Z1161⟩,Z2313,Z3675,Z6557⟩,⟨⟨(R u96 Z1445 96),(R Z7545 u82 82),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u49 Z2694 49),Z4050,(R Z6907 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),(R Z6966 u83 83),(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1508,(R (R Z7593 u83 83) u119 119),Z1508,Z1508⟩,(R Z2785 u114 114),Z4146⟩,⟨⟨Z531,(R (R Z7221 u74 74) u83 83),Z531,Z531⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z7749,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z3109,Z4602⟩,⟨⟨Z989,(R (R Z7332 u85 85) u89 89),Z989,Z989⟩,Z2083,Z3456,Z4996⟩,⟨⟨(R u96 Z1244 96),Z7487,(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 (R u110 Z2388 110) 112),Z3769,(R (R Z6758 u68 68) u74 74)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z7030,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1548 96),(R (R Z7638 u85 85) u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u113 Z2924 113),Z4254⟩,⟨⟨Z621,(R (R Z7240 u74 74) u89 89),Z621,Z621⟩,⟨Z1873,(R Z7851 u119 119),Z1873,Z1873⟩,(R Z3182 u46 46),Z4722⟩,⟨⟨(R (R Z1040 u68 68) u83 83),(R (R Z7400 u82 82) u89 89),(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,(R Z2158 u46 46),Z3553,(R (R Z6177 u74 74) u82 82)⟩,⟨⟨Z1328,(R (R (R Z7508 u82 82) u85 85) u119 119),Z1328,Z1328⟩,(R u113 Z2513 113),Z3855,(R (R Z6797 u68 68) u82 82)⟩⟩,⟨⟨⟨Z310,(R (R Z7177 u74 74) u89 89),Z310,Z310⟩,⟨(R u96 Z1599 96),(R Z7670 u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2999,Z4370⟩,⟨⟨Z692,(R Z7271 u74 74),Z692,Z692⟩,(R Z1948 u46 46),(R (R (R Z3262 u111 111) u119 119) u128 128),Z4934⟩,⟨⟨Z1119,(R Z7422 u83 83),Z1119,Z1119⟩,(R u48 Z2243 48),Z3619,(R Z6367 u82 82)⟩,⟨⟨Z1377,(R Z7526 u82 82),Z1377,Z1377⟩,Z2672,Z3879,(R (R (R Z6825 u68 68) u85 85) u119 119)⟩⟩,⟨⟨⟨(R (R (R Z404 u68 68) u80 80) u104 104),(R (R Z7205 u74 74) u82 82),(R (R (R Z404 u68 68) u80 80) u104 104),(R (R (R Z404 u68 68) u80 80) u104 104)⟩,⟨(R u96 Z1652 96),(R Z7705 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z3051,Z4466⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z7311 u82 82),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,Z1991,Z3388,Z4968⟩,⟨⟨Z1172,Z7445,Z1172,Z1172⟩,(R u110 Z2326 110),Z3703,(R (R Z6719 u68 68) u85 85)⟩,⟨⟨(R u96 Z1452 96),(R (R Z7553 u82 82) u119 119),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u113 Z2712 113),Z4068,(R Z6932 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z6945,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1474,(R (R Z7561 u82 82) u119 119),Z1474,Z1474⟩,Z2749,Z4084⟩,⟨⟨(R u2 Z470 2),(R (R Z7210 u74 74) u82 82),(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7715 u89 89),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3074,Z4506⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7318 u82 82),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R (R Z2025 u104 104) u111 111),Z3432,Z4974⟩,⟨⟨(R u32 Z1210 32),Z7452,(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u110 Z2331 110),Z3735,(R Z6738 u68 68)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6981 u85 85),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1519,(R (R Z7608 u83 83) u119 119),Z1519,Z1519⟩,(R Z2810 u51 51),Z4170⟩,⟨⟨Z545,(R (R (R Z7227 u74 74) u85 85) u89 89),Z545,Z545⟩,⟨Z1812,Z7767,Z1812,Z1812⟩,(R Z3131 u57 57),Z4642⟩,⟨⟨Z995,(R Z7341 u85 85),Z995,Z995⟩,Z2130,Z3501,Z5002⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z7494 u82 82) u83 83),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u48 Z2403 48),Z3810,(R (R Z6765 u68 68) u82 82)⟩⟩,⟨⟨⟨(R u2 Z264 2),(R Z7085 u82 82),(R u2 Z264 2),(R u2 Z264 2)⟩,⟨(R u96 Z1559 96),(R Z7647 u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2946,Z4306⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z7245 u74 74) u89 89),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,Z1911,(R u110 Z3201 110),Z4913⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z7405 u82 82),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,Z2189,Z3563,(R Z6307 u89 89)⟩,⟨⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R Z7513 u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,(R (R u113 Z2521 113) u114 114),Z3866,(R (R (R Z6802 u68 68) u82 82) u119 119)⟩⟩,⟨⟨⟨Z335,(R (R Z7191 u74 74) u89 89),Z335,Z335⟩,⟨(R u96 Z1604 96),(R Z7681 u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R (R Z3020 u51 51) u57 57),Z4422⟩,⟨⟨(R u110 Z717 110),(R Z7284 u74 74),(R u110 Z717 110),(R u110 Z717 110)⟩,(R u110 Z1959 110),Z3320,Z4942⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R Z7429 u85 85),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,(R u48 Z2260 48),Z3654,(R (R Z6517 u89 89) u119 119)⟩,⟨⟨(R u32 Z1424 32),(R Z7534 u82 82),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R Z2678 u114 114),Z3990,(R (R Z6844 u68 68) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6949 u82 82),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1481,(R Z7566 u82 82),Z1481,Z1481⟩,(R Z2756 u50 50),Z4110⟩,⟨⟨(R u2 Z474 2),(R (R Z7214 u74 74) u82 82),(R u2 Z474 2),(R u2 Z474 2)⟩,⟨(R Z1759 u114 114),(R Z7726 u89 89),(R Z1759 u114 114),(R Z1759 u114 114)⟩,Z3087,Z4534⟩,⟨⟨(R u2 Z897 2),(R Z7323 u83 83),(R u2 Z897 2),(R u2 Z897 2)⟩,(R u48 Z2035 48),Z3439,Z4979⟩,⟨⟨(R u96 Z1229 96),Z7473,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 (R u110 Z2375 110) 112),Z3760,(R (R (R Z6750 u68 68) u74 74) u82 82)⟩⟩,⟨⟨⟨(R u2 Z153 2),(R Z6989 u89 89),(R u2 Z153 2),(R u2 Z153 2)⟩,⟨(R u32 Z1531 32),(R Z7626 u83 83),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2843,Z4186⟩,⟨⟨Z588,(R (R Z7232 u74 74) u85 85),Z588,Z588⟩,⟨Z1818,(R Z7813 u119 119),Z1818,Z1818⟩,Z3154,Z4666⟩,⟨⟨Z1005,Z7360,Z1005,Z1005⟩,Z2135,Z3517,Z5016⟩,⟨⟨Z1311,(R (R Z7499 u82 82) u83 83),Z1311,Z1311⟩,(R u48 Z2408 48),Z3823,(R (R Z6780 u68 68) u83 83)⟩⟩,⟨⟨⟨Z289,(R Z7094 u82 82),Z289,Z289⟩,⟨(R u32 Z1573 32),(R Z7651 u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2965,Z4334⟩,⟨⟨Z666,(R Z7254 u74 74),Z666,Z666⟩,Z1923,Z3211,Z4925⟩,⟨⟨Z1101,(R Z7410 u82 82),Z1101,Z1101⟩,Z2204,Z3595,(R (R Z6349 u82 82) u83 83)⟩,⟨⟨Z1368,(R (R Z7517 u82 82) u89 89),Z1368,Z1368⟩,Z2628,Z3872,(R (R (R Z6807 u68 68) u83 83) u89 89)⟩⟩,⟨⟨⟨Z353,(R Z7197 u74 74),Z353,Z353⟩,⟨(R u96 Z1608 96),(R Z7689 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z3031,Z4438⟩,⟨⟨Z742,(R Z7294 u83 83),Z742,Z742⟩,Z1969,Z3333,Z4947⟩,⟨⟨Z1152,(R Z7434 u89 89),Z1152,Z1152⟩,Z2307,Z3666,Z6533⟩,⟨⟨(R u32 Z1431 32),(R Z7541 u82 82),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u49 Z2688 49),Z4022,(R (R Z6904 u74 74) u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),(R (R Z6955 u82 82) u119 119),(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1486,(R (R Z7579 u83 83) u89 89),Z1486,Z1486⟩,Z2776,Z4130⟩,⟨⟨(R u2 Z479 2),(R (R Z7218 u74 74) u83 83),(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z7744 u119 119),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,(R (R Z3104 u108 108) u128 128),Z4562⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z7329 u83 83),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R u48 Z2045 48),Z3452,Z4991⟩,⟨⟨(R u96 Z1238 96),(R Z7483 u119 119),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 (R u110 Z2385 110) 112),Z3764,(R (R Z6754 u68 68) u74 74)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z7011,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1535 32),(R (R Z7635 u85 85) u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R (R (R Z2890 u104 104) u119 119) u128 128),Z4218⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R (R Z7236 u74 74) u85 85),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R Z7839 u119 119),(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,Z3163,Z4702⟩,⟨⟨(R (R Z1037 u82 82) u83 83),(R Z7394 u119 119),(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,Z2145,Z3524,Z5035⟩,⟨⟨Z1316,(R (R Z7503 u82 82) u85 85),Z1316,Z1316⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3842,(R (R (R Z6794 u68 68) u82 82) u85 85)⟩⟩,⟨⟨⟨Z300,(R (R Z7174 u74 74) u82 82),Z300,Z300⟩,⟨(R u32 Z1578 32),(R Z7664 u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R Z2993 u114 114),Z4358⟩,⟨⟨Z670,(R Z7267 u74 74),Z670,Z670⟩,Z1931,Z3235,Z4930⟩,⟨⟨Z1107,(R Z7415 u83 83),Z1107,Z1107⟩,Z2230,Z3615,(R Z6361 u82 82)⟩,⟨⟨Z1374,(R (R Z7521 u82 82) u89 89),Z1374,Z1374⟩,(R (R Z2651 u50 50) u51 51),Z3876,(R (R Z6816 u68 68) u83 83)⟩⟩,⟨⟨⟨Z377,(R (R (R Z7202 u74 74) u82 82) u83 83),Z377,Z377⟩,⟨(R u96 Z1645 96),(R Z7694 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z3048,Z4454⟩,⟨⟨Z764,(R (R Z7307 u82 82) u83 83),Z764,Z764⟩,Z1988,Z3341,Z4951⟩,⟨⟨Z1163,(R Z7441 u89 89),Z1163,Z1163⟩,Z2314,Z3680,Z6641⟩,⟨⟨(R u96 Z1446 96),(R (R Z7548 u82 82) u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u49 Z2698 49),Z4056,(R Z6909 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),(R (R Z6971 u85 85) u89 89),(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7594 u83 83),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,Z2795,Z4150⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R (R Z7222 u74 74) u83 83),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z7753,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z3114,Z4606⟩,⟨⟨Z990,(R Z7333 u85 85),Z990,Z990⟩,Z2084,Z3460,Z4997⟩,⟨⟨(R u96 Z1245 96),(R (R (R Z7489 u82 82) u83 83) u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 (R u110 Z2389 110) 112),Z3771,(R (R (R Z6760 u68 68) u74 74) u119 119)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z7039 u74 74) u82 82),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1549 96),(R (R (R Z7639 u85 85) u89 89) u119 119),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u113 Z2927 113),Z4262⟩,⟨⟨Z622,(R (R Z7241 u74 74) u89 89),Z622,Z622⟩,(R (R Z1894 u5 5) u33 33),(R Z3184 u46 46),Z4730⟩,⟨⟨(R (R Z1041 u68 68) u82 82),(R Z7401 u82 82),(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,(R u110 Z2167 110),Z3555,(R (R Z6191 u74 74) u89 89)⟩,⟨⟨Z1330,(R (R Z7509 u82 82) u85 85),Z1330,Z1330⟩,(R u113 Z2514 113),Z3859,(R (R Z6798 u68 68) u82 82)⟩⟩,⟨⟨⟨Z320,(R Z7186 u74 74),Z320,Z320⟩,⟨(R u96 Z1600 96),(R Z7672 u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z3005,Z4378⟩,⟨⟨(R Z694 u46 46),(R Z7272 u74 74),(R Z694 u46 46),(R Z694 u46 46)⟩,(R Z1950 u46 46),(R u48 (R u32 Z3274 32) 48),Z4936⟩,⟨⟨Z1121,(R Z7424 u85 85),Z1121,Z1121⟩,(R u48 Z2253 48),Z3620,(R Z6377 u82 82)⟩,⟨⟨Z1378,(R (R Z7527 u82 82) u119 119),Z1378,Z1378⟩,Z2673,Z3880,(R (R Z6827 u68 68) u85 85)⟩⟩,⟨⟨⟨(R (R (R Z405 u68 68) u80 80) u104 104),(R (R Z7206 u74 74) u82 82),(R (R (R Z405 u68 68) u80 80) u104 104),(R (R (R Z405 u68 68) u80 80) u104 104)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z7707 u89 89),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z3052,Z4470⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z7313 u82 82),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,Z1993,Z3393,Z4969⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z7446,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,(R u110 Z2327 110),Z3704,(R Z6721 u68 68)⟩,⟨⟨(R u96 Z1456 96),(R Z7556 u82 82),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u113 Z2713 113),Z4070,(R Z6934 u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6946 u82 82) u83 83),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1477,(R (R Z7562 u82 82) u119 119),Z1477,Z1477⟩,Z2750,Z4086⟩,⟨⟨Z471,(R (R (R Z7211 u74 74) u82 82) u119 119),Z471,Z471⟩,⟨Z1712,(R Z7717 u89 89),Z1712,Z1712⟩,Z3075,Z4518⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7319 u82 82),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R (R (R Z2027 u104 104) u111 111) u119 119),Z3433,Z4976⟩,⟨⟨(R u32 Z1212 32),Z7465,(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2338,Z3756,(R (R Z6744 u68 68) u119 119)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6982 u89 89),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1520 32),(R Z7611 u83 83),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R Z2813 u51 51),Z4174⟩,⟨⟨Z560,(R (R Z7228 u74 74) u85 85),Z560,Z560⟩,⟨Z1814,Z7800,Z1814,Z1814⟩,Z3135,Z4654⟩,⟨⟨Z996,(R Z7342 u85 85),Z996,Z996⟩,Z2131,Z3503,Z5004⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z7495 u82 82) u83 83),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u48 Z2404 48),Z3813,(R (R Z6766 u68 68) u83 83)⟩⟩,⟨⟨⟨(R u2 Z265 2),(R Z7086 u82 82),(R u2 Z265 2),(R u2 Z265 2)⟩,⟨(R u96 Z1560 96),(R (R Z7648 u85 85) u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2958,Z4314⟩,⟨⟨Z645,(R (R Z7247 u74 74) u89 89),Z645,Z645⟩,Z1919,(R u110 Z3203 110),Z4921⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R Z7406 u82 82),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,Z2192,Z3564,(R Z6333 u119 119)⟩,⟨⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R Z7514 u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,(R u113 Z2603 113),Z3868,(R (R Z6803 u68 68) u82 82)⟩⟩,⟨⟨⟨Z348,(R Z7192 u74 74),Z348,Z348⟩,⟨(R u96 Z1605 96),(R (R Z7684 u85 85) u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R (R Z3021 u51 51) u57 57),Z4426⟩,⟨⟨Z724,(R Z7286 u74 74),Z724,Z724⟩,Z1960,Z3322,Z4944⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R Z7431 u85 85),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,(R u48 Z2261 48),Z3656,(R (R Z6519 u89 89) u119 119)⟩,⟨⟨(R u32 Z1425 32),(R (R Z7535 u82 82) u119 119),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u49 Z2682 49),Z3998,(R (R Z6852 u68 68) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z6950 u82 82),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1483,(R (R Z7569 u83 83) u85 85),Z1483,Z1483⟩,(R Z2757 u50 50),Z4114⟩,⟨⟨(R u2 Z476 2),(R (R (R Z7215 u74 74) u83 83) u85 85),(R u2 Z476 2),(R u2 Z476 2)⟩,⟨(R Z1760 u66 66),(R Z7731 u89 89),(R Z1760 u66 66),(R Z1760 u66 66)⟩,Z3093,Z4542⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z7324 u83 83),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,(R u48 Z2038 48),Z3443,Z4981⟩,⟨⟨(R u96 Z1232 96),(R Z7475 u119 119),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 (R u110 Z2376 110) 112),Z3761,(R (R (R Z6751 u68 68) u74 74) u83 83)⟩⟩,⟨⟨⟨(R u2 Z154 2),(R Z6991 u89 89),(R u2 Z154 2),(R u2 Z154 2)⟩,⟨(R u32 Z1532 32),(R (R Z7628 u83 83) u119 119),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2864,Z4202⟩,⟨⟨Z591,(R (R Z7233 u74 74) u85 85),Z591,Z591⟩,⟨Z1840,(R Z7814 u119 119),Z1840,Z1840⟩,Z3155,Z4674⟩,⟨⟨Z1009,(R Z7373 u119 119),Z1009,Z1009⟩,Z2136,Z3519,Z5018⟩,⟨⟨Z1312,(R (R Z7500 u82 82) u83 83),Z1312,Z1312⟩,(R u48 Z2409 48),Z3826,(R Z6785 u68 68)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z7098 u83 83),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1574 32),(R Z7661 u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R (R Z2970 u50 50) u57 57),Z4342⟩,⟨⟨Z667,(R Z7255 u74 74),Z667,Z667⟩,Z1924,Z3222,Z4926⟩,⟨⟨Z1102,(R (R Z7412 u83 83) u89 89),Z1102,Z1102⟩,Z2205,Z3596,(R (R Z6351 u82 82) u83 83)⟩,⟨⟨Z1369,(R (R (R Z7518 u82 82) u89 89) u119 119),Z1369,Z1369⟩,Z2648,Z3873,(R (R Z6808 u68 68) u83 83)⟩⟩,⟨⟨⟨Z359,(R Z7199 u74 74),Z359,Z359⟩,⟨(R u32 Z1642 32),(R Z7690 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z3032,Z4442⟩,⟨⟨Z747,(R Z7295 u85 85),Z747,Z747⟩,(R u110 Z1970 110),Z3335,Z4948⟩,⟨⟨Z1159,(R Z7436 u89 89),Z1159,Z1159⟩,Z2310,Z3668,Z6541⟩,⟨⟨(R u96 Z1440 96),(R (R Z7542 u82 82) u119 119),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u49 Z2692 49),Z4030,(R (R Z6905 u74 74) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),(R Z6956 u82 82),(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1489,(R (R Z7583 u83 83) u89 89),Z1489,Z1489⟩,(R Z2781 u114 114),Z4134⟩,⟨⟨Z512,(R (R Z7219 u74 74) u83 83),Z512,Z512⟩,⟨Z1765,Z7745,Z1765,Z1765⟩,Z3105,Z4578⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z7330 u83 83),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R u48 Z2047 48),Z3454,Z4992⟩,⟨⟨(R u96 Z1241 96),(R Z7484 u119 119),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 (R u110 Z2386 110) 112),Z3765,(R (R Z6756 u68 68) u74 74)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z7017,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1546 96),(R (R Z7636 u85 85) u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R (R (R Z2891 u104 104) u119 119) u128 128),Z4234⟩,⟨⟨(R (R (R (R Z617 u68 68) u74 74) u80 80) u108 108),(R (R Z7237 u74 74) u85 85),(R (R (R (R Z617 u68 68) u74 74) u80 80) u108 108),(R (R (R (R Z617 u68 68) u74 74) u80 80) u108 108)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),(R Z7845 u119 119),(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,(R Z3179 u46 46),Z4706⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u83 83),(R (R Z7398 u82 82) u83 83),(R (R (R Z1038 u68 68) u82 82) u83 83),(R (R (R Z1038 u68 68) u82 82) u83 83)⟩,Z2146,Z3531,Z5044⟩,⟨⟨Z1317,(R (R Z7504 u82 82) u85 85),Z1317,Z1317⟩,(R u113 Z2511 113),Z3852,(R (R (R Z6795 u68 68) u82 82) u89 89)⟩⟩,⟨⟨⟨Z308,(R (R Z7175 u74 74) u83 83),Z308,Z308⟩,⟨(R u32 Z1580 32),(R Z7666 u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R Z2994 u114 114),Z4362⟩,⟨⟨Z671,(R (R Z7268 u74 74) u119 119),Z671,Z671⟩,Z1934,(R (R Z3259 u119 119) u128 128),Z4931⟩,⟨⟨Z1108,(R Z7416 u83 83),Z1108,Z1108⟩,(R (R Z2237 u108 108) u111 111),Z3617,(R Z6363 u82 82)⟩,⟨⟨Z1375,(R Z7522 u82 82),Z1375,Z1375⟩,(R (R Z2652 u50 50) u51 51),Z3877,(R (R Z6819 u68 68) u85 85)⟩⟩,⟨⟨⟨Z379,(R (R (R Z7203 u74 74) u82 82) u85 85),Z379,Z379⟩,⟨(R u96 Z1648 96),(R Z7695 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z3049,Z4458⟩,⟨⟨(R Z771 u80 80),(R (R Z7309 u82 82) u89 89),(R Z771 u80 80),(R Z771 u80 80)⟩,Z1989,Z3384,Z4966⟩,⟨⟨Z1164,(R Z7443 u89 89),Z1164,Z1164⟩,Z2315,Z3699,(R (R Z6714 u68 68) u74 74)⟩,⟨⟨(R u96 Z1450 96),(R Z7549 u82 82),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u49 Z2699 49),Z4058,(R Z6912 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),(R Z6972 u85 85),(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z7595 u83 83),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,Z2797,Z4154⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R (R (R Z7223 u74 74) u83 83) u119 119),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7760,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z3115,Z4610⟩,⟨⟨Z991,(R Z7335 u85 85),Z991,Z991⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3465,Z4999⟩,⟨⟨(R u96 Z1247 96),(R (R (R Z7490 u82 82) u83 83) u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 (R u110 Z2390 110) 112),Z3773,(R (R Z6761 u68 68) u74 74)⟩⟩,⟨⟨⟨Z247,(R Z7054 u82 82),Z247,Z247⟩,⟨(R u96 Z1556 96),(R (R Z7640 u85 85) u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u113 Z2930 113),Z4270⟩,⟨⟨Z628,(R (R Z7242 u74 74) u89 89),Z628,Z628⟩,(R (R Z1896 u5 5) u33 33),Z3189,Z4904⟩,⟨⟨Z1044,(R Z7402 u82 82),Z1044,Z1044⟩,(R u110 Z2168 110),Z3559,(R Z6193 u74 74)⟩,⟨⟨Z1333,(R (R Z7510 u82 82) u85 85),Z1333,Z1333⟩,(R u113 Z2515 113),Z3860,(R (R Z6799 u68 68) u82 82)⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R (R Z7188 u74 74) u82 82),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1601 96),(R Z7677 u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z3006,Z4386⟩,⟨⟨(R Z695 u46 46),(R Z7273 u74 74),(R Z695 u46 46),(R Z695 u46 46)⟩,(R u110 Z1955 110),(R u48 (R u32 Z3280 32) 48),Z4938⟩,⟨⟨Z1141,(R Z7426 u85 85),Z1141,Z1141⟩,(R u48 Z2254 48),Z3644,(R (R Z6385 u82 82) u119 119)⟩,⟨⟨Z1380,(R Z7528 u82 82),Z1380,Z1380⟩,Z2674,Z3881,(R (R Z6833 u68 68) u89 89)⟩⟩,⟨⟨⟨(R u65 Z443 65),(R (R Z7207 u74 74) u82 82),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7709 u89 89),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3054,Z4478⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z7314 u82 82),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,Z1996,Z3395,Z4971⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z7448,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,(R u110 Z2328 110),Z3708,(R (R Z6731 u68 68) u74 74)⟩,⟨⟨(R u96 Z1457 96),(R (R Z7557 u82 82) u119 119),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u113 Z2724 113),Z4078,(R Z6935 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),(R (R Z6947 u82 82) u85 85),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1479,(R (R Z7563 u82 82) u119 119),Z1479,Z1479⟩,Z2754,Z4094⟩,⟨⟨Z472,(R (R Z7212 u74 74) u82 82),Z472,Z472⟩,⟨Z1723,(R Z7720 u89 89),Z1723,Z1723⟩,Z3078,Z4526⟩,⟨⟨Z894,(R (R Z7320 u83 83) u85 85),Z894,Z894⟩,(R (R (R Z2028 u104 104) u111 111) u119 119),Z3434,Z4977⟩,⟨⟨(R u32 Z1216 32),Z7467,(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2340,Z3758,(R (R Z6748 u68 68) u74 74)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6984 u89 89),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u32 Z1522 32),(R Z7615 u83 83),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2840,Z4178⟩,⟨⟨Z562,(R (R Z7230 u74 74) u85 85),Z562,Z562⟩,⟨Z1815,(R Z7808 u119 119),Z1815,Z1815⟩,Z3152,Z4658⟩,⟨⟨Z997,(R Z7347 u89 89),Z997,Z997⟩,Z2133,Z3505,Z5006⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z7497 u82 82) u83 83) u119 119),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u48 Z2405 48),Z3820,(R (R Z6768 u68 68) u89 89)⟩⟩,⟨⟨⟨Z267,(R Z7089 u82 82),Z267,Z267⟩,⟨(R u96 Z1561 96),(R Z7649 u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2959,Z4318⟩,⟨⟨Z646,(R Z7249 u74 74),Z646,Z646⟩,Z1920,(R u110 Z3204 110),Z4923⟩,⟨⟨Z1095,(R (R Z7407 u82 82) u119 119),Z1095,Z1095⟩,Z2201,Z3566,Z6345⟩,⟨⟨Z1362,(R (R Z7515 u82 82) u89 89),Z1362,Z1362⟩,(R u113 Z2604 113),Z3869,(R (R Z6804 u68 68) u82 82)⟩⟩,⟨⟨⟨Z349,(R Z7194 u74 74),Z349,Z349⟩,⟨(R u96 Z1606 96),(R Z7686 u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R Z3023 u51 51) u57 57),Z4430⟩,⟨⟨Z735,(R Z7291 u74 74),Z735,Z735⟩,(R u110 Z1967 110),Z3324,Z4945⟩,⟨⟨Z1148,(R Z7432 u85 85),Z1148,Z1148⟩,Z2295,Z3663,(R Z6521 u89 89)⟩,⟨⟨(R u32 Z1426 32),(R Z7536 u82 82),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u49 Z2686 49),Z4006,Z6896⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),(R Z6951 u82 82),(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1484,(R (R (R Z7574 u83 83) u85 85) u119 119),Z1484,Z1484⟩,(R Z2759 u50 50),Z4122⟩,⟨⟨(R u2 Z477 2),(R (R (R Z7216 u74 74) u83 83) u89 89),(R u2 Z477 2),(R u2 Z477 2)⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z7737 u119 119),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,(R (R Z3101 u108 108) u128 128),Z4546⟩,⟨⟨Z941,(R Z7327 u83 83),Z941,Z941⟩,(R u48 Z2041 48),Z3447,Z4983⟩,⟨⟨(R u96 Z1235 96),Z7480,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 (R u110 Z2377 110) 112),Z3762,(R (R (R Z6752 u68 68) u74 74) u85 85)⟩⟩,⟨⟨⟨Z161,Z6996,Z161,Z161⟩,⟨(R u32 Z1533 32),(R (R Z7629 u83 83) u119 119),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2865,Z4210⟩,⟨⟨(R (R (R Z612 u68 68) u74 74) u80 80),(R (R (R Z7234 u74 74) u85 85) u119 119),(R (R (R Z612 u68 68) u74 74) u80 80),(R (R (R Z612 u68 68) u74 74) u80 80)⟩,⟨Z1844,Z7824,Z1844,Z1844⟩,Z3156,Z4686⟩,⟨⟨Z1015,Z7376,Z1015,Z1015⟩,Z2138,Z3521,Z5020⟩,⟨⟨Z1314,(R (R (R Z7501 u82 82) u85 85) u89 89),Z1314,Z1314⟩,(R u48 Z2411 48),Z3829,(R (R Z6789 u68 68) u119 119)⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R Z7124 u89 89) u119 119),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1575 32),(R Z7662 u85 85),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2984,Z4350⟩,⟨⟨Z668,(R Z7256 u74 74),Z668,Z668⟩,Z1927,Z3229,Z4927⟩,⟨⟨Z1104,(R Z7413 u83 83),Z1104,Z1104⟩,Z2212,Z3613,(R (R Z6357 u82 82) u89 89)⟩,⟨⟨Z1370,(R (R Z7519 u82 82) u89 89),Z1370,Z1370⟩,(R (R Z2649 u50 50) u51 51),Z3874,(R (R Z6812 u68 68) u83 83)⟩⟩,⟨⟨⟨Z360,(R Z7200 u74 74),Z360,Z360⟩,⟨(R u96 Z1643 96),(R Z7692 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z3035,Z4446⟩,⟨⟨Z749,(R Z7303 u119 119),Z749,Z749⟩,Z1977,Z3337,Z4949⟩,⟨⟨Z1160,(R Z7437 u89 89),Z1160,Z1160⟩,Z2312,Z3672,(R Z6553 u119 119)⟩,⟨⟨(R u96 Z1444 96),(R Z7543 u82 82),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u49 Z2693 49),Z4038,(R (R Z6906 u74 74) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),(R Z6958 u82 82),(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1502,(R Z7590 u83 83),Z1502,Z1502⟩,(R Z2782 u114 114),Z4138⟩,⟨⟨Z518,(R (R Z7220 u74 74) u83 83),Z518,Z518⟩,⟨(R (R Z1787 u3 3) u33 33),Z7747,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z3108,Z4594⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z7331 u83 83),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R u48 Z2050 48),Z3455,Z4994⟩,⟨⟨(R u96 Z1242 96),(R Z7485 u119 119),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 (R u110 Z2387 110) 112),Z3767,(R (R Z6757 u68 68) u74 74)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z7028,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1547 96),(R (R Z7637 u85 85) u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R (R Z2892 u104 104) u128 128),Z4246⟩,⟨⟨Z618,(R (R Z7238 u74 74) u89 89),Z618,Z618⟩,⟨Z1871,(R Z7850 u119 119),Z1871,Z1871⟩,(R Z3181 u46 46),Z4714⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u83 83),(R (R Z7399 u82 82) u85 85),(R (R (R Z1039 u68 68) u82 82) u83 83),(R (R (R Z1039 u68 68) u82 82) u83 83)⟩,Z2156,Z3536,(R (R Z5977 u68 68) u83 83)⟩,⟨⟨Z1327,(R (R Z7505 u82 82) u85 85),Z1327,Z1327⟩,(R u113 Z2512 113),Z3854,(R (R Z6796 u68 68) u82 82)⟩⟩,⟨⟨⟨Z309,(R (R Z7176 u74 74) u85 85),Z309,Z309⟩,⟨(R u32 Z1582 32),(R Z7668 u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R Z2997 u114 114),Z4366⟩,⟨⟨Z676,(R Z7269 u74 74),Z676,Z676⟩,Z1943,(R (R (R Z3261 u111 111) u119 119) u128 128),Z4932⟩,⟨⟨Z1114,(R (R Z7419 u83 83) u119 119),Z1114,Z1114⟩,(R (R Z2238 u108 108) u111 111),Z3618,(R Z6365 u82 82)⟩,⟨⟨Z1376,(R Z7524 u82 82),Z1376,Z1376⟩,Z2671,Z3878,(R (R Z6823 u68 68) u85 85)⟩⟩,⟨⟨⟨(R (R Z403 u80 80) u104 104),(R (R (R Z7204 u74 74) u82 82) u89 89),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u96 Z1649 96),(R Z7696 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z3050,Z4462⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z7310 u82 82),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,Z1990,Z3385,Z4967⟩,⟨⟨Z1167,Z7444,Z1167,Z1167⟩,(R Z2319 u46 46),Z3701,(R (R Z6717 u68 68) u82 82)⟩,⟨⟨(R u96 Z1451 96),(R Z7551 u82 82),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u49 Z2700 49),Z4060,(R Z6914 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),(R Z6974 u85 85),(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z7601 u83 83) u119 119),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,Z2807,Z4158⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z7224 u74 74) u83 83),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1796,(R Z7763 u119 119),Z1796,Z1796⟩,Z3121,Z4614⟩,⟨⟨Z992,(R (R Z7339 u85 85) u119 119),Z992,Z992⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3488,Z5000⟩,⟨⟨Z1255,(R (R Z7491 u82 82) u83 83),Z1255,Z1255⟩,(R u110 Z2399 110),Z3774,(R (R Z6762 u68 68) u74 74)⟩⟩,⟨⟨⟨Z261,Z7058,Z261,Z261⟩,⟨(R u96 Z1557 96),(R (R Z7642 u85 85) u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u113 Z2933 113),Z4286⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R (R Z7243 u74 74) u89 89),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,(R (R Z1897 u5 5) u33 33),(R u110 Z3190 110),Z4905⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R Z7403 u82 82),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,Z2170,Z3560,(R Z6205 u74 74)⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R Z7511 u82 82) u85 85),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,(R u113 Z2517 113),Z3861,(R (R Z6800 u68 68) u82 82)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R (R Z7189 u74 74) u83 83),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1602 96),(R (R Z7678 u85 85) u119 119),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z3009,Z4394⟩,⟨⟨(R Z697 u46 46),(R Z7275 u74 74),(R Z697 u46 46),(R Z697 u46 46)⟩,Z1957,(R u48 (R u32 Z3283 32) 48),Z4940⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z7427 u85 85),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,(R u48 Z2255 48),Z3649,(R Z6415 u83 83)⟩,⟨⟨Z1413,(R Z7529 u82 82),Z1413,Z1413⟩,(R Z2675 u114 114),Z3886,(R (R (R Z6835 u68 68) u89 89) u119 119)⟩⟩,⟨⟨⟨(R u65 Z447 65),(R (R Z7208 u74 74) u82 82),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7711 u89 89),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3060,Z4486⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7315 u82 82),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2002,Z3424,Z4972⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z7450,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,(R u110 Z2329 110),Z3716,(R (R Z6734 u68 68) u82 82)⟩,⟨⟨(R u96 Z1458 96),(R Z7558 u82 82),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2734,Z4080,Z6938⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17020 ok17020)
