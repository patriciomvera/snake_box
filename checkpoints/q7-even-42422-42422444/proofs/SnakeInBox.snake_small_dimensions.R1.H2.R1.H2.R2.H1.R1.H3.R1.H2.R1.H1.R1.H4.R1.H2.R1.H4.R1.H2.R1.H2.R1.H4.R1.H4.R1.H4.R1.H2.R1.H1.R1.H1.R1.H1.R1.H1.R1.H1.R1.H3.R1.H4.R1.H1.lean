import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s37893 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3326245) (lf 9224263827654508593166) (lf 286731)) (node (lf 97318524477583) (lf 963865983540641827) (lf 130855172161606) (lf 97318524477583)) (node (lf 114912724082829) (lf 6715398556030482104350) (lf 114912724082829) (lf 114912724082829)) (node (lf 136355549880488) (lf 1098966829294845966) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 13892837519) (lf 3539285) (lf 1098989367538040852) (lf 13892837519)) (node (lf 1098981675520925874) (lf 1080983764853276707) (lf 9003083073541012045894) (lf 1098981675520925874)) (node (lf 50033618231379) (lf 9150512894450206359592) (lf 50033618231379) (lf 50033618231379)) (node (lf 9445818464106941382832) (lf 17248337958) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10404369013426366930954) (lf 3359103) (lf 7453232287984164061210) (lf 10404369013426366930954)) (node (lf 1126004372998078618) (lf 9150404794865009737744) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564368537) (lf 9150512901047276126260) (lf 14564368537) (lf 14564368537)) (node (lf 140204713140467) (lf 1157555959674814538) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 10773132750418941878306) (lf 1143997876692082712) (lf 801730901544681508) (lf 10773132750418941878306)) (node (lf 581699) (lf 6862900449926877265948) (lf 581699) (lf 581699)) (node (lf 6376087639) (lf 9372026969911710318676) (lf 6376087639) (lf 6376087639)) (node (lf 3227907) (lf 8781541968785162420236) (lf 3227907) (lf 3227907)))) (node (node (node (lf 145140367032336) (lf 3277107) (lf 1125977980356362254) (lf 145140367032336)) (node (lf 7583703087) (lf 1080963973643788342) (lf 137453047332946) (lf 7583703087)) (node (lf 61028197523471) (lf 9371765731446508404766) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727060930667) (lf 141301337702420) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 936845490254913678) (lf 3228003) (lf 7748371183765775745046) (lf 936845490254913678)) (node (lf 93696104730989123407855638) (lf 6198790635077291409424) (lf 9224471026222716846154) (lf 93696104730989123407855638)) (node (lf 64327135158293) (lf 8043591158634331406380) (lf 64327135158293) (lf 64327135158293)) (node (lf 1675407238955171892) (lf 13556596769) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 85835946946058649289785356) (lf 783705503086960656) (lf 7305712378589747757082) (lf 85835946946058649289785356)) (node (lf 12685058221) (lf 6862891440528599253016) (lf 12685058221) (lf 12685058221)) (node (lf 67626072629275) (lf 9150666024534118629430) (lf 67626072629275) (lf 67626072629275)) (node (lf 9372076526007534436538) (lf 141303619682412) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 100617059377319) (lf 1144000075715338268) (lf 90167873208356) (lf 100617059377319)) (node (lf 118211393167559) (lf 8043555121041219354652) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967038111) (lf 9372081032898448162936) (lf 14967038111) (lf 14967038111)) (node (lf 3227913) (lf 909805195020632078) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9887797112474236461066) (lf 3440961) (lf 84670314397716) (lf 9887797112474236461066)) (node (lf 16174686353) (lf 927851479636181027) (lf 7453376416366379712562) (lf 16174686353)) (node (lf 131406606491847) (lf 8043708244528061857822) (lf 131406606491847) (lf 131406606491847)) (node (lf 69826438094895) (lf 1044923634303172630) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1252047977422454807) (lf 3441009) (lf 130851950936086) (lf 1252047977422454807)) (node (lf 3825639465) (lf 8043483056850111528976) (lf 1126030756914511980) (lf 3825639465)) (node (lf 103367511432038939215151126) (lf 7600977387255553949740) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826975031351) (lf 17248927854) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 52231030431771) (lf 1116971880478433296) (lf 8560235090792355086362) (lf 52231030431771)) (node (lf 8523341855) (lf 6715371531134182948888) (lf 8523341855) (lf 8523341855)) (node (lf 138003407855819) (lf 9298140900131284402234) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606975676) (lf 891789696731086860) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 128104447402149) (lf 1134993975837745182) (lf 801732000385220646) (lf 128104447402149)) (node (lf 15638143177) (lf 9150422815860589019164) (lf 15638143177) (lf 15638143177)) (node (lf 1827025) (lf 17248124940) (lf 1827025) (lf 1827025)) (node (lf 3195157) (lf 6125057700878335901710) (lf 3195157) (lf 3195157)))) (node (node (node (lf 25840603750411) (lf 3293515) (lf 16778215444) (lf 25840603750411)) (node (lf 64324987412517) (lf 981897974504865859) (lf 9224443991430813040690) (lf 64324987412517)) (node (lf 7583965261) (lf 8855220874082240544808) (lf 7583965261) (lf 7583965261)) (node (lf 1080995317913600174) (lf 141297579900954) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 118757994471574) (lf 3375481) (lf 909809595349286934) (lf 118757994471574)) (node (lf 67624059232307) (lf 6641602564839673528336) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973401685) (lf 9297996778346138517550) (lf 5973401685) (lf 5973401685)) (node (lf 1153058410180968632) (lf 1098976176418750514) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 8191210140627843104910) (lf 819738699561877528) (lf 7453232293481722200100) (lf 8191210140627843104910)) (node (lf 1564861) (lf 9150404799263056248856) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 9371927886321861476428) (lf 8389369941) (lf 8389369941)) (node (lf 1153061709118554302) (lf 7453232280287582666764) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 90673421238059478307602444) (lf 837764093187670060) (lf 9224443984833743274022) (lf 90673421238059478307602444)) (node (lf 120410416455883) (lf 9372026939125384740892) (lf 120410416455883) (lf 120410416455883)) (node (lf 1990891) (lf 9529729038) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 9530343438) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1368207) (lf 3260711) (lf 9002920913168100835342) (lf 1368207)) (node (lf 131403384938639) (lf 1116988373153112110) (lf 115462277578826) (lf 131403384938639)) (node (lf 14027432077) (lf 8043564129339985739806) (lf 14027432077) (lf 14027432077)) (node (lf 1117024664621220008) (lf 84664610144276) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 1187857) (lf 3490139) (lf 127551268519956) (lf 1187857)) (node (lf 1499191) (lf 1117024657037197379) (lf 945866980341727306) (lf 1499191)) (node (lf 1522266157846519874) (lf 9372026945722454507560) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 16443662515) (lf 1044926383820439590) (lf 16443662515) (lf 16443662515))) (node (node (lf 120409073885339) (lf 3473791) (lf 747682208457998362) (lf 120409073885339)) (node (lf 4094124061) (lf 9150485859658302554128) (lf 4094124061) (lf 4094124061)) (node (lf 9150562459341049888920) (lf 9371783759039157452854) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 139105067229371) (lf 1157552661676752978) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 99517413531813) (lf 810733699330375708) (lf 7748542328248197529636) (lf 99517413531813)) (node (lf 14228750536) (lf 7822131141761518780444) (lf 14228750536) (lf 14228750536)) (node (lf 6376054863) (lf 9150666042126304673878) (lf 6376054863) (lf 6376054863)) (node (lf 3293443) (lf 8781559983183671934988) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1812045835) (lf 3424565) (lf 747680004065902612) (lf 1812045835)) (node (lf 3288670225) (lf 1144014369366392867) (lf 15570223208) (lf 3288670225)) (node (lf 114912858300615) (lf 7822257243650597011486) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930605) (lf 134151224066068) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 46732801155093) (lf 3178857) (lf 91269531746326) (lf 46732801155093)) (node (lf 105015642841255) (lf 7600743184681767469072) (lf 9003056058540317540434) (lf 105015642841255)) (node (lf 14564368595) (lf 9371756731943835041836) (lf 14564368595) (lf 14564368595)) (node (lf 139104933028053) (lf 14093533217) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 103914386186381) (lf 837748700024881168) (lf 9002812833374113513498) (lf 103914386186381)) (node (lf 16980091053) (lf 6198817661073102192664) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608357357895706) (lf 9372080996614564446262) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732019261) (lf 1126030759531855982) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 100067236446375) (lf 783713201077731358) (lf 97867675353126) (lf 100067236446375)) (node (lf 117661570236615) (lf 6862999529118679597084) (lf 117661570236615) (lf 117661570236615)) (node (lf 9371950412022486253726) (lf 17247862817) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3178765) (lf 78073244581902) (lf 3178765) (lf 3178765)))) (node (node (node (lf 112711552966797) (lf 3547567) (lf 909817289648668692) (lf 112711552966797)) (node (lf 1378133375302656034) (lf 1080973869248479299) (lf 891810590673649714) (lf 1378133375302656034)) (node (lf 8781650092566125297862) (lf 8043735266125826129950) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503584176538449985582) (lf 141297311465494) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 118208171548823) (lf 3539313) (lf 7453286328980669349910) (lf 118208171548823)) (node (lf 8120639513) (lf 6715326490739862650896) (lf 8120639513) (lf 8120639513)) (node (lf 119311441748119) (lf 8855419034664868462636) (lf 119311441748119) (lf 119311441748119)) (node (lf 1684415537855774774) (lf 966689) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 86441664369572614550798358) (lf 1143993478645309456) (lf 9224317877447106904090) (lf 86441664369572614550798358)) (node (lf 17114325179) (lf 7527046284777389129752) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029675210) (lf 9372026955618059157562) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2089087) (lf 82472767504396) (lf 2089087) (lf 2089087))) (node (node (lf 828759099802173604) (lf 774711499381112872) (lf 8560199068592405823526) (lf 828759099802173604)) (node (lf 43435877294091) (lf 7600977378459460927516) (lf 43435877294091) (lf 43435877294091)) (node (lf 1810641) (lf 88520082161676) (lf 1810641) (lf 1810641)) (node (lf 3326229) (lf 738668411462385678) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9961448981879765196810) (lf 3490125) (lf 909835981346619412) (lf 9961448981879765196810)) (node (lf 64325524299797) (lf 1135020364117164099) (lf 909835983628353606) (lf 64325524299797)) (node (lf 7583965201) (lf 7896026211044618059816) (lf 7583965201) (lf 7583965201)) (node (lf 62129856946281) (lf 11006910500) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269787) (lf 3506553) (lf 9224281846451064619030) (lf 1269787)) (node (lf 11585104751533025091634) (lf 7895981161854204739600) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 5973385289) (lf 9371864819434403758126) (lf 5973385289) (lf 5973385289)) (node (lf 2056315) (lf 1157536168196784198) (lf 2056315) (lf 2056315))) (node (node (lf 270365) (lf 927825091357073432) (lf 97867541135396) (lf 270365)) (node (lf 2105535) (lf 9371864807339775852568) (lf 2105535) (lf 2105535)) (node (lf 8389369885) (lf 9372081008709192351820) (lf 8389369885) (lf 8389369885)) (node (lf 2105473) (lf 115458116829196) (lf 2105473) (lf 2105473))) (node (node (lf 103365905588388) (lf 927836086473351212) (lf 111062620389426) (lf 103365905588388)) (node (lf 1053962173398221003) (lf 6862945487022662680606) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 66528037642281) (lf 801729253887852558) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522845) (lf 137448483930126) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1630375) (lf 3391789) (lf 945833994321805326) (lf 1630375)) (node (lf 1071953480082833550) (lf 837768491234181172) (lf 134153975529546) (lf 1071953480082833550)) (node (lf 44535523139655) (lf 7896017198347805163550) (lf 44535523139655) (lf 44535523139655)) (node (lf 7315742795) (lf 141298250317844) (lf 7315742795) (lf 7315742795))) (node (node (lf 5435957261) (lf 3408225) (lf 6567734527049943171094) (lf 5435957261)) (node (lf 65425170161715) (lf 1144046255204073539) (lf 9003056054142271029322) (lf 65425170161715)) (node (lf 133055269994707) (lf 7600842279266732589100) (lf 133055269994707) (lf 133055269994707)) (node (lf 2007157) (lf 141298385207334) (lf 2007157) (lf 2007157))) (node (node (lf 981886983952629915) (lf 684626312694005776) (lf 111061009776666) (lf 981886983952629915)) (node (lf 8389107765) (lf 7896134284241535614992) (lf 8389107765) (lf 8389107765)) (node (lf 52232909905995) (lf 9371864823832450269238) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204578660539) (lf 141301337997394) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 12080971941) (lf 954848888547205148) (lf 9002920925262728740900) (lf 12080971941)) (node (lf 1736908) (lf 9150296715071022415900) (lf 1736908) (lf 1736908)) (node (lf 6375989279) (lf 9372081014206750490710) (lf 6375989279) (lf 6375989279)) (node (lf 3416479) (lf 945832894810177548) (lf 3416479) (lf 3416479)))) (node (node (node (lf 5033385995) (lf 3359035) (lf 82471291109396) (lf 5033385995)) (node (lf 11879702697) (lf 963872580610506787) (lf 966764) (lf 11879702697)) (node (lf 114912858267791) (lf 9150422816960100646942) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429788193594314407980) (lf 10066599958) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1243039680132481045) (lf 3178861) (lf 9002758787979561713686) (lf 1243039680132481045)) (node (lf 855785096552530086) (lf 9297843639466133225488) (lf 1098993765584830546) (lf 855785096552530086)) (node (lf 16443482325) (lf 8043618180232095678508) (lf 16443482325) (lf 16443482325)) (node (lf 1135043461982863572) (lf 15570108449) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 8117414157133615939724) (lf 927820693310300176) (lf 8560181047596826542106) (lf 8117414157133615939724)) (node (lf 4228341807) (lf 6862900447727854010392) (lf 4228341807) (lf 4228341807)) (node (lf 138003542139083) (lf 9371864826031473524794) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658419772) (lf 1157562559563251828) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 2751782949) (lf 927828389891956766) (lf 127554489745446) (lf 2751782949)) (node (lf 7047028807) (lf 7896026204447548293148) (lf 7047028807) (lf 7047028807)) (node (lf 1056863) (lf 141296639574028) (lf 1056863) (lf 1056863)) (node (lf 3211535) (lf 7453160223793056235534) (lf 3211535) (lf 3211535)))) (node (node (node (lf 112161730035853) (lf 3260743) (lf 13288128532) (lf 112161730035853)) (node (lf 133603213615283) (lf 1144024264971190339) (lf 9002920932959310135346) (lf 133603213615283)) (node (lf 8781650092566125265038) (lf 9150566932148176764958) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735759) (lf 17248239642) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14429905047) (lf 3309941) (lf 9002812831175090257942) (lf 14429905047)) (node (lf 16711622839) (lf 7895918111459421437968) (lf 16711622839) (lf 16711622839)) (node (lf 122609976533143) (lf 9372026947921477763116) (lf 122609976533143) (lf 122609976533143)) (node (lf 66528440393785) (lf 16778535034) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 105014032031895) (lf 711652306357305368) (lf 1125984577426128922) (lf 105014032031895)) (node (lf 12819226783) (lf 7600842268271616311320) (lf 12819226783) (lf 12819226783)) (node (lf 9224362949183415074970) (lf 8855401035659521736776) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 115457138711704186634747998) (lf 8781343810401557757964) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1044936280432255142) (lf 918826688061136936) (lf 8560235097389424853030) (lf 1044936280432255142)) (node (lf 50033081278475) (lf 8043735265026314502172) (lf 50033081278475) (lf 50033081278475)) (node (lf 2105561) (lf 1125988426924900364) (lf 2105561) (lf 2105561)) (node (lf 3293463) (lf 7453232281387094294542) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9961593105864873598986) (lf 3162451) (lf 1071965570347876372) (lf 9961593105864873598986)) (node (lf 101716973740197) (lf 1117009263874179107) (lf 945864780647383110) (lf 101716973740197)) (node (lf 14027448465) (lf 9371765736944066543656) (lf 14027448465) (lf 14027448465)) (node (lf 111225898279994892218925104) (lf 90170758889508) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 50029725442059) (lf 3244411) (lf 9224416954439885979670) (lf 50029725442059)) (node (lf 105015911276699) (lf 9297933711458680799248) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973286937) (lf 9372062977818008420398) (lf 5973286937) (lf 5973286937)) (node (lf 68727732002875) (lf 141300532609094) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1319069) (lf 981868287690563608) (lf 127554355527716) (lf 1319069)) (node (lf 2105533) (lf 9150666008041444212760) (lf 2105533) (lf 2105533)) (node (lf 14832853149) (lf 9150548944137946316878) (lf 14832853149) (lf 14832853149)) (node (lf 1056881) (lf 134149814779916) (lf 1056881) (lf 1056881))) (node (node (lf 846773498580074636) (lf 1135001672419213347) (lf 130853829984306) (lf 846773498580074636)) (node (lf 128657491869899) (lf 8855193846986918133790) (lf 128657491869899) (lf 128657491869899)) (node (lf 1621361844068098088) (lf 1157536164438687758) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3473695) (lf 9002812826777043746830) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 4899282961) (lf 3457327) (lf 9224317870850037137422) (lf 4899282961)) (node (lf 1450033) (lf 927841584031490102) (lf 14093746258) (lf 1450033)) (node (lf 43435743043599) (lf 7896026205547059920926) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846282987) (lf 97867339808788) (lf 16846282987) (lf 16846282987))) (node (node (lf 114910844559501) (lf 3514795) (lf 6125057705276382412822) (lf 114910844559501)) (node (lf 34638307581975) (lf 1144050653250650179) (lf 1126010965705195594) (lf 34638307581975)) (node (lf 64327403610195) (lf 7527082324569524437036) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727329169461) (lf 17248436274) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15944730714125) (lf 756683904920084496) (lf 130852219371546) (lf 15944730714125)) (node (lf 12685107381) (lf 6198808653873847435288) (lf 12685107381) (lf 12685107381)) (node (lf 52232909840411) (lf 9371900852629469298742) (lf 52232909840411) (lf 52232909840411)) (node (lf 9372081034555501134010) (lf 141302814392424) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 10846928735012546469922) (lf 1116978477548199964) (lf 8781596025174830497828) (lf 10846928735012546469922)) (node (lf 12027664488512367419458) (lf 8043537106642709839900) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 17114587355) (lf 9372063002007264231514) (lf 17114587355) (lf 17114587355)) (node (lf 3547567) (lf 675618010907705358) (lf 3547567) (lf 3547567)))) (node (node (node (lf 24740957921293) (lf 3522875) (lf 909811792090447892) (lf 24740957921293)) (node (lf 11879686289) (lf 1116994970222878778) (lf 137454926381166) (lf 11879686289)) (node (lf 113813078204559) (lf 9150485867354883948574) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826572574827) (lf 1157522970835828758) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 47830836387863) (lf 3285391) (lf 111060741341206) (lf 47830836387863)) (node (lf 855784546461073558) (lf 6420169578360718196752) (lf 1071972167954841682) (lf 855784546461073558)) (node (lf 65426781003847) (lf 7896107278036934131756) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135043461982617780) (lf 1319020) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 34636696870935) (lf 963849490866397200) (lf 9224263834251578359834) (lf 34636696870935)) (node (lf 4228309023) (lf 8855148807692109463576) (lf 4228309023) (lf 4228309023)) (node (lf 122610245066907) (lf 9298122885732774887482) (lf 122610245066907) (lf 122610245066907)) (node (lf 139105067245757) (lf 7305550241306580729868) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 7046832169) (lf 981871586225709086) (lf 11141038118) (lf 7046832169)) (node (lf 14564270279) (lf 7600896313666168111132) (lf 14564270279) (lf 14564270279)) (node (lf 729121) (lf 1157515273583230988) (lf 729121) (lf 729121)) (node (lf 3457297) (lf 6051225688587089690638) (lf 3457297) (lf 3457297)))) (node (node (node (lf 43431850270731) (lf 3162443) (lf 884756) (lf 43431850270731)) (node (lf 133053390700723) (lf 1135019264605519907) (lf 945853785531105330) (lf 133053390700723)) (node (lf 5436465225) (lf 9372026940224896368670) (lf 5436465225) (lf 5436465225)) (node (lf 140203773485231) (lf 1044919782924886042) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 31337759301653) (lf 3252619) (lf 9002902903167637831702) (lf 31337759301653)) (node (lf 12416524441) (lf 7895963147455695224848) (lf 12416524441) (lf 12416524441)) (node (lf 972895731106496662) (lf 7600878309163263246382) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 113643749955258445145505848) (lf 1157533967831318578) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 122608365592719) (lf 783709901133471768) (lf 9224470999834437779482) (lf 122608365592719)) (node (lf 516157) (lf 7600869289869380583448) (lf 516157) (lf 516157)) (node (lf 6241869901) (lf 9372062992111659581512) (lf 6241869901) (lf 6241869901)) (node (lf 140204578824415) (lf 7453223273088327909388) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 33538124849165) (lf 1116985074618228776) (lf 1071947978162143270) (lf 33538124849165)) (node (lf 99739700883462732043010058) (lf 9150566931048665137180) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9445732885817342951584) (lf 1157507577135939598) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3490073) (lf 108861181181966) (lf 3490073) (lf 3490073)))) (node (node (node (lf 96217938927759) (lf 3293523) (lf 945866977925742612) (lf 96217938927759)) (node (lf 134702322573477) (lf 1117010363385823299) (lf 9224416980828165046342) (lf 134702322573477)) (node (lf 16174948553) (lf 9371846801737359360040) (lf 16174948553) (lf 16174948553)) (node (lf 132506789224625) (lf 90170758971428) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 50031738740763) (lf 3441021) (lf 8781388854094412939290) (lf 50031738740763)) (node (lf 1126004373065261234) (lf 7822203192758487072784) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16711885015) (lf 8043618184630142189620) (lf 16711885015) (lf 16711885015)) (node (lf 67627146502203) (lf 945866983227408458) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 319523) (lf 1116976278525206552) (lf 11006820388) (lf 319523)) (node (lf 1450145) (lf 6346391615862070296604) (lf 1450145) (lf 1450145)) (node (lf 16980353229) (lf 9372026966613175435342) (lf 16980353229) (lf 16980353229)) (node (lf 2105585) (lf 7453376395475658784780) (lf 2105585) (lf 2105585))) (node (node (lf 61026049777679) (lf 900815587818102830) (lf 111063962566726) (lf 61026049777679)) (node (lf 59928551710733) (lf 6862963501421172195358) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905372803241) (lf 88520216379406) (lf 136905372803241) (lf 136905372803241)) (node (lf 3195173) (lf 8560181040999756775438) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 548875) (lf 3162407) (lf 7748542316153569624078) (lf 548875)) (node (lf 131403519221927) (lf 963865983540813870) (lf 134153707094086) (lf 131403519221927)) (node (lf 14832738507) (lf 6862972508620426952734) (lf 14832738507) (lf 14832738507)) (node (lf 131957033337000) (lf 88520216461326) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 13892968591) (lf 3424599) (lf 111058593857556) (lf 13892968591)) (node (lf 1098979476296319140) (lf 1080983764853276739) (lf 1071965570885075014) (lf 1098979476296319140)) (node (lf 12470404365078758056002) (lf 8855401018067335692328) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 1153054011328954544) (lf 1157522971909570598) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 10404369013426501148682) (lf 3383707) (lf 747682207786909722) (lf 10404369013426501148682)) (node (lf 1548349) (lf 9371765723749927010320) (lf 1548349) (lf 1548349)) (node (lf 16711885001) (lf 9298086853637220974644) (lf 16711885001) (lf 16711885001)) (node (lf 140204713140459) (lf 1098989370558283850) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1315075283132653602) (lf 711654507528044572) (lf 9224173767756588924964) (lf 1315075283132653602)) (node (lf 614467) (lf 7379409283991684235292) (lf 614467) (lf 614467)) (node (lf 6376087631) (lf 8855419057754612645974) (lf 6376087631) (lf 6376087631)) (node (lf 3252619) (lf 9002902897670079692812) (lf 3252619) (lf 3252619)))) (node (node (node (lf 145140367032344) (lf 3309875) (lf 9224443971639603740686) (lf 145140367032344)) (node (lf 3288703017) (lf 1116992771199516707) (lf 15570141288) (lf 3288703017)) (node (lf 100949364644900102929465414) (lf 7379535385880762466334) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722712141) (lf 141302814277652) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 936845490254913676) (lf 3260771) (lf 8781388851895389683734) (lf 936845490254913676)) (node (lf 93696104730989123407757334) (lf 6346364587667236257808) (lf 1126010965705277514) (lf 93696104730989123407757334)) (node (lf 12544200349672429731860) (lf 8855247897879028072492) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 136905641320629) (lf 13557309514) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 85837127663781805736280084) (lf 783705504496336912) (lf 7748434236359582302234) (lf 85837127663781805736280084)) (node (lf 12685058205) (lf 7526974227183351070744) (lf 12685058205) (lf 12685058205)) (node (lf 104576584825608357357961290) (lf 9372026953419035902006) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2072701) (lf 17247944812) (lf 2072701) (lf 2072701))) (node (node (lf 11745435815) (lf 756691601501478942) (lf 1125990074984267812) (lf 11745435815)) (node (lf 13893181639) (lf 6862972507520915324956) (lf 13893181639) (lf 13893181639)) (node (lf 17114587343) (lf 10805583892) (lf 17114587343) (lf 17114587343)) (node (lf 3260681) (lf 945833992576466958) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9887797121270329483274) (lf 3473729) (lf 1125984577425457172) (lf 9887797121270329483274)) (node (lf 1466419) (lf 963880277192015939) (lf 7748524321546269409330) (lf 1466419)) (node (lf 122609439662223) (lf 9150512888952648220702) (lf 122609439662223) (lf 122609439662223)) (node (lf 13503584177088541573198) (lf 1157552657650221078) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 1252047979033067543) (lf 3457393) (lf 134150485868566) (lf 1252047979033067543)) (node (lf 3825639449) (lf 6198817656675055681552) (lf 137447141720172) (lf 3825639449)) (node (lf 103367511432038939215052822) (lf 9371864818334892130348) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1684415537923154006) (lf 16375513121) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 34636696838159) (lf 1116971880478695440) (lf 8781596019677272358938) (lf 34636696838159)) (node (lf 12819325111) (lf 7895963151853741735960) (lf 12819325111) (lf 12819325111)) (node (lf 120410684874907) (lf 9371927876426256826426) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872513900345000124) (lf 909804095509004300) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 128104984289447) (lf 1134993975838007326) (lf 8781451911086266007590) (lf 128104984289447)) (node (lf 1044953874766045382) (lf 9297996768450533867548) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 2105567) (lf 891801246301208588) (lf 2105567) (lf 2105567)) (node (lf 3227925) (lf 90169483231246) (lf 3227925) (lf 3227925)))) (node (node (node (lf 43432789794827) (lf 3342667) (lf 909824986230177812) (lf 43432789794827)) (node (lf 64324987412501) (lf 1080977167783411747) (lf 9224471013028577312818) (lf 64324987412501)) (node (lf 5436448785) (lf 9150368779262130241576) (lf 5436448785) (lf 5436448785)) (node (lf 1144046262788145326) (lf 1157562553523453978) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 972878685320454294) (lf 3408249) (lf 8781559988681230073878) (lf 972878685320454294)) (node (lf 67624193450035) (lf 6862963493724590800912) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973401673) (lf 9371783754641110941742) (lf 5973401673) (lf 5973401673)) (node (lf 1153058410180837560) (lf 97867340365874) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 8191210140627843072142) (lf 837753097467224088) (lf 8781397866791225835556) (lf 8191210140627843072142)) (node (lf 1564857) (lf 9371765728147973521432) (lf 1564857) (lf 1564857)) (node (lf 6241820701) (lf 9150666036628746534988) (lf 6241820701) (lf 6241820701)) (node (lf 1153061709118423230) (lf 97865930522636) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 97318390243469) (lf 900814488306286627) (lf 1098969576463302694) (lf 97318390243469)) (node (lf 129206509478091) (lf 6346436652957855711262) (lf 129206509478091) (lf 129206509478091)) (node (lf 1982698) (lf 10805690382) (lf 1982698) (lf 1982698)) (node (lf 3440925) (lf 130851414065166) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1630351) (lf 3309863) (lf 909805197973864462) (lf 1630351)) (node (lf 131404458745999) (lf 1135002771931029550) (lf 127556905664586) (lf 131404458745999)) (node (lf 14832738445) (lf 8855220868584682405918) (lf 14832738445) (lf 14832738445)) (node (lf 1925227) (lf 84671052595220) (lf 1925227) (lf 1925227))) (node (node (lf 1140973581) (lf 3539291) (lf 134148204101652) (lf 1140973581)) (node (lf 65424767508531) (lf 1135039055815114787) (lf 9224317903835385970762) (lf 65424767508531)) (node (lf 120410953392339) (lf 9372062974519473537064) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315731) (lf 141298385125414) (lf 16846315731) (lf 16846315731))) (node (node (lf 120409073901723) (lf 3506559) (lf 9224119719063502241818) (lf 120409073901723)) (node (lf 8389107771) (lf 7600977371862391160848) (lf 8389107771) (lf 8389107771)) (node (lf 1794139) (lf 8855337975369133785142) (lf 1794139) (lf 1794139)) (node (lf 139105067163867) (lf 141301337915474) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 98967590600869) (lf 819740898585133084) (lf 8560199067492894195748) (lf 98967590600869)) (node (lf 14228750536) (lf 7895918118056491204636) (lf 14228750536) (lf 14228750536)) (node (lf 8523604055) (lf 9298239994716249522262) (lf 8523604055) (lf 8523604055)) (node (lf 3318163) (lf 9002920912068589207564) (lf 3318163) (lf 3318163)))) (node (node (node (lf 5033271307) (lf 3359031) (lf 10066509844) (lf 5033271307)) (node (lf 7583703081) (lf 1144014369366499382) (lf 137454523727976) (lf 7583703081)) (node (lf 131405666967755) (lf 7896044219945569435678) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129722466349) (lf 10805493780) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 46732801187861) (lf 3211625) (lf 7453232285785140805654) (lf 46732801187861)) (node (lf 105015642841239) (lf 7895891089861657165840) (lf 1044950570190569554) (lf 105015642841239)) (node (lf 14832804051) (lf 7896026213243641315372) (lf 14832804051) (lf 14832804051)) (node (lf 139104933028021) (lf 14094180434) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 121506572230797) (lf 900799095143424016) (lf 801725403986542618) (lf 121506572230797)) (node (lf 16980091037) (lf 6346391613663047041048) (lf 16980091037) (lf 16980091037)) (node (lf 121510733439179) (lf 8043681238323460374586) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 134151224082548) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1384489) (lf 819741998096760862) (lf 108862791794726) (lf 1384489)) (node (lf 1646665) (lf 8043591149838238384156) (lf 1646665) (lf 1646665)) (node (lf 778333) (lf 137449759055994) (lf 778333) (lf 778333)) (node (lf 3195149) (lf 6124994650483552600078) (lf 3195149) (lf 3195149)))) (node (node (node (lf 94568470151309) (lf 3162439) (lf 11140382740) (lf 94568470151309)) (node (lf 1378133375436873762) (lf 1117002666804314147) (lf 8560199075189475590194) (lf 1378133375436873762)) (node (lf 8191291231262545068174) (lf 8855401012569777553438) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735787) (lf 738678859909857306) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12282175639) (lf 3178869) (lf 8560090973405255712790) (lf 12282175639)) (node (lf 12416639157) (lf 6862900443329807499280) (lf 12416639157) (lf 12416639157)) (node (lf 122609976631495) (lf 9150566939844758159404) (lf 122609976631495) (lf 122609976631495)) (node (lf 2039929) (lf 1319030) (lf 2039929) (lf 2039929))) (node (node (lf 86441664369572614550798350) (lf 1143993478645571600) (lf 9224416956638909235226) (lf 86441664369572614550798350)) (node (lf 12819292335) (lf 7822194189957278826520) (lf 12819292335) (lf 12819292335)) (node (lf 8191345281055680184474) (lf 9372062984415078187066) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 69827243729007) (lf 6051225687487578062860) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 8560118009301034123428) (lf 783718697226534947) (lf 8781559997477323096102) (lf 8560118009301034123428)) (node (lf 58829979623499) (lf 8043699236229295472668) (lf 58829979623499) (lf 58829979623499)) (node (lf 2105565) (lf 141296640294924) (lf 2105565) (lf 2105565)) (node (lf 3162391) (lf 8781388847497343172622) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9961593097067841052682) (lf 3359055) (lf 945864778902454292) (lf 9961593097067841052682)) (node (lf 64324987297813) (lf 1144027563506122787) (lf 9002920943954426413126) (lf 64324987297813)) (node (lf 14027448525) (lf 8855256902879259574312) (lf 14027448525) (lf 14027448525)) (node (lf 62129722695761) (lf 17248321572) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 32437673631771) (lf 3539321) (lf 8560235088593331830806) (lf 32437673631771)) (node (lf 11585104751533025091610) (lf 8043555114444149587984) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8120901717) (lf 9150512897748741242926) (lf 8120901717) (lf 8120901717)) (node (lf 69827377979499) (lf 945864784204152902) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 270361) (lf 954846689523687448) (lf 108862657576996) (lf 270361)) (node (lf 1548473) (lf 7896134288639582126104) (lf 1548473) (lf 1548473)) (node (lf 14832853205) (lf 8855392031758801862734) (lf 14832853205) (lf 14832853205)) (node (lf 1056895) (lf 127552744914956) (lf 1056895) (lf 1056895))) (node (node (lf 96768634421388) (lf 981879282807103532) (lf 115460666966066) (lf 96768634421388)) (node (lf 119860593524939) (lf 7379454321087469649950) (lf 119860593524939) (lf 119860593524939)) (node (lf 62129453998121) (lf 891801246435426318) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359007) (lf 7453286324582622838798) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 108862792450190) (lf 3457325) (lf 8781596013080202592270) (lf 108862792450190)) (node (lf 1071961176731410574) (lf 963869282075574307) (lf 13556957258) (lf 1071961176731410574)) (node (lf 44535523106831) (lf 8043591150937750011934) (lf 44535523106831) (lf 44535523106831)) (node (lf 8255299691) (lf 270356) (lf 8255299691) (lf 8255299691))) (node (node (lf 82209907429036952849072140) (lf 3440993) (lf 8781343815899115896854) (lf 82209907429036952849072140)) (node (lf 30239992635415) (lf 1135043453861691427) (lf 9224416983027188301898) (lf 30239992635415)) (node (lf 133055538430163) (lf 6715425585324827770924) (lf 133055538430163) (lf 133055538430163)) (node (lf 68727597867093) (lf 11945787425) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 119859250954395) (lf 702640711203520528) (lf 115459056353306) (lf 119859250954395)) (node (lf 4094009373) (lf 9372026932528314974224) (lf 4094009373) (lf 4094009373)) (node (lf 67626341195859) (lf 7896134305132256542774) (lf 67626341195859) (lf 67626341195859)) (node (lf 138005018534075) (lf 141302814310504) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 12081004709) (lf 963856087936163868) (lf 909817292601770020) (lf 12081004709)) (node (lf 1630279) (lf 9297870667660967264284) (lf 1630279) (lf 1630279)) (node (lf 8523603999) (lf 9150666044325327929434) (lf 8523603999) (lf 8523603999)) (node (lf 3449251) (lf 8781596011980690964492) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1155085) (lf 3391803) (lf 10334978068) (lf 1155085)) (node (lf 11879702673) (lf 981886979388497978) (lf 16778215532) (lf 11879702673)) (node (lf 131405666967695) (lf 9297996769550045495326) (lf 131405666967695) (lf 131405666967695)) (node (lf 13429734148749316948012) (lf 10805755926) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 1243039680132513813) (lf 3244397) (lf 9224119716864478986262) (lf 1243039680132513813)) (node (lf 855785096552530070) (lf 9371630615761105649680) (lf 115456640647250) (lf 855785096552530070)) (node (lf 1098999269854716114) (lf 8855274919476792344620) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1135043461982863540) (lf 15570575464) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 990895282853224588) (lf 927820693310562320) (lf 891797395863027738) (lf 990895282853224588)) (node (lf 4228341791) (lf 7600770210677578252312) (lf 4228341791) (lf 4228341791)) (node (lf 138003542139035) (lf 8043708259921224646714) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672658288700) (lf 137449758998646) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 57727112241189) (lf 954849988058832926) (lf 11140956198) (lf 57727112241189)) (node (lf 7047094345) (lf 9371765730346996776988) (lf 7047094345) (lf 7047094345)) (node (lf 761945) (lf 725162012774154252) (lf 761945) (lf 761945)) (node (lf 3244303) (lf 7748308128972945932302) (lf 3244303) (lf 3244303)))) (node (node (node (lf 918828892453732493) (lf 3293511) (lf 13556596756) (lf 918828892453732493)) (node (lf 102266796671155) (lf 1080976068271767587) (lf 909824989183164466) (lf 102266796671155)) (node (lf 8781650092016033906830) (lf 9298140884738121613342) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735727) (lf 891801247240732698) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 963870386419859607) (lf 3342709) (lf 9224173760060007530518) (lf 963870386419859607)) (node (lf 12416622761) (lf 8043492064049366286352) (lf 12416622761) (lf 12416622761)) (node (lf 999917878962176198) (lf 9372062976718496792620) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 66528306077785) (lf 16778272890) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 122606218076311) (lf 711652308504789016) (lf 9003083049351756234778) (lf 122606218076311)) (node (lf 17114325167) (lf 7895990173451506008088) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956382669815962) (lf 9150548940839411433544) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457138711704186634616894) (lf 9224065668171392303116) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1044936280432255140) (lf 1080956277062172707) (lf 945847188461338662) (lf 1044936280432255140)) (node (lf 58829174300683) (lf 9298122869240100470812) (lf 58829174300683) (lf 58829174300683)) (node (lf 1777825) (lf 88520215658510) (lf 1777825) (lf 1777825)) (node (lf 3326231) (lf 8781397854696597929998) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10671497359) (lf 3195219) (lf 1098987168514752532) (lf 10671497359)) (node (lf 134702591025331) (lf 1144030862041055299) (lf 8781596043866528170054) (lf 134702591025331)) (node (lf 14027432137) (lf 8043618178033072422952) (lf 14027432137) (lf 14027432137)) (node (lf 132507192074449) (lf 141298250907684) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 50031738724379) (lf 3277179) (lf 9224443976037650251798) (lf 50031738724379)) (node (lf 138001528610995) (lf 6715398548333900709904) (lf 138001528610995) (lf 138001528610995)) (node (lf 8120901657) (lf 9372080992216517935150) (lf 8120901657) (lf 8120901657)) (node (lf 68727731871803) (lf 1071965573770756166) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1319065) (lf 1080947480969109528) (lf 11006738468) (lf 1319065)) (node (lf 1515697) (lf 9372026936926361485336) (lf 1515697) (lf 1515697)) (node (lf 14832804045) (lf 9371909873022863589454) (lf 14832804045) (lf 14832804045)) (node (lf 2105599) (lf 9396207628) (lf 2105599) (lf 2105599))) (node (node (lf 1433647) (lf 1135001672419401772) (lf 134152364916786) (lf 1433647)) (node (lf 1679437) (lf 9371702681051725103134) (lf 1679437) (lf 1679437)) (node (lf 1621357445551554600) (lf 945844441963970574) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3490079) (lf 801718806916775950) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 4899282969) (lf 3506479) (lf 1044913186124136462) (lf 4899282969)) (node (lf 3288719405) (lf 954863182198259747) (lf 130855977467986) (lf 3288719405)) (node (lf 61028197556239) (lf 8043600158137004769310) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040943819) (lf 108862456250388) (lf 16040943819) (lf 16040943819))) (node (node (lf 792721505079378060) (lf 3539297) (lf 90170020102166) (lf 792721505079378060)) (node (lf 65425170161703) (lf 1144052852273938499) (lf 9003083075740035301450) (lf 65425170161703)) (node (lf 48933972369429) (lf 7600869300864496861228) (lf 48933972369429) (lf 48933972369429)) (node (lf 1675407239156768852) (lf 13288128545) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 33537051025429) (lf 756683906732064784) (lf 134150754304026) (lf 33537051025429)) (node (lf 12685107373) (lf 6346382606463792283672) (lf 12685107373) (lf 12685107373)) (node (lf 67626072694859) (lf 8855401025763917086774) (lf 67626072694859) (lf 67626072694859)) (node (lf 9372081034555501002938) (lf 1126027460996972648) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1324083581899038754) (lf 1116978477548462108) (lf 945846089620799524) (lf 1324083581899038754)) (node (lf 1468216364308684866) (lf 6641602571436743295004) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 14967070879) (lf 9298276037806919712880) (lf 14967070879) (lf 14967070879)) (node (lf 3383707) (lf 9529622542) (lf 3383707) (lf 3383707)))) (node (node (node (lf 42333143965709) (lf 3350935) (lf 945840589646282772) (lf 42333143965709)) (node (lf 16174686381) (lf 1135009369000796218) (lf 16375529588) (lf 16174686381)) (node (lf 131406606491851) (lf 8043699237328807100446) (lf 131406606491851) (lf 131406606491851)) (node (lf 69826572574799) (lf 891801246972297238) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 47832447000599) (lf 3342703) (lf 115458787917846) (lf 47832447000599)) (node (lf 3825655849) (lf 6862891436130552741904) (lf 9224444009022999085138) (lf 3825655849)) (node (lf 47834326425623) (lf 8043681230626878980140) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827109511255) (lf 2105452) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 52228882915351) (lf 981863889644314640) (lf 8560199061995336056858) (lf 52228882915351)) (node (lf 8523341879) (lf 9371657641756916432920) (lf 8523341879) (lf 8523341879)) (node (lf 138003676356811) (lf 9371909862027747311674) (lf 138003676356811) (lf 138003676356811)) (node (lf 139105067049149) (lf 7453124193896525578252) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 7046897705) (lf 1080950779503992862) (lf 137450094542886) (lf 7046897705)) (node (lf 15638012103) (lf 7822257242551085383708) (lf 15638012103) (lf 15638012103)) (node (lf 106390194915959185433296928) (lf 747686058225090572) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490065) (lf 84671925010446) (lf 3490065) (lf 3490065)))) (node (node (node (lf 25840603766799) (lf 3195211) (lf 15972810772) (lf 25840603766799)) (node (lf 1482805) (lf 1135019264605519939) (lf 8781596032871411892274) (lf 1482805)) (node (lf 7583965263) (lf 9372080983420424912926) (lf 7583965263) (lf 7583965263)) (node (lf 140203773255855) (lf 1044919784603189274) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 3825410069) (lf 3277175) (lf 9224263832052555104278) (lf 3825410069)) (node (lf 16711622825) (lf 8043537100045640073232) (lf 16711622825) (lf 16711622825)) (node (lf 999917878962077846) (lf 7896026214343152943150) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 113643749955257345633878072) (lf 909824992068845618) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7010483411371519295630) (lf 783709902542848024) (lf 1125984577426210842) (lf 7010483411371519295630)) (node (lf 516145) (lf 7896017195049270280216) (lf 516145) (lf 516145)) (node (lf 8389369947) (lf 9372081006510169096264) (lf 8389369947) (lf 8389369947)) (node (lf 140204578824383) (lf 7748371178268217606156) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 59926403915789) (lf 1134999473396146216) (lf 91267384836134) (lf 59926403915789)) (node (lf 99740291179273090748661770) (lf 9298140883638609985564) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 876611) (lf 725164211931660302) (lf 876611) (lf 876611)) (node (lf 3244315) (lf 111060204470286) (lf 3244315) (lf 3244315)))) (node (node (node (lf 113810124972175) (lf 3342675) (lf 1044946171204288532) (lf 113810124972175)) (node (lf 134702591025317) (lf 1135024762163740707) (lf 1071965570348187718) (lf 134702591025317)) (node (lf 14027399313) (lf 9371864816135868874792) (lf 14027399313) (lf 14027399313)) (node (lf 1153054011731804368) (lf 11140382753) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 50031738707979) (lf 3473789) (lf 738675009203240986) (lf 50031738707979)) (node (lf 9224227824150620029082) (lf 7895990169053459496976) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564384921) (lf 9371864822732938641460) (lf 14564384921) (lf 14564384921)) (node (lf 13946306041455445885018) (lf 1157540566511796298) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 417827) (lf 1134990677302861848) (lf 137449960325156) (lf 417827)) (node (lf 2105521) (lf 6420178592157042720796) (lf 2105521) (lf 2105521)) (node (lf 14832738461) (lf 9298276019115222040654) (lf 14832738461) (lf 14832738461)) (node (lf 3162371) (lf 7748524300655548481548) (lf 3162371) (lf 3162371))) (node (node (lf 11142112670088899641358) (lf 918829986596020270) (lf 115462009143366) (lf 11142112670088899641358)) (node (lf 12249052440094493458444) (lf 7527046288075924013086) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 132506789159081) (lf 141296774512654) (lf 132506789159081) (lf 132506789159081)) (node (lf 3227941) (lf 891790798793261070) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 141841429446666) (lf 3211559) (lf 8560199055398266290190) (lf 141841429446666)) (node (lf 131403519221903) (lf 1080959575597105187) (lf 13288521798) (lf 131403519221903)) (node (lf 13758980237) (lf 7600842271570151194654) (lf 13758980237) (lf 13758980237)) (node (lf 136355079848104) (lf 141296774594574) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 113811198828687) (lf 3359067) (lf 1126010965704917012) (lf 113811198828687)) (node (lf 1098981675319574692) (lf 1117012562409111587) (lf 9224444002425929318470) (lf 1098981675319574692)) (node (lf 1522263958689046594) (lf 9150548923247225389096) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 16846332147) (lf 891803996489564198) (lf 16846332147) (lf 16846332147))) (node (node (lf 102815008792731) (lf 3408255) (lf 8781397861293667696666) (lf 102815008792731)) (node (lf 4094124085) (lf 8043618164838932889616) (lf 4094124085) (lf 4094124085)) (node (lf 14564270233) (lf 9372026952319524274228) (lf 14564270233) (lf 14564270233)) (node (lf 140204713140443) (lf 1157559258209747018) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1315079681179164706) (lf 774704902311346204) (lf 7453376408669798318116) (lf 1315079681179164706)) (node (lf 680003) (lf 7526983236581629083676) (lf 680003) (lf 680003)) (node (lf 8523604059) (lf 9298140915524447191126) (lf 8523604059) (lf 8523604059)) (node (lf 3260675) (lf 9224263826554996965388) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1188989886728962064) (lf 3326259) (lf 1098956382323769358) (lf 1188989886728962064)) (node (lf 3288702993) (lf 1116992771199623222) (lf 130857453863016) (lf 3288702993)) (node (lf 100948774286038799349235726) (lf 7527109338470707314718) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792478765) (lf 10805411860) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 29139004497941) (lf 3309923) (lf 738672810179985430) (lf 29139004497941)) (node (lf 101717107957927) (lf 6420151563962208682000) (lf 1044950569519480914) (lf 101717107957927)) (node (lf 102762974726248130400632852) (lf 9150395803058917769260) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664576213) (lf 13557047370) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 85837127663781805736280076) (lf 810727102260609040) (lf 8560090975604278968346) (lf 85837127663781805736280076)) (node (lf 16980091061) (lf 7895909108658213191704) (lf 16980091061) (lf 16980091061)) (node (lf 104575551798932480008470554) (lf 9298276005921082507318) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727732084845) (lf 137449758998636) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12282306727) (lf 774706001822973982) (lf 1071946879187402788) (lf 12282306727)) (node (lf 14430052551) (lf 7600842270470639566876) (lf 14430052551) (lf 14430052551)) (node (lf 14966972575) (lf 2105377) (lf 14966972575) (lf 14966972575)) (node (lf 3293449) (lf 1044913185855012878) (lf 3293449) (lf 3293449)))) (node (node (node (lf 95118293082253) (lf 3506497) (lf 747687700647411732) (lf 95118293082253)) (node (lf 32439284441139) (lf 981894675969933379) (lf 8560181060790966075442) (lf 32439284441139)) (node (lf 131405532684431) (lf 9298086841542593069086) (lf 131405532684431) (lf 131405532684431)) (node (lf 13503584177088541573166) (lf 141297311383574) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 1252047979033116695) (lf 3482023) (lf 10067296278) (lf 1252047979033116695)) (node (lf 8120639541) (lf 6346391609265000529936) (lf 9224471046013926146158) (lf 8120639541)) (node (lf 103367511432038389123694614) (lf 8043708252224643252268) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1684415537923153974) (lf 16375881844) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 52228882882575) (lf 1134986279256350736) (lf 9002956948562189631514) (lf 52228882882575)) (node (lf 12819325103) (lf 6420241640352802766872) (lf 12819325103) (lf 12819325103)) (node (lf 138003407855771) (lf 9150666026733141884986) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153060609606779068) (lf 945832893064839180) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 128104984289445) (lf 1144001175226703902) (lf 7748524314949199642662) (lf 128104984289445)) (node (lf 1663051) (lf 9371783744745506291740) (lf 1663051) (lf 1663051)) (node (lf 1826977) (lf 909815644810723340) (lf 1826977) (lf 1826977)) (node (lf 3277077) (lf 7305649321597894688782) (lf 3277077) (lf 3277077)))) (node (node (node (lf 43433863536651) (lf 3391821) (lf 97863783038996) (lf 43433863536651)) (node (lf 31339638464533) (lf 1080977167783411779) (lf 7748542346939895201862) (lf 31339638464533)) (node (lf 7583965257) (lf 7379517376979811090472) (lf 7583965257) (lf 7583965257)) (node (lf 1144045712696787118) (lf 747687708901818404) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 972878685320454294) (lf 3424633) (lf 9002920917566147346454) (lf 972878685320454294)) (node (lf 67623924949019) (lf 7379472327789397770256) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901719) (lf 8855337970971087274030) (lf 8120901719) (lf 8120901719)) (node (lf 1153058409375531192) (lf 141299190513714) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1318945) (lf 900803493189935128) (lf 747687706016137252) (lf 1318945)) (node (lf 1564849) (lf 8043618169236979400728) (lf 1564849) (lf 1564849)) (node (lf 8389369933) (lf 9372026965513663807564) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099197104318) (lf 108861046964236) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 103915460010125) (lf 918828887084204067) (lf 9224471006431507546150) (lf 103915460010125)) (node (lf 129207314784459) (lf 6420223629252828135454) (lf 129207314784459) (lf 129207314784459)) (node (lf 1908841) (lf 9530515470) (lf 1908841) (lf 1908841)) (node (lf 3473693) (lf 134149948997646) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1368215) (lf 3326247) (lf 9224281842053018107918) (lf 1368215)) (node (lf 855780697969049742) (lf 1144009971319816227) (lf 13556875338) (lf 855780697969049742)) (node (lf 990906280989769868) (lf 6715425577628246376478) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7449976939) (lf 141297579147284) (lf 7449976939) (lf 7449976939))) (node (node (lf 26939175854093) (lf 3318163) (lf 6125012669280108625942) (lf 26939175854093)) (node (lf 31339772698647) (lf 1135039055815114819) (lf 1044946171472969802) (lf 31339772698647)) (node (lf 1089990970954121427) (lf 9372080988917983051816) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16846315699) (lf 1071947981584711718) (lf 16846315699) (lf 16846315699))) (node (node (lf 102265185861787) (lf 3539327) (lf 97866870046746) (lf 102265185861787)) (node (lf 4094074925) (lf 7896125277042280857616) (lf 4094074925) (lf 4094074925)) (node (lf 67626206978131) (lf 9150485880549023481910) (lf 67626206978131) (lf 67626206978131)) (node (lf 139105067032763) (lf 1157559258746617938) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 98967590600869) (lf 837755297094647836) (lf 909817291930681380) (lf 98967590600869)) (node (lf 1671368) (lf 8043492070646436053020) (lf 1671368) (lf 1671368)) (node (lf 6376054815) (lf 9372026971011221946454) (lf 6376054815) (lf 6376054815)) (node (lf 3326211) (lf 909804098462236684) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1812062219) (lf 3408183) (lf 909809593067159572) (lf 1812062219)) (node (lf 7583703057) (lf 918836583665786938) (lf 15972810860) (lf 7583703057)) (node (lf 114912858300559) (lf 8043618172535514284062) (lf 114912858300559) (lf 114912858300559)) (node (lf 68726792233005) (lf 747686058896179222) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1243022086335823893) (lf 3309929) (lf 747680008763654166) (lf 1243022086335823893)) (node (lf 100617327796375) (lf 8043465042451602014224) (lf 9224416987425234813010) (lf 100617327796375)) (node (lf 16443416787) (lf 9371765739143089799212) (lf 16443416787) (lf 16443416787)) (node (lf 136905641074869) (lf 14093918290) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 990879889489084556) (lf 900799095143686160) (lf 9224173762259030786074) (lf 990879889489084556)) (node (lf 1564735) (lf 6420178589958019465240) (lf 1564735) (lf 1564735)) (node (lf 138003542139091) (lf 8043699252721969889338) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366077) (lf 141303619698804) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 26940786663461) (lf 837756396606275614) (lf 111061815083046) (lf 26940786663461)) (node (lf 5436416071) (lf 8855247889082935050268) (lf 5436416071) (lf 5436416071)) (node (lf 778329) (lf 725157614727577612) (lf 778329) (lf 778329)) (node (lf 3244301) (lf 82472901722126) (lf 3244301) (lf 3244301)))) (node (node (node (lf 112160656195725) (lf 3211591) (lf 91267384262676) (lf 112160656195725)) (node (lf 102816619602099) (lf 1117002666804314179) (lf 909824988512075826) (lf 102816619602099)) (node (lf 8781587041621250719886) (lf 9371909846634584522782) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507192090831) (lf 10335035418) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12282224791) (lf 3195253) (lf 801723204292198422) (lf 12282224791)) (node (lf 12416639145) (lf 7526983229984559317008) (lf 12416639145) (lf 12416639145)) (node (lf 122609976631447) (lf 9298140892434703007788) (lf 122609976631447) (lf 122609976631447)) (node (lf 66528440393833) (lf 2105462) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 86441664369572614550765582) (lf 702645107102547992) (lf 1071941381092376602) (lf 86441664369572614550765582)) (node (lf 12819292319) (lf 8043555118842196099096) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029675162) (lf 8855365006862502707272) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 69827243663423) (lf 84671790792716) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1044931881915957412) (lf 783718698635870248) (lf 9002920926362240368678) (lf 1044931881915957412)) (node (lf 58829040082955) (lf 9371864809538799108124) (lf 58829040082955) (lf 58829040082955)) (node (lf 1810593) (lf 1071945231396356108) (lf 1810593) (lf 1810593)) (node (lf 3211543) (lf 738668412133474318) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9961593105863934074890) (lf 3457359) (lf 1044943972181000212) (lf 9961593105863934074890)) (node (lf 93091568025198314593337380) (lf 1144027563506122819) (lf 909835984299442246) (lf 93091568025198314593337380)) (node (lf 14027448521) (lf 9150404808059149271080) (lf 14027448521) (lf 14027448521)) (node (lf 111225898279995991998988336) (lf 801730904430362660) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 50029859676187) (lf 3187075) (lf 8781596017478249103382) (lf 50029859676187)) (node (lf 103916399648923) (lf 8855211853688846254096) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973385241) (lf 9150666020136072118318) (lf 5973385241) (lf 5973385241)) (node (lf 69827377979483) (lf 1157552660871446598) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 270353) (lf 963853888912646168) (lf 111061680865316) (lf 270353)) (node (lf 1548465) (lf 8855401009271242670104) (lf 1548465) (lf 1548465)) (node (lf 14832853197) (lf 9150539936938691559502) (lf 14832853197) (lf 14832853197)) (node (lf 1056893) (lf 9396125708) (lf 1056893) (lf 1056893))) (node (node (lf 103365905588364) (lf 1080958476085461027) (lf 127555295051826) (lf 103365905588364)) (node (lf 128656686547147) (lf 7895963155152276619294) (lf 128656686547147) (lf 128656686547147)) (node (lf 66527500509225) (lf 1157533965415399438) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408159) (lf 8560090969007209201678) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 2751668241) (lf 3506477) (lf 9002956941965119864846) (lf 2751668241)) (node (lf 8781505959783715618958) (lf 1116991671687872547) (lf 137452510462026) (lf 8781505959783715618958)) (node (lf 52232104534087) (lf 6863008537417445982238) (lf 52232104534087) (lf 52232104534087)) (node (lf 7449960523) (lf 1318932) (lf 7449960523) (lf 7449960523))) (node (node (lf 97316511015053) (lf 3473761) (lf 693636813906198550) (lf 97316511015053)) (node (lf 65424633258023) (lf 1135043453861691459) (lf 1071967769371443274) (lf 65424633258023)) (node (lf 133055538446547) (lf 6862999537914772619308) (lf 133055538446547) (lf 133055538446547)) (node (lf 68727597867061) (lf 11946696754) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 119859250970779) (lf 711647908310794256) (lf 127553684439066) (lf 119859250970779)) (node (lf 8389107757) (lf 9372080975723843518480) (lf 8389107757) (lf 8389107757)) (node (lf 52232909905947) (lf 8855364996966898057270) (lf 52232909905947) (lf 52232909905947)) (node (lf 138004481663163) (lf 1071984265468428392) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1368103) (lf 981870486714081308) (lf 9224281854147646013476) (lf 1368103)) (node (lf 47834058006599) (lf 9371657643955939688476) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070935) (lf 9372026973210245202010) (lf 14967070935) (lf 14967070935)) (node (lf 3482023) (lf 9002956940865608237068) (lf 3482023) (lf 3482023)))) (node (node (node (lf 15944059559947) (lf 3473723) (lf 801725399422943252) (lf 15944059559947)) (node (lf 16174686383) (lf 1080966172667043898) (lf 134156391448686) (lf 16174686383)) (node (lf 122609439695047) (lf 9371783745845017919518) (lf 122609439695047) (lf 122609439695047)) (node (lf 13429788191944845393964) (lf 17248206870) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1237015) (lf 3211631) (lf 97866601611286) (lf 1237015)) (node (lf 828762948696850582) (lf 5829873768000938803216) (lf 1126015363751706706) (lf 828762948696850582)) (node (lf 1761367) (lf 9297996777246626889772) (lf 1761367) (lf 1761367)) (node (lf 1117027414004367540) (lf 17248878696) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1302559) (lf 954842291477438480) (lf 8781541976481743814682) (lf 1302559)) (node (lf 8523341883) (lf 7895918115857467949080) (lf 8523341883) (lf 8523341883)) (node (lf 122610245066955) (lf 8043735281518988918842) (lf 122610245066955) (lf 122610245066955)) (node (lf 114852675792889672121417788) (lf 6051171644292049518604) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7046766631) (lf 963857187447529502) (lf 130853024677926) (lf 7046766631)) (node (lf 12101532535098593321030) (lf 7379535384781250838556) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1056861) (lf 1157509776025010188) (lf 1056861) (lf 1056861)) (node (lf 3408145) (lf 8559964868217642598414) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1171471) (lf 3342663) (lf 14093533204) (lf 1171471)) (node (lf 133053122248883) (lf 1080976068271767619) (lf 9224281861844227407922) (lf 133053122248883)) (node (lf 1712209) (lf 9371927861033094037534) (lf 1712209) (lf 1712209)) (node (lf 132507191861423) (lf 891797397272313882) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1253401) (lf 3211639) (lf 7453376400973216923670) (lf 1253401)) (node (lf 12416622745) (lf 6346436645261274316816) (lf 12416622745) (lf 12416622745)) (node (lf 8191327264458147414166) (lf 9372080991117006307372) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528306077753) (lf 17249026170) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 122606218076303) (lf 756688302966595608) (lf 9224443978236673507354) (lf 122606218076303)) (node (lf 17114325151) (lf 8043564126041450856472) (lf 17114325151) (lf 17114325151)) (node (lf 1810525) (lf 9298239987019668127816) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186097745982) (lf 90169349013516) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1417261) (lf 1080956277062393896) (lf 8781596026274342125606) (lf 1417261)) (node (lf 58829979607051) (lf 9371909845535072895004) (lf 58829979607051) (lf 58829979607051)) (node (lf 2105553) (lf 141296773791758) (lf 2105553) (lf 2105553)) (node (lf 3408153) (lf 747675611388231694) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11745239183) (lf 3227987) (lf 108859570569236) (lf 11745239183)) (node (lf 103915996995749) (lf 1080981565829988419) (lf 9224317901636362715206) (lf 103915996995749)) (node (lf 16174948557) (lf 7600959370658021179432) (lf 16174948557) (lf 16174948557)) (node (lf 132507192074417) (lf 1071946882073083940) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 32437673615371) (lf 3391869) (lf 6125057707475405668378) (lf 32437673615371)) (node (lf 138001260109979) (lf 7379481334988652527632) (lf 138001260109979) (lf 138001260109979)) (node (lf 14564384981) (lf 7896026217641687826484) (lf 14564384981) (lf 14564384981)) (node (lf 69827243630651) (lf 1157555959406379078) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1319057) (lf 1080947480969371672) (lf 130852890460196) (lf 1319057)) (node (lf 1515681) (lf 9372080980121890029592) (lf 1515681) (lf 1515681)) (node (lf 16980353237) (lf 9150666037728258162766) (lf 16980353237) (lf 16980353237)) (node (lf 2105597) (lf 137448349712396) (lf 2105597) (lf 2105597))) (node (node (lf 26941189316623) (lf 1144008871808360492) (lf 11946344498) (lf 26941189316623)) (node (lf 59928820162635) (lf 6420241643651337650206) (lf 59928820162635) (lf 59928820162635)) (node (lf 1621361843598065704) (lf 1044923633766301710) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3522847) (lf 7453376396575170412558) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 145138219417616) (lf 3162419) (lf 9224416950041839468558) (lf 145138219417616)) (node (lf 3288719401) (lf 963870381587218467) (lf 134154512400466) (lf 3288719401)) (node (lf 61029271330887) (lf 8855256897381701435422) (lf 61029271330887) (lf 61029271330887)) (node (lf 16846250187) (lf 111061479538708) (lf 16846250187) (lf 16846250187))) (node (node (lf 936836693155233932) (lf 3162467) (lf 6567779563046216957974) (lf 936836693155233932)) (node (lf 65425170161687) (lf 5756068777307456864272) (lf 1071967769908330570) (lf 65425170161687)) (node (lf 64327672045651) (lf 7822230229749414133804) (lf 64327672045651) (lf 64327672045651)) (node (lf 1675407239156768820) (lf 13288874054) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 51129237069845) (lf 774698303698001936) (lf 10335731738) (lf 51129237069845)) (node (lf 12685107357) (lf 6420169582758764707864) (lf 12685107357) (lf 12685107357)) (node (lf 50033349713947) (lf 9150548930943806783542) (lf 50033349713947) (lf 50033349713947)) (node (lf 9372081034554964132026) (lf 130852689133676) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1324087979945549858) (lf 1134992876326117404) (lf 9224317882944665042980) (lf 1324087979945549858)) (node (lf 1468220762355195970) (lf 7600833263271384809500) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 14967038159) (lf 9372063014101892137072) (lf 14967038159) (lf 14967038159)) (node (lf 3178761) (lf 801718802353127438) (lf 3178761) (lf 3178761)))) (node (node (node (lf 42334217707533) (lf 3375425) (lf 1044919782924828692) (lf 42334217707533)) (node (lf 11879653521) (lf 1144016568389754938) (lf 137455329034356) (lf 11879653521)) (node (lf 122609439694991) (lf 9371864810638310735902) (lf 122609439694991) (lf 122609439694991)) (node (lf 69826572574767) (lf 909815645481811990) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 47832447049751) (lf 3375473) (lf 127553416003606) (lf 47832447049751)) (node (lf 3825655833) (lf 7600761199080276983824) (lf 9224471030620763357266) (lf 3825655833)) (node (lf 65426781003799) (lf 8855337969871575646252) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827109511223) (lf 15972810785) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 34636696870927) (lf 1080943082922598416) (lf 909811794372542490) (lf 34636696870927)) (node (lf 4228243487) (lf 6346436649659320827928) (lf 4228243487) (lf 4228243487)) (node (lf 122610245001371) (lf 8855419042361449857082) (lf 122610245001371) (lf 122610245001371)) (node (lf 139104664395965) (lf 693631310173995020) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 97318121824421) (lf 1080950779504255006) (lf 7453286337776762372134) (lf 97318121824421)) (node (lf 128107668906183) (lf 8043618171436002656284) (lf 128107668906183) (lf 128107668906183)) (node (lf 1827037) (lf 9395511308) (lf 1827037) (lf 1827037)) (node (lf 3522833) (lf 7305604285601620901902) (lf 3522833) (lf 3522833)))) (node (node (node (lf 43432789811215) (lf 3244363) (lf 16375513108) (lf 43432789811215)) (node (lf 33538661834789) (lf 954876376337989699) (lf 1044932977333436466) (lf 33538661834789)) (node (lf 5436465169) (lf 6641602578033813061672) (lf 5436465169) (lf 5436465169)) (node (lf 1144046262788374734) (lf 1071945232335880218) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 84628054252200188107210772) (lf 3309943) (lf 7748542320551616135190) (lf 84628054252200188107210772)) (node (lf 16711622809) (lf 8855193839290336739344) (lf 16711622809) (lf 16711622809)) (node (lf 999917328870719638) (lf 9371765740242601426990) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905641238745) (lf 1157540564901183538) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8191075032088930599054) (lf 810731499300347928) (lf 91270471270436) (lf 8191075032088930599054)) (node (lf 499761) (lf 7896026202248525037592) (lf 499761) (lf 499761)) (node (lf 6241869853) (lf 8855365009061525962828) (lf 6241869853) (lf 6241869853)) (node (lf 140203773386943) (lf 91268860657676) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11068316686594672459788) (lf 783720897659125804) (lf 1125991174495895590) (lf 11068316686594672459788)) (node (lf 99740291233316286277107722) (lf 9371927859933582409756) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 876579) (lf 738678859104550926) (lf 876579) (lf 876579)) (node (lf 3277083) (lf 115458251046926) (lf 3277083) (lf 3277083)))) (node (node (node (lf 113811198713999) (lf 3391829) (lf 111057922768916) (lf 113811198713999)) (node (lf 134702859460773) (lf 1144031961552699427) (lf 1098987168515063878) (lf 134702859460773)) (node (lf 16174948497) (lf 7896134297435675148328) (lf 16174948497) (lf 16174948497)) (node (lf 1153054011731804336) (lf 11141390374) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10404224882845128286218) (lf 3506557) (lf 91269800181786) (lf 10404224882845128286218)) (node (lf 1126004373065261210) (lf 8855220860888101011472) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564368585) (lf 7822347327737772490804) (lf 14564368585) (lf 14564368585)) (node (lf 13946306041455445884986) (lf 1044946175029739594) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 1351717) (lf 1134990677303123992) (lf 801730900873592868) (lf 1351717)) (node (lf 2105505) (lf 6641539521041959993372) (lf 2105505) (lf 2105505)) (node (lf 16980353181) (lf 9372062995410194464846) (lf 16980353181) (lf 16980353181)) (node (lf 3195139) (lf 8560181039900245147660) (lf 3195139) (lf 3195139))) (node (node (lf 11142328850567662002190) (lf 927837185984806947) (lf 127556637229126) (lf 11142328850567662002190)) (node (lf 12249124504285802504204) (lf 7600833264370896437278) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 136904835670185) (lf 1071945231530573838) (lf 136904835670185) (lf 136904835670185)) (node (lf 3260709) (lf 8781541969884674048014) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 1237135) (lf 3227943) (lf 909805197302775822) (lf 1237135)) (node (lf 131404458746023) (lf 1080959575597277230) (lf 137452242026566) (lf 131404458746023)) (node (lf 121509793849485) (lf 7895990176750040891422) (lf 121509793849485) (lf 121509793849485)) (node (lf 1117024664621220008) (lf 1125988427059118094) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 927837191354318991) (lf 3391835) (lf 1071984262045827092) (lf 927837191354318991)) (node (lf 1098981675520925860) (lf 1144034160575987779) (lf 945866979670638666) (lf 1098981675520925860)) (node (lf 1522266157712302146) (lf 9298239969427482083368) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 16443662547) (lf 909818394999078950) (lf 16443662547) (lf 16443662547))) (node (node (lf 120407194837147) (lf 3441023) (lf 9002758790178584969242) (lf 120407194837147)) (node (lf 4094124077) (lf 7896107262643771342864) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 8043618185729653817398) (lf 16711884953) (lf 16711884953)) (node (lf 139105067229403) (lf 111061479899210) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 1315079681447600162) (lf 783712101566103580) (lf 7748524313849688014884) (lf 1315079681447600162)) (node (lf 14295867593) (lf 7600770212876601507868) (lf 14295867593) (lf 14295867593)) (node (lf 6376087583) (lf 9371927891819419615318) (lf 6376087583) (lf 6376087583)) (node (lf 3285391) (lf 8560199054298754662412) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1006739467) (lf 3391797) (lf 1125977980356444174) (lf 1006739467)) (node (lf 7583703085) (lf 1135007169977540662) (lf 134155988795496) (lf 7583703085)) (node (lf 100949364644900102929432590) (lf 7600896314765679738910) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930637) (lf 17247862804) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 46731190542357) (lf 3342691) (lf 9224110709665224228886) (lf 46731190542357)) (node (lf 101717107957911) (lf 7526956208386795044880) (lf 8781695129655400267858) (lf 101717107957911)) (node (lf 12544308438262711230484) (lf 9297969755648862617644) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 139104664576181) (lf 17248632906) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 85837127663781805736230924) (lf 819734300642795536) (lf 8781451904489196240922) (lf 85837127663781805736230924)) (node (lf 12684992669) (lf 8043483061248158040088) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608357357961242) (lf 9372062982216054931510) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732019293) (lf 130852689199214) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12282355879) (lf 783713199668355102) (lf 9224443983734231646244) (lf 12282355879)) (node (lf 14430101703) (lf 8043564128240474112028) (lf 14430101703) (lf 14430101703)) (node (lf 17114587295) (lf 1319041) (lf 17114587295) (lf 17114587295)) (node (lf 3326217) (lf 1098956382188765198) (lf 3326217) (lf 3326217)))) (node (node (node (lf 112711552868493) (lf 3522881) (lf 11006148628) (lf 112711552868493)) (node (lf 1378131176279400482) (lf 1080973869248479267) (lf 9002902918560800620594) (lf 1378131176279400482)) (node (lf 131406606491791) (lf 9371873817837565493278) (lf 131406606491791) (lf 131406606491791)) (node (lf 13503521126143666798638) (lf 88520753332246) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10671562903) (lf 3506545) (lf 137449020801046) (lf 10671562903)) (node (lf 3825541145) (lf 6420178585559972954128) (lf 1126030756914577518) (lf 3825541145)) (node (lf 119311441748167) (lf 8855364991469339918380) (lf 119311441748167) (lf 119311441748167)) (node (lf 1684412239320891446) (lf 17248977012) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 86441664234464075638292494) (lf 1134986279256612880) (lf 945840592062660634) (lf 86441664234464075638292494)) (node (lf 12819325087) (lf 6641602569237720039448) (lf 12819325087) (lf 12819325087)) (node (lf 138003407790235) (lf 9298239979323086733370) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609204125884) (lf 1125976880844013580) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 128105521160357) (lf 1144001175226966046) (lf 7748542329347709157414) (lf 128105521160357)) (node (lf 50033081294923) (lf 8043681221830785957916) (lf 50033081294923) (lf 50033081294923)) (node (lf 1810649) (lf 1157552656979132428) (lf 1810649) (lf 1810649)) (node (lf 3293461) (lf 7748371179367729233934) (lf 3293461) (lf 3293461)))) (node (node (node (lf 43433863667727) (lf 3457357) (lf 97864454127636) (lf 43433863667727)) (node (lf 33538661720085) (lf 1117005965339246659) (lf 8560199086184591867974) (lf 33538661720085)) (node (lf 5436416017) (lf 7600878305864728363048) (lf 5436416017) (lf 5436416017)) (node (lf 1974385) (lf 11007172644) (lf 1974385) (lf 1974385))) (node (node (lf 118759605141657) (lf 3449251) (lf 909809596020375574) (lf 118759605141657)) (node (lf 11584834534455804051482) (lf 7600833256674315042832) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 5973401625) (lf 9150485876150976970798) (lf 5973401625) (lf 5973401625)) (node (lf 9445854496202495295672) (lf 909835987185123398) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 270367) (lf 927825091356811288) (lf 9224119724561060380708) (lf 270367)) (node (lf 1564833) (lf 7896107267041817853976) (lf 1564833) (lf 1564833)) (node (lf 6241755165) (lf 9372062994310682837068) (lf 6241755165) (lf 6241755165)) (node (lf 1153061708313116862) (lf 111060070252556) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 846773498580074636) (lf 918828887084392492) (lf 108863597101106) (lf 846773498580074636)) (node (lf 129207314800843) (lf 6715371534432717832222) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642313) (lf 17248141326) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490077) (lf 9530425358) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1630359) (lf 3375405) (lf 8560235084195285319694) (lf 1630359)) (node (lf 1071961176731410598) (lf 1144009971319988270) (lf 130855440597066) (lf 1071961176731410598)) (node (lf 1695823) (lf 6862999530218191224862) (lf 1695823) (lf 1695823)) (node (lf 8255283307) (lf 90170758299668) (lf 8255283307) (lf 8255283307))) (node (node (lf 3288473613) (lf 3375457) (lf 84672461881366) (lf 3288473613)) (node (lf 65424767508519) (lf 1144046255204073507) (lf 8781695125257353756746) (lf 65424767508519)) (node (lf 119861130461395) (lf 6641611587432091074604) (lf 119861130461395) (lf 119861130461395)) (node (lf 16309182643) (lf 1157559255793827878) (lf 16309182643) (lf 16309182643))) (node (node (lf 119857371906203) (lf 684626310546522128) (lf 108861986488346) (lf 119857371906203)) (node (lf 4094074909) (lf 9371864802941729341456) (lf 4094074909) (lf 4094074909)) (node (lf 51133398278171) (lf 9371846809433940754486) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204578857179) (lf 115459526410322) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 11544101029) (lf 918820090991370268) (lf 8781559996377811468324) (lf 11544101029)) (node (lf 1736904) (lf 8855148809891132719132) (lf 1736904) (lf 1736904)) (node (lf 8523604047) (lf 9298276023513268551766) (lf 8523604047) (lf 8523604047)) (node (lf 3350935) (lf 8560235083095773691916) (lf 3350935) (lf 3350935)))) (node (node (node (lf 5033287691) (lf 3522871) (lf 82470620020756) (lf 5033287691)) (node (lf 11879702701) (lf 954865381221621818) (lf 16375513196) (lf 11879702701)) (node (lf 131405666967751) (lf 8855274911780210950174) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429788193594314408012) (lf 1157516373765963798) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1243039678521868309) (lf 3342697) (lf 8781397859094644441110) (lf 1243039678521868309)) (node (lf 7010591510958326464662) (lf 8855121781696298680336) (lf 1071972167417954386) (lf 7010591510958326464662)) (node (lf 16443449557) (lf 7379535393577343860780) (lf 16443449557) (lf 16443449557)) (node (lf 139104664330421) (lf 17248698450) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 990895282853224602) (lf 918813493921603600) (lf 7748524308352129875994) (lf 990895282853224602)) (node (lf 4228341815) (lf 6641539518842936737816) (lf 4228341815) (lf 4228341815)) (node (lf 121510733439131) (lf 8855355991966666555450) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329235005) (lf 1126034058066739316) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 31338833174565) (lf 927828389891694622) (lf 115459861659686) (lf 31338833174565)) (node (lf 5973286983) (lf 6863008536317934354460) (lf 5973286983) (lf 5973286983)) (node (lf 778321) (lf 76974471151628) (lf 778321) (lf 778321)) (node (lf 3293453) (lf 6567716508253387145230) (lf 3293453) (lf 3293453)))) (node (node (node (lf 112161729937549) (lf 3227975) (lf 11945787412) (lf 112161729937549)) (node (lf 133602945179827) (lf 1135017065582231619) (lf 8781560004074392862770) (lf 133602945179827)) (node (lf 8781650092566125297806) (lf 8855419026968287068190) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192090799) (lf 10805788698) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118209782210711) (lf 3277173) (lf 8781451902290172985366) (lf 118209782210711)) (node (lf 12416639129) (lf 7600770206279531741200) (lf 12416639129) (lf 12416639129)) (node (lf 118211661586583) (lf 9371927868729675431980) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440393817) (lf 16778215457) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 87421577519247) (lf 702645109250031640) (lf 1098962979259252762) (lf 87421577519247)) (node (lf 17114325175) (lf 7379481339386699038744) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956933029609626) (lf 9150512912042392404040) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 69826975227999) (lf 7305604284502109274124) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1044936279962468516) (lf 900812289283219496) (lf 9224281855247157641254) (lf 1044936279962468516)) (node (lf 58829979639883) (lf 8043708243428550230044) (lf 58829979639883) (lf 58829979639883)) (node (lf 1777873) (lf 88520082243596) (lf 1777873) (lf 1777873)) (node (lf 3277079) (lf 91268994875406) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9961593105864873607183) (lf 3539279) (lf 108858899480596) (lf 9961593105864873607183)) (node (lf 93091568025198314593222676) (lf 963886874261880867) (lf 9224281872839343685702) (lf 93091568025198314593222676)) (node (lf 16174948559) (lf 9297978760649094119464) (lf 16174948559) (lf 16174948559)) (node (lf 111225898279995991730552880) (lf 1044925284308811812) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 32437539397643) (lf 3219847) (lf 8781695096670051434518) (lf 32437539397643)) (node (lf 138001394393267) (lf 9150359758868735950864) (lf 138001394393267) (lf 138001394393267)) (node (lf 8120901705) (lf 9372026949020989390894) (lf 8120901705) (lf 8120901705)) (node (lf 69827377979451) (lf 108862456561734) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1319071) (lf 963853888912908312) (lf 115459727441956) (lf 1319071)) (node (lf 1548449) (lf 9371909843336049639448) (lf 1548449) (lf 1548449)) (node (lf 16980353243) (lf 9298113889528636407886) (lf 16980353243) (lf 16980353243)) (node (lf 1056889) (lf 130851279847436) (lf 1056889) (lf 1056889))) (node (node (lf 103365704188044) (lf 1080958476085649452) (lf 11946262578) (lf 103365704188044)) (node (lf 128657491853515) (lf 8043537107742221467678) (lf 128657491853515) (lf 128657491853515)) (node (lf 1621361844068098120) (lf 909815644944941070) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3440927) (lf 801718806245687310) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 4899151889) (lf 3359023) (lf 945833994992893966) (lf 4899151889)) (node (lf 1071961176664227982) (lf 1144013269854871604) (lf 127557442535506) (lf 1071961176664227982)) (node (lf 61028197556295) (lf 7600878300367170224158) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255266891) (lf 2105364) (lf 8255266891) (lf 8255266891))) (node (node (lf 114908697059469) (lf 3490145) (lf 9224065673668950442006) (lf 114908697059469)) (node (lf 65424633258007) (lf 1144050653250650147) (lf 111058594136138) (lf 65424633258007)) (node (lf 1744981) (lf 7379508371979579588652) (lf 1744981) (lf 1744981)) (node (lf 66528305913909) (lf 11946434610) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1286173) (lf 711647910458277904) (lf 10335649818) (lf 1286173)) (node (lf 8389107741) (lf 5829873772398985314328) (lf 8389107741) (lf 8389107741)) (node (lf 67626341195851) (lf 9150512902146787754038) (lf 67626341195851) (lf 67626341195851)) (node (lf 9372081034555501134042) (lf 127554154315880) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 30239724216359) (lf 1080949679992627228) (lf 945846088949710884) (lf 30239724216359)) (node (lf 12027664488512367419458) (lf 6862945485923151052828) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 14967070927) (lf 9298276025712291807322) (lf 14967070927) (lf 14967070927)) (node (lf 3514795) (lf 9224443970540092112908) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42332338626571) (lf 3506491) (lf 891797393312530452) (lf 42332338626571)) (node (lf 11879686313) (lf 1116994970222805027) (lf 15972876398) (lf 11879686313)) (node (lf 131405532717255) (lf 8043681222930297585694) (lf 131405532717255) (lf 131405532717255)) (node (lf 1957999) (lf 801729254424723478) (lf 1957999) (lf 1957999))) (node (node (lf 30238650343447) (lf 3244399) (lf 108861718052886) (lf 30238650343447)) (node (lf 855785096552431766) (lf 6198808649475800924176) (lf 9003083080138081812562) (lf 855785096552431766)) (node (lf 65426915254355) (lf 9371783753541599313964) (lf 65426915254355) (lf 65426915254355)) (node (lf 1135041812513849524) (lf 884769) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 17044242358287) (lf 963849490866135056) (lf 9002902905366661087258) (lf 17044242358287)) (node (lf 4228309039) (lf 8043492068447412797464) (lf 4228309039) (lf 4228309039)) (node (lf 138003676356819) (lf 8043744288718243676218) (lf 138003676356819) (lf 138003676356819)) (node (lf 114852675792886373586534460) (lf 78074720927756) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 7046766629) (lf 963857187447791646) (lf 134151559610406) (lf 7046766629)) (node (lf 14027399367) (lf 7527109337371195686940) (lf 14027399367) (lf 14027399367)) (node (lf 1056857) (lf 738678858970333196) (lf 1056857) (lf 1056857)) (node (lf 3440913) (lf 675618017350172686) (lf 3440913) (lf 3440913)))) (node (node (node (lf 25839664226315) (lf 3424585) (lf 15570108436) (lf 25839664226315)) (node (lf 133053390684339) (lf 1117004865827602467) (lf 8560235103986494619698) (lf 133053390684339)) (node (lf 5436465229) (lf 9150666011339979096094) (lf 5436465229) (lf 5436465229)) (node (lf 140203773485263) (lf 909815645750247450) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1677910037) (lf 3228023) (lf 8560181045397803286550) (lf 1677910037)) (node (lf 16711622837) (lf 6420223621556246741008) (lf 16711622837) (lf 16711622837)) (node (lf 999917878962176150) (lf 6863008546213539004462) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 113643749955258445950943320) (lf 891810593559330866) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 122608365592731) (lf 756688304778575896) (lf 1098962979393536026) (lf 122608365592731)) (node (lf 9371806279240076607646) (lf 6715425574329711493144) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241869909) (lf 9372026963314640552008) (lf 6241869909) (lf 6241869909)) (node (lf 115457138711701987074490430) (lf 6567779557548658819084) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 26941055082509) (lf 1116985074618007587) (lf 8781695105466144456742) (lf 26941055082509)) (node (lf 99740291233317385855918146) (lf 8855419025868775440412) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1712289) (lf 725162012908371982) (lf 1712289) (lf 1712289)) (node (lf 3424537) (lf 97866064740366) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13892722831) (lf 3277139) (lf 1126008766681628692) (lf 13892722831)) (node (lf 134702859460787) (lf 1117010363385823267) (lf 8781695123058330501190) (lf 134702859460787)) (node (lf 14027432081) (lf 7896107275837910876200) (lf 14027432081) (lf 14027432081)) (node (lf 132507191877809) (lf 1098968479837356068) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 50029859659787) (lf 3416479) (lf 90170288537626) (lf 50029859659787)) (node (lf 855787295844221082) (lf 7600842263873569800208) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14564384969) (lf 9371765743541136310324) (lf 14564384969) (lf 14564384969)) (node (lf 69827243499579) (lf 108862456643654) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 303139) (lf 1116976278524944408) (lf 134151425392676) (lf 303139)) (node (lf 2105529) (lf 6198817663272125448220) (lf 2105529) (lf 2105529)) (node (lf 14832803997) (lf 9298239990318203011150) (lf 14832803997) (lf 14832803997)) (node (lf 2105593) (lf 7305712370893166362636) (lf 2105593) (lf 2105593))) (node (node (lf 34637770711055) (lf 819750794189783086) (lf 137450899849266) (lf 34637770711055)) (node (lf 59929625469003) (lf 6641602572536254922782) (lf 59929625469003) (lf 59929625469003)) (node (lf 136905372803273) (lf 1157552657113350158) (lf 136905372803273) (lf 136905372803273)) (node (lf 3178789) (lf 7748524301755060109326) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 145140366901264) (lf 3195187) (lf 1071934784022609934) (lf 145140366901264)) (node (lf 3288719377) (lf 963870381587324982) (lf 14093828178) (lf 3288719377)) (node (lf 52232104501263) (lf 9150404802561591132190) (lf 52232104501263) (lf 52232104501263)) (node (lf 137454927306954) (lf 115459526115348) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 7674638256168252850316) (lf 3195235) (lf 7453223278585886048278) (lf 7674638256168252850316)) (node (lf 65424633159703) (lf 5829855753602429288464) (lf 1098989367672602698) (lf 65424633159703)) (node (lf 51132995624981) (lf 7896017206044386557996) (lf 51132995624981) (lf 51132995624981)) (node (lf 1675405039931916340) (lf 17248600134) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 51129237069837) (lf 774698305241579536) (lf 137449289236506) (lf 51129237069837)) (node (lf 16980091067) (lf 6715317487938654404632) (lf 16980091067) (lf 16980091067)) (node (lf 67626072694811) (lf 9371909859828724056118) (lf 67626072694811) (lf 67626072694811)) (node (lf 9298289549712696230074) (lf 141303216980076) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1324087980348203042) (lf 1134992876326379548) (lf 1071946878650515492) (lf 1324087980348203042)) (node (lf 1468220762757849154) (lf 7822194192156302082076) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 17114587351) (lf 9372081028500401651824) (lf 17114587351) (lf 17114587351)) (node (lf 3211529) (lf 891790796242714638) (lf 3211529) (lf 3211529)))) (node (node (node (lf 42334217805837) (lf 3408193) (lf 1098962979258581012) (lf 42334217805837)) (node (lf 16174686377) (lf 918844280247222307) (lf 16778215542) (lf 16174686377)) (node (lf 131405532717199) (lf 7896134291938117009438) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856700463) (lf 945844442500841494) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1252030385236410391) (lf 3408241) (lf 10067214358) (lf 1252030385236410391)) (node (lf 8120639543) (lf 7895909104260166680592) (lf 1126015363751788626) (lf 8120639543)) (node (lf 65426780905495) (lf 9150485875051465343020) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440148023) (lf 15973228654) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 52228882915343) (lf 1080943082922860560) (lf 909811795043631130) (lf 52228882915343)) (node (lf 8523341871) (lf 6420223625954293252120) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356763) (lf 9150566947541339553850) (lf 138003676356763) (lf 138003676356763)) (node (lf 1153060609606975708) (lf 9395404812) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 101716168335525) (lf 1116979577060089886) (lf 8560090982201348735014) (lf 101716168335525)) (node (lf 15638077641) (lf 8855274910680699322396) (lf 15638077641) (lf 15638077641)) (node (lf 1827033) (lf 10805673996) (lf 1827033) (lf 1827033)) (node (lf 3178773) (lf 7453178238191565750286) (lf 3178773) (lf 3178773)))) (node (node (node (lf 43433863553039) (lf 3260747) (lf 966676) (lf 43433863553039)) (node (lf 29140480991253) (lf 963883575726948419) (lf 1098976173398786098) (lf 29140480991253)) (node (lf 5436448841) (lf 7379481348182792060968) (lf 5436448841) (lf 5436448841)) (node (lf 1144046262788374702) (lf 88521021767706) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 101165808427158) (lf 3342711) (lf 8560199059796312801302) (lf 101165808427158)) (node (lf 1531963) (lf 6420241635954756255760) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 8043618181331607306286) (lf 1777753) (lf 1777753)) (node (lf 1153058410180968664) (lf 141299190431794) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 8191210140627843104918) (lf 819738698689306648) (lf 6567788577942053109796) (lf 8191210140627843104918)) (node (lf 96718788214909369626001440) (lf 8855256894083166552088) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820749) (lf 9298086866831360507980) (lf 6241820749) (lf 6241820749)) (node (lf 1153061709118554334) (lf 6567788564747913576460) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 11068532865974057410572) (lf 810742495423397932) (lf 1071947978699030566) (lf 11068532865974057410572)) (node (lf 99740291233317385788735498) (lf 9150666010240467468316) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 194620672196642) (lf 747686058359308302) (lf 194620672196642) (lf 194620672196642)) (node (lf 3375389) (lf 127552879132686) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11745353871) (lf 3424597) (lf 1071967769371164692) (lf 11745353871)) (node (lf 9002857885867424759972) (lf 1144031961552699459) (lf 1126008766681940038) (lf 9002857885867424759972)) (node (lf 1728595) (lf 8855364989270316662824) (lf 1728595) (lf 1728595)) (node (lf 1153054011731607728) (lf 11141128230) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10404368998033204142090) (lf 3539325) (lf 6567788572444494970906) (lf 10404368998033204142090)) (node (lf 1126003273486450842) (lf 7896026197850478526480) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16711885013) (lf 8855364995867386429492) (lf 16711885013) (lf 16711885013)) (node (lf 13946297033705294348346) (lf 1157552661139882058) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 29140078370853) (lf 1143997876691820568) (lf 8781451909986754379812) (lf 29140078370853)) (node (lf 9445588753034933305504) (lf 6715326497336932417564) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826911) (lf 9372081009808703979598) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 891789699281633292) (lf 3219847) (lf 3219847))) (node (node (lf 91277957943850287122137102) (lf 927837185984978990) (lf 13288439878) (lf 91277957943850287122137102)) (node (lf 14027432139) (lf 8043555122140730982430) (lf 14027432139) (lf 14027432139)) (node (lf 136355549880520) (lf 1157555955648282638) (lf 136355549880520) (lf 136355549880520)) (node (lf 3309861) (lf 9002902898769591320590) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p37893 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4dda9ecc01103a14efe3b987791a461dd469486271b9600ec9df8bb2a7af1dcc3bb8d270ba20df41bb93cd85924f329eac3110e6d4f4e5d9804902654f4647b88f4a79f4f2c5818015279b039c5b153cb8baa0df41bd804701454f169e28cf6a7931a1c2f153c78c6e084a9e2c189050d4f0e476889ca78317441be837701cd4efe2e5837d06e204ca9dec68d05ea09629ddc383005e0f6a97cc68925f121de2448785800a21dc45c87849e130bd4086479d91da1e72406c80d1e120e729dcc37b06d20044005820ca76f0dec1b4800d000e08329dac26b030d4ece3b985a30bb14ec62ae858127554ebe11b818903914eb61af86d9270621029d5d369024d4e1e2e18773270d4ea61b485c302c14e9e0b8812ea74b16ec9a48901111d4e8e0b8831d06860dfa9d0d38d0a954e7e02f805d16594e7611781eca73713f4259539988da165c70893890bb20f8427e83908d071de423c8682a72f1de43414e118ad615b41c84e0f9c22383c1bf539587c2112a9c9cb3300b62d429c8c83f06bd4e3e3348646a71311b49c485d8a71b123c248868b0a9d4e2e1f0840ca6f74dec1af53898772112a9c3c44b08a2186c32f461f8c3e178a826c29320994e162729368a63f1e6444d47cda63e1f329c1c79311c94da62dd87e111ee2242090d36902414e060d1820ca6ff05c42bd80490261225e47b887c8f2f1e5c44b85baa6fb0c5440a48698b7e112a40ac5650c5a07841fe8815113221a29bdc83d1203240c480537991de1f329bbc1d126eb00441e153738a061b923edc8d90fb54dc617982a926df1a3412c4db98bfa1b9a6dbcdb91b6e0dfa9b6c17326aa17441bf536b824e09bc3f1882991ce20a206fc17301bd056e0b7815aa6d31f9c1af879710894d9e103875b0cc94d962bc8746a6c705bc0b98b28a6c33a6474a837ea6bf39f4740837ea6774cec3e6535d8c2241629adce151c2e0dfa9acc68d0bc54d5e0b9850501c94d560b980e4a6a705bc1a3815a900b4cec402535190ba21d29a7c807269b23643d94831920620c29a5c6190bc51d5e3b5858f0ead4d263b58756a68f23dc3f053378ee219bc1af88c3118a210a478c8d911e14cae2dd88851206223a98bc3bb075121ae481886a916323b445852eda662066a44fc89f0bbd349640487cf91721f3a123c1950ef21dd43b9837b06d2349430c82470d1a1c5c285865d0cbe103c1068445087e39449768ea70c223aea429c88d10a54bb696a81791d4e00c496f478f901a12243c7887a9dbb1de43bb8edc9e1b1e3c4064f098f1e21523bfc77f070221341cf4ed9870a4cfa3d8c8ef0f61091e69286190ef21dcc123865c9cc30e0420c92ec833f05e498b819e848f0da469286190eea1dcc1b88247266d38861c081790ef21ddc2ff8601075606ac1cd819b1043214c446880a848f103c76c819506d20ddc1588d2502f24cac2a0843f086e0f8474f8381048e3984702802d0efa1dfc426839b0f170eac1c64247870218640bc87790eea1dcc14a88210efe207c125824705be1c64342865f03e6067c405878b10a60e7c25c8f0d04c63882410c38102f21de43bb8805109a06741cf839b035612e41d58d210c123c223c3c8210f0e4d063c28004a6570da469286190eea1dcc2e585c306e24cac2a54d218ef21ddc2f585ed1a414ce61c293409dbb17ac2f68d889db3349430c87750ee60dc41b48ed91dba4cae345932a9db33b946929345267211fc2e585c30a163b642a553458c324d0e3bc87730cb93b661c2840f086e3b649a0c4b9267f0e7c244933d909a4cee4778872a673349430c87750ee60dc41b4933785ee1c72976c61125bd217646c885c9a4b1dd43b9837106d24bb4692871d0e2e1a3417b477b8ef60012986c179261920063c788009a4b349497685e30d1a3a6299ac4050721121e1c28486a5d7001497581868f7f23b43df410180520464080532582f24c92999c29509724ca2997c66b0bdd21e64468878a65b0e1434c88a38bbe121c4519323917221da692d323265a1a147578ec7265e0654121836906ee0ac4760838502f2142c692878711464b3c2ef4d25870a1ddc3ba882110ee091c6928486a663177c40288ef113d4cbe14a8ecca65b090c97687750ee60dc41b4932b85ee1c62994c3850912092c993c879111a208a992c1f9033d4c8e97693218d16178a98fc8ef103d4c760d9819ca63705e414a92ff8bbe4bfc1255319882e19a46ae4d258d2e1a646925317900a1dfc40f824aa62b04640595313a5ae207a988c247103e1dfc402819ca61f0a4c724530d852a092a985c8a30bbd4c2640e930791da1fda982d30325fe177a981c26104911ea647687a8a603098c2ef824925ff228c97ec8b910411e0646c8780a5f71afc6be52f98eee1dd413c86b2a5bf4b7c1ef4861911a21823c1c3dd10ba1e0c97bc78100094b7e96f885ca5eb4b8442d52f38706177a978c19f25cb4b9440252ed8c3a3a9c9768e50a5df177c45287898f161e2400252ed80620e0c30581790bbe22943c5878902f20012975c7f711da1dea974c39f25cf2134972c77f0efb1df400252e3913e4b86477884ca5bf1e0c96ec8a10bbd4b6e2f092d9899e125296bc8ef10094b561c083831dd14b4e0bc8e80a5a33ad40d98e6aa59f183475d52cd82f2067a965c17b048d120e1c28482a593119411585eb0cdd) (ReplayFast.packedGroup 6 0x348c0e4810519a2013c0a28693070e36020a2c7750ee61de46cf831502fa1ddc6ce93c116e60b2427980330ed21b6c471879110220772082c37706f61dcc3bc80151912348c0e4817d002e355c9ed85e50eee367416484f30eea367c3b48105275e341434a814504dd348e3bc87730b860df41b48009001a068c6ea816319de016c62c41058eea1dcc3bc8d9f0b960df41bb8371062e0c441858be11a0a352409793af020a00240d18c591baa016c6774d198ef21dcc2e885c306ee0da426d82b71b1a02ec1ae4cfb8ef21dcc2ea837d06f60e940508d57002e2c4a417c7730ef217541bd837d01422c4c2e1845d08c635e4083840508950a8e47582a30f3220ba415c903105533a61be83770ba2038a66ad36902491f6644c87d899871de43b982090cbd31ee18b8126907f1a549ea48278ef21dcc41385e7107d209e3bc8773104e355a63ccb0f111d31c63eb88e7112530f63ca87b8979b17441bb80c691171e644454b698fd6052a587c9030fd5031e063935491ab23bc46a48c385ca4bfa460c17926211ed67788f0b09723c8a0a1c7790eea1dcc0a187b51b3d215e0518b12907f17b464448278bd231e2407c7770eea1dcc6d086bf1b211ef62dd86db2706224a3dac62b19a9050e3bc877302851cbe1bd837706e20da4006936c84db3b949878e908287189c3168cd0820f041c3b987791aca1dd46b481430c52215c66141458db6209c47b88e2828705140068009028505160838e730ee60dec1bb87b4828709b42f287790ee635942ea837b06fa0284587822d0ed211a433888c30f2a225442188c10f2623946fd8da90eee359c3ba8d690b860ddc1b883691c8a4db40b18b69187a13cc164814502861b6c2dd872f06bd1ed60e48e8b036231ea1cbc7990f7909b60838857020e1dcc3bb8d670eea35a43bc8d6506f60ddc66186291e2617a40e98c7a83c30e5c97185de820f1ddc3b98d670ef235940838c7b0bd2078475a42278d1a0a020f0c7770ef21804083c38d1a221dcc3bb8d670eea35a43bc8d650baa17441be837b06ee041c34a8cfb0312330c31480e71c4e2da406b804f1c8a051e00380a0820f3444019817d0eee1dcc6b387751ad217441be8377020e2c3c0a38bcd00a215a418b818919f60b140f080a518e107860b4936a828f17541bd837d01420154688803302fa1dcc3ba8d690ef235943b485d10b960ddc1b880451986089c31483151b52078440788130f361e543f588fb01ce389c097873716d2035c07485ab1c8a051c0a78c3c820f344404481070312013a083c7730ba20df41bb8cfb18e21ddc3b98d67058a1dd46b483110ef23594116816d02fa1da42e5837d06e213cc3da80a5179a04bc68c8791104e23d4136810706be21043c988e5107d041e12187730eea35a43b48ce9187a04140838d311ac20b8c2ad873299d31dcc1bb8369067a0ce4674835d03464edc1574d198eee1dcc6b382c50ed2238c41fc6db0bca4f6a3dac7770ee6359c27982c50eea35a418887791aca11a4116816d1a2200cc0be87690b860df41b4826f104e1e443da87d5107e024c06e835f00aa02d40a18163187934461bd837103da1dcc3bc8d651a322c3c3ba8d690b960df41b88cc30c52372c01c8d109a3317541be837b014534460998bcc9a1f1de43bb81c10c0133de158829506b9227644e85de995b1e544614c7181ce2da2581c37706e21a44143485786f60dc40f446098016136a230c85711ce23021aec46100661dcc9e08b6306ba343c2ea837d06f6005c0518b0288c31dcc3bc8d2306ba343c23287771a4e179c3ba8d290c1232b43148769044e19c445f879110221184790869519ee0c541bb837103c205f414346098ee611843bc8d230eee349c1ae8d0f0bce1dd4694837706e2346434a8cf718e234443138f13050e1de43bb81890c1134663b984610ef2348c3ba8d291e42189c6888c718ee64f045b1835d1a1e005c9e58b0288c31de43bb835d0bfe11825d9c18903d111863b987791a461dd469487771a4e0d7468785e71e26189c6888629195a1a4427785d106fa0ddc2308033008e01245818bb3279a4ea2230c7730ef2348c3bb8d2706ba343c2f387751a523c4c3148cad06f60dc40f6435d8baa17449e783c30bca1dcc3bc8d231a32344423087751a52189c2b287771a4e1da41bb8371277e00cc1fe886510ce1e443ca88bf11f619c41ae822704561cdc6568c710d221a549e253bf8ee6346468885d506fa0dec05193bf16054f3e3b987791a461dd46948d191a22189c2e1837d06f60ddc1b883690016003c1d2816326da391468f8c2101722d8a68cc3870ee61de469193d318e21dd469485d106fa0ddc68c8629279e32b268cc7750ee634a43bb8d271a321a4c3bc8d2327a631c42f48f1327ba3c829e9c5d50ba20dec1bb93d30bca4dda9e9d3d327ae3c84789838727bb1dcc3bb87750ba2170c35886871e463c2c1dd8ef109a612e468f53d78ee61ddc69387751a521a4c1c38d18a7531dd43b98d29062e15a43bc8d2308d208b40b687771a4e1da41be86db11c623943c887930fc21edc4498125012616ec074813f00aa4ea461053d38ee61de469187751a5218a465693d70eee349c3b485d10b960df41bb8371070e346434984eb0ac24f6c2f286db11c61e4443e84a701ce2d8c05393d2a7b717542e8837b06ee)) (q (ReplayFast.packedGroup 6 0x1de43bb85d50ba20dec1b483c327021802397c7730eea04bc58a8d7f0e5e1eec9db87750ee635fc3bc8cf30cc61f5602f8dfe8f771dd43b98d7f0e5e04bc58a877906fa17442e1837706d203940b18b7518b601746ff80150cc633ec64647b791321eea397c7750ee601fc2e885c306f60da431b863f19e6085439781a7001a00445ba87b71a511ee6116846901251ede26d8790828f1dcc3ba93c116ea0df42ea85d106f6051c6ad93db07863234005801501422c520a3c7730eea4f045ba87771b4201fc1be85d506f6179c711801701ae2c540a38e428f371de43bb85d50b86112c1d185fe8f231dd43b9880f0f2236423ccc8990fcd1e4605d8e488287050c5ee8bc501f22e520a1c143186a03b46a146099ca23b541728e98858b1e643fa414381e603ac62a407f8ef21dcc2e5837d06e201fc0a1813317c1050e03f87730ef217541be837b06ee0dc41b48143016a028c9b68b1316e60b14083803b01ae36c2162c5d500fe0b142e5840c858b1dcc3bc837b06d20dc41bb8143016a4db45b985d506fa01fc0518b13058a18246ca85430ba2170c00a8c89102213543dc8d8d01723162304c143016a1dcc3bc85c306fa0da430485830b0e35e462c808102c5182628582c5022e044c28582c501d2050c05a81170ef21dcc2e885c306fa0ddc1b4879b0f6e043c0b180e30f222dcc0528d05049a0d7405d8d8d0ba2170c30447b98b8602d41b4837d02c61de43b98bcd0016002468c8b728f6f0dc41b482f88f23050c05a807f0ef21dcc2e8837d06ee038c6d8879116e51e6e28582c5028602d43ba87730ef217442e1837d06ee0da417a861d0e2e1a2c15984d706ba363405d87b6858b050c05a807f0ef21dd43b985c306fa0ddc1b4815f18b20b146ca80ed0b0e36d43ea8b73016e0d743c880a51a0a1e6c731861d0e3a0934159479b8eea1dcc3bc8d9f06e20da437486f31a92093417d47918ee61ddc3bc8d9d09e61dd46cf83170ad205a403f87690baa0df41bd81230fc21e4444885bb0122215a162c143016a1dcc3bc85d106fa0ddc3db87730ef20b143cd8d81014e3832162c7730ef20da42e18143016a0df40af8c5906e203ac6a487b91b021f545b980a7058a1ba417e47d5828602d467447b98ee61de40a180b506fa17441bb879b0f6f038c5b9479b8ee61de41b485c3028602d41be815f18b2174405c8d8d0f27122c26b42c58eea1dcc3bc8d9f062e15a43bb8d9d0ed21a4c275873311f21e4c43f84a6828701fc6e082c50ee61de403f837106f6050c0f88cd103b639aa162c7730ef2050c162879111ea1dd46cf83170ad21ddc6ce8769107e1cdc5818d0483bb07b40c741438ee61de43ba8d9f058a1e440ee87771b3a1a5468287790ee61e6c6c085d506f60df403f80a3162621943ba8d9f0ad217441bb87b701ce2dcc1c381070076118c0a183fc83bb1de43b982c50f221e6c6c085d506f60df403f80a3162623d43f087751b3e0c5c2b487690ba20ddc39b87b901ce2dcc0528d050f6e0e1c0838143828606240ee47b78ee61de43db47b98ee61de42ea837b06fa01fc0518b130eea367c2b4816918f600ec68883870f6f1edc6ab479b8ee61de443e87751b3e15a43bb8d9d0d2613ac25387790ee617441be8377014e1e6a3dbc7730ef217541bd837d00fe028c58985d106ee005c3cdc0e716e50b163ba87730ef2367c18b816900fe1ddc6ce85d506fa0dec3ea88e3058a34149e08b7309e60b2406e80a7014636045898015002e32246ab879b02fa06246688039044a0e1c083846310291e6e3b4837b06ee0dc414381d30d22179436d42c58ee61ddc3bc8d9d0faa0b149e08b72858b0b140b484f3014a03723cac7770eea12b420ec6870d610d6e47387d6828b21041af407f80fe04bc0038e350ee61de403f93c116e604bc0058009000e3462097c5d506fa0dec05041058ef21dcc2ea93870cc501fe3b9877916264f045b9807f002e355a041c7790eee17fa03fc145020a1dcc3bc8b130eee36749e08b73059213cc0b587751b3e1da42e5837d06ee0dc49ed85e5083a01540038009010635e422e87b919de01fc62c85910f2a0d6c1128cd1275e341434a80a50db62f84470812f0f3603a45b447958ee61de49e08b7302d600cc1bb836901261e5419c87b68f731dcc3bc93c116e605ac019837706d2087c0498795066e1ede15b835c810710740048055028a4f6c2f287730ef24f045b98b13020a1ddc6ce82c909e605ac01987751b3e1da4040808318b233bc19e821f0f2a024c2d7846301ae041c0a683870fd636043cd869311c21b6a3cac7730eee1de46ce82c909e605ac3ba8d9f0ed20ddc3db87b90f261e5447288430db60d7c34a83151a0a4ebc668441d8ee61de49e08b731626051440885d506f60da4417841d27024e1a20ec1450ee61de458987771b3a4f045b984f302d600cc3ba8d9f0ed235e467d8cef0cc6017c10f8dff1bda024c20e84170f7237c43ca8405112a041c2b285ba99f70dec1b4938090231de43b987770b860df41bd837706d2003c005801102c6074462c8cfb0bfe36341d180b91af201746ec41458ee61de458993c103ba2dca082c7730ef22c4c082814483bb005464441058ee61de49e08b73044a041466841458ee61de458987771b3a4f045b987751b3e0dec1bb8017002a355c64493db0bca) (q (ReplayFast.packedGroup 6 0x1cc20c1c17703050e661c08398873b0e041ce418582ee06120c0c1770301024e0b680928ce31dc433840dd82d60372399c76d0e651cde3b687368e6b1db439a43db87060f6a1eec38307b90f661c183d887af0e0c1eb43df87060f7a336c7710cd920e642488388fd321243f4483b913222223f9c8990fe5001641d8004904b20ec41247d390761f4a3e4c83b0f911e9e41d87a68fa322343e847c7911a1f1a3d7c88d0f5d1e9644687a490db23144364867918a219a40cc8c51031204e46288129107239c441487f91ce21fa443c8f7110d20ce47b8832910b240c44248a99172233a3eec8b90fb91f1645c87c4914b236445947ad91b21eb244dc8ef11551e7e477879e912b23b4465489391da22a22efc8a50bbd16ee44d85ba912322542dd488f912616ea422c8910b75210e44785ba86bf21141af478d90860d7a002c78d000932163b685850dda156c6424485870a1212244c385091105260b381488297059c0a54d5382f64c0a124c17b049106760bc819c833305e40cc419b82f2066a1cfc381073d05360b3814c88a7184c229422b88ca08aa432c5a110c9222e2cb888a91f31dcc47c48578eea215a6a8c77726e523963ba88e4960705d458140e382e6038a6a7c31b27391ee60b687b88feb15743fa4d4982ee4ed26a1c2d3275d34ee3ba9364814705d4051409d82ea027204dc175013502860ba80a0813f05d404f412d82e204b2098c1710261058e0b7816282bf05bc0af46818ef21a0233fc7790cfd19f63bc867c8cf71de433d4d398ee24b22073c17301cd03860b980e08e8f1dd43a346e78eee1b9a3b3c7730ecd1b963bb86e48dc71ddc37146e18eee1b8236fc7770dbd05760b7815c82c305bc0b047658ee61d923b1c7730ec51d863b987608ebf1dcc3af47458eea1d123a1c7750e851d063ba87408e7f1dd439f48f582ea23d2698c32726fd211e1af85bb263e211a41ec83d06bd34a61af8849108d349e0a781149a4705e498e4cef8c2e183c90644538c1a48ca226c381097233ba10bc4530b821132108c21106ca085a690c02f1cc130d63098c349a270e0468948bd83fa22f440bc903102d346697087f89a2705e43c84d1182f64ca2677c51b267d31b667787770ee631b2686c74b00fd342e30786131e3d3416970881e99ef1a646c7439ba5ce0e6a3fbc1770fed33ce25f839e98f331e44134c199832017457f4781805a1e02677c7770ee633bc97d835c99df1aec3608d1699d73bd43348ef09603307c02e8b0098731b343634b09987201745844c598ef2316467585ed0bd23532675c7790eee35d42f58d4e98f331e46054ce98a860fc2673c7750ee6150438b4ccd87020e7c645c6c710a2236e45c88da830f05dc0c348f3917223ca63cc6c118c931b66368d7298c71ddc6314c598ef21ddc62c4c7599163b3262acc55199a3bd2631cc7518f2318c2f38c5e99cb3a040fc8ec099173abc25c8e9e98171ddc6058c8a99a31c940414c55883610847744c0b8eee315476e8c0a999b1064780424b82f6092a426c8ef109a32361c0839a991731546a985e918ed1fde0c385df27861fda644c60d2615321e45b884e990b148c3a988891132242a5eec7750ee62f745ca8d3b0dda34e245bc8d9116d2f763ba877317ba34da641c17b25fd31d63bc877718e9230e0bd88c2990335f4675863d1ae931b668986bd1ae131563bc8c5484db31b4717826d052e3a0a5e6c7790eee1dd45e64c5599063b746a848278eee1dcc03f882718aa17ac6ac4c798bd217ac6734c7599da31842f68ce48deb0e0497446f18de21bd40414c658ef21ddc6328d211a1617a46864c6d84da0a5414f8e3898cb1de43bb8c6b18da179c6324c71a662067262dcecd06f60da41bb837126be33dc9b04c5998fe32042f38c7498ab1ddc3b98827191530d63a58648916b23bc45a4c0b8bce32125f0cf2d0f2a3c425eecd850dde361a453c8a70bbd2f366cd8c870bda35525e2ce8b1e460a5476f4b958dee1bcc0414afd8c762bf402e8c0a96eb32c43778ccc96e7190431f807e914322849794b6982f24bb258ac5df25c60e6a589c1070ef21dd46ae863b198218a46af47b38d9a3b1a3c0c13700e200143c087b28d4b1a942f1422b8ee208ac2f58670960708e404f48f98b321d9a47ac47d04820282472c32b0e89222e235939490fb11cc2b685d88cdf1dc4337486582e603240b148578d5e15d43a148418eea0b5c35586e2826705c4099483f847207b2417c0d305aa039a40ac3170e6920462de85c10819203e27b859d08da17621fec45f07f920362dd8c7902991fd60b4830901e6048a3f5c1690b0e03b405e81490a4e222c3fa470d89ce02e406e437d86de17341be870d0e891f9e0b6803b0ace049a3f0c169062600e40934147859213cc2dd8c7101b9038e27d80e281070ddc041800700120da415b81468f2320340ce41478ee61dd41be83770106001c2e880e516ea051c3eb8d290f2217442e184da8faf1de43bb87bb877617fa397c4050099020e3ba87730e5e356c1be85d50ba20dec1bb80a1162a020c00780e5002e2dd2041c07f0eea1dcc3bb8da10e5e356c2f385d50b86020c6fb8eed0f763bfc22584191afd020e39780828f771dcc3ba85d506f60df40508b1500fe1ddc6d0872f1ab6179c6fb808b071a10146e3472f8ef2175439783a3270e) (ReplayFast.packedGroup 6 0x35146b1854f0212042c20680e917be315c019838f0682164c09294550fbe4f046c48b0f16e202e40a44cd386f60ddc9ec4bcd8eea1de46658ebb07562f345458a8d0c1e227c44e889b116218bc31885e506f60ddc72881d299974e4c75d85e70c521c9466986ed1d8e1ba43bb85cb0b860dec1b883691b320be497c81e91a96332a6ccc6e90b96170c6cc8d4b8f2a1522669c6e90eee1dcc2e585c306f60dc41b48cd303d23b1c97c879505f215246a55441a8821eca9c9cea70bce1ba41d587770eea172c2e1838f272615246cb851b1d5d4e4e24b87750eee2a4c30b83830f2a227444a869b1d8d3cc69c986349d1f3a3c1238f30a8b730f43f854598366066aa2bc26b030951562e585c309161522a18d431049122be78688aea8a70024109478387061e0a9f3c28904b60952782c1ab27cd3bee1c283831df61e547824d998eee1dd46cb86ef1a7d352e3bb87731b322e546a55451991a3a7aa19d4331d81513e6ff839ea89b1de43b9837b06d2083c106843f0cb91b0e36686c299cf1a2c673544b826e01c2a24c7790ee610dc32e544790a63232a22c21328870024107544186f60da40058011042950fe0fc819aa87b00b43c4543b80220adaa1cd3d1108932060bd85de8f671ecc3bc87770ee63202a1bc51b091130765af80b9183950d61498c829b2b009c6ca4d73804e35caa19ced50e963b3231cc6390bbd316e7668eb50e96343c62d5431a64e121aa17c183285b1fe496b819ca857227ca14c89b0be93396972819c98ab31546724e2187b633c6426885a99cb339471047a78f4e2152676ccad1211318e1e1838c96e7105c74f47b396e61de43bb877319da18ec678474d98c62dcc62c47378f663b32338c22d08d20c5c2b4816911fa231c39a87370cda19c436a874d06bd509e16886e4826315dc18e8130a84b15ac2a75423864e07b2a10c2350cfd507e0088210a83b0b64073541b89fa13d41d45419895e505e1dc838ea82b19a49c98632a8271a2c2a28492a8231b342f8540f882e0f6a721c4b9073d341668292ca9c83390c720837ea81b13ec073540b8e664f449c85409892e501e2858492a80b0a540ce5403853e0672a00c545270139860ea8e60a7ff0db41b98280a7fb08dc0f653fb852e092a9fcc321045e0dfa9fbc7210e3215bc9df53f58cfe18029f9c6850d5e1c7a0ccc29503314fc614a92caa7df1b3434e53eda7ae08fc1c693eb88ea4e5a6e5c68d04ea372a9f4c23b0cfd4f9e12d8190a7cb0a549b6c19d03564db29f1c8db10114db69b68190a6574cac29353e183aa063a980c4bd26014f7e25c839ca6f74dec3aa53dd85a607429edc27904a94f5e341823f27ab08ec0c753d3838e09ee13d8190a79f142c24353cd87e60e429e5c3ab071d4f1634584930922131c29b53c38e421c5c18f8746a77f0c943a348f785a21b8a15cc41911ed0ad615c8363056923de47b8c8ca76f12b41c753b5895a0e429d8c29f052a3eba9d7c50b096a4e029d5c2db0dc514de29685370bb14ea61dd838ca73f1c7c3a3939586c21d9a9c9c8b111394e1e2568490a7031a2c24a537f88324dce429839ea6db096c96541298252044a450c3db10ba22829b5c4750cfd4da6237867ea6cb0d941b9820303864cce15981a8a653214c1ce531f8cd217ca98ec10f02e204ac2ec5311845e07a2987c4a109094c2614b8ee4a607125c2435301853e031297fc2c9108d1c763a4871b8e3a178438d52fb8362060a979c46b07194bb620b839ea5d3105c1cc52e387061e22964c29f25993cb69bc80c49e471fcc1af4f218a16349a78fd2f507bd240e48188dc91234e0c48348378fe620da436c86d11213c4e1f98f11892e0e42785c38f071a13d42b985d89e03180c2ff82db1dff13e43714ef18a161222776c83327213b9613092ca9dbf0eac74cc497071d3a2e36385ed03390cee36386c30ed60cec741cd5d0ea93a061928d3a9ce70ec41ce4e63852e4b2a728c1d51ca239860d5818e9ca30fcc315838d075617ca71cc6cd0d3d38be48185de9c4f10641ed92f5073d388e1c683910756383624b839d1bff4cf42424dfb81ae030c3e793409be31e246f6c8232595375643183da9b970bbc12b4dc784f636e60df81909b6b4b2c05484849b63098c9654da988ee02826d0c8e327a21cca6cfc8951039367620583909b370d340b14d958116010a6c8c4190de9363e06b80ac9b1b06dc0c14d8785124ef20c0c1ab0301361643c87fe9b030ca43a34d7184be35c26bfc4a104c635f62429327259535e60f986670cc135ce04592f70f5a010a6b8d2cb1ad34c240c34d67855a4ef26b2c8d50d8d358630c88d89abf0c6c0f64d5d8f2e242a6adc27915f9356669484990b75355e40c878c9aab1b34250869e98f70e140024afd8d1a0bd412b490390f2121247bc3db11df0eac476c3f30719239e970839c91b31a142f147cda5961f3406148cf87f20f6a465c8390b75231620c839e8f1f0e143c748b982d24eaa090c169024122ce0b493b0915705ec98048998c822bf20a3c16b028d1fae2ae87ea911b05e4999470da73e4e4a072c2d901c9157e0b5870c87fb157c1fe48158eda2052444c16918f521263bb8db88db71dbc36d46d98ede1b6236bc76f0dad04960b48124824705a4091412782d2049a3a9c76b0ea51d563b587548ea31dac3a847318eda)))) (q (q (ReplayFast.packedGroup 6 0x7e40cf4bf996e2314a5f6c0ed17852fae01387888397072c75d4be799c2338c3768cde97c31dcc5ca86ef199d2f7e350848710f223420e5c1cb17be178a0e5ced503962f8439286ed00fe041c33487790eee1dd47638eb50d620e1c2ff4be18c6e2f9a0e5c1050396178c31b877306f60dc4222943325f201fc041810703d218a45f04be7a866020a0e5c6371daa04143b9837b06e250cc766807f0106041c0e5862918b6178c0f48be187ca333a5efc1050c363b025eec1050c3651225e5c40f191918ce2f98e610c652c960d5819096131a3c24a4b01913e226c98f4ad9971602dc59248ef96fe02e458f482792021d523ebcbcb187603ac696479b8a8a043a3c8cb7917fe03cc5fc4769824a1d363dc8c3d0fc90c560d585f4820f1d34083426d82f231c20e5c6691a1904be0da819a821321e424341059d4e1de43bb837b06ee0dc41b481090ed2072c74f8ebb26be3ad400486011a1e1e6c0978de7034607a420c810504da3b0418a804e8ed304241bd837706e20da4123c01126bd042608487d70ef21ddc08485ff075618040d58ea707063a7c12380071c6a3b341aec179097e0a7c3c842479d3e1ddc3bc81090c02065467d8de7020a3152084c10903963ad2084c1951d4e17542e885c306f60ddc1b4800f00164d540b180a103a204241d583a3074a0adc123835d1bb238140da829f17ce31a405c8b4086bb0d740da8bed18fa017456c435d86ee0da40ca82b70ba24d541c1877706ba209c7228e490c2206d435f8768904f02f405d81b516510d763bc877706ba345463385e91a2d0d761ae877711de2c02123c37706d2065415b85c302c61ddc1bd83711bee390478c8c6d053e0d7460c86bb160104261bd8377032a07442ea800b0142003c1b482b717ba0e9c75a8109048e209c6328ecd0b860da40b18777053e1af45848dd897bb0dec1bb819503a2002c2e18369001e058c75a837706d2065415b8109181631e46328e49017a06d45f54bcd85264b2a5e2c3ab19192dce366866915112dc66a080eb17b52c56016944a96271ec40364add8e4a3aea540d307030923be35d8ecc90bf00c41ef47d5a706223a3dac1771cd51ece9858795a5fa4b2a3b4c9d728551d3603f862701051cde33489ee8e4f19a40d594108dab05e499893248da71c9476345cb8a860fba222ced52866334476343f5880a0fb218ac5d507e618442e1844f0ef200bc18a86690e990c561f986110ef21ddc75a87d70bfe3a7c1d583f684db17542e5837b06e207b42068dc107f22c4c76041e18e5a211a0e5c1090bca4b547538ebb0396078474f831507ea0fcc13643f58c220fd46f383f7883233c49dd43f58ee61de432e86190cc607cc30885e504124b4c1bd837706e20da476a935f0e4a4b745b488a503564b449f08634862b3a7c7538ebb0c224b5408485e5081e09b41f98e2100022c52136c5d50ba2318a0f0c5d50b8611240e58ea71d764b5408481e11d3e3b041fb83f50c221de43bb87750ed20dec1b88669082e01fc5318d751aee1b54369862d0d2a1cb46638cff25ba227c0f48189116e4b8463f938f25d2087419f858b1b4a211a0f0c77903c23a7c98c8ec083c33a7c3bc87770eea3b0433484171aea35dc6a68693070e35aa0e5cec702123a7c3bb87750f2a3abc0e586b118ea38320e5c5d10b96170c1b883690d0a1a242698c751daa152417c8bdc83331aec0f041098ef21dcc2ea85c30396042496a873704da0c5430c865f0cba07cc2258cc31d4e1ddc2e885c306ee0da42f1868b0332134c3da82b1178a34720ccc61125a617442e1837b06ee0dc41b4868b113e134c96b8c7526c23b349af8edd03310c56084837b06d2072c2ea85c308923b04a2287b284db09b408483b11dd109b608485d50b861cdc34685e30c3211240e5826d062a0ec477a43158eee1de45b98d7484db042439b868d0bc618641d88cea8213042476a826d0c324d0c222934b0d1a3aec1bd837706e20da475393611bce0e0c308817b0bbe00bc971426d9d82072c2ea85c316e25102123c5e519a631620e5c1cb11de217c2f383150bda042476a850b0eea1dcc38d85e506e20da4136824705ee3a4497c86cd1d1d09b63bc837706d20bd4158800f04da334c63541cb91de17941bd83770396217c2f685e707561de43b985d515021c9c62c800b277202843318c610faa2b72540c10911de3b5442f85d50b862a045b8c00b089d2a063bc877306f60da42228619041a197a477c01110bd23b675d8e6b03b6370242fc3b11d3d1d3653188a08e6f042476a472991c224043a947278bca334c9dc874c862b3aec2f383ab0ef21dd43938315151a2a2c44e88b111da18ba18ac727075623b418a47278c223a9a18ac5e707563a9c1c18727114e4c2c44e87c9264622c431983150e6e15a439447379d4e0e0c2f3807f09de0eac3b487270f06229c98585df00621f24991886107ae163c5b88729871e125c2438eaf092e1e547638e170d2a02ca393c00107ba0e3c42f84972646121c75787950e6d04261d586e9199601fc75d860f179a1bbc37687270e521c944778a8102112dc60b4878307ae00ac22c8cd495030e3c5b88ec71df61de4540930b2646125c3ca8bdf096a120c7574bdf80fe1de46c186bb090e2f825b8c6e90b96170c2a487951d8d042603f87790eee17542e585c31b26) (q (ReplayFast.packedGroup 6 0x8d49cb4d0b8b2a091c67fc4f709ea0e3a67dc3010b3a0e3c27a824699ef0e441f7838d09fa165c2b5846d048d32d62ca8cb4934f017c02e89a699e31c943504ceba8721cca673c51b090d338e2bd813299c315dc0994cd583260b4c0c749459a7625ea48ec4f509b51eae1b68a9702f605e48d48cd51fae47bc48e81d5065207947b1809b011625146708a59125600040d581c10f561a0c313893c99c305ec54b8179235200448f383b123da070452c491d82f62a5c0bc91a9106a47b448e83b1133b00448f3491d82f62a5c0bc91a919aa47bc6708323064a20d48f6836d133a29640d5891d0112012a48ec0210f4a22b42f9866713ca1024050891d0c5225124cec17b23de3f5c7b1809b0116267448e892b0c521a0c49e4ce183262a5a66ac17b02f200248d44cd388f21a024f8c6cd144526764f8899d00722512529c17b02f246a454b800d002242d48f38a59035607048f683b1191a212c3ce8a529517035c8274a59831e0c840c84a53999e413a41ac1c1031d204e409883493db11ac22749e593da294c4f2862914b127b64f6862b0c4e27c24f6c9ed0c5a2a2a54bc17702f645a2511ca2314ee1b0454b4cd188e20282667c0d70045332e282941c83a717f40e94cc78652072a661c541270132de1cf8be1018532d627b8368937726ec502805b127931fe00a897298fb24642f4894098f3100c1dc824698eb0b346364c71869a033c2d0816298db08dc18d81ca98d707043024c6782ea05c46338dbf009a0de40bc836706ea0dbc9af935b02ea05bc0b88173001200340088de31c66035c4878951026e017472789671116043a633c37902f20d9c1ba836f26be4d6c0ba8173001200346f18e3318cb035c045890e98c321ec2424c1989763b62588c2f902192bee0ba8b1102de2b440338afb16d602dc60c80b506ea0d9c0d382b696d705d40b7817316d62aac02e8b3498b71a3c248435d87020d7262cc8531159315e2ee85db0ef9315623c867a987716840ae4c0b818a0e7c5f0c7d310a92f7627a8b958b3a091a3d5c04300421e7c3d54b758d1a095a56ec3470b36042c0af48ed8c2e14841ef48af87064b7a43ed2d725c20e7435f819c90931a3412a480f82f20a4c67247b5864e4e9a3c9c61d07dd1de627c86e48eef13d43c945b98b6616dc2dc86ef066a502a3bac2db10911dce2cf834f0ec51c6619487448de3141c16e80e68da706d42fa88af03391ae628393548d4f193c33f465f8cfe18263a2861911b21d1a2ecc6a7064a178c30c87448bab0f0430245d18a820fba2e1c5c70b7a004426d45378ada15cc249444580a2013411c80a080ff01fc9fc437f80fe3c2a1bdc07f26390dde03f93c486e301fc29b436980fe21f2180c07f101d0bfe03f9398850b01fc9d1428380fe4e22123c07f0bb1072e03f837e83030bfc1b08300820f0a141b58282820b1b04324407f820e041403f861d19ce1dd43b9837b06ee0dc41b48eaf070a3b349b081cb0a161c6c16f81811d3e2f7476092cf2636091a0c0c10500fe18740e5850b020e0dc41b487750ee61c6c1f8840f05be06043428ec706ee0dec9b08ce71d5e3b342e885c3072612e4269844510a20e7a222c7770eea4bf49918249090a1a5c67b41cb9d7601fc082861d19ce3abc0838c0b070a072c63a8e9f09124c8c985860d1d824d142078ed8839701fc0c086851d8e041430e8ce71d5e0da41b8837706f6041c605838517ba3b0496785df10f2121c250935a8303041c082807f0c3a1dd43b9837106d21c5c38c854705ed041e082807f010718749ac407f9d9a04140c081cb0bc24d0ca248e9f07023b5403f8b95081e020c7578c75267d020e0e585e1020a0604a248e9f26860e0475d8ed500fe1bc45ca840f0eee1dd4343868f1d8e302c3048725113e150c04192e11b2e1aec1cf407f8cbe041c75d837106d201fc17c85c30ba2072c2f081050302512426982431daa1de43ba844518ea1c946c5407f9daa3aec083807f020a072c2f0877903024d0c3ba837b06e2351c3768d3d07c234bc3168cb30baa07a232fcebb020e072c76a87790eea0dc41b486870d1e0be43698d46820f3aec08387b50cbe072c2f08105030251241c08e9e8cbf3b5430787790eee197c2ff83ab113e4b840828181039617849a1840f2892514232fc107020a06040e585e12686103ca248ed51d76183c75a8e6b1d3e05dc1c0889f113a4b849838c8d075617ac1c6840511da060a083cebb020e075408281cb0bc21de43b981810cbe51340d1818e820f041c0e585e1020a1dd41bd837106d22b742ea850b07de10140f686b919692b760838ed50dda175608281cb0bc21de43b981810cbe513468794490baa174463181050302072c2f09343087e512476a877506f60dc41b4888b080a07b435c8b74820f04140e5877306f60dc41b48083020e18a420281ed196e1ae60c9825105f111160e5837b06ee0dc41b493610d123b1a0c0cec103962b743448c0b088a0e1476a8d0b114e177c40088791d762b74a19808300fe1ddc3ba86690c522f8424b86b904b6072c3448ed50ef21ddc62d8eb51cd606043004be1a86601fc04186290cd20dc41b481cb15ba1a2417c84451daa1dcc1bd8c5b03d2121c65b850b17c12b767638ed528662b740414c0b86f60ddc1b8836902f64d82222ceaf1d76072c3438444833f) (ReplayFast.packedGroup 6 0x13202bcd1b0ba6345c626800b000e0de402b8375001207442eb83c30ba611fc2e284d51c663a7425d83b102ea05cc5838b67002a31da68fc2790321346e02b8eb2989b05d40b8872f0f1d312e306941496db05d40b7837906ce510c0434b3382de05cc68d8c4b016e2db257fc16f02e6347c62680b716dd2bee34485e29397034c00784d280b305bc0b98b33017630fa02bc17502de01640f98057010e378a02ccd3b00b2001c3c7cd831b7d016668b847f0ba6171426b93170a16345c69d878f0012174c2e28d1708fe135c2858d7f1b123b646c18db31b5a016457d478f9396362423f85d30b8a134c3c7848910e64b840ba8173073a006400d8aaa93970d9c1ba82b708fe174c2e284d302ea05c46e18ef71c763a1425e829f1ac51e3e23f85d30b8a134c4e58ef71c763a1425e878f0335272e1b38375056e05d46c4848910e64b849bc92d7033636ec71689cb073a2bfc00b80c29b1312e425d8e469b07009c6f149cb82ea05bc0b88173139535fe6e180271bd535de25d82931afd35d625d82931a21015e0ba816f00c2019402b8ace93972b6401a89ca9ad7174c2e684b30711358e57f80351761352e13586a09a2f345c6a58eaa9a9b05d40b8804a9a97150c7278d47805235166df8d3b82ea05c43974d2f9d4600bc6f14d179a2e05d40b8804d1a4d345e68b8d2d9d4600c47274d179a2e349e6df802b1d45345e0b8816f021a05d4025837d03aa0fcc0b7817106de0de41b38eab1d4607a475c879b0c220be47688d170d1e3b1425682790d6d345e00080031a2b1c947984cb78246052458787de98fb0c5c3994a97816e38ca545c68904a9298e198835e8f0f1e1c1254a4780b636b2520c51f091128fe0a78d2713c704342b881328d471804301850305ae1a8c37149cb95a202dc55541ef9d0e0a7c71e41eb83d60db40f749c58c2a503a26ec22d08d219ba26cc4dd0b7e1362495c05b067a0532493c2cd046206840e849198b4e058a456c68f123209649a9834702c2133445649198d1e0d346388161115b166c24a41e583c607940e54047938a00440234857869e167c3b347c3864a215a3d0c43907d9011e4e28009008d18ce30d843f07d9170e27c86de808f2a5c3d0863302f63f5c8f389c518ce011c0c78193037a07048f683b10b861f0c8f4861b080a33dc1fa47c384b605ec2ee841907ee32341f9884b00a60e443df8117092e02cc82745c382f623d4050847b08ee291c51f89e30c5647ba023c17b1fae271454b81e30b8626ec02380a123da11ec23883b1148210648f487ab8c360fb22e1ca9703c607940bd89c50f564d84103800d216a170c0d481ab038247b41d887c30f3a22b4425892712560e749ab80bb121d1f0e0bd89c5001a42d44e580228b8705ec4e2800d216a319c14481a5069a1f0c49091f51232103c25f8a6b126e006c2e183011255269e3ce8020915b1e943ce88ad109617cc6468667081e269c1aa8662939705ec5454945897612123e1c9c502f606a40068289069a42d44d391f5097e29ac605801500b6272a3d5ca9703ca27140bd81bf1b8e064482791f304b61eac16a82d7001a42d406b897712aa00643e184970d2625141c847c382f6413c4b280010bba25ac058838709fa1f043e1804d25c221742bb8c8d057212cc9d3840f23d2150c1f547a182f63d8c54b89c518fa3f5c04591e714c61e840c887ab001a42d49ab8a8b121d1eae4e2817b05aa413c48780d7151d1e860bd91e71fae3d8c54b89c50c66319c63e8a630756022c00085dd035606f40df81c1004247b43d087a50f3a2174456884b0be6323415c8667081e47a430d8661040e1eaa63ec09b037a24c611c818e8c6705ec7eb91e723e21084498863318fa027423d8471148131fe0e088f5013a11ec3014c7d938a2a5c0bd83ab076247b40e088f50c0518ce4e28a9702f626ec8f683b1152e27144dd817b1fae47c42108c8d1096224c4588632937707040c788f503c6180c33ec47b014118ce0bd91ef152e47c42ee91ed0cd24c7c31981ab07e6063c0f180450cfa291c23d844492632a5c498817b1fae479c8f88421138a00044dd81f318fa3234425884f001a068c3df934d216a01c409b8135221a063c0c881e304b6084c1a2810d022e363c8274c7d938a2a5c0bd83ab076247b40e08603071a11d4a1049bb926205ec7eb91e718fa47b41d8817b1fae26ec4984a5388de19ea4ddc17b23ce47c42108c8d18fa212c4498a5302f647b454b91f1138a47bc334931f035606440c781a90596078c9b0867d069a26ea63eca9702f647c421089c5038206440c78a590352003416581e3051242d49b0834d124247d49b484bf0c021b2c666493182f63f5c8f391f1084227140008f6314c60eac646884b109e1e749a6808b003e24c4035846d08a2167449b80b9151f003485a4a6b897e32da531c9c5152e05ec045892b076247b40e08c6b0de226ba3d5c7ab0395274e0458c7d127b24f463f89d293fb0ec43668a4a935f022c487892b00362462490c921135e269c48a492193fa2484033893093fb016c4d389fc940b070416b8190938b05ec0bc91a88c8327145358a050c82298a535c63d0c7627f2506c5990e221d8a4e2ca6b151e18fc506494994d6271402e89489a1f140c27f838e91971c6c39086850e8d0ba619a88cb05d1343632e8665046b))) (q (ReplayFast.packedGroup 6 0xde4077821f045a302462786a70cfe089c31b86550ca630dc62081431196119c2c787450eaa23246ae40ef83a603ac0a2817502de2b4c18487d50332174c0b28d2911fe005c61b80ef182609bc62887750d221aac46487d78e66314a137c1d301d605bc0778c130faa05d45698165028a0c2400b8c37044e313c694888111fe0dbc2e6826f0e8e1a443578c490ac61cae05384a684df074c18480eb033205bc0b8836f06f2232462988150e661a543148c1317661e42113c5d706f217ec9cb414582de1dc43b78c4f1d9a3142077c16f03a603ac1b785d70b9a0de407787710eda313c32f8c5281df074c0b780eb1372319c3ea817515a603bc002887b002e30dc052830902ca05c4694814506be22041ad879901ba1f9c3eb8227070e3122113c7e718ce158c3f081271ae6374c00584a31c3612ec24441d38faa0dd40ba816f02ca05c41b785cd06f22e345608333044e2f6c3a386910e561aac3548bab17a20c1416180a91b4600545cc8ecd17ae08b40a2882904de005c0be81d3178d1cae2e6836f02e2089c5ed87450e8e1cac5e7c70311b12e9e1d083c28e5705c41bc85d7044e2f6c3ea8bd9059213cc395939717ae17341b787450e8e1a14390861917433afc75986691d711cae0b88bd90ede17341b787450e8e1a440b78b8d066605d456081650bae0de42f28d610db619fc4758bd7045a34a4183830517422eac5d986008acb17141b38e50844f05bc0b88b8d066605d456087d50bae1c8c1858bf917b20b24279872b0e3615942f28227044a087c1168ba1174e2f5c32993e8844f1c8c38d84f305921db40b885c506ea05941b783671a5223ac36d86910d2a1d9c5d58619044e1c7a2b2c723059213cc395871b0eda05c40ba8ac10b8a05942eb837906ce4e5c5eb822d08d234a41af87b70fb2159499b87318c6e1d9a2b2c8ff02e20de42eb939717ae06640b785e7178e2f3c39887350d2615945e883870fad2f3e0b883790bae4e5c5eb85e7178e23fc0ba8ac108d213cc164876d132a05bc5c6819918ce059431386210fae2f3c39985bb0d261a5409f813b114e1ee406e87c926292f3e0b8856118611cae3b6817102ea2b040b78b8d033217140b285d706f20d9c79287630286164c39585e5272e2f5c116866926f51cae0b78171171a164c3b68175158205945e78bd7045a11a4694884711d61cac36d4bcf82de05c45c685930eda05d456081650bae0de433f86370eaa241c485890d270634a436d821f0e562e9c3cb865508ba2f3a618c38717a12fe63ea85d306ea1b940b881751582005c00a8bc70bfa2e620ccc5c506ce1ba43b181988983223c44184c097db05d40b78acb045a30ba5e0c16f02e230c40768bc0966305bc0b88bec964305bc0b88173164203b45984be78f72046406e48c981d615a462947d582de05c40b98b3701d62c9a375c76f059213cc3ea86d8833317341b786e90e8a05d40b781710bae0de40b9814317f23b1c5828b6517ce066411682291a7a31cc9cb85fb002e34aa0ccc171177a17341b786e90e8a35042b4831702de30b42c9834102e62d940ba8b050ed605942eb83791dd20d7c694890d11d64d244648d3d272e17940cc8d3f0bee34ac23384f1108d06660b88bbd0b9a0dbc37487451a8215a4375816f185a164c0b98b6502ea2c14519876b18ce059435d84f31a6e1e5c36d846708ba1c9469581991a660e8477748c982ca34a4464817316ca05d458285d306ea11a426e88470bca13cc3728d3e9dd305bc616859302e62d940ba8b050ed6174c1ba8165058e0b246398d3f1d9a34f423486e50bca17f43378d2b118e13c43cb4ecd8bae0de42fc939697cf17341b786e90e8a05bc0b8814317f23b1c5de8d41062e30b42c9834102ea2c143b585d706f218dc33f8d3d0c7a08b45f3817316ca05d4582816f185a05941bc8367041e084c02a8ecd1a0e068476ec01518e53b5661e878c9d9b02dc15e8f2302992fe60b781710dee1bbc5fc4ec782de05c43768bed97da30ca760c36f06f207a23d0c40507ea0fbc3d082ff07193aee16582b69d6b12e49874eaf9c4221546464ea7845e07c22b8c571274d3a7e2b887b49d231e142434e8f85da095a07fc7db01fd39ae16a8e618a02039a728c7631ac21d9a724c0cf0b42057a723c4e30b1216ea722c04919c5390616b86ad0dcd38d601680049c5b12bc25882469c4305e40024dc18c2a00bc6e04e1782ee352413585df0c4a1a82706c3ef08d60fc2702c86509f603241b193549bef15b42064de7a6821f1497e80b31bb303cc1244dc18706106c96f4dbb90c60f7a6d9c5a70ec5342e2b6838f08e6342a6d2cce90a8636662f084949b2f178435882d70d6d364e12b82cb04b1363e20283ea9b1718749e14c7587ce0f8467b4bdd8686064c63a81908a6f11ac34585370d164e045ee84929b0712a41c74d7f8c1a22726b1c4c9091d346e30d83f09a2f1f143fe4b07a5ba22dc9c748a3870a228a41bc33305d620dc0a540578a1617342e28d1708fe015c2a58549160e05c40b78f091a3534ee1dd86029a373a540b880071c6605bc08682df0012002c73e8d751d3931de0e08602960f015c697477f8efe21ca0c1c1db0305015e02b83e1189a1e3c0038b0700ae103c68b850b1b123b62626c17502e20132583cb070f1e2d9e0058e9c960f05d40b8805707c2) (q (ReplayFast.packedGroup 6 0x16144dc8142858f05bc08e817106de17343b5876d028630cc2b28746828305bc08e80ef1642174c1ba84f118461b940b78175159617f40a0422982de05d45658171170200ec1c38c24828b05bc0ba8acb0bae0de42348467185e308c2fb9396827703bc0b78171023a2e042ae817515962c840b285d706f21e5c42288fd268e225c09d8c2f272e17dc00b8c22827703bc0b78171023a2e042ae817515962c840cc836f0b9a04ec3488747166220543138629184a1e440a28c29002e0e1c61141f182de05d4565837506de0054143818917d105160b78175159605c45c0836f06f2029c34c8889181e00cc0f88189028300545f4413b82de05c45c0836f0b9a31f461987470d521cac614411d81de2c840ba816f02ca05c41b785cd01da161c55d813b02861dac0a08bbf08d204743a2874711961a4430e814517821aa43558bbb1752155c27680a9108a387444b851d094905160b880ef01da05045df858702de04ec0a1876b0b9a0dbc08e87470d222c8416484f3045205145d042298d9605d40b88abb177e11a40b285e50bfe1b6c47487970ab2155c5db8387177504760a2817502e203bc0768abb02822efc234822d02de04ec0a1876b023a161c590819902ca2cc438d855b1e4a3ca43348f1b04522f0416484f3108e1e5c39688e90db508a60ba81711576005c00a8bb50bfa2e5a0a2c17502e203bc0768abb02822efc234822d02de04ec0a1876b023a161c59081990ba60dd40b2836f0b9a18dc3aa8909121632b433785e503c21d14598855b0f2e13cc5e081450dcd07861b785cd0c32232a0a2c691120a4f44485816502e2156c3998797062213b45d486ad177505060b781710276050c3b5811d02ea03bc0768abb0b0e2c840cc85d706f219fc9cb86370bca047c3aa8b310e36241c485890d0ab63c949c1814117823b3400a8b96828305d40b88abb02ca0b2427986db0f2e1cb422e8d291772087c32a8ba2827704740ba817101de03b455d85870332174c1ba816f02ca175c1bc813b177e19fc13786510c96047c5d18bb9010e0504598821f00b611746fc8e070eda358470186e31c022f0436786d103c104ee08e80ef0ba617141ba83670276074c0a288c91781051631b817502e203b455d8ba300b611a41168771131a03dc2c38b2118ce059427981450f2e210c40d88c7161e07fc337892b0bd202dc672414582e20dbc2e6855b178605143a241d38b8a0d9c3b3413b81de17141b3813b0ecd05163818140827705d40b880ed1576161c59086370cb2196c5dc805d028204ec4dc8bc0827713cc09d414182e20dbc2e6855b0aae2f0c5dd813f8d4a1d1a09dc17502e22aec234822d0ee2174c0b285d70f2e210c463886b0cde109c2f285e707260f0c5da411d82ea05c407780ed15762c840b78341067a0ce40a18ba3175e00544148b9681df05bc0b880ef185a047469e813b06820cf40a1826f19bd04ee0b880ef177a05bc61685d706f2047469e867f023e2dc418b85690c6e05cc5b281451a7e13cc16481d302ea2c140cc81650276050c2c98755121624343cb8d2908ba087c699865519bd04ee2eb83790cfe05d4582816f185a0594137865119be34cc10f859108ba211a09ccda10db5047e1b785cd0c1104760b980ef16ca051469f84f30592074c0b88bbd02ea2c140b78c2d02ca0dbc2e6837902722dc43a3811f023a0c3c1898cf9196200545d98c72823f05bc6168171068215940a1411d827611a4116884706be047408f87b70fb21ee409b80dc827708b409d4139845a13cc1648317027204ee0a0813f02760d7c3db87d917cd04e618b856908d208b427982c9108e16ec09e8139072e1ee408c8146828b074c077817316ca05c40ba8b0502de30b40cc85d306ea08a40a282c7057a0b0c6398d0719f23b344408d3d028611a42c986e302e62d940b88bbd02de30b40b286910d5a1aac69a8b710ac613b467541d381de05bc616819902e20dbc2e6876b0eda36ac0a187e116e10516077817316ca05d45828edd01de0c24114814502ea2c140cc8ecd03a611a469e430982de30b40b883410672050c4408d06845305c40778bbd02de30b41b785cd061e0c5c67c88fb16e1074e0b98b6502e22ef40ba8b0502de30b42e9816506be4e443ec93d1002e34ac3ba81d31a6a158c27680a7108e04ec06e41d38d221aa45b885690e6505160ba8b05045208b46398ecd1a7903be0cc817502de05943ea81d301d60c2456980ef0b6e16cc27684f109e6312461b8c51028a1f5c47f8d29045208b45f78227189d23fe2e9816f058e0b0c5f78c130d5a1dd23ebc5d306ea05bc47f86e30d221aa43eb49b98ba617141ba836711933944371414582de05c41978335183622040a140ef82de074c075817515a61f54077801517dd03be0b781d301d61f540cc814501de0af416482c3183631446098ecd1192313a47dc6ab0e8d23260b7817101d622040a1817515a611a418485d306ea059442086e511ee2324629871b0bca1a44799873311f623f465687970e9e1372440c5d30b8a0d9c72888f681df074c075816f02e203bc198832f066a302460d81431053068441488810cb217141ba83670ec60ac4346871e91030de41b3820e90530dbc2e687450fc32f3c3a3426f8bae0de4329867e81df074c075814502ea05bc569819902ca05c41b785d70b9a) (ReplayFast.packedGroup 6 0x5ec71a472d937631fa395c3b718f11c6667b83ec8e2305dc644470982ee1e22381c02f1c4d051e3b781468da30ce43f546cf88d6148a35cc687270d0b1e11082c684df18dc13746b587023882355c02718ad0af61c08cf2839f13cc15e41cd839e0dcc0e646a78782360a338c5950eed19b611786a68cbf00c447645d18c3a1742072c17301c90b0e1a482c28caf0d347244655864e3912322c4ff1c8118e61aa8db28c430d5448c46098a061dd22fbc4f911ed176616e86b88b730d2450645b78af21c622d9c68f04b116be34782568acb15f4472455b90fa17d22a9d3df097237fa2a8c50b096a1252291c46d071914662a985bd0aa1139e25088a2894b12fc1ce439783f24c94306864906b322dc40343418d121ad219fc4ef0bce1b62188c56f0e850c3e117820c86170c7c38487428613088433742c78c7e19ba161c7110b321d9215ec2c90db109be0ca816f02e20de41b3805503f208545bd41a18342083a114d3130339089e98a87bf0ef507c60758baa83d3225435041e18972388a0e9c43f1a35066627992fe828b1d2c3644143816e32da0a0c017195d04ee45a864482731d2c3928a9a823f183c68a411d859213cc9d640ef82de05c40888e4f0ba60dd40ba816f02ca05c41b785cd02e60664077811d01f203cc58b8ab502722e3c3b8822d08d204ec08f86370282050c0f083350e8a1d545c98905121224042ad830b27a232b442187330cde13cc34885e50dce2e420a0c0ef023a03e4079811f027605c40b78139171e03ec0cc81d30b8a0d9c3b1861902e205d40b78ab508d21dc44c18c6702ca0dbc2e6878911b21d1c5c9855b0616177c422862127a21cd208fc13b02e203bc08e80f902ea05bc0798ab502722e3c234822d0ee205cc58b819906de17340a087471726156c185811f02861c6c19a8f250c4e2e140a284ed09e22e241c38b82828b05bc0b98171162e174c0b28847057a0b245bf88f71721047e0b880ef023a03e40b780f3028a2df42e6836f0e8e2e4c185855b027605d455a8139171e11a43b88173162e06640b2837903a621149e887350c521e440f48189023d05162e283670ece05120e9c17102de05cc58b84f313722e420a2c0ef023a03e40b7817302e203cc58b82c30b9a0dbc3a38b930616156c09d8175156a04e45c78469045a1dc44c180fb0332319c0b281430e360cd47928f291e5e0d7c42386210c4e18ec34c883b09ce38bc4508522828304ec0b880ef023a03e40ba816f01e62ad409c8b8f08d208b43b88173162e06640b2869102822e4c2ad830b0e6623f43cb84ed09e62e245c886ad13722df40a182c30b710506348813b02e203bc08e80f902ea05bc0798ab502722e3c234877102e62c5c0b281410d561abc5c88b89059213cc2ab888f27061b6c2f28ba0828317341b78745027605c4077811d01f205d40b780f3156a04e45c7822d0ee205cc58b819902ca175c1bc836716fa0c1416181410286232c19a861d06be34a43db890d0eaa18f45bd821300aa1ee4019840d03da2e1401e8790828317341b78bcf0e8904fe38185e2827703bc0b8816f0b8a0d9c2c281430ece05c4077811d01e603e40b7836f0b9a04ec185830517262df42ec87468277047407780f901e605bc0b885850286160c5c3865b16f60cc431b8173162e16045c589b917220b240ba8ab502722e3c234822d0ba605942eb93370bca179c5d38b82827303bc08e80f901e605bc0b88175156a05cc58b8139002e2e0a09cc16f02e205d455a8173162e089c08fc01516ed0476077819902ea05bc0b2817106de175c2e68379164204745c08acb058e04ec5e082c9023e16bc234845d185e309c33f81410caa197c31b814318062cc419f821f062e4dea08fc0ef164205bc08e81751596047c00b8c23002a089c5f4411f81de2c8409d8bc109e605940b78171023a2e042ae82c7023e050c2c28797118e23f448580f102ea2b2c4d6819918ce0dbc2e68c2f0f1204fc09c863703c21d543a8874506b21b343998b30827f18e426e413982de05d408e8acb01de2c840b88b8102762f0427982c70aba059408f81430b0a30bc3cb80f1135a0664633836f0b9a04e43a288cb0c164bba09cc16f02e2050c598871b0ce219a4794411f8b8a0d9c3b382c701de2c8409d8bc109e605bc0b8811d170215740b2813f0b760e5c3cb88e9059205d456585d706f205146138139272e09bc2f2811f18061b6c598821f00be1a4c00b8093185208a4611413982de04740a28c270c6e0b1c0778b2102762f042798171170215740b2813f108621ac3cb88c701e205d456589ad18ce174c2eb8c2f17da04e4336801718460f0c1c984230c224bba0a2c637058e03bc590813b178213cc0b78171023a2e042ae8165027e1e5c46381751596174c1ba85d706f205046178bed027219bc00b85e918464ddc5f4413f81de04ec5e0816f023a17141b385810a32160c6158c27028230bc0a281d30cae07c409f876283e305bc1d084371846179c77e413f8ba617141b785cd09a61a2c38f813f0925051608e816f01de160c61381410b8a0d9c3b381398bca04740b78c2f01de2c8409d8bc109e60b240b88b810aba05d456581990c6e047c26e8b31117e0c5c9e88139102a1a4434a8629181e07c43c841418bae0de4328867e82770b1c0b7811d01de05c40a281410276))))) (q (q (q (ReplayFast.packedGroup 6 0x914592533f82d602ba5bec4b916fa4c3299ec191032606fc0f2533b80563d923b6c475264d1bf63b5876d0df92dc62cf8b70a6631814993c23f0cfd4c7e25c84849f2f18347cb531d806214743bb4b918c1e2e4298cc60f23fd4c4e30d867ea60b481c30b91f8a5ff481c3099200a5f312e452052f1901650fa42fc51d10bd4ba60148f6aa5cf00ac7a652e5847a0282971c59f0ebd2b2e06b8acaa5bf4cec24252d582f242a2969c617218d230612d81ab11814b4630a921aa59f0a5c25e8d7ca5330a549925295a5ca4c9292fc0271e91477606b80c2a34721e4a1b519f8a9603ba8ced1dd0c26476289ed1890c2e4672801c031005a400a80fd2090c2e4882506ca0d203d408e90a8613241d40866779232a01b403430b86152581403694c861325291e1e0bd8786a00f0b949194ff18c26431a7d3cfa70c2e184c8714fa7a1d218548794e91852e3a42799c61926411e563ca8c489e630b949fd4f29805a04dc79493409e5f48e43429234820700b409b81032681201696484bd10093cb63b58e829e531f3c0624f258aee111278dc61d07e13c660178fce9e17183c91c4efb8256111277ac0d704b602c2778c68d269533c61318cf0964b2c940ce4edd82f64cc476e4eef86921d9a774c02f1fb93b7614987b31e0a067276cc2d70ef130be0bc8c2e9d9b186c8f84ec78c32483a759c61124293a4684a829322113946172917a9c9318749904e4785264bc2722c8951c71110e0bb81b3088537c61498df09c8307e40384e2f86320a023c3c2930f0d389e13187b286b318341ac4bd181ae2f426d5cdab2279381e30a88a69bff035c0584df9806247a26f3c031242136ee6d4920c9b6700c49064d078c22341a221d2e5287d10c62218431048d36ae01891169b5318549164da3822e02ca6d0c6150bbd367e2a383ee9b23202c0ce4d5d8c22414a6a0c177208d040e3ee81029207240c61c4d3f897a1eda436c2932649108e43684229a7b0b949034d3783b635ca69ac4a1090d34ce0188419184e36ea695c4191e3e23121acc66906b1345e25d83810bbe214c43c8bbb09120f449774bdb82f62f6a68ac3cf09113446989824a985330a41254d078c1a483a67cc76d0ede1a723c0c38108321e0267bc38125ce2ed267ac86313891ebe3d787fe99e7214c5da4ceb84be414a629c13718a5322e64584a49007304c0d98803260e3122672c0271f71337e135925e844f00a40bb826b044d1e160bd83810f0932c65da933d128920763df881c97b700b45ed4caf84764e5a63fc4a1128931f6130825f20b931e68d981db1eb901ae3d8806a98e7208c1244c57a85a3122629c4bf0189314630692ee989f151c1f84c4984be0612620c25f186f0a4c619c1b1186350b40c24c2f805a4bba616d11f0c1e445a461c60f118530ae1c0943c914312e44504c138366304a450d3f1103e22844114c299e5a207a613c3811c693096911860d2449308e77883ee983706aca024c1385260672608c25b0309303e42a887b112d2fbe25d8bef176930368f78c098c1a47c2601cc030c1a184c8d14c03a33e183c8d34bf98366515a07ac8731a224de407a80c497df4cf42444bed914a18ba5f4c25f0f652f9e172860f0ea12f6e0028de710f6121a5ecc1b712571c244954bd79b0a515a5e8c0b11a2e515a5e7c031211d2f364009456978f13ec0704b95977a2e54a2b4bc38c1a48621acc64706b251625e0d1ff177f18349004bbd876206dc6674bbb89760e7a5dcd3970cc12ede860860d217d03c607880b28eff12ec3bf8944916b0fd4202840f116a0fba3c2c7851289242628e890910f6120a5dac4bb0739228697088a09767012c027857b274d2ebe2cb9424975700c47dd4ba9a60e06c40c24ba7833a006c0614ba3847609040274ba1809636a40284b9985ae1b9a5cbc20303512e563d287fe97273f6c3088fe097231c9437f47fb830e18d445287fa971f0d2c2d94b7da64e12120bfc17f0d39101e42a839c8803100420347b58f6a013a0f8cb8f03e22df40798c1283e303e40f84b8f975233e40768c0e971b0c749d34b8b8c2a3f8a5c4c3f11c1a2e525abccf5181a02e45ab4b5b8b360572597cb2f182202dc5ad4b83859e4d52597c0bd01762cba193c04d064e013a5c0c23301412c165828fa704be3fc25bfc1850f2b1e543fe4b7186a61d925b2c56f0e7d2cc6086854e9643112c2cb859d16112c1e2ce84508d3f22a434f4b0584c209ac7ce4b01801a3eb2569cd9f0d412b2e242933b01852b0616d86e695770ab412a49bb937628363068613204126ee811860f203d26e625c87b692571ffc0c249198ad615cc1f749098062001247fc00f1f5923f614f819d27c630e247dc26127e123b60d892d72805239628583ee919710ac20083ec917f1e74425839c916b142c76c48a190f2225e1cf8889881e3bc41f8488189fe124243ed307103a354a402c805090921de9bc80c2908f218c1ee483b84c22f32414c6b5114d0f3630b8fe887970f2c1e68e90902b205430b860f200d2056806861120411fae28d86171145101e20382468fc30b9428f94308fb33fa43078fe08faf142c1f983ee857300bc15c419982d606623d9c17b0f651f563068b068f6f0e14717411d82d604723bbc17b10ed1dd60178d908ea305dc98247438c1a2c02375c16b0dd51cd622c8e468e67) (ReplayFast.packedGroup 6 0x19e63208177001a06a484d9179001200441448fc322d612fc4e986750cf209048ba8421181604d44908b07126d274e25f86030c020eac3658c8a8c83011c440894918ce512c0c78a590322072c03f823b0352180c320860091030aa444085b28c83140c47b418b9576520c023818b037a33fc117800d047608e41b28c6712920794a42947b00120044a2589f10c823bc40d489d30cc61dcc3b189fd8b322c224e9c04718ce0bfc6324641808e319c4e988f90c82319463a821693a748947b789d31fc527c64f889fc99ff062c0de818e98cb2c24a1284f50b3a136a53ed0c31ee23f94632905c93e327c418d86cd1fbe26bc7b54a1d94ee287435e8a7c93fb3f9c4d78f7293e33dc44d78fe493cb3f9c88e813721890c6e4bb8941002a275a188c7410e8e14b42ba942483170c4402394550b5e319c4a4834303960c6c0d2818a86230c4467f83110b7e173c2e38c671292011c13a81cb055216cc1a2834705e20d249b88279290a1a3c584854f13ca0f9c2f149e5801202844908fdf1fce27c47f2431198ce2524023827503960aa42d98345068e0bc41a4801126e209e4a42868f291e2c24248856b062227f42e0854f14520ffc0d485e303124fb430d89e493fb319c123859713f9279632089e52459523e0238c67129209d40e582a90b660d1c0068345002209e4a4284db0b8216744fec009078602844908fdf1fce3f944fe8fd8a90b1a3c3bc548395762524023868f0ef2520a440c34503511de637287791101520e0bb8abb22f245c4a3d800d0022426c8b59485097e06ac6a08177002245ac8b883b1001a426c06b948312ca13dc4b6548da2f604dc9de90f6a9171c945495489802245aaa43c4bf008e05dc210839f1816214409b88db21ee051457e917a91f31d9c47c859f1611521625f83b1073a212c3ce8ccf1a81520e0bb9171002245ac06b83b112ee25544b285e9078611e44b94949808e0a94a2a82711a820b4c16b837328f605dc006909b01ae0024008897712be25548b594831292173c27b80a112ca0064487548382ee25b425f9178929305dc7e184db22f217042ce85a10b3e1af40508948a8f7011ca3d82a505aa5152a40c4fb0a021242a3ec6cd14ed29ee53d8a770d2a284aa3dc00d01bd2aee0bc91af00222aeaa3cc66924312aee8fd804702ee45bc55d9055290242ec06b827101be487c26c84bf12d92aee0bb916f02f246bc023947b037e520c55d868902f246bc0bb916f28f606fc90f81c1242e51e4370947d2439520e85d905528f2037c06b895ca8fb1b3450a5479a8f205dc8b78179235e4154a3e81c1037e520485d80df01ae485c90e921f0dc21b344bb548182f200348d7547f98da064aa3ec25b28f705dc0c8916ea8f305dc8b79477808e51d6633944aa893011c3448c67289115f62be832b0e8d51ce11e80a2917b18fc1638221117951c627a8575048d51be0af800702c1107620e828099db0bbc5ba4887878e156442288870a51109e1ca84268cdf18ec3378ced0ea951b6119866289031204293546b86860ada581c045160551a65f58d9097bb1a2413c8bdca84708dca1154678aee12caa32c3230265518e1918ce0867b0cf40a5435d836a0ec41ae4ef5870a1e22745c8d525ae4b8425c82951d164f7a153d4550b5e06440c982a7055631b25abc68f1bf64d0414487c51dea0952597cb2f16ad51862b58599048d50c610181c3035137666ec8486a84b1a3c2494919923250c2514ca2318ea50941c84a238ada0f842a74a019cd6034a4daca230d761afc5144937936a280402d89369d7729ec53e86ef1461268e2d98ebb0b5d24564d18951002a2452a2fc6990d26285228cc5af16ea1462a2ec10d28b30d3412c5451860a5142a2ac68f04a94e9e2bb93a6a8a30b0441e449f86da4e9a24dc49f09361e5aa26c96d143a02dc4da544b8d1209e4a24c25517bb2f7412b54458d0e507424854438d0e124aa20d2cb103e4b84252543d83820642336c1c1106a19b40d454398a061b7aa19c04d08e201dc222543189ea2e221cdc3b1073550b62b584f50b2a091aa0ed41d071d50ae12f904aa83b0e4465a8492a82b0b948dd540f880a0e3294ac179004e4a52a05c1f923e14fe60138fd6a7474e8c79f53d9810204529e8cf9f004e3d029e2c0271ea94f06965825f1f3534de0bb8d369c0f0e0c7034d2b805e34aa6d0c3831b413abe1c087888eef0e143bb4db387023aba6d5cdb31b55342e685839098f705e463d4ec78c3a3b1a6d4c6111b512eae0178baa858f116c16348cb8c36232a70bc8d11c2d4ee60138fe4a75b0a4c0d8939916fd0ef61de8368a747009c7cd539984be41429c9c25f20ad23060c988c1031d4e460058fce9c8f05ec7235357805a3f3a614c80320a103ee0058fe881ef11e49f440f589760a4c9ab80f501f603dc6145357852612ec0bd93410eee4d5c3c3538f8c3a23626f8c17b1be14e262858d1aa70f182c2f1537ba71e321c646537781aa034a9b6c85110aa4bf49b0cf0d27c92df625c8b7c8e1f0fc4387865c983312ec9b083d307aa30629b0c17b0dea0f3c3bb4d9f8c3a367a627c61d189d4d5e3e780f901891ef63b787bc81eb12ec07a848896fb2df4242887310f64b5c412824527e14d4e41882eaa68b1b1c1d593438d96181299fc29326d9092e122824a964b05a499f424584b6)) (q (ReplayFast.packedGroup 6 0x4260848d41008e04a413a827102f2412c63381c10c020964154833da7aa072a084c17920963504000833d092e042482b8c6b07760eac0069051196240aa084c129008e1a3419e87c3092e417c8308d4104f2417412d80010d9a38e451b8a9311a21bcc084433d808e417c094824f1a8209e482e827102f2412c6338391071e11cc19e90570beb1b3482f81792096000423f800d002240ac26c84bd14ed0cf60e088350d4606a49f4820700fd0c6e53782a780221362094c33d20be05e4825800108fe011c09482a9054e094a094c0471a82064418d81792096064c094868d20c2070482b905f2892417436681bd067a4d6c194948b20b10d0668786e4867b0c6c0bc904b1a825124196d43d0dc10c6e0bc904b1b723502153c349002209ee00684d9037726d450e4129808e319c12a8257055231b2044c3b10bea31641ce400182f200048258047157605e40bb800122ba022413885af037646dca2a82d1237204a48d886cd04f62a4c8d9872523760bd4a2f8a71059e25dc50a80a5133215dc5c6427b81122aec023817902ee00048ae827128aa0b4416791b9025246c40dd91b70d9a25dc50a857d1332029482541bb82f200040bb915d008e02241388abb28aa0b3413d408982f200040bb915d008e0224a3a91b681130a9c24b808902f2000409491b102ee457455d80470d2206ec12d82750c8a4d7c82591b90d9a38e446688d111361f1c05884ab0636292c2fa85ef070e06ac52b818f1b0246cc3138a928637005c00d8941047a275a153c0471576319ca128d0b18b509a613c8340837705e40bb800122ba022455d804718ce062c2d740899576011c34780892902039a044c04715760d940bc8001025246c40bb915d0d1e319c04492d52896003c00391b90ef207448db91ab0d9a0c6c1d880a108f6292a044c1790002022482541b98d1e0d1ca2c408986ca0d840bc8001025246c40bb915d008e2aec34780d703a22554044890f0032259468f91b306221a0c8db897b127a1c9433491bb236a0bcc3ad8b750c324fda08dc2f128b902260bc8001025246c40dc81bb06ca0cb41538055011205e40008129236239ec0bb915d1cfe011c633944b236e01cc005807500ee25448d5895912ce16441d881fb003e206c40b87a30fe620f43e2833d023609a405642a791ea02844b9847b0bd62592094c17902ee00048ae804715761a3c094825704b209c413a904b054e46ac007800b25aa19047e780d70cf20d941a5834d12b22544033805b12ce3344487467982f205dc8ae8c6726be071433c818f121e07940458f5c854f00040bc804702ee457455d812920961a3c12b827504e2096c12c85e518ce0a9c9af81c50cf2063c0f2807f04763d7442784b51612124424b8e6b127a213400380cd1f9e248417f89ae909b0e4c96a801301ae37fc02a896312b2243c4aa87c1066222f400c884c909f00040bc804702ee457455d868f0252095c138827526be07140c7823b18ce01fc33c904b04f209644408641109d22060bc8007019a034449b8fce909f4b5406b896d0bee1802153c00102f2011c0bb915d15761a3c094825720960964144827104b60aac96a86412372035c25f80c312da1f2c153882f8f7e37fa33cc1c512611906a40935483872f841ce4129800205e409492d5000e3f3c55d81c3099e46ac26684c9096a011c3478c670bba50742558247077e0e341f983ff0e0646b2153c04715761a3c63384972839070e000812925aa05e40bb915d008e2aec63382a7008e2aec34784911612319c12681c30b36042c1a3946e838720bc28080d2831751fc0c84129808e2aec3478129096a1244584817902ee00048ae91b90b72062c1388279049a0bbc4da412982f205dc000915d008e2aec3478129031609c413c824d03862c2424885b9143a0bbe27f86e2838705e4000804702ee45740c5904b049a09e413880b515763bfc07181c301ae09de4af89770d7a25fa0e1c047069223e42cf8ef10ec5062e05a817902ee00048ae8047157651541a182b702b70b340c8412982f246e4000c0471576319c0bb947b1292062c00081c10386003484d812903960aa42d982f1068e002487b8fc3026e254406b8d40825305dc00081c1002245ac0e1800d21362524a3d804722f212fc094815b0b5e51541428d410403035c4b6894d12ba13d4055896a82b7011c0bb832504ee35048bb80d712da25ec27c84f512ee1a4c4b5412982ee00040e0801122d6003484d804722f212fca3d868f1a82035c4b684db0b2a167c4b8897f02520c640d282588253011c0bb85af19da0c7c8bd86ed12f50006008864102ee011c6338881129200040e59179001a426c8b5812922ea08040048fc30842056c0d48289290d056e023868f0632350412c828901ae29aa094c1770c8245ac0238c671102252400081cb001a426c0048fc305de05dc8bc917b1f86011c8b9916b016a12fc094916d0c362bec8bb87250cf22d942a190f702b604dc4e046798c36011c6338b0912325092094c04702ee17743818d2b07f2142c2908f5521ee0bb409442ef808e1a3c0bb85dd19da0bbc30c800d064a1c7c8bc909b0a16150425f8d2b22d90806023888128a6000632081770cf207cc101820122ea3f0c4e9941f001a45ac84d91790842011c0bb8001057a213c9a688b700e230d4a4649d3834e) (q (ReplayFast.packedGroup 6 0x4a48ae80b1000209c40ad4001825205e4023817b237202c4127868902ee45740c88193046e000440d86090cf246aa000c0b1008e093c0bc8177025245740c991b90d120424000847f071e0e342b986550966343c28086792356003c96a84bd040105ee058828902f204a400091b90376125c13491ab09721214a27887310ea4b8446a88a5073a1b1c36483ab09de1164365858f071a0fcc2b98341063604a40bc91b70e9200042428871112a1efc43a88a5016239ec73f8109008e05ec8d9834904b609349df80b30d4228c475d83170ad20ba21a4c17902ee04a48ae85dd0326284c0ea86950c690d061f9817902ee04a48ae80470bba09e435981930e46075431a91b284d305e40bb812922ba011c6338269289617d2134c17902ee04a48ae80b1008e319c5ee817902ee04a48ae91b9236e09a436691b107760c6c2f18605075217fc0e286cf0c9a19fa134c179025246e4000826906360d2453b4269825205e48db81bb092e46e405882890212000423f804709fa4e6c1dd80e71c2215dc2ba91b112ee2a144cc8a93014a285471c824d119a28dc46a86f30d8a1c748dd41bb825205e48dc817722ba04240008047071e0eac32091ab077646c41a08269236e12840dd464181620a240bc8177025245740848001008e12e41ce88512646236c75a86c7236e1b2c134427798fe20bc43840b182f205dc094915d008e02c41388276816302c40bc81770252457413b82db032109de0008109025205e413b91b7094219048d580b123721b8c77f84b909fe29ba320c17902ee04a48ae804718ce512c05885f582f205dc094915d000211fc687827b06ab0e3c177838c84f7343c30483bb1732064213bc17902ee04a4a3b915c83771b3453840b1825204240dd80b101ae1902058c12902f246e4023817722ba02c4138819105b2071c8d881bb04f60d8c4bb82770d9a167c3b187671ac246da13dc129000209ec1a4c4bd0c8109ee0bc8177025245740238c6714ee1b34a2591b6837704a40bc817722ba02c402382710dc246e2058c17902ee04a48ae91b902120004023834904b609e413a91b7094209ec8d584b91d6a21cc43892e10f7e22541ce80b11c720eac06a91b1063617fc30281bb047e4d7c1aa8dff01a64b5213dc001021204a40bc804702ee45741a48279236e128412d91b904f612d418d8485077621c472291b084f70004084812902f2011c0bb915d069209e48db84a12372319c0dd85f507720edc1dd91b104f61b34346825114e246ec3e18a3728c22a4c3798a848beb04a41c78e6b001e002c96a86210be90d260bc8177025245748dc800108fe011c0c88193046e1de41a486890d1a206c1c7838d063615cc0dd84b30c72003c28085f525a9206e1dd81d08637000423f838f06360e323bcc179025246e402386e1a356095433cc001097205e40bb812922ba064c084847f008e1a2434691b71d6a21cc970839d07560e3c1c685730b6e12cc27a8a7a84f704a40bc91b9021200048d8827b236e12841a4825b1c72234443c84851d6a12f48d58641801e4b521a4c255008d09ee0bc8177025245749ed80468253011c633827b2896004409442a785b2038a094c2a7016a04a4000847f09b10a9e0bb8273801a426a094c04704f61a240948109000205dc006801104aa426c8b5827301ae12ec06f896c84f70424000817704f645dc250800d21360a9c00880d722d612ec537896d065b140407042a7801a000423f82a6863713d4177c573096509ee006827b0212000402382ad05de0c6c250838f072211cc1f983ab0bba037c00480111fca480c1fb9211266a027453e431b801a011c09482ad01be25ac5388a1b000211fc19686bf06350cb608480d721890bbe19682ef03821b82177c12918ce1b8437188350b9e140c0d4807f0c06081ca10427b808e0ab4177827a855b06fc138819084f7125c094827b055a13f427a850118d600440068001069206ec1aa85f5218642dc32090bc8beb000425e944c86930004862920524520ec465842ad84f60ab4000847f096616f42e485731c220e340088129000211fc73583c3038218040d4800d001223d41a2835306a2045426b891503762792156c19103820ab42e385c90ae64dd41c642ad800211fc0c984b3273613d4280838d00221954006804702520ab40dd834904a50ab60848001218a481425d820084f704a40238c6704f6062c129427b8252011c63382750be904a6000804705120ab433c90c504f604a486190bd103612e400890b684f7011c3bc827b05520a94633868904f21acc0c88193037a331a33cc0010cf212f425d8011240919e602382ad054a042433c800091031284565484f90e621369bc91dc82531de413d81c10252180240dc109000212844814779808e0a940bb917900020ab484d84bd021219e623f80df01ae0a9c4b6427b808e0ab41448109000205dc365827b22f2426c25e86c70c8b237419ec7d123b909ee63380472896011c15286e10dc6070428186030253064402382a9054a319c13a833c821304240238d41025209e41388d0f0dc5042609481792096000423f8047021209343228011069209ec82f4645808e04a4084824d1a8205e48258c67008e04a413a82710beb072c0de81a900fe063a084c1090bea415a320c4b928f917d60238d41025209e482e85f520bd) (ReplayFast.packedGroup 6 0xde41b381731d3a4d7c0038b21041a378c20c870307b2274c42d84b525c24b5c0698c8d0512067400c801b15511c0e0ba817107e61c0c0298dbe93734b8418d419b83363a524dac999091125665cd8b1b01522e7a080c1010fb618220cdc00f03363a724a8c9511d0d239e0bc8dec8f2b0834332439982de05c4087430f84c238a217dc8e7103d0bde1c08419061e0e62158c25f0f29066e4dc824306ea05bc1b3817303360ac424589b4856326e4121836f06ce03bc4ac82f68337090c4dc82fb03360eac1ba8367001a0ac40b7817301a612d4203c381080d26d64da80d285f705bc0b8836f06ce015c077810f09261a2c17d49d7896a1dd24e9c419118a4bd41ec49cb881a0e320cdc19b001a26e4121837502de0d9c0b982b101a6272c245838e93970dbc1b380b0833726e4121895880db01b49a7819a938306c4495497192e2354a4dcc2430ba617140b781731372272a137ce851de617140ba81710bae0de41b38deb08a208540fc826f157201745d249b986ea0d9c4dac00d056126be1dd838e9333001443d497f8e2a23624b8c1791045101e0028406908f0014423470382ea05bc381897112fe00fc562806715bd25fe0ba816f02e22ae40338ab492e305bc0b8803d00ba00ec5bc4703921e00ec381490f82ea05c4573803f157904a6094800902520044094800d1a5e243c4b88dd71c7a38ec71f84191b120c5a4b8c129001a243c2e985c509b6175c225897112f634bc4bf8e1d1ba6106418b497f92f6035c5b58de292f712ec25f8f0e92e337ac77b8e1b1dd6035c25e8b6a921f3a744878971097e3b2a4b8c129001a38ca487c129001a38cc4b885d3025200342e284db18b62c2469789370bae112c28584970d1e178c305890f16d634ac4bbc0d71c39243e4878dd292cb25946eb4971825200340948011126e3a747198d2f12e23b6c6f48ee3083225ce25f831692e334bc76081291d960a5c25f896b0c8125b60e081a892d74b8446a86c70d9625ac1ce83ab076231ac6fa496b918a0e741d583b118d63bf24b3cb6116ba1aec5b149658c9a374a4b1c293053e3b8a4a8c4191bbd1b4e36686d283df0bd42a280ee82f702e418b412982f6001c73e81291d3a04a47518963126e05bc0b8836f06f2259428581ef021a38cc4a8879b1da2185c710886307ba0fcc62681ec83df25940f785c50b9a056c799854a92cb07bc0b7817106de0d9c077810f05ee3bc40ad495185be142c4a88eab1aea3a524b1c16f02e2015c0878d2c92ab006c00c8aa4929b02ec05e8b2c8e0705bc0b88ba500b62e1a224cc8d061f001442a417b825217142eb844b06ce0c3c1ba817502de05c41b7837902e63a8c9af8e9d1bc610642248acf155205ec0268eb907e618441fb8703277612d405c885b1c664b5c06982890036067249ec38d075636ca224c16f06de0de40b9870d03da05d40b8804d1d720fcc308801707ed07be2e285d7025211245b6837902ea05c41b781ed009a0fcc1bc8367041e17142eb844906ea05d41b781731d463afc9af8e9d1bc618544a681f907ee2d4400b8af6825324f4094815b03de3bc475f493d8252056c49e868b269607bc75f415b8b8a0dbc2e6836712a904a6007836702b60dd415b93bd1d8207540ba817106de0de40f68129009a09541f982791d463b447628eb90706047a0adc1ef02b63afa4afccd915e60174600415b92b2257c30c85e302b605ea4afc5c506de17341b382f90a9203ba4aec50b0e2524f62e2836f0b9a0d9c49e495982de05c41b783670f362c424aac2fd0a9e03ba0f7c1ef0016378a0f7c5d70c6e003c9f481ee92a317142e6854b05ea15220f7c3670b8a18dc3b388990bae01542278379041e0dd40b78173056e07bc5a88c05152e336244cc37506de0de41b3895083df0dd41b382b702ea05bc20d88991e0e07bc66e495183f24d7a02cc13702de016460b494d882e106c6f5494988323232084c5c50b9a153c0844941870a0e0c77c493d85ee467a49bc38107063b9a498c1790ffd00060009468924300045f5491580023bd2487c00116ad0e6e000839a921300044dc4829800220a23f5c0010fd5240e0008d3e919b000470348bd80023ca2457c00118a1229e0008da091470004699489f8002345a44ec0011c6921d600092ea8f0300043c0482f800230aa3eac001184d1ede0008cf68f130004757478380022422273c00109cd047e000811e879700041e5477d80024bba3bac0010ee91dee0008dc08ef300044514743800235fa38ec0010fa91c4e00088ae8deb000464446e180021d0a362c0010f6d1ace00087828cf30004625464d800237ea320c0010ef918d6000877a8c13000497b45f580024d022efc001114d1776000930a8ad3000444e434980024b721a0c0010bbd0c6e000889e800b0004002431780021bd2174c0011a410a8e000932c84d310841cf41038002040a127c1b7036a3992100c0011ae506ee086854c82f70dbc1bc81ec821303bc2e985c502de0dbc2eb8367021105e6000878882ef142c16f80ee82b704a42e2816f02e20dbc2e6836702b605dc34582f9166105de2e2816f02e217342a585490e2604320adc5d30b8a05bc1b785d706ce03bc1bd82f68253174c2e2816f06de175c2e683670d1a1a3c2a480ef02130dec17e40b185ee03ba023c2a30db100060bc8177008e)))) (q (q (ReplayFast.packedGroup 6 0x3f2058c059126e034418784d70a3217d43e286410ba602c425684970b8a136c09481770ce2002411346719b9e19c47954227a5c2295c0b7817102e612fc38787151ba636b408c822715b225ac6ee471594ae12fc4628ea28e1f295c25f8f03118a38020bbc30f016212b46df8ec50a3204a402c893701a20c3c26b8a570bea1f1432092e10c121f6c34580b1092e19c425f82bd0cca25440bb829f118a2592338ce2b044e4c5473c825b0325199652b817502de0de41b382bd081e021c9a5820e8a33016474e430f89ae02c424b8059126e295c1878ef71dd6394c77384bd0f05135e5658e4e861f295c4bd8059126e17d499184851d5502c62e980d10b8a016426d80b103923a746968a5700b224dc4bd864125c24f2c1ce41c98d161232084c0591ca6292c07e8dea8163174c06885c500b2136c2e693a080b304241b78367016217142e680590392153c990854a839301640e485c501a2174c2a084d7061e14643428665077635ac1f083a88ccb171406885d30a82135c005817102ea1cbc1b3837502120acc1b785d706f21a044a6821303da00440e888990e2a257a28cc0590bc50f9e1d1838c861f175c1bc843707520eec9cb870f0bc50726005805906ce17141bc8763039210dc55c8664839304241b3800b02e205d439780d106ea0acc52b8379042600446f18e7d142a258c579808b1b7d01661b380d106ea04241598a570392002c1f3861b07ca507c1c880110ce2378c02c8e7c839317841b380d106ea04241598a570b8a05bc1b785d70b9a05cc2a7854b0c3204a40dd8df707220e349da867107760a040c98b2f143a2b6c12f830e837704a46a6410982120dd41b380d1287606ea084c1c912ce178c2e983750bae17341bc85190326063c13c86e3002204224b3c68d0d1e2ada084c81b03a20e342ff9313081a19fc77881088a330dbc1b382fd010604a20ddc5c50b9a03bc2d9854b010606ea0e4c5c501a2174c28c84d706ea0de455b868d002207249a5837506ce034415b85c506f21d9c1078ac51a7625344af8ac7161a18f438a495f8ba60dd437283670b8a1d9c52b895f15fe336c68e8c690c7a17a478a495f8ba60dd437283670b8a1d9c0b7895f1802308460f863d0d763c9a4afc5d306ea1b9452b81730172257c4b38b410bd23c5a4a6ca5702de05cc4a68c1d16652b162eb83790cfd1c5652b816f02e61c545624b0d94ae2c347464ac794ae05bc0b98aff017a02ec59d489986ce17143b3837501a20adc2e984d714ae2b1c44c863d1c0637cc25e8afe958f373472e8ac71bf92c3614f8f26929b295c0b78173166602f405d8b388e2b295c0b7817312991466068836f06ce146417e801113451466068837506de0d9c28c9425095a2c3228cc68f0ba60dd41b7854116221c543858519050e12b435889af0dc92c46068837506de0d9c46c8b0d850e50eca2a4b0b9a0e36ea57bd30307152b9e4dc8bba95bf05e448a83811dd52b6e1bc85d7272e0dd40b8836f06ce39c47258e6f1cea39dc7078db70cd2098c08c8bac95af186c2f14ac786f20d9c1078a5702ea05bc0b88137142a2b1c5bd803917e92b565378eaa959f035c2fa87c501592b3600482b6959700a46df4ac98c1a0d02562cc07016e2d4a55fc60f06812af655387dd00762aee01f8aa28fbb05d40b88173154e2c6c01e8a9c81fb295c2fa87dd01f92ad625d831695272ad45494aa782e205cc5538b22957300441064aa782ea05cc5a48039154d05de0148a571c3a37bc08c80fd826e03f40bb80fe956b05d40b78171156a2e1401c8acc956b05d40b78171007e00f455a48478a36211a55bc36f06ce0bf40dd4a97897a26d2549c17502de05c45fd8b7900762b12542c17502e22c2c6608039179129f60b88173163600ec5a440ff826e03fc30441bb81de17140b781710b9a06ea53dc4bb136929de40085de94e301043d6860894df150c1cc4a6b8252012a52bc0d11c65257e5b080b91a3901664b1805912be07e472e405982ea05bc4b18059026e257c02f8ac8946318349bd4a1d81a20dd40b7836f02e60a1c12a8e371dc239b470c826b165d233e96b831a90b700ac30888ce86271844806426fa60e515a0cdc02902f1059601686b481b7106c30a885e81a3034450e81291a9a36fa068c0071bc6066c50e812901a202d41ba817502de05940b8836f06f20d9c0b9800d041a07246d3935f1cce06c40458adb156e2a845618ad715aa157418980ed0b0e086c0fb8cb70292036c791419b943a04a4068816f02e2063c42d81c10336003c003810f1a9a056c7788a3104de292e7298a379c3604646e14a31800e378c50e812902de05cc0c980d101de066c12680d3096a1dd4751485b943a04a40c7837506f200340e8424f90b6093c7444a1d83360344077836706de05bc0b8810f01060bf2509cc5f15ae005c59f485b836206d473740d190b6066c1b7836714261a3c00785430a820bf412c8e9d01a2150c1b3836f0a820bf42d78c5b092e096c02b817502e20e04727872f1b7e385498a87bf0c69286e0bc880a9427284c0078eab1d9612e474e4a1591323afa4afc17502de257a509ceab00ae27c628589b5870a26d24f2cabf15d200fc586485b833617140b781710b9a216c2a58f090a91274e99185dc90b73a8c00781290336003402b850b06ea05d40b7836f0bae) (q (ReplayFast.packedGroup 6 0x422a36ac6370ea919c67a681db222d19962c18457110d175e00588f48ad702842b5807b00fa2fd22b5cbfd00f23242234c22114c5050626f85bf0b9e05ac25a8141014a029c6508c95193a328c2c080f309fe1dc42dd87e9024a00cc234414189be173c0a08cc90bae1dc405080a3006622e42c6858917fe01ec662414189be173c0b585810ad622cc2dd80330fd2028c3fa814115c515ae3b88cb301e6044c705446982d6028c2b584690bae15742c086650ede21149a38671014a325c340c01715c119c60a380b50172048c074815f0f21199665f801715dd175e65d801715d511a62eb8cbd08d22b922ebc01708ca2bb22b5ccb9002e2ba216ac2d501bd0da62cb856b09520da40b8817725e503fe08c80fe8ba7166c2d08b088b9b184c36a45c5903e21cc6da413b8cd204ec18d4537877e0e3228cc491175e125226bc38d0812079a225c51b0e2510c66778eb320410ef61de8490880320841cf404b8096512a1dec04b28390e66025947086ff012c48c437d80962e221bdc04b28890de60258a2886ef012ca304375809650b20c5c04b03150dc602583bc86df012c99e4369809610c21b3c04b08010c3e0258e2c8603012c3d041e58096079217fc04b18e90b3e0258cb48587012c6854283809614da127c04b18d9091e0258cfa8413012c39541ef80961c6203fc04b00fd079e025837e83bb012c1bb41cb80960dc20ddc04b06d105ee025830082ef012c17f417580964eca0b9c04b050505c6025824682df012c0e5415b805e0012094c04b01fa0fb41f88387285a0ea2077c04b01fa03bc98b40fd87fe0fb2077d42d07e1034628e86b280b70b3c07340598c2a1c4a025c17102ea016c02540578f5e3652025c5cd0096175c206805914de3aac0b98a570976015a058c38101f9015e02b89f10161012e0778de31b7e05dc077805901a2174c2e2836f06f204a453780b109aa142c0f6804b00ae295c549816f00ba05ec0dd412981a2174c2e285d70252112c549815b00ba136c0b7ca57152605bc05c817502e227920bbc39302e7012c28580b082df05d40b98aa715761f72077c05902de05c408780ef0a1605d40b78177081e021c0f98dbf025205d40b98a93157a295c025838100ae05e44058009016e4b3473e4177825205d40b98dbf152605dc55e41bb954e00f453e41778096295c02b817a82b705c4542890f007a00ec5ce40ef94ae0164058850b009618cc5b6840f14de25ec025831700af015c058405b8e5e29aa025c0ef1d3a295c02d80b90022056c008817506ea05bc0b88379025208240e8818f0096093c5618b7702ee2f8a0adc4b50016056c005817114ae02e425a805902de0de41b3821503ba06ec08741dd86f20dd40e8817102ea1cbc02c816f06de043c08682c303ba175c1bc868106ea07440ba816f02e20dbc12781e715862f945f98b7717e20c3c5f1405b8016016c0948209002204a41bc8367041a07ba104c17502e2175c2e683bb0096272a0f7c17302ea0dd40b8837903a2012c0c7824f16322a8459e8b3f26c600e4523405b801612d402c816f02e2056c02d810c82b7175c1bc8367086e186c1d48011077608345dc405b82e205d4005817302de0de41b3821302b607bc58b8a9d00b62c720f7c2c306f20d9c109817102ea1cbc0b7836f0bae05cc1be81ed0cfe08240f78b3916562cb459d830f807218f46e642098bae0de433f817502e62abc5518ab3154a2ac431e86291e3907be1b7817102ea1cbc1bc81ed06ce084c0b98d4500722d1402dc05b1bc5056e0b881750e5e05bc1b7837902e62ab459b8b2716aa07b402d815b169906ee1dd83a907c20e320bbc0391b7d03be74e80ef02e205d4397800b0f1e26d456a805881df05dc02c816f02e203bc0dd8d271e121e6c0058eeb0eee3b5a077c1771a5e08240778d2f136a387a077c05914ae15140f78e1d01de38641c18e2b05be089e0bc882327f50826094817700b2089c1c189410a8a0822113c22714ae34bc74a864d052e3b2a104ca5712ee0822113ca571a5e05dc02c93bd051219320bbcb671d3a05dc751420980b2174c2e2817502de05c42eb817306f62c9c5568b4d007237120bbcd2f07060014431812906f20d9c6f18ed10c2e0f7c1ee840f15721c0a0adc0391b5902c61cc8059816201640ad410995b22ec202ccecb00b23a7452b8e4f02e205d439780b106de0d9c1c084bf1a8e05e417e80ef0a1604240bb80b11da105de05885cd06de1d140bc8177157e38920bbc5c506ce02c43b185d301a2016426d8171023204045ea86ef17a504266e88abf1b9102c60588e4e81fb001460740b19d96174c06885c500b2136c05880fd1986295c0b881750e5e135c1ba816f06de0de41b3851912f62b7c18b880b081e021c0f9800925924d7a07ec17102ea02c439784d70ba603442e2805909b6295c0b78177026e03f41048109146e260a084c5d301a2171402c84db016205c40ba872f09ae05dc07e81090413295c09b84bf080e05bc0ba8ad102e6005c59a40fd82e205d4058872f09ae016477b838101f905de52b817102ea02c439784d70c3a174c06885c500b2136c6f58e03070212fc0028cc3181e37ca058c1bb00b224dc52b817502de135c187868b0162397c7298e57097e0c5c320840f0832105c9708ddb1cba1994104808681fb373c7018e2b0232) (ReplayFast.packedGroup 6 0x2b8404781710286028c09181250076326407383870149028e64a8b9b02e2050c2bf87df12022c3c44280a301ba2fdc199805d0292326c0bd81750b2e327c6548ca10dee1d4c25e852681bb15fc2cd85a70b4a32846548c9b066a14a2051c7df110a2c3c48087e9192a2e6c0a1857f02d207c464f86db17ee166c2d385a5194232a464d876b066a1bdc3a9845d0a4e12dc2dd408f864a0ca40398ae106562e6c18f8c9506060d842df84df0a0613dc2828467194a327c5a382c9011e024409187e306b603742af80b502c62fda048c0e912cd023e19283290a0a2d1c2818ca505921dbc27b8c9f06562e6c23384df0b7e05a418f8c9506d60c0c1b6836100aa028c01d808f0122326422b81230fea03a40758ca117ee057c05a81470b12162c64d8ca90e0a288a22bc7e30f324d1c1ad835f108a157c198858903ff2fdc64780851935028e2828b47002a31742818ca5059213dc64f846709be049c3ef87e30fca205c1ad8c3d01ba1ee405d8ca3192617ec49381d119a6323c0ca86370662087c0ff407386560ca41928b9b02d20c7c64a830306da145c5a3807309be140c27b8467194a327c3b782c90146028401981270fc61e643f4835b0abe2fdc03c807b191e326c19884690b120d7c65185bb043a115c62e8c990bf64faa0a1c0eb01e62fdc2cd8ca080e70db4051851302e215fc19283290a2e2d1c1958b9b063e32541b5830306da0d840508007001201cc02882b717ee0e1c64980eb066602940a141f18afe32542d0859517ee07c436dc3330295145e1b5850501cd144e1958329064a2e6c18f8c9506d60c0c1b683610b7a171c2bc873b0aea15bc65080f309e24d1c28980510145144e5cd8c990986325465080f3193a05a40298ae10076118c0738b471e7a3d1c6d784ed0dee211465485130a2e1d947a28f430c36172a278c1230987039c05241bb81b20ca4192808d0986326c18f8c9506660cac5cd80eb06061fb43f993471216049409189e50376325c23381710af215d464c8c9d00762594570446789fa141405241bb86060364194831f064a32541958b9b01d61fb49a3812500660b1404684c319361dbc0b4836d09de16ec233845f08ca2b8464c8ca3013e15e433f843f081903661948325011a130c64d832b17360db42aa85630aba3274650859702e2140427e8b47192e005c570807701410236194831f064a3254199832b173603ac1b085c10b9e02342b3855d193232840dd847708ea11ac64b8ae11946326c2f3805d02961fc465684dd0c6e18ec65487050ec9023622a8329063e0c9464a832b173603ac3b7816906d61c8c406808d161e210c27784e509e6325c64f8b4708e6038c2788c98811b11542e48c95066603ac3b78169029602349a3884509de139464b8c9f02f611ec64d805d15c1023664a833301d6052c0a48455101a125c3b789df06060494091802712c605e45a388d1033213cc06c8941011a23a4570847d08f6328c64b85e70d421b6a406cc9501d61dbc0b48303193a13ac42285bb268e0b1409189630149130e194831f064a3254199832b173603ac1b684c3101a1f7c58789508a531bdc3aa841b0a51130e19283290986327c1958b9b0ac6285427a8c9c901b0c9419484c3193e0c7c64a833306562e6c075876f06d60c0c0918905193a029427580e312c602d44b2880d15c1241619283290986327c18f8c9506660cac5cd80eb0ede0dac1ba84f5073232842cf8ca9120a13cc5a380e3016a25da482c329063e0c9464a86f706660cac5cd80eb06060db448289f10ea9130e194831f064a3254199832b173603ac3b7816906060db427289510fda2c3c9a384c3024a210c019845d0fdf028c57044c386da0c94194832b17360c7c64a80eb066625443f7888309ca0d842b1855d193a328450a85bf0a0213f45a38c9701720e5426186bb195228763828762942b0ca4192832b173615746508555142a05c24a8c14b00aa01740508ae0920b05a4482890b268e1fcc3cb812502961174019805512a12856194831f064a3254199832b173603ac2ca8599193e32a435d8a150eae242c3f98149016a02f405c8c9317062d1a50ac329064a0db44f8c6370c7619fc65149e58afe168c2cb859d1952328464f86f70d761d4a4bbc149161e1dbc0b48977108613cc4bdc0e7168d25de22c8457192e0e1c64c496b8d521b8a278c0b506520c7c1928c95066605243f69347161e11541958b9b02d20c0c2b3812500762b8423e847b1946325c3b8884309de13c46528b470d5225324b3c0eb01e62fdc650859b02c1259618187ed268e04940198329064a125c052836b06da039c2e780a292c7325419980eb06d6052405a80de92bf117c4229347024a00cc01d8951813e2b82052c0a5168e029c64e40a5815602945a5480d82ce117402e859110190d1e1a38162929b141c16e86e2884f1624213494182d613cc3cb48c989f2167c4644937a2d647fc0ed8f64923347f48ff86692401243e235938a916707e47f448998b4a27b2443c51b0d65208625481708fbb0fb40bb83ee8fb7186c3d7c40503dd1e861c089b927bd1e6e14f84bf01850dee256837a8f2300a4672406d884207e4036478f88da05c23c1c29720991cae8eb81b722c51c661498295206110be21781708e2b0e0c3be470f8a620fba381c70304be337a381d06504c2))) (q (ReplayFast.packedGroup 6 0x24045708c8f269201e49e3407d861e2d9203dc329064a0cac5cd80730aba32841b08599143901ce1958329064a2e6c18f8c9506d60c0c1b08073192e028c09f80cb194601f403d8ca901ba05c439d85750e7a15bc3b286e7194218dc65285e70296033c64d40dd86520c9403d8ca900e6325c0658ca308ca028c1958b9b063e0c0c1b6836101ba13e42838c9f168e28740a040dd86520c9406e8c9d09be01ec6548073192e032c6518465014604fc1958b9b02d20d8407185bb10861fa44428143193e1d8c1958329064a2e6c18f8c950dd21c1465080f30901050e1958329064a2e6c18f8c9506c213ec05287f5024f1d8c3828ca081c70ca4192807b1952028c1b0873106520c940398c970196328c65285e701ba01ec65480a3027e0cac18f836d06c2038c64f84fb0ec61c1465085830285038e19483250b0216346508bf70e0a18e206ec329064a01ec65480a306c22874093407b86520c940658ca3014601cc64b80dd02e201ec27f8ca50bce051a03dc0a301ba05c4194832500e6325c0658ca308ca04fc1958b9b06060db40718ca50bce01ea071c4df09f2141c64f8b47014a162c45c8033002e1fba03ec0e306520c940398c970196328c23280a3027e0cac5cd8169063e3254181836100fa32949ca8ca9066a03740b884df0dba13e428384ff0e7e327c05286e90b161e5c2dd890b0fd21d54091863b0c7a03ac0ff809081bb028c09f8329064a01cc64b832b17360c7c64a830306da15e42ba856f1932327465084e9066501f607185e506520c94051836100f632a406e876480f70ca41928073192e13bc051813f06562e6c18f8c9506060db403d81710af215bc64c8333194101ee1948325028e0c7c64a833500e6325c27780cb19461194051813f06562e6c0b4830306da0d842e381bb193e13ec5a380a50332163c2c98c9b17ee01ec64986bd023a073c116822111c62b84647934700fa02440914199833222e411680330fdd06ee2c586bb0f2e242c47487530dae1ba4348873e828f0ca41928073192e032c6518465014615d41cc8171193e14042c586bb0dd62d1a071c325065201cc051813f0196038c2b7817109be18dc64b8ca308ca0cac5cd8169063e32541b08a1d19520cd42ff86dd09f21cfc64f86e90b163a0a071c0e30bca0ca41928ca1028e052e31b8329064a01cc64b80cb19461194051813f06562e6c18f8c9506d60c0c1b681710af215d464c8c9d09d20ccc654865b191e0c24463879909861fd20a3c329063e0c9419580e3081e18dc2f280730196028c09f836d024e050c28385fe8287137c64a8b9b1942325c651846502d202943fa87e5268e32b442284dd0612161c2b58ae0824f0ca41928073192e032c651846501460cac5cd831f06060db41b08399024d038e31b85e506520c940398c970196328c23280a3027e0cac5cd831f192a0c0c1b683611936038c65080cf0aea0e640b88127993e14040a08b4681c715bc0b8856f143a197430c85ff0dba1cfa067cc9d09d211940b480f30b061e5c2dd88c70fd234e426e812518ba2b8401994728197028c09f8329064a01cc64b832b173605a418f8c9506d60d840a18ca509de032c65481470c6e194c3288c8f193611640678127193e28746508583101a16ec5fb87e90fea0294064c0c901c5049e22c8589108621ac213805500be115a067c329064a032c65481470aea192c352873f0e02178a065c329064a050c65280a3063e32541b6833503e205c49cb867f0bca18dc06583990a02327c5a3858b0d764d2444881ce81970db4194832506b6326433f8637272e179405181f102e20c7c64a833500e6325c0a18ca509de0dac1b080cf193e14242c586bb2692241c9c186d90dae0afc3488c930e7e3bc406582b2819f0ca4192831f192a0cd41958b9b06d60c0c1b084fb168e029409386bd1926033c5fb80eb0b2606ec0a5801700aa115e47a8ae0819f31c40678acc824f0cd40e788e111c624049a387570fea049c64d8ca10066243a1adc0a306520c9403983f306b6162c64f8399071101ee638807b0d010d6e194832500e6325c22f80a303e205c418f8c95066a050c65284ef027e0cac5cd8169060616ec42187e91202051c31b93490d761af464f8c93073213ec40680a517ee048c07486568667117c0b480f30dee19942c2895f193616ec02a87e9058a1b6c0928bf7007601ec57041f186520c7c1928c95066a01cc64b8143194a13bc051813f06562e6c0b4836d0af215bc64c867f1942117c31b86f70b0a3a0a0a3c36d0cfd050e1b6939701460ca41928073192e17e462e81430e7a1b740b8414386520c944a6801b168d04fe192832906c21dac654876301bb1c0409f40a3864a0ca418f8c9506562e6c0a185bf0afe16f40398c9702d20c0c1b680a315c203745fb8333028e24340f8835b0b7611642328c9b194605d42cb8ca9194219fc37b86d486b70c94194831f192a0cac5cd81430b7e16f464b876b195205d42cc859f1936044464f8395075239520f8c5bf06520c941b584e909de32740a4c96b1949051e181836d0fd20b1409286db0066015404f40dd828605a406e40a3864a0ca40398c9706d6028a06ec59b0b4e16942d08ca11952326c64f86f70ed60cd439a883905d5028e2df808f802e25ea039c32b06520c945cd831f192a0dac181851300e6) (q (ReplayFast.packedGroup 6 0x129e96f80c089473a64592402582d605b41d583bb004a3ac40da80111cf5121e30b84190895120645f801e88fb096c54544718c824de406044698f3a1f2a233c4b9199a0e7ca2786971a09117e3e988de88b3142c6954457852e5102213c6cd097e0a5c64543fd884228c21fdc2b7037a05ba159c2b306c20a021e3cc87073d0e6685d8781241103fe01380fe86ff09c403f435b8b9e21a21a9c02f0f1101ae013808b00d619021a1c6130681024e049945b0db50cfe2cb846b02e10ce63af85990b3e123a199c5030dc50cae2ce81e6849f0d0c0c98191059a093a194c305106d0c764cc8484861314742438031070a2662181c61d061e0e1c29d83ee85934b2c40e8dfe858f0d841b6820c84ff1284243887110f24c1c70b42418c1e17744798b908467064c0c7825b035637fc76f8cce8443150c20283ff080612a40b8821f0b4216946d2421f822a043c18e8ce283ff150c0ff8387074a123a0ffc3ff08060e3c2548171099610d41d441f1846208341b181d0839f1b34a14831a837708f404d41999106241a011c7a70045053608783470225052e33080c70cb9052614a86d2828f185c91e414386da0dcc13f4141812e013209fc8950ad1049e2a08492824b363c202840f0f163232091c88b07210486584837f28490476119867c81c7187438740dd867216440a640d9a73a08bc1b08212813f08cc04f40cf8c6e07e43a589f714560d4c3b040cb8b2e113a064c7190f0640a2063c3530ec5028e1318249103a02b2048c4ab0721023e01880291ecd02360d88085852a315a03ec23f0bf6334a03dc24128d901e61e0838e80e70ca4192832b06d62e6c03985cf00f2130c194832500e601ec5708079193a11dc23e8ca30ee211c41b0830306d60c7c64a832b173601f42b185c108aa17240b480850b76223c3f4887f02461fd425180e9194211fc2a5854d0e160fb2042c329064a01cc03d8ae108e2326c2e080c680f701e4039832506520cac5cd831f192a0dac1818361010a01ec2d8808d192e11cc23684791932326c651803b0fce163c2c48583045a1f946548c9f194230f438288c90f721dcc652805519260afc048832f024102361b0830306d60cac1928329063e32540398079010a01ec5cd807d193a158c22a808f0122048c3f187e510fe219c0518ca30192326c235808d193200ec1fe84a307f6188c288802f0e25032603985c1064a0ca4063c3610b1e160c0938ca881470c0c1958329064a2e6c03c8c9d0ac60c7c039808506c23254047809102461f8c43f836b00f601f42378c9b0b1e160c6548ca1094e1c143488b64811f0d84181836b06560c94194831f192a01cc03c808500f616c42e084550b922e6c0b48055011a326c2c785890b0632a464f8ca10e0a23243b98765194a324c31b82bf065e023c65184750ca632643198c8f0076153c10f80e90241023e11685e7266d0236235846f1932328c01d874d0fcd01ee5cd807d193a158c2e780e7168e01ec3b88ca3002e11e464b407b8b9e115445c803b193211cc03d408586d62e6c2e784c280fb32742b185cf09d213ac27684e1192e32945a38c9f08da11ec23c88c919362b846518ca90c7601f427880eb01922fda03ec7e5195a13742f286e480f30ca4192807300f2328c23e8ae108f2325c2e7836b011d01e603985cf06520c941b5807908ee11cc570807b811e325a03cc329063e0c9464a832b173601e465080f30aba01cc1818361193201ec2c085830b0e327c64d8bf708e211b45708c9700761da402a8865002e2d1a03dc329064a326418f8c9506562e6c03c8ca101e615743b8807308aa05a4181807d194a02345fb807b15c200ec0428125270a327a03dc361064a0ca418f8c9506562e6c03984550b82173c3b88079194201ec65480f30aba17240b4847b08e2325c64d84ef0bce0f1c3cb88430cca231c44286e9058e14943b28c8f08fe196435284b2810b1dc40b4803b024a1da49a38055108a38142798b4680fb01cc2e7836b12d501ee194832500f2328403985cf06d605242c28329063e0c9464a86f7066a0cac5cd855d0ee201cc22a816906d602345fb807b12161e5c4a084e5168e032464f407b8ea61d5435d86bd0c7618f464f8c931936323c0428c7080f301cc2e785c906560ca41928b9b063e325403c8ca500fa1ba439c870519520cd40518c990ace01ec64f848b0965028e22a847708e611ac5708c97193608b42f3858f0cdd01f603985c90e7e01cc2e085c900fa12b42a4407d80fa0f94352407d86520c9403c8ca500e6173c2e085c906562e6c1b583611932159c03e848b0a921d8c65480a30b5a13cc0468b47018e2fda051c3c509160cac1948325173632642b3877100e6173c2e0845502d2134c1c984291936163c31d842280fb0ca41928ca500e617041b08c9f00f61d8c654407b89ca1dc403984550b920cac1948325173605a418f8c95066a1aec2c581bb274a179c31d8c9708da326a03cc0730b921aa439f870b0e0e178a039c32506520cac5cd836b00e6158c64e8079194a13fc4b5407986520c7c1928c9500f632a419a832b173601cc2ae8ca10ac632741ba8c9f0ace32642da85ab0aaa0c0c1b6836101b21aec5fb859b02e213f42808b4700f2328c9f5807d0bca1ba439481ce80f30b2464b8c9f0d76325419a85e7067e0474470822d0442) (ReplayFast.packedGroup 6 0x9c045806c90fb102402746998d3233f468086931a051a6634c887d1ad91a6634b86991af521f634a8d6e90e32ed476f894490d712e446248698626408a433c02d0a9104ee3a5813a90cb13fc62d485fa7ce061242bc25b05125152423c6170bbd14ae29a852b1042316a422c7011a3239ca044c1b701111cd61c18734908700bc20c844890731a3412c871f0e36186442b483786220c9467648298972130c43c8a40904f50942d7946302250c7625c84a10639207625c8c0e88b31ae426984b508b10afe0fc886d269e2c52023c2bf008d205e49892fa901b076c7b74807859a0b4ca2a44d589ee13523fac40f27111fce43e871c8fe33f1c3348f5b013a022c49f88ae8fdf108415e47ed882e0af23f4c137096d1f9e21e81708fcb12843a04471826e00b406b84708e830e145ed407380e61d023f1c4050c651f7e01687088f9710141c547c1a8ae3614987413b8c1a04ea0adc15b11991ee6205838a8e7b00a439e47a7870a47ea3d1c4051b3d08a614a82288ee706cc3b9479f8c22217a3ccc4bd052e03123b9c77318911e2e53b8c488f072f5c69a477f89421b123b9c7090ffd1dbe308876d80621c523b4c38302f2229a3b2c51d1a6908a61148ee48eaf0a546194755870618442ef474d9bb202ca39ec1db10e91cee25082c88e7317d43e28dfe8e6b00bc0bc46d78a361b5a2ffc6050eda17fa398d3310bfd1cae509872992aa2bd400a8b4e8e4714ac0b8471d84c21c022adc3b1036a226c2ad47198cea1802387c4fd06ed1c367a68f6305ca3dd2385c7250ba91c060db818488930e04224466f8e0219ba2d5c6150b5514960be85248bf30e042fc416b870205aa13fc38504fd0fee16683fa85670b2c15940a5814a2562383c617110d03d61c080f48e0b0e0c98e4701816a3a4237bc38115910de62cb8378824f1a2c0934313878a0c4a19fc56d067d1bae0378ea88dcf028c74d43cb87060f2a372c38110511b7623d92e4813f27a44d2805d00ce247c04f89dc8db705bc0f281c5031d008e1d881b5004639ca18ec3850639118697084610739119623d809c88c34b5c9bc8ba687f3076c97d43b5870a183c1fc802b108d08ae23285eb045611841da46d793a6122236ac1db1fc119762ce859f0cb91abe0ed922c8d4b10fc627436d85260ac2107c36d041d1a067c0808b1ff919be84682952129199688784b92225196e9a9883c8cb312f485b4657805e47a2329c385122a3202328c1cb2701192e2cf8eee8c8f0d1403f46238ada16540b845fb8e1a2aa454f80671549042608488ef017a02ec58b45318b2e14c421481708bf3108430989b9073d175656982488b7735a46a945b5a652130a2d8c4a30b5b14e40b845ab882e3c7c97645938a3a1dea2c8c54528262bf417a93bd0d5e4fcc38d834f0c3223e22c5c61d0a820fa22c3c26115a6354a2c1c47527d1034601880d08adf0ec4a2384c28ad7102c0b885678baa158e27f80788a4f170430d85268abf06740c2855d851211f20d0c2310696068206fc2d901bd155629e8d8e8a97150c2e583eb0bc210d42148493092a053427a857702e10f1e1dd85ff09fe26ba14cc3c718690a36210943f03f2201c45b8646844b06d41d884bb176a344c4258299051a1e749838893004236340c285f3044a1ee41868ed487370e041cd454987021df2294c011001e0ad2293c43b1a19141e252885309850b7628382dd0dc914960d8872a8a2f4ffc0c6451384c215a444a869c866b1dac19a882728a114462bc87448a1305ec1c6450384d638e40d98bcd11a513ce015871489e30ffc0b844efa872360c36f43038c3a0fd4a07933508da0c0a276c1b3186113ae1c2856889d307e438e44e588421dfa26ec38515cd134e256944289870e041a040fd885203f2253c25b28a9128e24a84930903132c1fbc4ab02e104fe09f8e38820300a40804389809a3a7c027416b959210849b9402581463a6c012800f1c6100960b58167004a1f2c05f83891cf60a7c76443898146004474d40259c26028c74d879d0f7e009425141c388ea079a0b4c497091d028e1c0806f1d5205ac0b4816d0146125c70980af0f821f143e3879f0bea007c1d581c31b7a009c014802b1bc23934750854303a63af437a8eb683870e04a078eb71d4218441a040a380de3aa40e18e31090212d4248868b1d9e028c6de9335071e0e4475083ab07e6185c1fb84c2814701bc7548481096a12443458ecf0d723b0c62d8e93091e0e040b5816d01460eac00f87a5157e3ada051c06f1d5205ac0b4838907e6384c25380a31d420b942a18e4c89034f2c0b5816d0901129e0b4816d005629c20e1c16b02ce0e3c1d584a703860302253c4bf1d9101be0b584d31c62129c0b3806f1d3603043e78851176a0eac9bc88731d322512269c0071bc2137424b84d3004e00bc6de93351d4113762538de109ba00bc013802d1d4236f472684051d6e367c767860f0d8913760378e9b001a39ec25386b518c1112e30b844a89a70e140b5816d0c821e7c9e5801e8987001c6f044a780de3a6c25c8ec880df05ac0b3800f1c6201bc01287a30f9e030425e8ec880df004473d838f001e38c424b84a7096a0ea4005840f1bc201bc709442f888210ba037c16b02d205b40b380af0f821e7c3d89379003a01bc0cb80be894f125c0b58167094d12de25e92df2601)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24ec00b8a44924f249c52849d3a4fe4a1433492788cbb186c32e49cf874e029c27d84030e7e22e4278859f07fe188c1d08d1b07024c9c5418a8d152226e6376920689f7029c27d83ea8d030e0447786811efe19a47be454b8c76152a27dc4fb1171266631389ee8743266426584c709e210a41d084810715266626584c709e2255426584c709e20dc41f543e981fa0dc41f4498f874a503a45cc385074e22e4910497b80fa0e3245fc3a70c7618fc4fa8b7113b922e605387a7070a22fc85d8129243606ac25a921f0e9622e42a64967876e0ffc1c64955876e0e32485c2371abd22fe00787a68bd705eca07457d8116404a2a5c63f141d11a621c854a814f17ac05384c709ea13dc03c890a85b315f44d940a7814e002c16c85bd08d2136a2cac72501550b661c18469070217ac053800b21aa0b641d3837b07060e04934895524dd133e1c183810b2a4352234c5eb07060e0426791f885b30b64a06442387060e0421141bba60e060a053c0a70bd6131c45f8481076e133c15383a7095a12ac39f8469070606ec4ba896712f602ac4bb80d7131e170c2fe89790d9a4a8c3929296931f0edc4c740ab815625f24c7cf0108ea0e324bdc383128e244406b8977a1c21c948744975870640247c586b701162442453c8a71269259e1c1907d210a3d0c7d089258e4a259a45fc8bf014d1ade87280d7210117f6949928d0e4a4a42169c97d128e02ae00b8a4e814f25d41c1838108d23de47fa9269074e49bc2f581bb0116029c4a3872524d61a1c35b86b11db217f41c740a7926a0e9c1c183810aca244c83480ab014e249448882d3281925d61c1838108d23de47fa9269074e49bc2f584ad095649ac39f87250376259e0458946929b076c13587fa8f7325140b8459587020e0c934926f24d61c94255832d0e7e253483444698bd611a42ca84c70996259c3dc817112d710241c647b989561ee24b3c469074a16562f583a707060e04937926924da499c48584f70786172420493b50b8649ac39f8594921717ac2bcc37b07020e0c933926d24d20e9c93785c30af249aa2cac7250d9a2a52234c5eb03560e9c1c18381121649bc934926d128a11a426b838f099a41a415384ad21aa035c39f926b0e4a25f2234c38107061a9c93483a724de12d41d583bf02e2165426690d508d212b419689558e7e49ac8348725129b035c4be446987060e04a129241052e11a4834494589563672234d1dd08d2333a485c5eb0996242a493c0171295242e1dd84d68bd70e0c1c2838124ca06ac25a9289001e004486e91c7053e500c40587d1121515e639286cd152a1cfc2ba857907150e9e1c2838306020e9c904452d8a5a2a2452685eb13b114b629689cf0bce2752296c5ed0bd22922251c13713550e9e799868b074e14b42e48945098e128a453c9430d26251a2bec9bf0d26270a1d3c945098e132c0b883b7129a122c2678301124e0e0c25a8011074e002c1c68211178e11dc23a84091e020d1c61d90b9070615f42fd900920163f4445390048bf704dc4d8891700be26a22bed0390bf63efa1a3c14d043e15f41a389518c421c6a4a6c945098e132c0b887cb876e0e3a325c2d71dfd13ee24582c289f313e49e14301928a249c30e8129129a0c0434584cb0a82362c27cc64b273d0c064a689450c3a03f44aa8945129a002c180861d01fa04a449384f912b213dc27a84fb0f9619ec1c2809d12a2259c5248975002e24fa4a8c3852552403c7c7808b12a1259e4af896312cb19a436692b092c74adc36692a68603251430e894d09f20e1409480fd12b219ec544830102e216742cf85a109a2313c5338a99137e18ec80990ed026e450a180c9450c3a03f44a684f909ee13ec52689790602027400b894292bf4acc95c8669255525661dd873089f303f427c895582e216541be4951926a1a5c3498925277e251a4a6c40301c51e3e1c091f88b1713c4255858b0f1e0e32098c0f901da27840988984928b24c41c283811c9247ea4a0ca2f14761a4c51c493187020e0c8fc49298252192a493c37b271e2412487d0551fba42ec2fdc0d70bf513c620184f0921b06cc042490ba3ba41e2483c6cd01ae25e2482c383070a4822480cf431eb23e1c7b08f8d0a063e2a395cf891e763d840fc872a91df23bc01c803b13cd23be4c7803d13091e9e1c087a691d328b4494803b1319238e048817088bf29cc05480a7142e51944d040c38186117c36348e18d8a3b7c3d048d38d1605c40e584cd09291c563088714919b1bdc21094469117063c52c888a8633096418c82549193076c7b4488fa4421c9490e4795a4321c8e30792208be71664293454d802246ba097c12f1af217ca21bc7630f290dc629a87228253153421b861b07da04a421b861b111e0ea42398d1b0a6a0dc4063488f825210dc30d84cb098e346c31187ab88ea052a2a6c4371a361eac09484370c36153429e80fd111e031e68680c70ec619841b293ea8a9b1eac2b681290a9a166444785268f5710dc3d5484f909e1222094c4371e3614ec30d83ed0252231e10483a8825304a445fc3a5071d22e614f940327c61b22453c1b511f917ce0da85f28dab3cdc36a8fc2825310dc30d8128912347b409791a8911f0eec443838e91174e740f6823b0cc1221e30d843701dd22160de81bf02dd220e0de81bf06de21fe13e816e80db) (ReplayFast.packedGroup 6 0x123424781810e7e12a407980e703d6064411b81ed06d60584371813882c30cac8f341398702263451d8a1114721a5489b8f83023241ca079c38113d626144f089f301e61bcc89c40e7a7fe04f2052c0a901da1e9c6618da507fe0dc42548c5b030214d41f28403080a04b401c83810d722d9407380a5071e343c35393d7018e0ce4104813927fe04f44f989e113de1bbc4e9413d864207b209cc191032608dca3981ed06c20dac0e88009034600340b0845f05ba13ec45382d900ba1a62052c38103d6041c052905081cf14141c74039880a02a407687a71986369420183ff00720dc46cc8405015203b43d38cc307fe100c6d2803906e20fc201cc12d070224dc0ea8cd5031e064c2548d0f0d4e316c1c793d728e600e43a2841c80730e0449b832504fa039c09c8039133e26444cd89970c521a4c93e41398702251c453893f0c5249f2073c18107021c344a08f828157163c31d842281531014212843d0b4a168c21d85bf0afe16f405583e307c203b41c28381043e04b426281391ef63fdc835912f0232260c4d08993132a04dc09e80f9131a0b0c3748595063e1d1c0cc840d0d822104354898b1312264416880a901ce253a0ccc38507020662161c1191306265407c898d13420e141c092750e960b0c2b1413981da0f8405584250b7a10ec20285a5043e1314096843d0b4616fc235838116121234661848f0e7e125c09c84fb013a15e489c91331e9e249489b4579870215e47bf8f771f063e1413182e50e1504e61c0906f20ee41d409c90728af313ec08c8563134215e44c944c5825a0e141c092731f0241c489a848d1986046439f89df133d066626281990ea5165608c899313421c5c2b186850af3103436088f71315158e08c8383070a260c4d08995133e04f464244fb870240047fd8f391f7a3ffc08c8725133d12362568687091910960558385070203b41f084f1084a47ea22fc3811e8241cc7cf808b114d08261c08209153241d483986cd20d902ae1f080ed086a02ac21284f0887315cc24742bf8e9615e453f86bf1455082622f8980815710d427885c7057e1ba421c8435070a04a4235840504120b14529809d071e343c28084af0e7e13ec27f80ab202a165480840ab870a022c0558f910e4a3e5227fc93f125a179c4a144fb870a403c9528f8f124a4aa21a3c385255e4adc7c9892520250b162b18958857f10d410482bf071d000e0e6809d068e0e1404e81cd000640448e982c51f210d1e1c291d51f26404c162c08b036a246a001c003070a1fc433481b713a90afe07683e1086a13c4212812908d613fc257895914a6133c1c2812908d610d427884ff12b2294c00784af01da0f8410484250022100c2028439081e0d1c041815d025a0ad416284fb12be15e44b18965201e495c8759141057e47422bcca9914f21b0451244fb870a2a0c4de8a7514421b444cb44d18326335471742c5870a1d9c1b1836503a20b12267c385256a4aec95692bf16e64af2212c4a9091d10364c989a10d76266a1d2c13713850b3e37689e91505084e1098a8c81db027c1c0840507fe030c15383bb01da07540c7893681db0ffc06182cf09ee13c42d083a507ee0e1ca1282a707760e9c0c08381221e479c69e89e1146626b469880ed13190fde202821e874b0ffc06182a707761e9a195cd3d221d0b761c090d9226e17ec7ff42a7818613dc1e18131874a030e1c784f5018604c420282a709022412153c383070a0e042bc92648263030c1c7857309ea05c42d0859f06560dd404f83a70702103415382dd276e0884266873f09de04c452c818f273a32bc41f80870a5a3fe486b85fb22610b763d382a7871e15cc20680c309ea05c42d084d1054d0b162969216854f04a433d84f509020cac153800b01390a9e1c281290022027c0058211242e14b416e890e81870e3c2b984f502e216842cf832b06ea0fcc04f83a7070a12d41538481002234ec268800b0c0a199c2eb86cb0bb2030c4438211121d030e1c183850bb64a2c94391c72512437414f80c30d8e24ec49388d70dda2fb2153c38f0ae613d40b883a707060e141c082a7080a49949db84cd099d0a9e1c7857309ea05c41ba83850702103415391fa85870c7c3a242a78b42167c2b9809f074e4edc110873f026229640c7819103da192c11d860682630e040f5893713d626944f989f502621bb489c41e78bc2124a05bc383232a427c8c8904901ae25f4392918c813f029c04f859d016e0a9c201817b03cd0a9e45c809f0b3a02dc06e838b012205ea06ec4f507ed02de367809f9172029c04f84f50586124c2f083f0813f22e405384fb07fe188c26988b9014e13ec27884cd0b42167c2bf83ff0c46100c1d083a707060e0439f89cf0cce197415380d90426027c02a88bf14da271c4c0845b0a9610940d0886f14560b1405b80dc917f0e0431e863b13d227fc4d8896921b6068405b8a1884272a6c31d8a6881b30e04900409f874e029c45c83a109f60ffc31184f10b3e100c39f89cf0cce197410985a1080a0e044ef88bf14da18f44f489ff24fe400406c8629013d277e4f29284917f029c45c83a10702152c10880d9038224dc45f421387022b044e989df13ca27a45368a870a961bcc1188213068a28f24f4c6ed0c7629824f2d27b0e4a4a024efc381153629a454a863b25064a0436692769277)) (q (ReplayFast.packedGroup 6 0x32c0f980170706066435c8391095605c400781c900220ddc1b48663251e4a6c94e91cb019e438a0e4c38300220722109c0110006005c1d583b703321ae408c80fd070608242558171092e07241bb83690cc6463c94d929d20fe140c8e541c9961207242208d990cc10826001839083930b7494e41998006132c06e839082cf000c1c641318956120432885b10a320ea208cc4a907720e2a07ec11901fa0fa421a88e282330e842f08491071a0edc084c0ab0929032e00b80a9019604a41d08a5318aa0ea2065c00b002e032a067c29f0da5032e1c180cb047e033c90540b7847602da067c8f50022000c1c180cb04762e8c0c780cf036e06d48b040cf80060e0c4e8891b139200f47b340cb800602de341838c815324141c280a78252486a00bd3a9000709f400b8199000611cc1dd82a70231000e053819904f6000c1c180a9013e04c4204847508ee34ec06590091f16170c05b40cb895a1f2a054c0a700061ae405440b7a522022c27f40a987064842053c199002e02a408c80a68153027c06540a7814e090c3488199002e000c1c194010412033c24b84a901520b642d885390752003c294832d0b4a0454087821f05be0c2c02484d1016e041c1308587165e25da054c19908d60ea2053c6910332005c13d80030706042405394010412046400880cf0952059c2e0846b08ee4c5c39f8ac1001e0394169821312ee072440381d106ca058c15f80a883934954392924c82cf000c00b8199019e0044104838302be46f48319253001e14a419690c901ae0a7c4b04119841211cc1c383b90b5a123a084c3830006042400b80cb04121a4408c815f249904660cc80030706173c235847308ea4c5c36f852d2519032e348819900060e0c1d38131019611cc23a8d3b0b8614b42fe41098d22066400183830212059c1d3813108e611d469d85c30231059e0cc801700060e0ca008209019e49541c38b0902be0da423a931709de0466296929282131a440cc80170dd21c9406582090e7e033c1c3810908ee0b4c007832c821306640018017002208241c1815f237a003c929852921920a7c51340cf8412123c29c87cb282e05c2065c691033204c42e4847308ee1cfc5278167128d030e6d18112802f000c4988017018611cc1dd82a6818709ec001800f002e30ec04f83a70706030c2e484751a764edc2e1873f0a5a401489d90df0bfa0e9200bc003039211ac13d800f0706005c1dd80110d720c7c10480cb11320e3c353817516120a0c196852912b21b8c1b1837306d60b6c10a80a10a224e9c301858317661cac0678fa11f7e3ec408c8108819f0e0c067913f2106158c7c6401780060724235827b001e005c18f844f0b7e038200bc003039209ec0078383002e3ec4161831f13d90b0e1c1800304f6402c80285bf0b4a165c24686df20121b34167401783920e8c00b42bf870603b416186cd057d0b0e1618a7881db035c83d40bda1ce437c36690e4802f0724235800304f6003c1c186b900220c7c22780cb113216fc2d18b090dbe0ad400b898112c2254c4b786c1017a439a00bc6b900060e0c35b80ed002d0c7e235844105b208249c6401784f6000c1c190e721be42ac0da86cd149a276400b92e5128507260e483a881db0e0c07682bf81ae420a076c0ed136e26fc15f86bb056a271c1a788f881db0e0c09b80b9220244ec521801b11f902a613d896912a603b403389110152256a109c27b00060e0c7d0900520163ec4483900883934c5c008800f075611cc1c383b90392084a067c2b5019e0c7c14f89ab143e02e44b0431f870646f488082970945033e15a8383219243a487190ab052a033a15fc0bb017226aa109cc5b00061ae41048491091e4e342f08599056a13bc0a4c3830e7e343433d8149253e4a7495192970e4a084a0a4c38305ba084c15f85fd24aa473c0a492a085bb4a3c927929b0292472a16cc57310410b3e53c8979058702e44df427d800624120e4c1cb039109ee0058198841315b421c41998706000c3c7416d81ae255a0b3c01913b5057e5848c5b0a722082079c087000e06e40af40ed92a601744b440a988ee2e0201cc00b0421000e05480ed0072000c1c383a8815712a41b84003807202a407688c7000614d4247400381da02a42028039118e002c98b812900220ffc001857f0cf60e1490b809d042203cc0b681670b36169c055416d870a3f720b3c38528f204e653289bd00ba24fa079c385243502ae5438a7314fe29b4548894b0aae138422e87710a9605b4211400381da02a401c88c70156166c1f883ff007203b405483a9080a0e1409493170cf6004446380ab0b36002c90b8003013a100c30e81390bc203cc13d8d971aa103ce3a480f30d62133c1678346815700e400580ed015200e446387490b5214ec2df83ff070a04a498b867b0022100c2029217013a000c05580f3027316dc3a28325032502ae1c280ab027103ce1c28213128e15f47c940ab82ce03cc52e80ab126903ce0b3856109c203ca055c16d00ba26cc4de856109c202aa0b3c93914be01744db40f382ce2994499816d01e5059e0cc893f122e059c055419982da017407989bc8273404c80c874b202d03ce1c2895f0156297c36086bb1432509c53340ab8ed6116c05540a5a0de41dc3929072807303b405487a71b4a100c202812d0072330c1c080a51612) (q (ReplayFast.packedGroup 6 0x4c2422b8b7f103e006c43b416780061eca0aec96d0c8e20d2011c0d70045052606b879a8273000c50d9324825f515412785ae825b07e41fe411d881e04ba08cc0030c221772084c4b50d7103ce250890881db34440ce40e5852a0a4c87340cfa632481a05ec00316d102ee14990c48173278c08a40b79ca243da052c293013f10040ce407d84be40ca02ec2e51f75016e8f79007222d013601782f6807b000c3be4017a16e002c7d640158e7e2d942559424800700541c1878f000601f408c80b700b6005c1db83a880732e3c1bf4017800601f404f800f023203849d486b90dbe00f4008867b0072005400b8383139a2824503895b017a17a4076403d801e000c03e8119014a10bc00883910172000c03e811907520edc32893a90d721b7c052809f002a005c1c1873f007a017402689cd1416282450385e90bf9013605c809f075200f452c818f000601f408c83b7014a05c4005811d045e4e74026820d274e0d140ab803f8a72045201ec00301724ea403e86b902320ea41db84970016005404f80e10c6e042401e8213058e02e400583a90006005403e809f0c6e04649d486b901c2042424b83b7007a084c08e803f19c24c44027403d802a005c001838311ea1a0c11a8caf174627ec49189dd007a240205cc00300fa046405bc0a5099625540b8403f802a000c1c1804d1d4e00fc48040a9801e0382052c07d0956082204fc00b00fa000c08c809f27521ae4560838d002202a4052800f1996005400b838312ea07c45018a0912b602f405d80b7056a27da05bc01100060e341db807d02320e4425581711996027c9d486b91582005400b88070ba6206c15f823112b502a6001809f27520e4403e81190d720e341db84ab014a002c00783ab158200540278327009a08dc9d380b72802057c2d883a3002217840e881f1056a0d8c05487610291029600586dc80fb0054482403f800600fa02ed3d7071900ee2579334802b00ec1c0838523f6002c0018955002a028411e80110171005600a800312aa04a400b805b00ba004410889f7071a0e441dc8017070a04a403e8a07013e280c4ff803b0006003c07283eb12b61c3c05d854b21d901760948017002204b41088923139a01740018955025200ec9d4867b03d6029202ec0170252084499a800f065a03ca02dc00307cd005600881290422033c00b892300ba273400c801513f2256c1dc805a825b04a400b8003072206441088e6b139a248c079c01512b5017602e8129002e000c0d082cd13f6248c23193a903a2073410c823702fa0e440c989dd0f8600f49be8a0a819f000c05c86dd071902e60948003042202e4232838c8173263c47a800327520e14094803b002e273450380b913fe0fac99a83a909fa0edc33e83770472152c0c78525233102e647a8017140e263c501805d00060e0421483a3286627e4581856509c6072411540a5831e029202ec0030c3a0fb402e800307460e2a052c1eb070a486c90c916f242e232439b405d82520044108861d00060fbc1f685310a02005c4ad8301140610d46cf803b070a003c0ae89a9017242ea01dc03b000603f201dc20902ea0bfc0ba80ab0a86000c01d805d012f025c1c4405d800605d4055803b0c66150c29a8199095612b439f812d02ce11e423d823f08f603cc004800700ba16bc2d982cb06960ada02ec345041e0bf201dc1750a86066425584ad0e7e02ac001838d08f211ec1c4812d047e22b41df8455091612a400b80cf014a0b7c2d9813913f6280c4c38a0713fe26a4491805d0b1203ac116803b012504e60d38210814b005c00180a51476282c546827b128d02961c080a509f6246409c427b9a9e1a0211fc003070205840c08a2d147623a451a86271efd05d600183eb047e09ec25584a900060664256873f070209f41c6846d02ea0a9c0c08a3b146626e451e42a79b32172a13ec4ab0006142213dc4ab000606641c0823f02c2172c2f08509092908fe25580030a122c220e4c003039208fc314862d14a908fe0018a5b0c562a320b6c2e504910376255816d01ba02ac1c4847b0719037625580dc82db150c06ecb090a12363a00bc0dd07060e0400b91f880bf10b43f3401782da000c9da8391095603740cc873f071a13f402f80170c6e0e0490191ff240e1c94546863f0c7a24645348a9b077e05d20e4c00313e626644f3416d81ba1e9a084c383239241ec8c590df036205b201fc8ef125e244c01f891e81bb004400b800b070603747ed81f923590376005801700060e1406e80fd823203f202fc003002e18dc4bd8003071a005c31b805f0776315206ed1af03f23f7202fc383070247e400180170c6e0e4423c805f01ba03dc33f818f1746042405584950bc20fba084c385070247149388f7b230e076c0d889c881bb0dd41f5859d08a2037400384d480bf005c31b8003021200440b3847907220dd4004805f160e0faa084c00303920e341c88479002200243ee85e102121e9a0e4c0030722004402fc383070241a400b8637001200347fa821711ea435419680d712d2017c48840d98a86172c1f592db08d1032e27e84f718b5005e0018017019603640e48390842b16f42df84b283930e141c091fb000612a406740d9802e03620ccc0030ba1033e30d83ed07de10ac1b840cb802e24c2054c5e10cc1005e0548167076e0eac001811901fa) (ReplayFast.packedGroup 6 0xfd41f78077071112ce259861d11b2020c901817723ce48148ff8261052a059c3f18bbe82ef10141fa83ef02ee0e32259c9370b6212ca2e3c2951ae1170e0d989150b6f126c405825b033a0a244244415805a10522dac02d027116c60148f648b5b13140ce45ab805a0ff2257c4af03624bc227cc12719861a2c2a0861d099613e22bac1b1098a50fa053c0a723f513e627c85750e3e24a438b45a783660ec442293e71a2516860ea83f3069513a630a84e88b33348c1448c111091140e28194568b1f18542c744ed84b60a2427645978ab60ce22bcc6b90af2134a2cac4b90a71163e20b853a8b130d4c22d45878dc623dc16b82548aff05e4226457d852e059a2a5c4b90ee9027e888854b013d15e625a850b0b55152e2a582f7007915ce14b82188adb12fc2b4d37f09850d0614483408acb06dc245456384c2059a2b0c02f08321c4a2afc51b0ef5152e0048baa8a770c5c9d787128a7313fc97645318c2214b6017803c8a53096c00145259aca0a8a28cc3530985144e13583e28a23097c1f1450991360a8a282c71d0a07200418d450185464b8473944ffa5c20a8a27dc1f9017913de1448208859b0a2416644ef82f231ca274c41709b913861e78316890f00bc24344d5a6460c7a267c6b519e913160bc880a827f076c1f14003800604fa259c003102d04ee001813a895f000c3ef4471800611c2251c0030ee5126e001892a891b000c274448b80061e2a241c0030e7911de00188ce88d3000c5ec446580061ce20adc00302b5118e00185128203000c080445f80062b3a22ec00317cd0d0e001834288b7000c564424180060902035c00300d5089e0018226839f000c0e744558006173207fc00301fd113e00188e6889b000c55f4443800625c20cdc0030335000600180008873000c49041038006040a217c0031c8d10b60018c188857000c6f84429800650d2212c0032529108e0018786883b000c76e44158006110a208c003117910360018c2e8803000c69b43fd800622ba1f8c0031c4d0fa6001889c87cf000c46143e3800621d21e3c0030e65047e001811e8773000c3a143a98006203a1c2c0030e210e0600186f486bf000c370434b800619e21a4c0030e110d1e0018e208683000c326433980061902196c0030c690c960018608863f000c2fa431b8006177a186c0030bb90c06001856885c3000c1a442c380060d02151c0030635001600180048403000c100429b80061fda10dc003115508660018c828393000c98d41af892e26ba04fd0fd0392027c87d81af222244ac8ad8617034241020d7c1c9013e456c87d81af22ae444430b8383228e000c28d86170362177c2ee82cf100223cc144818504b6094c16f82a30dfd06be888838522b5027e0e490f706020864888821b0536027c30b81af04da0b0a0d7c51b036606bc0d68e591cb6449481e9131052a223412f844d09720b841718d7d0822105424d835e813f000c896913922960a5425c8e8b0366027c4398d1506350a6e888829b0c2e0b3c0078324853744b414a8347059d086e14d821b06710c2e00186170dad086e001851b0c2e06c416185dd2646086a161d121010a40da14dc339069626ba147c7071e261faa10cc30121ee0724888830b0431086e25c85b51dbe120a10cc003058606c410c8617108e17741678b6910024c8c147829b25f60614186821b063e09aca1b84b9226d0c7e28d8617207e382c704903706be113425c87a10822105424183af093a1e5a161c2190c2e0b0c16742198362456410c9042861743dc0e4830b22210c060e490f707020cb488883010c2e0c7a1d3c1ab26850c06001912d22b20a5482183011c4d0cb6001911106f64524891861706590ce60d88338874b1c946a543858c2e07421c0c0030702444430b81d1070a45140d888471002515c81d4385a222185c1c1c68f06890e068a4837f8d1e0dc61b885e286ef0a541bac1b504110bfe69d87bb078e4eaa169c4b9136907260e4911c858f000c4e041c9a1ee444416381c906ea0bfc8a791290c220b4a1bad3590d1a0dc630583458006177c40081b110be0b3a0e4c00311b2182c18d92d7036207241a242ff836208641149034858f444c88882c700063ccc6d485df10020bfc819911b0362515a17fc0031e6636a418d92d7059e0d1414482fe858f3ccc16341dd8f960772163cda9058d0da625c91a309850d2e24b87ea868f0c048884345836250148864339a25a0214821432d852a2fa481d432b80561e220bcc00302f10c9e0018750863f000c2ef8825063d0c9614a829f21210c7e8868295223644346d8903286170744180c617223d0bfe00188d90c160c6c9708d61221e444c88c85b325da25fc25a8b0885ef184488b42dd853e082216dc1b304110b4e0d8829504110b1e16382cf83620822166c25b18650b1e87e82c3801e0a7c84742bf87621eda13ec3b10f4109ee25e824e84db12e4470424f8c8a051211fccf30ded08e6001811f0e4a0fcc78886a0804712ec011423784c230da11ad36d16fa08be76f93de845706ac10941c98006072210cc4a104d6515c3e08c310ffa1afc34f4213897a0a7c8ee8d252805083e0018a7707f10836001829511ce05e412d880b18360642104c00304d9074600181b103930c6c2b492d7260e157a0d0c00303621e2a0ccc26b17a105d61308297097e)))) (q (q (ReplayFast.packedGroup 6 0xb434593870a751a4e06d868b269600b40208575241d11d606d80410d26077634583bb03ba12b425482ff026211d49d4469381b63ccc016857524011a0e476833881d700b40bc87ff06721ec418f92fd0f8a097c62480b3089e0924075819700e11a06016833925ae0a54a02844f03664e4a316c3d90079179e94c90c48bbf097c22745998c2247ba1ecc611217d0f2e3089222866b06bc90540db866a3f7406d8041066a400c18f92fd0796186446c85e687970ce496b85de820b06cc3ff880b0b31036e06d8041066a482480186b511761a343ba8419243e4d2c968921b03f204142da433581b6010419a8fdb006214741698fe68717210c28e863f07560f641f983cb092e0e2a19ac04101b61f544318855066a1064435879f24610cd631683348a2b0c7483143358dd21bac8f49213105e2374411880b005a12e41698515066918fe28e88a28c5b00b4372862b8d1a4e1a0d7c179035d036e02080db2006010490485e98e2a48620d7c80b0bd1036e02080db035e3f6a2e3cb93007906be0208b930ed9036e0d7802d000a218c02085c701b618ac38a802d244648b40d9849b1ac21c0a315c02d122a202c34685e90c56488a2e3c02d241a482c31691e9007a128c6ae41af8082171c0d78041001e26bc24b90b90fd2484a31dc00f2171171e016800510c647e406d802d122a208c9008d611de2171a2f4c1b30bd118b601685c3241518ae30883448c4706cc90545dba7ee095a0d7c1af0611171e8f3920311f6481227dc61509f50cd614a9299280a4c349f886c9035a0cd2217c61124310fe612f874c8083392402040578782503a020c057008245ba1a4c3b10b8d0a0e0fc842e80ef022c1d881b5134e0cb202bc0771b3e101402b8077189e151c6cf828300820d247b49219000e076c85d8293036250ba1a4c057008201dc6278d9f0a8e0b3414191ea80af3924020834900ae1e8c8894057808201dc2a38c4f1b3e0a0c1f98fdd1ed248640ed805707f101de1a480411c92444a020c0410f4601da2e3c1b506bd01de03b90f700ee010430e840507de23642859117223609fc819448da24204a489340418bb6123402085c7189e1a94207917522e6001c30684dd2135176e0208f55008212342e38fc3004e313c2078317097245e2246c0410c6a01042e38c4f1b3e103c235916b025210d424682c509e1171e03b90f70083010431180070bb6313c20786a50b8e3db47b78f490c1a13722e3c5db0c4607ac627840f00820b34352800b0c3a001c23f8195056a136431581db0c5a171c25d82931955171e81585c7218918b685a8c0909b918ae8f792310c5a41622edc0410016188c3528f652402176c8ff462380ee020c0209033221a06c462b8293000e423a2fdc29508cd0b362a38c4f05ea4f62066cafd059a4ef2020c041019a17ec627840f0bea3d8c79b8f6d1ee612e414a846702d63dc46b08f6e8bf701dc7a680cd808203342fd8c4f081e188c0138fe10c3a3f9c14a864508ce1bdc7f28d611fc5188e627840f062e12e40bc87ff07f248c22fdc04100ee3eec01380050c3a303c25c911c819b010434085f527f203322fac547189e187431540cd989e103c2a3861d02f20c5c3ff84bb0c46367c1f980cd0bea17ea315c0cd0c7d188e31f90b4808301dc311863b00823d94094800f1e923db43158f6e8083367c1f98c4f0a8e1a0c0948435001e053408b80411fc6176c7f04041804e0c943d6808b00811a0e49b82011fb118ee7a68fbb004e18ea311c61d0d02313c6cf854707e6188c31f8f630bea3f5a340c0770106443231fc68d05ea18f42d187208c7b4ef417a8d9b022918ee887812922320ff488b4623819a003c8f340cd8a8e4ef417a80cd022901de31180770c760d2430e8f55005218f231dc63b0c4518d6005916a8c4718fc31a83490c3a1a0420283f507de103c2858fc3005a0f1c31146818c7e0d24330861d069218f631e9178891b19e48b88fc3091a45ca33dcfc502523f2a33cd16b025245d2330c029005a3cd232ed16b0c9b003c84d46478986191643c88530972225a320c007213518ee005863a8c7f0d247e1802d069245ac094917507fa45ca31ec6b5103918ee1a4916a8c6b0d2430e935922d118ae0d8862a893f1f443cd4349869201dc24f46338bce35842ef449f893e0d22316c25f1141127e30e80e9080a0fd436783ef01c60e24050c445093e0282311c44910f60eac57b4607800e42d2259c13501a50d261a4860709660d2404186231ec518ae149860d041118a63068f6e8c4718747b9881d052a2094965825f1e7d0d261a486228c4f0a5422746239c92066c3ff83f924310d261a48083096600a430e86b5103a47d407a8609800e4312303ce491ed117f62ba90868bb3214c43c822f845e4c7a1a4c083069217622fdc3f91fdd17662eb8fd702f23f9c411829527810d2604185d70bf63d8c7b981b1069217622fdc08308721ffc40585fb07f247ba2fdc1b107f2501491845f5880247ba2cfc59f1b1517a60ce82891092096c16345e7a3d6487c47d921c8bbf47ac90f92992435176e306820e896712cc00585db0bbb18740bb45db8966002c2eb81290c3a4e3c2ed93590bba16c47eb45dd8aea0b1c13091f08bb73f942ba92348bb3202ca0245d7805200b479b45cda60e0ee22d8c261058d01de30e80e9080a) (q (ReplayFast.packedGroup 6 0x3f0a2b5c00f218d14be1e284310585131630b91f682631a3c1dd89af06f61a9c09884c50ce60bfa276c6bf0d261a72262c68f07760e341bd86a70b0e17fa251c68f2351127e00884819e321c548d94441a3c63cc48f243f78952162a082c5bd020901de0138076858b173c1624015906e005201cc0390b5d0f66254848087ab150c1fb434380624b9a153c543054d0246201809083ff07fc06c42cd859a17d200bc17d002d0c26204856a83870dec17f84cb0776070c9d442d985fe25649b483730dc5089698b93a908820b644d741af852e177a082c52f284a15dc0a640cd82f20d0a054c68d0bb50296020916c802f005c06680a50152415c0d88c57000e0a4c85e40178152001c082801720550416066890d002e18240544017819a029402080b507aa0334609880925fa202c3e8829303660ea44018017008200c404f90550a8a500425a80c5026a045416f93fb20bd036e06b801c819b041406d8225019a06bc0d9837b23e62e5482741af81b6181a082c30901b70334020822501b604140d787a5177a414a06dc0db07b1032e06583c287b3005c0528041241206bc90b4335853e47d2112c575044a479a184c01723d5089602080a9093e06bc31940cd8bd2033406d80410b2202a404f84a30dad036e0208591013e029490580310e2a488a066c017098a42ea037c7791e261aca00bc06f002e1aa421680a9000e02ee815825f0175005e066806f01520154003800b1852005a066c06f014a02a4003800b21ae3104836406f87b202940548041019a01540378e9723da47a40d9800b23ce036c015822481b702d40bc880b0d2903460688f130611033602080cd01b600c434c40cd80de0f6405280a900aa01049058ea5066a033404f8029044a18ca0d7c041035e00c4276449f814a02a400591fc87b3127c1ec85e88c0f02948f643d98c0e01041ec84ec8c0f029426290bc89db027c57e84ed277917a630380a88b87001c85b45b19b0e027a24fc0a900821b5a1ecc0310b8507f66ab81fc858f2c2c01e419998fa059a07ac0d7093d029607a8199280212d42c885450152010416384d31e6616c42f481b1000e0f6414980a518ae105c82d43d9a0560f640d045398c2a14e22f4d04f23e647c40d894571a324bb22d8c5e923d10b1e07a81990b2201040ee91e7058e47e205dc1b10eae02ec618442d885a227a0ccc5b1033202a482a81b118ae0a4c35ac007217516c60cc80a9008216c42f481b1000e1ad4216902b010a431235ac1a1113e40aa2f4d05304be1d5c90945b1833202a4020863300160b1a28ec02b1e910b1e828825f0362061440086d0833303d40cc80a9000e03d40d880cd209e42d410991f4833303348f5414f85ea2bf40a78a3f06463c2207ac041013e03d428e8199008202a416380311e66163c35a875524590b1e8f4905304be30cc14986d68333010404f80f501520b1c34590530362036c36b837b077a379c24b81988a3b03d402081dd013e47e40188f330ed2480207ac041013e03d490480310bd103d63638041013e03d436e851d00621b7c16985b08dbf02a4018800500161b4236ec041013e03d46b0803100820c24002849710c614740188b0b0d9f4f341ee40f58082027c05486c70d9e03d436bc007217116ee13085ba8d9f010431980a88d8f1314020809f0d521b1c28e8031216a2a5c8fa46c780820b1c04f46a9898a01048298041217201040d88213242518ce00591f88aeb002c05444c5800e02a21ead20b20a6200c85c43d3804e3d9a12ec4bb0ee907de1ea83d3267102a626280a9035b3f9c0468f9a81530104054809f098a15d40d681f704ba1dd425a9401243d0976020921283ef090c0fb87350eea202c41184b5280218ca0fbc6c725321aa490441ad835a484c01786b50eaa48c20d6c4b90bb20a54374880b10462374a0292cd27e24c3436481ad03ee09743b582eb004a20c4a2846c1895a504a2bac6c1098a00bc39a880b0d9e15d491b8d610b6316c491d46d3800a1b463aa91fe8d9f06c4a0246c1898a01048fc804119d61b02363c80925fa33ac9f841df860e077c40982ea8d83003c61b90b88d6f18447b646b1801e3d22354cf33241d1a7e30a841b12b9131634f8fd70d3e1314017871523dd1a7e02080a90d33033404f4693912a0c02340c4ff10d517f600782b68b6f11dc9924591a80215142c882f5106e20e2262c0410152027c06691e888eb14740188059882e0162163c03101b706c40bc85b68153010406d80a9058e3f6c018858f1e663f8a163c0a901b601047ec81b1098a003c16385fd006205e43ff880b0d02312423a46819f323e746098fa48bfb3e847d8900510063faa163c2c71fb513160ee8fd8894700c40d744759fe63fb47d781b3098a500a163c031035e3f7a075c8531ce502a63498475005a036c345800510aa02a416384190d0223144a484b50922125c07583b121110b1e016833925ae06c41638c13094600f4308906f001e40ba163c1790ffe1a2c9a58c490bf902a6016833925ae1a4c23a80db0152106429d861103620e6c163819d04b60a24424925c8153065423a81cd01b602a477891e7001e00b419c92d703621a568fa9403216902a6016857523e200b42ba81b10d1603a445681af24ee17f400790ef026e035c594948101510cd619a91e888eb11d406d86930832) (ReplayFast.packedGroup 6 0x17482a43678c2246ca02ec00b00b904c61d5813083ff0a7c12740ad822e02b20cfc1db22b9051e015871482630c6c786829f28060e9c29240fd87b245b2072c147242101760988441001e017206cc3470635017602e80e501b23eea02ec05d01f904ee014803c81fb03947eb405d81ca017409881291fc5017607280fd02760b94309805d1f6e07247d5405d85ca03a42b9805d1fa904ee072813b1fd103f607281950dbd0396098812901ca07fc1d0800f0022330c0cf80fd220a45548939093229a08a6307841c81fb067c0988011001e07fc11480fd225643fc2e3909081fb067c098800f01fa00440ff866f080a04a411281390bb508a60cf8131001e0e8407e8011080a330c0ff912d22163d4c3378424833f04c41d08cc30022003c094819f247247c401682e5236a108c860419f82620e8466181ff030204a40088211001e0ad41b3819f23521a7c85a419f85ca0df40cf829304510df68dc90a905ca04dc14b874b182a18e468443678262003c1d08011198607fc8fb91bb218e04c409482930b69033609491f7019a47c2114d0a9218a4304863829503f20b9466b40d9826203942a180d90452369424a84350d0e053432a8cd503260c8c1404229826203642a180e5098e132c1b3814d0af60df42f0849328c60a0a112c0271e990736229803c827704ec0e641dd804e3d720e6c131025213e209dd38f02631afc2978131242608940e680e502761a3c1de812f0022125c12d837b026210c41148382839b039409d868f077a04bc008849704b60dec09881dd1de22c2c18d8f0d07060a7c0e64383a39a000c8e4413b826204ec90942b1804e15fa09dc13123d20ac41bd813108620a5c09d42b1826247a4072868b270e10743594237a0a6098c9084229853e0c6c16190530fa63c340bc80d7017e01849644227804e00f20e6d325241d070e6ae907c82770c6c41292111b62414a072c39301ca04ec0ff8129074203f4007844107e610142018011056a330c0e181cd06f61cfc11382b104524ec411b8fb6856319ec7dc8fc90cc20ff2114c1b1041250bc63786251419089e7ea8fc1070a3f4a09dc6bf01cb089c072813b03fe04a400784410082300c11490a5234a0e0c8c04229808208a484e90a70d26428a114c04118060a7c2db90f9234e19cc8bf413b8d32039611380e503fe04a400781c3082a110409481ff002e0dec11482b1219e433486990cb03f204ea158c2950562115486042b1802e1b5a114c129072608a415885c70d061232158c017095e4982114c1290562171c33981b10452454a158c29f0252005c36e86c70c990396113813108ba0394929868f002e4a8c94b860f06890396098800f01ca0ac222ec225044e005c098837b001e117487490df21ca43840d9860f06362f34816445d802e0a7c21886230411089e11386b30883259c1d0852b1611089611281c2844f1104113801122c9089e220845d03fe0e8400780111986457c8b390f5044e426222ec6990883110422e81ff0252004488491db0b56477a22ec4410262484a220c6b303fe04a41d080fd07e610146618011001e110422e81c386f6070a22ec37b0709110688291e12386089c8574385870a4bf422091bf1ebe47040ed834a88831104859908d215a11748584385870a46741864441a6121104883422586f60892359c1310d651b7e0088fce8dbb45448aa860d0b6d16d688f85b52471105691b9229082a447236bd0f121e6105484b46d1a5c627f43af41218a860482363c29f0b691afe0988fda856306c415890828d6700448d646a983f2184c05e469f8b8e47d2257c4af22591a66098916c8d0700b43414695886a0532349c29508a9089e01682e5044d19ce01682e508451936016831f25fa20ec96293c90c16103231ec25f02d90176309805d085118ce25a848e86670ccc30045738c2615ca2f3c25f005a0b9427745c7853e1152297c1310c7514a61498454893f184c23bc3e90635106e0168fda83e34e740f8818e876f0edc4b543cd98762d6c9c043a9852a0e5e1048f0502cd0e0e23b886c843b0dd48b84131870623fc1c180b5072e04c410e80311f761514a0084cb0c7908761e283830b8d04c61c183c5043a0e5c3478815009604c41de812f1fbe125c7f385291fc90e5e1c18fd7072e0e0c5c5821d083a127a1cbcf3307060f341c1821d093e10747eb4383870636a429643839e6614ba198c74b052a0e5a182c5e721810b663138f0528090b061d481ab0322096c21542838322508c0c9421d893e0b6400b8fc3043a0b6424f80170c99087624f83c505b208742c8809f026e00bc192934d05060e0c00b9174850700bc20d8e40843b127c1c182d9002e00bc345821d050642948d2869f25b10a0e00b9169005e0a54141421d893e0e0c16c8017005e087414f8283827245d210ed181050646920fec21d06620c1416081fc87073ccc16cc52f1f86127c29782d9078a20541c14607886200f22fac29f218517a61e2843085b30dec16c43d98c2e45ea16cc3d9001e3eb4969852c8387070c17f82c505b24c5a2bac6110c2e4b0a16cc46f05b10f6624f857505260cd2112c2ff135e089433983d88aeb0f14218852d0aea3f5a112c2ff0ce6089211bcff3204a08dc7e645df805600bc79b452f8e6a14ba2edd10307fa44122c5c297082115d60b38fe504c2))) (q (ReplayFast.packedGroup 6 0x128491781db1ee10a2e1e3887b0516097c82d842525f2417a145c3930dce1a444178823005a11a4227816d05164e3c91f428b878e237c42a802d1c8612e416993df0516107c209850f075e1ef419d4693a0aa179c9c792208d0720bc41183c710aa132c9c7868304be417a341c16d247d018e03180c086bf0ec40db835e871710643ea88630715197e20c865e8cf31f5442a802d118a19e233dc421086919e610e929c835f522400881af23cd17ae30d8176835f00447ec81af002217ac339d3050bab14b48fc45cd8b9a1c0227ac25f094213d439288d10baa2f7c3e380c385be142c061466f801a42da330c4ad266917ae330801120a210141c88497281e097c00687dd0c3642dc8ff92011bfe1f1c22d440b880a150c15389450bd6363a02bc05706aa4cd41df840b273519860d78011240e4c6432ec2271ec9194e3078f968c9b098c6aa41af835e267231cc15b2401162e25e858a835f06bca444635827619e20d7c63500223f6482891f9005e003485b81af240918d6008905104be3f6430e81771eca24dc01383e28c6712849014629804e3da2312d1ff0a6247e2311d1e90a56443230ac417186915e635387b888a7114c2bc46138d9223541514603874e414a2edcbc3243517463148f6c80df146c03745c7920648122e2c4c523d116de30991f68b6b12ec42745b1919248622d5c4bb061a137499188888b2712fc9a284a48af33c2c91643338666180a29dd05903b63cfa294cff105850f061e08730850b0454142810e88bb4e9ca12413b8276017431b8572827745bc31b85290a7611742bc813b22ba3f0c8b6802f0b2616c409c4589836a084a29dc6370a7515e631b813b0082457422ec6370af104ee8b7853b027615e48ae917b22da14ec7e182110ae6162422e91708b13259c7e181f907762564a0786f11eaa027421c872925e114a629d852902b63f0a294c5730a5200448b6857f808245722bdc05d22d504ee8bd851b027514a629d857922d202cc8bd915d1f8614a432e4579816652222b9c0b322d514ee05986348a6f12fc0b5452f881214da292c02f0eea154438944e9804e194a26ac6610f223d2a260c7890899125614b8c5288c311841514435804e10d2224c0270f110c5e016821c853312fc14c421fa84a2474584421d88420c5a0f3cd9f0a8e087a059d175016645b430a841703ce45bc10e809f00621c4c29d852122f5087605981e722de08748b48591067f1a3c30f41ff897e07fa139c4d518fd087605982730892426c8b68615082e0dec8bb8495005e3f0c004915d0526087435390470526090c13180d71b62041c07082c9103e2d6424b846107220cfc3194495882e25cc8bc4449a2da02d4006915d092a15e42249176892b00bc0038fc28893185420b8e6907261b9c23f904704c61c4c2248317099e189c2c083ad075e1564260443581162c4c19c4273a2de079e059916d09d2426c8b980b322da001c2c48fc282771dec7e140b3816645d2080cbcb1b1d02ce8b984350202411c0598405027645dc9da940f266a45bc1d58497196209ca09dc4050c1a098c1c088a9027645bc2e8917b0e4a1a8424b93348277139c27a850b0f2645ea059d04722e6183421a80b322ee04ec0f3445585ca12520f3d16f271e45ec82381e7213612ec8bc8297049d0e7e21080271569079e006810082773d54295813a81673d54306821b04c60e0416f82c30f8a22a442980b322de39248bd8e510e4a43dc3508543092e079c1cf40b38942139c05993150a16045c08990f6886b10d48b4414589720512080c43522d245748ba80411806411c8bd852522ee04048b79179052a12e422a81451f86237446a87d10b8a1e6c3204101808212b434393351eaa14ac87b8e51280e0402295c54309a514961318167052a45e227ac4a119e110d627a843521ee45e48b784b90106149227ac39309ea0b34601843522ea411c8bc916f22f61d2c25c877f22ee1a2400684d92136093c06b828904aa096416a82f10ec22dba27ac4f5086a457487b917922de010425c8525a2f62904439932325c2131c9ef8f5509f30eaca07443d887a155227ad175086a45e4166915d208e45ec8b784b908aa3f0c00381ff2135115621081f9053110d622a8434827704ec87b44558d1e4e1a21ac393086a037422a90f688df45ec87b819b089910d61e28543086a0414a128b0909a60474255822107d61674228817b08de3c02265c4211c8504162a1843501ba0034a128b09104e041411082ed02660fac2ce814c823b04748b644af8952194208ed15d095e0472117c87b045d131e014831e895f0104220d17b0c1e45ca08ec441023a461431b8678823b110408e916c892b147c0804493858621e425d84dd0fea12221cfc54319d2172c20782210c660e7a08ed17122ba186c1d882c306020c6c42988931e1a0474646448d884200b4224411f87da0fcc08f44358a86509458484f50956088421a4441888245aa06ec40501ba4cd2220c44122b911760da86a888ab3d540cd84c2888345c48ba81b507620d7c8b9443580be0faa203c3b1080d109663e8d6120c1102e2058efa87b3001443d8863275226bc1f9849707b11056673851b092e1b3a1ecc48507b612d4207931684f70a5c13d43a780563cfa1d0c031122900060008f05089d0e168b9801724650e0e412936086fb) (q (ReplayFast.packedGroup 6 0x3f947ed826101d20e4c5c98301064e059c3df9307065e0a240c3818503aa088c18382bb01420394282803d1fc63f7c2ef9431001a3e6c5d08fad01ae02b2072c26102ce0c04983818505760c9c0c3830704460cbc15192e105c222dc1c98195082e1b9c6f28fe91a521e3428288eb103214e464681fb09c6192430a86d90dde118a050c6e905d61b9c6f28eec80e706bc050801b00e60394130802f01d20e4c28c873507c6126c227861710461b9c11182bb0eea354c25a8307065e500408340e5835e02840398037005e0e2c39a80e50985028601b80a1035e003407c40a1806e4842039c0731fba01cc5808073035e00dc2168fda80e70284019807304c2006c0748109005e1cd41f1849b089e14b441182230c2e18446a9832f03bd04260068073006e06bc07cd0b902ea484a050c073035e00dc00d80a104c203a41c980f9005e1cd41f1849b089e208c11182bb1aa60cbc18386e70a5a185c083ced30cb503e613083930dce3d9c9048ea5242a009c1f1849b089e110c0eb81d903560aec14482e3035200340f990b9086a29ec3c2841f082614346ac40a18dd209840748393014200bc39a83e30936113c41188d104460aec6a98307065e1b9c175883119f220f2050c2611ece01449064073835e00dc90e9211245e1844340923a808f12d40b54037803600dc724840b020e07ac0238b050daa01cc6538fe501373f843928fe8808f006c01b81af008e09842a1840b01363db482c80270886003416f90bf0226045c22f409b84c2150c2058e4900a23dd430787250a0a3dac04d8f6f0c36346c2e5843b04423dcc278848f02ea13247a4409b8c6e233423183ab0d9617fc1c64047881631f47b88051245d00de0238fe1035e006c05080471fca09843ec8fe90a0a1c947ef805703d63cdc36a83e300e61fec65380370286026c5784047808e48640d7801b0142011c90e82610e46223c282921700ae07ac7b488c9011601cc5788ca70286026a023c1af0036028407c8261008e48cc0848f6d00ae488c82c81b70fe6141437c87828213009c227849b051206ac0d4800d03e642fc21a839f14f6103c9c4922c808f03e40d7801b014206540848057080a011c09f860f0a0a13d482b413fa472418430d88e504fd011e13085cd008e48aa084c1af04c201440508f7509ea3cfa023c7250c1e098421088cd02d6173426e832702ce118c27184b905c6011a07cc1af003648bc05080f91ee2015c91e922720ba183c2b240f9804e076c63e83e2814318746cf840501423f947ee86d504c2061c400881d1fcd02866cf840507e6313c20780a104c203e47b68027086a113c24d81f3051206ac0d440f99b3e0fcc20280a108023dcc0ba800d1e9102867b88401245d0146013813e8037014488680511fae01440d780a1003647a407c87d50212218c8f8865f1ac247da07cd1eb0c7e11d43ea84c510aa073200dc051014206bc8f980f923d647a43ea801b10c647c432f8f3323ed006e0d7882f0ffe00b41c986370842123410b839b020e0c7c3b483ab2496418c13594570356006c30286f116b10c7e3ea8863005a494432f858f24c503e601687d510aa21ec07c92530eca419a07cc86b0a29028602880a123d600b40d7882f01f247c479991f7089a47ba07cce490b6e00f2050c02d035e24540508ecd035e1f5440e91f481431bdc8f7407181421ed4222405180a23eec02881af00e23f6c5d5831f25fa03e47f2833b1fba0e647cd863d1fd10e666b0858f1fc50cee7ed870509723f9a07cc00d1f5a05d47f3407180a201c407c833b1fd21f6418d88250c7a3e6a19dc54109a503e60388051035e3f7407c8fe91fc2183c4148fe681f335841818fe31fc2175c1fe407180a203e47f2826100e23fa417284430b76175c0ea8405009e503c4a2847b014103e67ee8fe504c203e47f482e50fc2110c24b93350bad03e613080718c3a3f8424181771e6d0146038837b00e206bc02880f885d3407c26140f981f2027a145c00d217103e61e38863005a03e4145865f06750a2e90a85e720a507366b0921b10d648da07ccd61039901c60d78051013e0a2c1e38863073201c40168261093606ac41788231dca0a240b69215035200340f98781218d01c60168261093606ac41788231dca0a246a983390f620fe420c81a9001a07cc3c08071217e03e41744425801a43021fcc68b0bc6483437b8ec6873300b4908865f247a0e2e345934b0b1e48d2145c1af00a20a2c04f433b87164882145c28b105e208c016905d04c23b9424d8289001a06ac0d481f307320e2c85c858b24250a2e016831f0f8a20bc41187ff078e21ec12f8c49089e06ac144800d035207cc1cc83f909420e2c90841cd805a0b1a028c1cd00a20a2c3309033044a19c4288428b839a06bc88d800d211e05d488e41cd80a206bc19d8e49001a00b418f87cf105e208c0e6842504c2110c0b683e300b60a2c0ed861b02ee3dd2212d0c3092a48ea0e6c02d03990cee343802d0cc2042456b905b1ede097c35783e2821300b4084821c85a71f5c53d4051835e0144889800d222e423c25d816b2232186c03e8177044a19c41f1405180a206ba145d22d24721774406405180a21a4c341828a80a300b418f87cf001a014485d8495243d01460168c7d07c60754169840500a24cd4a07857727350b4e63e853b0e82) (ReplayFast.packedGroup 6 0x14dc907405183b212fc05a80430036020c1938051005a009c06e816b1ea10c9e02e82fa80a3076400d804301ba12fc02884c102d64552028c4bf00a2194c433405180a2215c208428b8d1e2b5a0ecc1d900860a2c00d431f85520a940d2871902dd0a2e1e2828b00ba4c1402e83c50ba9076600d804303b21a3c02e8ad723f10a2e2c88e49013e00b4145805d0da507660ec804300ba18e20ecc1d900860174337430780ba48120ecc01b00860a2c02e91f9016a01740ec82fb8a86087c63283eb0ba60f520ecc05d25fe0762145c05d02b739248fc411f9dd205e2083c8550fdd013628c92088087010c7ee8043020e0134021815b00363bc408f8795243e15b4904411f809a006c021815b1de2186c14587952442487c90e92190986141c42983ab057a503c20785b1023d056e0218fdd009a010c083921b243e14dc90c4043809a056c021801b05d62e4c7ed8fe71de20da47f442eb809a056c021801b05d63bc41369213090e48fa175c14300350ba696990b885c715d490941438c164d64218404380360a2c30d804326b21f647f38fe509721dfc7cd4043808617ac30d85ab0286191c117414381f2050a169c61b1a360fb42f983ff018d010e00d861b26b2010a15dd0590c1e4182021c04304fd0a2e3448ad684ff00340f9d0c70c1e42fa021c61b0976010c01388b501c9073625d82c30d8a214c24b93cb1769056e02681f3039a3f9c91b815b242509f63ba821d241d07360e68b0b1fc616547ed41cd961612e42b482c310a607320f9c04d03e63f9c1119231246e233401e83ab281e08be0138f72844748c4306923683f709f47da41f3809a006c041845304d9013602680111fb10136008804d23f5077e2cd8162809b00440ef804d001a19cc30d9207216e4c6490284bd061a197499184051845077e00891fb002201340ef801123f6013400892ff001a42dc32e9335092e171a0efd2072402157c8fc404d809a0044312404d80361a349a5804d00360b3400881d988ee443a026c04d002247fa026c011177d006e026801b22d1013600d804d1f8506be25f82fb27f5048e071916c809b01340ec801b035e03f428c916c809b01340d7801b01660e4c30d81df080a232c1fa83ef0156048a0efc1af003602cc30d804d03e6077c2a18ce90b96383421d82210806358c0b841f3809a06bc00d80b303be07ae30d854319d2172c21d83d5080605340b183610265077e0ec81af003613543c484410985076602681af00363ccc05940e38c2245ca026c1d901c601340ef81af0036462489e8518809b038c0ec81af0036077c006916d005e106422590a7005e12ec0268edf0f09077e0d7801b0bd602ca071c1d9003606bc0ef80e323121064017833925c2466c15e800d2141077e0ec80e3035e006c0f591930a62077a0f5c4b903cf1dd48b640e3835e006c05984051196367c071807083b306bc0ec802f00360c9442e81e71eb605dc8cb41e7835e0764017833925c2006c435917883bf006c8d041d9803645b400d93c5003645bc00281af003602cc30d881d22f1075e13187e4839b483c90984cb241106de016910c82ef106442d4175885e4822084c4ab0a82330c2cf83f681f3001408440e98a3247a2058c03d004e3d8a044c59923d1015e08491f4806f175c7dd401b806e006c7eb4043897602c200dc1af0112010c01b801b00ae1ae425684d3096a504c28584c51a55015e0d78089006e015c8f54089808600dc00d80e90c4606bc01b80f9011247a48f5861b035e00dc32391f48113022401b813fa3ee183c8f7410990aa08ba07ccc0d23d600f4606810923d102260218037271e47a2021c043011200dc0d784c50a31010e0448043003606bc4eb9400811300dc00d8043035e022407c91f723e647a48f787250a86102c30d860f07de413c7b183f3129903e607c802723d2102c7b140f9981a1522044ce4923d1010e01b91eb008600dc0d78057883200bc55a8a8e808700dc8f7803723d6010c01b91e9006e006c0d7861b151e022407c91ed00ae3d8a07cc02705a61002044c4bb076221140448cb10d2e47ca021c03723d6010c0d7803723ee47c42fc84bb151d010e01b801b035e47ac8f791e9189e367c20783f3080a47d47b18e43004e022c0ed884b0f52010a01bc0371f3600dc0d78fe71602097c25f82972596213440f40ad88321492039c5390aa2016201bc03706f606bc01b801b01d201cc1e28735015a0ba4017833925c221ac2ba803c815b0e4c373802f064a217420c86e9015a3ab407c87132776156409f8d61243504fe017833925c24bb44218581075e0eb499540f98c162362056c02f0ed20ce4970886b1ac248da039c1af00e602b490480f904da484a07cc073086202b60d780ad027e186c07c802702ea05dc7b441758c36191c01381771ee5050e00690c481f303e40d7413f815a03e4013813f24363da421082c310a6050a09fc0ad0213009c1618853021204fc91b842102872f14a07413f89f21e82084cf6f09963dca07cc03d015b03e40564107801a42ea07cc0270c1605dc072cf750c1e3db2056c795000a182c40e80a1a47e183c9184073835e00dc00d8073014248240568d61241d02b621084dd051502869c7803680e701cc6b08b0a80e7313c30585471c1a1a141c98ad708a20c0c2d281e6806f01cc01b801b035e))))) (q (q (q (ReplayFast.packedGroup 6 0x3d947b482351ee502de05b8029221e444c11a82e8816f009c22a80b7046a07ac8288fd908b20b4c13d9200816f11a490280b703b111a601384638c123f9a22cc5c31fb1115682a91fb1fba114600390bb03b2035c3e8879b243d0cee90c833b23fd112e10680a100790ba691f905f08aa447215cc37b05720a2c2168007074e00ac7ba8f651ed23d2428d82dd852616d215cc4310582001442a887b10c60b7415c8f751ed210547b342b98862112c228800705d20ae47ee83b51fd1114686390b9076a42ea225d20723f60ed48fc42dd85ba0ffe00390be85a7186c0f783ff03a610fc29e84f1061e01e416944438c364f22217c0231e9110b6904828b23f2414c00390b9067b0a4c25d833d03b110ae828812920b510960058f9a8847002c7ee441f811e00f220dc0072185104e3e293148823001c81544039fba3f5c1e38fe68657150c0e9424580560cac2158245084503b614980ec8803488c307922a87f348f4307922e87ef044c01b43f58752484a122c80b048901ce018807287930f240948c2487d33034094808887c73eb4016908e87bf002c14543d3a4be3eb2182c17910160c147d643d183ca063a1e6c3ab11990f2e7b284391fb10f261e5920a878f0e0c40e43af8d6e3d9a1d6c41d0b850e7e8ff861123f10e6e1d49204873318743d74141881205021cac2c121890e2e13e91ea86d302243ed8c0c86a708d48894343865e18440ba833b846a48c2197d209046a484a193cfdd046a3f9a174c2e924110c961ce8c8d096a103c2d443178bb6088c11a8c0c8627482c909835d21710bee20e90b684af009c07c4067896e019c40240e981d23f5a12ac25528d6095a175c5191fd10ba67b384e91fb50b768ff9233243248342438fe0811f023c1a19110857b42e4158c2dd24250a6686382dd247d0a2e2ef83d31fb509f685a81cd23cd08e60c9822583220a0c4858112843f13dc1294217883a3eb20f5d23f240e08d491041e7832a502c44841d99016208c99f41c383f219ea0d3c3810d5222a40d58191031e096c0cbc1d5047104de20e90ba820b102c0f54037820a00da098d35d0385041e02e821e820b00b411241038062106a07ec72d0035010e0be804281ab002400d40a589421faa010cfc30036457401080a501c614b2054c2f50151014663d887b1a69008602880fd004200f2034c405071a4cd41d18497279e363a028c63500a245bc00d915d00d2038c28c4069814a45b4059861b0882191c8bc4021805e45b200fc4b505120cb43ce8325269a022c03583950042007c0cb80d5096601a2035c289004e0cb43ce808b086a01ac0cb813526ee007205bc85310f221c2028c57b003601442bf80b300a2186c9e4801b22ba45e40288103016e102c9e28104816f110405b81c8820702cc028861b0bc617ac799868f1eae460c158917c80a3006c028812302064572082d177208e098c3134103a2da11648bc9177208e0a546d8835310450146091916d00a245a207fc4bf0262141a075c6170159018e30d81208037010c7e18063008601742b9805d0086006c8b5800d21360a2c8bc84bf03cd030626184bf01d5018e03180431f85018e02182eb22dd011e28d84e68087010c0238b008087011c00d804300ba018c06080ff0b220dec3ec8fe91fb23f9c7f08fe50986026c08c885305c223cc15e88a5081e040c1e883c904821bec31782df0e92199c2d981a70cc5040e02e87891fb103fe06083c5008e010c02e8fd917562e4c2a440c1808e3f6c0608063808e010c0318b8b00c20b0c4298fe70fda3f8a031c0471fb6006c021804701ba041401b80470086006c04189bb0a92018602e8fd8808f006c0218047001a076434780610b222b5c03182e9015a42e2031c01b008e0184021868f15ae16440ec80ff00c612d425f8c5b1612484c91f850b005e10641ef8859112a125c35c923124760e9482f406381fe006c02380430d1e2b5c0ec856924260a8c16192e126f20af4829878901ae018a07fc01b008e0184021868f15ae1644218406180c2076407f809f0862219a07fc0470183006c145804280c3006c021804700b31a3c9a54047801a011c860804703b2010c00d80610b2203047d380ff096a2c2428590b9005e0162060c5431612003486084b504d2214c2944061808607640238061013e03040068fa710cd03fe27f826881831094016800d0b1e42e2030c047001a4304023801b001a020c847849f218d014634780ac808f076400d80430d1e014402380610b22484c43480ac80c3010c02e8047042e01440ec801b115a027c0168061246e163c90940618cf212d462d8b090a161b4409b83e90206218c16f85af0f86018432f929d0842311c3778c4480c34a8c3bd92c6808f01440ec8043003601842a18b09246e011c91840618036010c03084b51612142c028911d01ba3dcc07f905e80c307640289237062e4472028c1d9008612fc02883c50832231442887cf00c212fc189856880c3017410b84bf016a006c2c89371079a027c47c813718a6311c61f82890d7a51542d98c430c961ab44bf942480a309f4028810703b212fc907921520a610843f7829910a225cc3e7806101ae030213ec051020e076400d80430b22027c01684bf04f9041e0ec80b50036010c02e8e4905f612fc08385f92459041e960810707d24542028c1d900a2) (ReplayFast.packedGroup 6 0x9da066c1931216064205bc2830646011204ec25105da064c9fe819080b308544088390808b33846718390807300e402c804505ea1514413404580b21a3c1de84ab008a150c1108b09071a022e0bd83ea808b1a3c022861e810f021c7b840458d1e0ef4254804b0b0e10c4097827100b2023c01c8195008a05dc0c781ab038a05bc178808a808b1a3c1de84a9095604bc047805d013a00fc0b88365008a19dc3b1800703e2198c23581730719011602e84db008902762e0881118c501161b289a300ba2c240af85b90216004c2198044811f09d474740879eea01ac7b6405980b201748878059025e096c34783bd092e00e402e8f6500ae414203dd20700d647fa02cc0590072021c724808f00f644442c7911880b30164043c07b025e096c34783bd092e012c043911a81334454001911c810f447c035911680f700e403d8e49011e021c347934b20a6091482d40878d1e0ef424b812f04b6015c01c8e49075e00f203dc07b0096417403d868f077a012c097825b092e00e4043407b80f61a3c1de8497025e096c03590590d1e0ef424b812f04b601ac01c80571ed901ae392860f00d5021e02b8f7080f704bc12d868f077a125c03d80391ee901ee02b906080d707a418040578826131a029c007006d0116102807b010d00fe0f693dd031d00e60ca8053025e09c413a868f077a12a44a28039008a05bc0f2818f047a015a01cc591025e09c413a840b00721b6c297803f0af1014e0978275016209c412d868f077a12a406e894500960274003806b019a02dc469816f03ca102404c8052819b1a3c1de849700ba10c40669203060e000c8fe406b825e09c413a868f077a01ac36d40cd886203347dd80ad2221027602e812f04b61a3c1de849701ba03bc04e810306260504018812720ae417c1ae902a8283445488e835d211d049e2328339218a156c85e40ef81de040e8fc9051221e42dc018846481df10c407786e506361f246ff8bcf217103be82f902b053e12fc23040cd820600f205bc68f05560bcc12c40b18ae2117204ec12f04e209d434783bd0952012c36d852f05e60c440e588390ca1025681380032039022e27b85b280af017443e80130f7213340af404580ba0bc402b8012807304bc13882750d1e0ef42548945007205bc0f28095031e2ecc43e82310f72057c2e9859d010d00e609782750d1e0ef4254836527ba063c01c93a702821ee49cb861f0416111c3ae8662807306e434783bd0952046c178803f008a012401c87b90a46021a01fc1b905e200fa035c1b909520aac50084cd0f720efc26b4057855616ca028c4111f3500d63148fdc8003015c01a81290002017405b8195209e3d8c8f991eb12ce12840058fd70422027401384390116502c21a8af9019a202c207861d01de079a01ac1470003000402b800b00a200dc00783d3052600d44608c4f1b3e151c32a869480a304a400783048003015c05b805d00160a2c0028179058221ec40582d91fce487c9098f7320be431491d800100a24c3c25a803d079e01aa02bc0b70162049c11481091ec6479c8f58057004e00a47eb910d0d4a001c606827c8453049c05880b723d2413c7b191e723e600ac12291f123ea0c7479991ea824f02dc0588229058e042430e824b05a6049c01382b8824f0b4c002817910f6202c41182d920be0e54902921f1fce36c400f930e82131a2c0848126858f02dc05882291c920b241698029058e0b8e82a9051046a417a163ce4904960b1c17186a5189e001c18b840f05d235dc09b42e9a17617ec86242e386a64472163c2630b8647ec149873a8497480c91d8235243908e6901922f246a0d24913422984720a2c16081791016208c16c82290496113a114c28b242643149028f7304523f9a122c417058e133a11cc0b701620b24047860305d2001ca09824504720b8a164c17910160b6400383948473098c1498497059108a600f8774844b02442a1823901ce51942688112839f06d41d881ce816302dc11491f7209e3d8c1d3813f23de113405887a50f8e066c7eb910d000e42d413e823323d6039c2a18224845302dc22580350676036c11493a2855f3dd40138fe8845308a401380e507e20a547b942298fb20fc406fc2951fcd036e9dc8f70806b02dc0ca80b5052623040738191050606ac06f93fd033a0d841b5880b10120abc3d292fd006a36c4830822920b100d682e8f7101ae036c01a8b1e8677106c208800703e60fc414a90c485c7147485c4245a186480c7b8824524210b1e1f9893c842f098c27740b7816e085c163938f07bd0b1e9c78d61058d085e05b82171ec60334013827b80163f5a066c05d23d6001443d8863019a47dc2e2841523d1085e02e82e30252085c7ba8f3f1ed23dbc7b9827b0d61085e17181290896114c013800b001e085a171c3df041a0b8c01e430585820c1205bc0b706764e3c0a34057800a015a0a3cf6323de051c8f4433b816e04fc7b184030676009c0148fd7221a14ac003838a88073d8c1d3c13f09e647a219dc13f007905de6a18719027902de05b938f02ed0ae62018fd88047486482c92231fc2008c1ff40779eda47fc85f922300ee0ae20bbc37b02ee0ba6145842d000e0e9c0158f651ed20cf47a44177800a218c106837b0676484c1ca8f73240a05dc00383268573001c7f040b786f60ae422580b705a7)) (q (ReplayFast.packedGroup 6 0x834918405380ee014c20e831b001e01e47d6802f068d01e6005805280ef007c02983e905861cd413d405380a601dc03c803f010247ec7ec831b005e31ea040c05300ee020403c803f061a14643e28fdd1fca034427384a104c6086c0618fba810304c482885191f3501e60298079073e3f6401780d880f30204345807926962c2a040c43100f3014c03b851901be0e5a03bc01f23ce02240744053803e014c9ae904f083a1042029c05300ee01e401f83ac80f3014c03b803f000e04dc11a841d218901de0298059000e01dc1cf82fa80ef1a2c9a58b0b083a430401e8539006212d4a00908e808f1f3c023405980a6001c2188057861a0c6c20e92fd1e1a4f948624053803e47bc8f381190f9e001c85a8047829247d201fc343073d00e600f800080473d94014910e803f008c041801e8047012c02b8195003e00fc7788b0b007201340298023008e01649099053242203cc8fc405996160342023d11d223640cc332877e80470134346808f0046011c022816e80af007c01f8ef1161600e4904921b243e0b0c429804d00a647ec28c87ed0d6a3f72029d3a905fe01149b54023809a3bc49de82f5056e0d3401180b700b2014c088402386ca4ef41a6804d0d1a046c142812b0a7e008a029c5330047008c0b88d0f078101160e2818f04760cca01fc04b003e00fc57e8039008a2c2c02982a3113601dc909920f241a484490581b500ad01de58582a311360c6c63d8dab0062064488d911522321c9c88e40578cd25042029d20924321dbc889404785e60aac9b740459de2007a01fc04720a6011c098803f008a0b0c1d09032808f007c0238045007e096c0299111063600f43e48de709ce12840784053808a00fc12d803d0062446c2508098807f007c9de8289007e04c402b403f803e011c01f804504e2007c9de828904120b0c0d581b510f2063c9138d3503c60794285834d050900fe01f801f008e107a01fc01f277a0a2401f920b036a0824023cef1161500fe00f8195007e007c9de8289008a011c585805300af0dd482b4053807a0a2c015814f1eca10bc7b54047803e4ef413881950c3202a43ad82b7016a053c145871500ed011601c9209008a00e40ba876d22250116022803902ea014c005800f241200e400f825b0d1a3ba4023811b022e415422f90ba808f007c9de828905ea09c413a803903ca05bc0c781ab047a0674027880b07e63a0443080470a16254408a4053803e065401fd3bd04e209d401f83650bf9011601c8175008a47ea023cee907b9011690e9217039e487a011c5cf077e0d5200fc04b0072007c023840503de040c6c79335281e13f4a339432803f007c023802320ba4184215905120b2069c2124023803e008c02b804500a6481c91c800b055e0ff202bc01f0046480c91792350016036c1fe4045813a007c011845309420114029c4531eda47fc00582271fc10116035825b00f1007e00f802308a6027482e906120b2416c0d3810a803f0274011804700a6011424b84a1071e48f47b892350756007c246851f1fca2fbc20d4045808e0274029825b0046021c02b801f014e48cc91c80ef218e0ff400382ae803f0e4c01c8195223608e491a80450026036c7f28139003e0872029c393032a064406681930356020412980070512014c6c840a7810e01ac91680ef217e001c0e18fe0813b00e490c8039013a47ec011921b243a48840d38422813b00e401192210072415490d921d2432069c7ee8007217607fc90f4023808e1f6c011405380a617641e540539ee610e47f34023814e011c31b802320c210ac82c905f0c1e09b2011c047025202dc053819501fe001c0878023013a014c01e410f81420fe407287d9004e0c740674023800e02dc01c830d058600f499182af01b634d4250850b07ee033412d808700f601ac21c802281ff011c05380ff01420fe40f9829f097a220207fc129032a004c30d81d3087e142c44581ab09ce08242fa923a814f00e4023921f0c6e029c7b4921d2442065490c8795016e11340e7819b242e444c04e80ff217502069fe890b06c20dac15b825280f306440d580cd043d011613a804500f202040f782ef070e343c2ff408184e209d42f081030236043c0b78081038a0fac2b382ee82070f94708838d27360e4207dc675038a1a8a052d33512ce1014a07939b00163c9203cc0b7072201e4278853d021e05540a98012813b001c56b861b013a07bc089810d07c214f40a8888b038a10da026c271038e0642023c04b009a00e402391f9014a10c407d800f135e4ea485c8215061206ac15840fb808e01348fc8431241606d400782bc814b011c02691f907be181a023c047014a00e408f843101f6003c1dd89af27520d5424b821507e60c24a0d81ab081e0a6428d8ce726a20f5a07dc0fb20ba418482b90590a361c9408c8375048222a414482df04a6096c9f7905e81f7040c01e802f01f5040e005851b051e00bc081411f808e02941ef828f0e2a48ca023c0a5009a4c148289207008e480a052c039009a47ec910921900721134005811e809b012c0268431014a414c90884a11212484a052c04d0862029428c810b839a0142052c04d0862029400382eb0a36121c081c4e71fc902960268431113e430c05290c6809b00e490c9221086201342268fdd0fa2001c85d803920aa052490f40ef8942) (q (ReplayFast.packedGroup 6 0x44101839f035204c425f834081c3184458584311ac23ccc91781752462038c308841908ce0a5c054c00d217d027630584311616015401980e101d20bdc05480890c223ccc0ba9231013a038a054c01b0d1a356c6b3808f01520bd431080b881c30384074c027161610c47998175242603e4071c011073d03860a18089161610c43088d611e6648bc90c81d726b9037e218800101bd0106000804081bf005c091405fa632017a06cc02d00521f643f180e4807f10e43ff80010882060c24d905904d6097c917803f027d034e34584af092103460b68263209503368dd860f2365030e1b391ac817f1d6429340b7a36a18348d940ab95ae1f6c0e088350322296407d81ec814f03548ae40a5814e0294000802122f60c3499180ab22de50dc25d8640815700040528021208e0dec8bb83f105261902053c017000202940538e6907261b9c0598637004201548bc82950392059c10482a325ae07f496640a78002005c01086e90016017a052c0010bd2005c071409d83ee12e42708776813748fc04b90610362017491082130ad5026617f89590cfe0dcc16286e2812f0004049c00b0041021e000904680f71a9487e40778a3600ac4da4075887614f468d406f8972185c2804067862a064202fc00122d6005c903405b805e46b202cc1b30a05015e27593070071011e20293a8807f16b42ae849a807306cc42f82da803f09ac035401d84b6016a000c001003a00e402c801e807702846b08222803f007c000801d0072025c01d803f008e0d849e98303080a4cd4a0787db0a5e12c40f584451cc24e9c1d5830f0aaa168c207824700ae48148ff920106623f6202bc01d0a7a000401c803f008e055c1b293d3064a214442a885325fa3c340ec93e5218a0a14069401f803e025c8f391eb003e007401c9335281e125c1d5855323e900ee00f8001003a00e401f8195008e0c0c2029335281e00ec29784b1061e017c21e81591b1e06041c4870f000e0ad403a8356807f007c01f922923da0a5402b91fd07920e5a02bc001003a00fc00f91ed24520a541cb860b184a0f1c2219216807f007401c803f073201463ed8452807f00740008039007e0144005803f803a00e401f940f0fb6015c1d583a92462481491b812d1fcd015e01f83a9007e025c82f9205000e015a01fc001003a00e400f91ef281e1f6c01f8051075647c47eb88cd23cd00fe0058039003a000499a84b10076017c6c7850b003e198424b83690fb61de401f4059801601462029335281e259c25883a3061e1554038403f803e01ec92c401d803a414c00e905900b20074308807700ba00fc4d7800f2752002c24b83f320aa40ac7cd905f00ce00bc1c18dd4807f01dc3088059003a000401f8d6120ae416c0da84fb083a014201fc37d0c22418420e806f082200fa03bc059003a025c1714059803a007c827401d803a016400080771ac22c2c1d44077803a0a542188396803b00749094059803a016201fc02f11fd007601c8077003a00fc000809301323584017805d0002003c00580871f5a3ba40c8822b1fcd0266017805d135e002c24b8ee91fd2339c43d83831fcd024e00086070d0a4e1c06c4087876e26bc356895880ef007c01f83e9003e00fc0058077007e00749d483f3135e125c1a3887b10c60f6c2079317096a017400f848523d5007601f809b003a00bc0058fde803b026c018802f0072026401f800f003a431404390be803b007c0ca82b5036a00cc000829301ae067407688c11016078c1db94190f4a1f449cb80e1003a333c8ee80bf16be0ecc2c6822d0125026e04c803f001e027204cc03f001e007c01f805d23d647b48fa8589216900fe01f91f90132026c01f832e8137026401f808107e9026601f8059803e47a202bd21f067a4312023d3d303ca0f440c981c510fd00fe023803f073e0e6a01fc047012e00fc02b8519064d015e0038056808f026402c80010d0a4d2c00f91f1082e09146fc802f221a3f5c00390b50d8247ac5dd804710a1016602c809b260a0b0c39a8fd88137026c04b80a508620bac0538487064d029e774803c814b026c04b8451046a0cf4304409d858218b204dc099012e007c04d91f71fae121c8f5409b812e007c8fb91eb000e146c85a83350b69026600f91e6812f0dec00040878c220dda03dd25b24860d2492b405b892e01aa029c5430442123a000c05b00a6007c000805d0149016e029801f00b6414400090590132416c37b8853012e016c029807b1c92418203dc05b003e417402980010132416c82c8083034e3e6a02dc053003e00041cc805b00a6007c04e80010132114c1259335092e098c03d82c310a6025a02dc099003e014c04e80010122102c0418405266a503c04384970756016c9179203246a3f94096922680b7114c180889506362094131807b04921a8402d809b0e4a233491c409d803e479c04c91f10072007c02991ef0dee214c1a491ed012e024420580830a5e1014038409980a6007c3ed8000812f1014a0781ef0756040c080408381064cd2043c52f00e1020e254840b0122101402f8d8f012e02aa03ccdf9221901de0178fd680a7007c02991e9046e484482980792412128403b803f24264b3c31d407780ee484203cc079010310c47998b0a80f3007c02991e92422414c03bc3f1052a484a029c07900ee014c3088b93005e) (ReplayFast.packedGroup 6 0x14bc33f8181940a18020bdc05d23cd021e0439044805b00b402f4177a5c203320a7c06b236d03fe17c80ec815b412c8d7825f2372057c854805d2356001c07780ff1f9e46b434580ac823731e405f942b030d03fe07791ad237603fc87e94150a42090408b40ffa09603bc8d691b900ba46ac07f811786f646da07fc1190e4a1134131811b020622a447988530d3a053c16f86bd118a03fc7908fce81df01748d5800706f646dc7e7810901de46ec8d4812701e2209406890fd081607743c440ef800e016402e91ab024e214c08b80ef21f9045e02e91ab00a6018c25a8269236903be02e91ab01e2001c3ea8058807f0dec3478109235a02b401f40af801603ba029c053054d00ee08b86551e2202ba01cc03b0071015e01d805682eb00ec2794173807615820b8c03b0a0105b601d864682cf00ec28c40ad807602b20afc03b0af9056601d861282af00ec2d5415580760f620a9c03b0925054601d82da829f00ec2764147807606820a1c03b059d050601d81d0827f00ec10740038076000a09cc03b04d904de01d848a826300ec26e412d80760a32095c03b0add049e01d84c2824700ec214412180761bf208fc03b0819046e01d83f0822700ec44f41118076139a087c03b02cd043601d86c4821700ec186410580760b82081c03b0435040601d863081ff00ec37d40fd8076190a07dc03b0431019e24b838f0756096c34b806681f31f1c04a40f38076158a078c03b063503be7e78027804e017a00ec68f025e00741de40ed8226077c08640e980761b92072c03b0331038601d8208817b00ec05e40d98cae3f5a05ac03b0a5900660088fd901b2006c00c80b5287a038205ac0111fb2036c06c40198076006c06c80b505aa00447ec84d901b63e8c80b80e101ae130c25f80fd03822aac5a1885300320e72071c5cf0dc631aa070d00f202e030601d80c081b700ec0e640d9801a00ec0088fd900363ecc7db84b901b206440e081fa81b300ec13c8fe50efe3e62067c03b0a125042066c03b0545007e250801e817f4c1c05bc03b0601025601d82c280c301647eb806100421d54400801b1f9e01640d8818506f62c12030c09500c23fa401d8301112a1efc3ce80011f9e00347d68f9b04c6065c119409586f63f9202cc059012a3f3a02cc0590d1e006c156837b0382178c19980b718d611e4a1e866d031e09d418f93e8816f3bfc43286e2812b00ec3478001068a008202cc03b012a3f3c000802106f63f7c7cd80591fc9025601d801b025e1a3c1de849704b60dec7f28061012a01ac180901b112a1efc71c8fa91bfe00347db40ab852e1f32051c03b053502861bd840b0449020601d8548807b00ec9ab803c80c30204030408580761db2040cf331fc6020401d8417058614e44298861096a3234a0083ab071a0fcc5d589c4810339247ed407b8002005c010405f807600f2028c009051500fe0038fce80770204051812900a200ec02f91aa80770144051808100f6033400087db088203940d8803b0156009c01f403b80a201ec0668001088206c415d808101462b5c01d868f016e0214050403b814602040e9850b00a201ec0668001088206c415d8795000e1e0c0f983f9042600ea03dc0510146020402087db1eba3ccc8d791b901f20774014807b1f9d02de0288081027e01048d440ab80a202043ec80411f9d0146028808101460024055801a81470144040845301463924305808108a600445e085db01aa07042f1868d181a088c006881d03222edc412825b1cc5028e04080b708a5014602880bf1782004405f808100a2028c05bc041016d02fe04080510146182c31b812923fa236490180bf240a10ac7248ef123f6479c3268895065902fe0948041235600247ec80270fb63d92051c08108a604a406740518102182c0518453080201440668001036a110415d80bf01b230b4050808d0ab604fc3fc812128ae1e541fc84b90d12169a05fc051019a165c0504051801a07cc05f87950102114c0048051020a00dc05084bf080d02fe1d880810012014407287d9004e1edc13f40a38102010405f80a3018700348d84037801200da051c0bf001a0ec4061808100821ba4051860b236646bc30691b511b246dc77891a9237212e49ef86cd10962144449932311b64cbc242848918721b0c24e84990522161479640c39c92020205fc0811c92020402080bf2362485c0048fdf073248a412b8f6a817f02fc06190bb09724312061c4bb097e487a05fc3b10c16236431580bf23d642ec90e8427243d02fe040862b018602fc73992e10082036c85480091f5a1aac1cc8f4881b70ec43db808107622fbc28581d31962155c31b860b0102142c1f78e7310a2236c42588930762236437480a3073213c406d84df01be1b3461c829d01d21b0c2f791ef0b0a19ac79640df845e3f9a061ce7310a2236c3e783b10dd202043058bb70bb630345f7850b057e3c6c1f7840f080a17442f180270052088c14b84670d92115c0d787991e5e1d3c194409d82fa0352040c09d010200245c9409d81be030a040c08101c502266e3888307a102060708055003602740a18f672426022458584310c16003446c90b924220a5c040817508ce03b4207936681db0dbc12d80ef026103a61d8842681c32c2c02a801b0862184401780e101120ab40068dcb26e248c485f888502de)))) (q (q (ReplayFast.packedGroup 6 0xadc0ad880705a20654026809107aa014c2a1808b0c090136374833e80530dec05491b700660054059868f209606fc63c80dd000e46b40758058802b02a400a80bb00020dec8db91b3003a46ec2c8802900bd005601c80bb000202a4097904b04ea093412d868f077a125c026837b236e1a9c00a828900661b6c29782ab069e033c8dd806b215a476c25f824f23b1033e0e5871a819702b48d440bb815200cc05680d0815300e4054837b017502a605480d4817703540e080e30336063416583330176073c33f40bb8666073430240a9807202760e0804b01c6063a046c0fb0b665154042c0d504e20572019c08d007200cc04e805d1c9247e42c88085221d027607380d480670174046803300ba481c8ff809d00960074901409d81aa023602e91ab000245ac046837f02f500e602e803906f624648ff920123fa480c04e91ab00020ee48b59051260e2fe204ec37b00ba480c8ff92050d9a0ee40678893035617bc1d580d5031e16841c6408d80020174902808d22d501ee0b3806080cf1a3c1de84ab0196272a01cc039016600040bc806700f63f9c00491b880f705e401c80b300ce000403d91b300123f8203dc179007202cc033800100f646d40048fe280f702dc449837b0cd201ec1d885ef0d9a00247f2407b8cd202dc4498001022e1b341d885ee80cf000403391b3236a01ec8dc406780ce48dc210812a80cf02544298067245a1fbc054406782ce02dc44a889306f601ec91a920f0d9a392491c872527de019c34d407b820a22dc05b8893084223340b5866901fa0eac35d838d0be20fcc0d593e1069500e60bc809d00f6045c0d9837b246a48bc334812d1fca01048f9868f007101ee0d1815100f63f3c8d98669017606648dd8725016e233445888950bda05fc08041999c9246b402d858e817706f4825407b836602ec03d8fe903920664210835881771aa405d41a3a36a06cc0de905a830b06f405b81bb20b105460038023016e1a44983815106be46ca0a8c1b302a2061414484a7024505e60bc81a3016601048f6868f00120dc48d841a3800200248d84179a44a3f7c9118095119a05ac0b383ab096a482c029940f02f24452021c0431f9d068605291ac833300041c24197804642d20cac36306d60bf46c9416186f606520afd203037a41420adc5d315ba041a0acc2f103a1023602e808d20a1052e9cc81b8806700cc8f3413580ba414408492028247413c8f98109836206f207dc03302f5032e02e80ca81e70a1c12a40e580ba008c07b40d1800246a2062c023235100de01b805e817706f47cd40ad817602cc056837b18fa2ea405b40ad817602cc019847f015902ee000803304860dec8db80410902071c08480a12376412c0d090fc8083001c0114033801a008e05d80410046035401980d1052e12fc0af825b06de06440d281a301e2056407d87d30e920b7c062813506ad0346121804101aa00cc00480711fce017c051c02f2425014614b80d50382064412d92cb103e4b8446a8050810306bc0c7819114b204f49ce83652665014614b8592806700cc020803700a2090c02080a101a900ce040802380ba008c7b282430066028c020800900e302842028091071a01c423d846d0712363a064c3c30b8211b40a540ab86f600aa051c04100fb017c02e91f9001200bc7ec403380fa15ea015c0e31069008e011805f00ba00ac0ad4023804600cc02e819723f1008e02e807d22d600cc121837b0142480c0118161042e414203ec09d008302ec0518293008201f402e819880fb00042bd4041814602ac05d829300020dec020854301ca0342020c37b00820a4c000807d247a03cc8bd407d80820a4c03e80c881a300840e980b281930004064917a80fb048c03e40c98002048c87b40a3834e0324051915c815b02b48d940a398f2028c1308116819302ac06891b50192075c8dd40c98156090c1bd91b7014246cc06490fc81a302ac121837b236e392405091b3070246ec87e92fd01a1075e30d9320834f02ac02e8083002502ae055805d23560174000916b275a02ea0ccc1a720a102ae1bd80bb033200048db904b04c6035c8dc84bf0155066612181d703b246dc0cc91b883b30a4c1218143014902ee0ec90b903be090c72490c7017642a406a80a107c6423c172837b2186085c81540bb800202ec01041df801242a400080bb213507660ef81d9000242a40b380091f59077e12180d521520f1405d81d683b3017485b40e79e66039a0ebc05d22ba02948b5403981e2200401c41d1855209620e6c4790cfd03de864924b24a6030492040e3839a070419980f701c64fa20e7c5cf0dc507360c08a0501ee31aa030c0611fdd06fe05f8d48830306fc0c041c980f622ca00ac37b0029071e00091ac8033016400c41c580aa00820e1c1672359043e01081d30ae501f603e810e82470b94091403581e200d400241bd84de02da0dcca81016d0296000916d014a45a20dac001235505e697481788207000400b80b281930b941f38103019106be1b9836b03da33520d3c25f021d0686172810282c70a540874029a1fa00a47ae413383ba017a076c00122d102e60068009017203b40b185bd026506761ef805e833706f428b4199852e03ca001d2472492000c9224197a676017a0cac001050d064e0b38fce81cf0dec41a81c10322296407393ff0502) (q (ReplayFast.packedGroup 6 0xa84416882b106620f41738120805f05f406a8023002e0e4c005803b005e418482b8f9b03660254354842b0e6a414a017c00b02fa0354011802f021606c4991813700be01a406c402f8076002c0be80d5004600bc7ef81b3037a3f943448036805f017c0be80d5004600bc0d8817d01aa008c0de810b01c206e4991828904b601a454592108077002c0be80d50046005c04d8047135e003c24b805f021a1fac85c8fdb097a028a01cc17d01aa0dc4011403782fa035401180571fbd00ce0be80d50282008a018c17d01aa008c79f813f20b100ae0be80d500463d8c09f91ee8047008c8d940298252259c04c4023800646bc0148027006246d401191ad082e00ac09890a88057008c8d68029004e059c01940238006008c01891b50052009c8d7940f075608fc466802a8067001c0214023800600c48da8029004e46bc63c811b2352008c9c791bb017e042c0c388db04b62a2c14481452371008e63c80228063000c0148027235e025401891ad0c3619148dc4031800646bc014802702ce044c015c043000e42a2014c029015e3d72014c00300163f3c8d7809510f201a439a91ac804f009c06a80312355006e0e08a5900960ab4015801b07a1009e0138001235647e400480b51fb1009e0148f65000246ac00480271fb100a6014800123560024044800d20a20d9485b80d7080a503c33e872f009e03e401d4029800647ec90281b50052003432c810c8053125c3198009266a00a2018c00122d606c4018814b23cd00c6000916b036205040af4029a7a2017a00ec18f03221f6c09e401b855203544b682070051005682a80038006007400a80f110024bea00ac0390066005400d803100bd00ce347800306e2007200ac033003a076c02f80390006007400a837f006e102c32b40158072006c00a8f6300c60a2a01cc0370006007400a81b100be00bc0a381b920a6110c63e4037803a000c00d8059035a3f5a019c05d23fe006c7f0803306f648ba019c003002a02d490680f1006647bc0318165222d00ce001801d04c2058c91840038006005402e91ab006646b456b80ef0d1e0312019c0030036064a00ec01b0042000c00d80011f9e01748d581c3002a0004001801d21fa018c050401d8002006c001803c8037006c00e8001006e00e47aa803f1c9200cc237403f803a000400d80391eaa05d48b64039803a0dec020837f024500de00e800122e6007400d8f6d06f648bc0d8818480670cac00a401d8036000c00e915d18f20dec011c04d236d00760208003003a04bc8d4401d802a3ccc001801d09460ef200ec37b0006125c8d980032376096c0a7401b803a000c00d80412351006e0198691003a001c011801a80670074003802306f647ca00ec007002a0dec0018033000246dc01b801d1de246ea01bc003236500ce0418003006646b4347837b236e000c00a915d23660464454934b077a46ec8258497074900ce1bd803300060dfc8bc8087213603d4093403380ba04d48b5401b824603b2001c0d5003607040014031836e3f5a00dc0151e66003400d802300ba479c00d837b004600c48fa8023006e00cc06090d0806f008c8f64033804602dc44a86cd0182433486981710e4a12d40b4869a8063006c28580310012003401180e5006605cc030403380fa00c62a1853506f2005430d83ed0f56031a001c191001a00cc2f0801b01aa0dec00a8f330012096c02e8031006e000c24b838f07224f5c06484730b7e0d6c06340378066178400a8009003603541bd80370b9601d42a1814d0646195466a8280806f006c06a800900e200da018c009003603541bd93ff106a04f40388031011a006c00a8f3301aa00c441a8039092e0e44190800912da081c1bd93ff027a012407f8197004601fc16b8c6b075601e419c92e1094a47d201cc0151e66096c011837b003647bc8fb806b23e500ce00d80d506f60054018800904b6178c56b83bd092e0034001896d106a081c327818100fd000e011805d01ee01ec001403180360dec00682b280371a3c00d82a9054a00c406a808f034a00cc12683d1017100ce01980d480630354018803380360aa4152818b0b5d00c600a868f15ae005400d82a9054a09d40b7800d07f609e40228ef10d1e0ef41e884ab0062019a00dc015001a1a3c00485b328aa0c6400d827102ba00a41b2937102b2081c05881a903122b5c5d080670b9200c62e0854f020d00a6004801b110a2e5c0b740158072005401485b328aa0214014868f002a00cc018803f277a040c8d6805300e643f2029c033007e040c8da403f86f6005401494550d1e00cc029827101660dc48dd91b7007e46ca029c029002a1a3c18c945502c20a1c8dd91b7003a46ca018c03300620004059837f005100fe00a802928aa096c2d982df0d1e01aca048240806300a406e91b31c9246ec01980291eba0dec8db801d033e412c0df80b2805300a401c8033015a46a405580d4805300cc056803f01d9005601980ad002a02cc0148031007f0dec0914031805200cc05480ca80530dec0198015016602a4347803106fe00a2018c36106c60aac0794029806602a401491bb007e02a401c8029237639248d680150b22027c1bd91b7006214bc06985f7056e0dcc40393f4806300c40198015016602a463c85130152412a026c0bf1a92412a014c0290dd200e434780a91346) (ReplayFast.packedGroup 5 0x71400081328017002c00a81c50002006c00ec05b00bd006e0058015038a012c00d8029004d006e00a81c50002012c8db802d21fa0b348dd91b3089a214c825811100be142c09281dc8017002c00d80150275002e00a801b014e00848ba800b1de2411c013917b22f212e400e916d286e21cc9bc80070292426a00ec015208e043c30d8afb0a1604448bb401b80023f3c00580270002006600380db2151005e00b8009003a006c00c8fd6803700740088027001a006c8f890b504ba054c8f4401b81aa070452c818f055a012c00d804503d9007606a81c10022009c004800d0486007c02890c11f5a4d942a5801d2171007e00690c50022036c0134017803e005a011c011004d007e06a81c10022063c0068009004e075400f805103c22c041f9854b040242e42028f48803f035400880270012003400f8b01216a132c0258851264600da00fc0d5038200240068637013a035400880271fae13942a5849723d20e442028080802f00440068009004e005c86284bb003e3f5c0bb8268803f0354008802700120064025801b20be08bc139923a802f003431b90c501aa07040c8825b0022009c004818f0976388c2c18c7703020eac5f78bb50a16214497e92cb04920a2416f896d00fe0d4408a905f1fce11c488e4015802e00c40be80d5004600540d881370055005e01a8017003e259c09480330131007e00b80150339005e00f817d01aa008c00b8027004a005401784b900723dd41858f6680730094013817d01aa008c01784b9002e00e49198077241900e60be80d5027e008a017c025002a05f406a8023002e48fc7b99231076a484a00fc17d01aa008c0138025002a007c30d8afb021603a40ab9323006e05b400380de803f05f406a8023002a007c7b7813f2459007e0be80d50046009400a801700723cfc7ba8f6d003e00ba01cc02502fa03540118027006206c409f806d24623f8410983fe806300540184037a18a430c75a902a806b05f406a8023006a415c01c86890212489a01ac17d01aa008c0d9801501e2200401a8f3f0306416201ac17d01aa008c00a81b3037209ac078880100663dc40c1922e805f05047b840258006005401a800302fa03540178022802b000c0be80d50046009400a81b10286051c0de81b9051247ac23e921c8027011c009402f802a001c85d81b106da06f48f58141243900960be80d5004606c40be80d5004600bc0138025007602f401e8167006e07e482987db20b500f601780270272036c231403b82fa0354011802f004e04e400b923e806f04dc0be80d50046041406680bd01c2017c0dc811f11e24b8419b81f500ca099c13281311c86))) (q (ReplayFast.packedGroup 3 0x1400683d28027003c013800d02ce036c7d640118016001c000800f004e002400c4007801e009c2f2801501aa029c2b980071de204748bd806f22f1003e00a8093001e00440009390801f0044000801d025246cc8da845b10f201a4099400b802a002c8b880012362008c00780db2179003e00a91710002030a005c0170016003c00980071f9e001c00c8026800f009c00a800101da02940109047021e142c00382dd2135004e00a80972721003e005801500aa0714000801b004e02bc0078f5d002646b402d8154803700540e280012366006c00a802502ce0682012c015038a00043ed940f003f0f348da401b802a) (q (ReplayFast.packedGroup 2 0x3f72005c003000a00548b78001235e00247ee9219000e009c0b39209281e1f6c1d588cd2435001e0018005002a45bc000854c800b002c0078027000e000400880051f9e070c0078027000e00140008fcf02660004a0787db003e46ca002c013001e009c06d80f1000a00347d690b9025610843ed90c0800b) (ReplayFast.packedGroup 0 0x1800500163da404a8007004e000c002801522de00048d784490012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37893 : (runProg 6 (evenMask 217) (s37893,get4 s37893 0) p37893).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 12] [15] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h4 h9 h21 h50 h51 h57 h67 h74 h85 h98 h114 h115 h118 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u4 Z141 4)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37893 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3496,Z7144,(R u1 Z13 1)⟩,⟨Z1180,Z4397,(R (R Z7656 u21 21) u85 85),Z1180⟩,⟨Z1954,Z5223,Z1954,Z1954⟩,⟨(R (R Z2676 u114 114) u115 115),Z6158,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨(R u67 Z344 67),Z3715,(R Z7269 u74 74),(R u67 Z344 67)⟩,⟨(R Z1356 u74 74),Z4693,Z7791,(R Z1356 u74 74)⟩,⟨Z2084,Z5394,Z2084,Z2084⟩,⟨Z2891,(R (R Z6404 u21 21) u85 85),Z2891,Z2891⟩⟩,⟨⟨(R Z643 u9 9),Z3880,Z7415,(R Z643 u9 9)⟩,⟨(R Z1518 u85 85),Z4846,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u112 Z2281 112),Z5629,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3132,Z6616,Z3132,Z3132⟩⟩,⟨⟨(R Z905 u50 50),Z4119,(R Z7520 u123 123),(R Z905 u50 50)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5062,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2402 48),Z5849,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3321,Z7005,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 (R (R Z164 u2 2) u3 3) 4),Z3559,(R Z7166 u118 118),(R u4 (R (R Z164 u2 2) u3 3) 4)⟩,⟨(R u32 Z1210 32),Z4499,(R (R Z7672 u21 21) u85 85),(R u32 Z1210 32)⟩,⟨Z1996,Z5257,Z1996,Z1996⟩,⟨Z2736,(R Z6208 u74 74),Z2736,Z2736⟩⟩,⟨⟨(R Z404 u68 68),Z3769,Z7313,(R Z404 u68 68)⟩,⟨Z1383,Z4735,Z7816,Z1383⟩,⟨Z2146,Z5438,Z2146,Z2146⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6461 u21 21) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z692,Z3993,Z7435,Z692⟩,⟨(R u96 Z1556 96),Z4910,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2315,Z5702,Z2315,Z2315⟩,⟨Z3157,(R Z6680 u118 118),Z3157,Z3157⟩⟩,⟨⟨Z967,Z4187,(R (R Z7559 u118 118) u123 123),Z967⟩,⟨Z1796,Z5097,Z1796,Z1796⟩,⟨(R u112 Z2434 112),Z5872,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3353,(R Z7045 u74 74),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3616,(R (R Z7200 u74 74) u123 123),(R Z269 u2 2)⟩,⟨(R u96 Z1247 96),Z4557,Z7697,(R u96 Z1247 96)⟩,⟨Z2020,Z5287,Z2020,Z2020⟩,⟨Z2807,Z6270,Z2807,Z2807⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3828,(R (R Z7339 u21 21) u85 85),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1424 32),Z4763,(R Z7845 u118 118),(R u32 Z1424 32)⟩,⟨Z2212,Z5473,Z2212,Z2212⟩,⟨Z3018,(R (R Z6480 u21 21) u85 85),Z3018,Z3018⟩⟩,⟨⟨Z740,Z4037,Z7468,Z740⟩,⟨(R u32 Z1582 32),Z4940,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2338,Z5745,Z2338,Z2338⟩,⟨(R Z3206 u118 118),(R Z6908 u74 74),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z1019,Z4245,(R Z7583 u118 118),Z1019⟩,⟨(R u98 Z1858 98),Z5145,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u112 Z2474 112),(R (R Z6056 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3413,Z7082,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z314,Z3668,(R (R (R Z7237 u21 21) u74 74) u85 85),Z314⟩,⟨Z1316,Z4631,Z7729,Z1316⟩,⟨(R u48 Z2044 48),Z5336,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2836 u115 115),(R Z6344 u123 123),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z3858,(R Z7372 u118 118),(R (R Z613 u68 68) u74 74)⟩,⟨Z1473,Z4800,Z1473,Z1473⟩,⟨(R u48 Z2243 48),Z5540,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3100 u123 123),Z6522,(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨Z774,Z4075,Z7493,Z774⟩,⟨(R u96 Z1643 96),Z4999,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2360 48),Z5810,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3259 u123 123),Z6963,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z1121,Z4327,Z7629,Z1121⟩,⟨Z1899,Z5189,Z1899,Z1899⟩,⟨(R u113 Z2515 113),(R (R Z6121 u21 21) u85 85),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3452,(R (R (R Z7113 u21 21) u85 85) u118 118),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3503,Z7149,(R u67 (R u65 Z126 65) 67)⟩,⟨Z1193,Z4411,(R (R Z7660 u21 21) u85 85),Z1193⟩,⟨(R u98 Z1963 98),Z5230,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R Z2680 u114 114),(R Z6173 u74 74),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z353,Z3739,(R (R Z7281 u74 74) u123 123),Z353⟩,⟨Z1360,Z4711,(R Z7801 u123 123),Z1360⟩,⟨(R (R Z2109 u9 9) u57 57),Z5414,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R u113 Z2928 113),Z6426,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z654,Z3884,(R Z7421 u123 123),Z654⟩,⟨(R u32 Z1522 32),Z4865,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2292,Z5662,Z2292,Z2292⟩,⟨Z3138,Z6632,Z3138,Z3138⟩⟩,⟨⟨Z920,Z4139,Z7539,Z920⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5066,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u48 Z2406 48),Z5857,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3325,Z7012,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3566,(R Z7175 u74 74),(R u1 Z199 1)⟩,⟨(R u32 Z1218 32),Z4509,(R (R (R Z7676 u21 21) u85 85) u123 123),(R u32 Z1218 32)⟩,⟨Z2004,Z5261,Z2004,Z2004⟩,⟨Z2749,(R Z6222 u74 74),Z2749,Z2749⟩⟩,⟨⟨Z475,Z3793,(R (R Z7320 u21 21) u85 85),Z475⟩,⟨Z1397,Z4743,Z7820,Z1397⟩,⟨(R u98 Z2164 98),Z5442,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2984,(R (R Z6465 u21 21) u85 85),Z2984,Z2984⟩⟩,⟨⟨Z705,Z4007,Z7441,Z705⟩,⟨(R u96 Z1560 96),Z4921,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2319,Z5707,Z2319,Z2319⟩,⟨Z3167,Z6698,Z3167,Z3167⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4199,(R (R Z7567 u21 21) u85 85),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1812 u97 97) u115 115),Z5116,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2453,(R Z5934 u118 118),Z2453,Z2453⟩,⟨Z3372,(R (R Z7051 u74 74) u123 123),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z293,Z3620,(R Z7207 u74 74),Z293⟩,⟨(R (R Z1279 u9 9) u57 57),Z4575,(R Z7703 u123 123),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2024,Z5293,Z2024,Z2024⟩,⟨(R Z2813 u51 51),(R Z6288 u123 123),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z545,Z3832,Z7345,Z545⟩,⟨(R u32 Z1432 32),Z4772,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2219,Z5499,Z2219,Z2219⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z6485 u21 21) u85 85) u123 123),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z747,Z4045,Z7473,Z747⟩,⟨(R u96 Z1602 96),Z4957,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2342,Z5749,Z2342,Z2342⟩,⟨Z3211,(R (R Z6920 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨(R Z1036 u68 68),Z4255,Z7606,(R Z1036 u68 68)⟩,⟨Z1875,Z5157,Z1875,Z1875⟩,⟨(R u112 Z2478 112),(R Z6082 u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3420,(R Z7090 u118 118),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z3677,(R Z7257 u74 74),(R Z321 u3 3)⟩,⟨Z1326,Z4643,(R Z7771 u118 118),Z1326⟩,⟨(R u48 Z2050 48),Z5357,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2841,(R (R Z6355 u21 21) u85 85),Z2841,Z2841⟩⟩,⟨⟨Z618,Z3863,Z7376,Z618⟩,⟨(R Z1488 u21 21),Z4807,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u48 Z2253 48),Z5558,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3105,Z6572,Z3105,Z3105⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4091,(R (R Z7501 u21 21) u85 85),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1647 96),Z5028,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2364 48),Z5816,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3264,(R (R Z6975 u21 21) u85 85),Z3264,Z3264⟩⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z4339,(R (R Z7635 u21 21) u85 85),(R (R Z1143 u85 85) u118 118)⟩,⟨(R Z1918 u97 97),Z5197,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2646,Z6126,Z2646,Z2646⟩,⟨Z3458,(R (R Z7117 u21 21) u85 85),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3528,(R Z7153 u118 118),(R u67 (R u65 Z130 65) 67)⟩,⟨(R Z1197 u85 85),Z4427,(R (R Z7664 u21 21) u85 85),(R Z1197 u85 85)⟩,⟨Z1978,Z5241,Z1978,Z1978⟩,⟨(R u49 Z2687 49),(R Z6180 u74 74),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u4 Z366 4),Z3759,Z7296,(R u4 Z366 4)⟩,⟨Z1373,Z4719,Z7805,Z1373⟩,⟨(R (R Z2133 u73 73) u97 97),Z5423,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2946,(R Z6444 u123 123),Z2946,Z2946⟩⟩,⟨⟨(R Z668 u69 69),Z3975,(R (R Z7426 u21 21) u85 85),(R Z668 u69 69)⟩,⟨(R u32 Z1532 32),Z4877,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2306,Z5679,Z2306,Z2306⟩,⟨Z3147,(R Z6648 u123 123),Z3147,Z3147⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4163,Z7543,(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5070,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2410 48),Z5862,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3331,(R Z7017 u118 118),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3589,(R (R Z7186 u74 74) u123 123),(R u1 Z212 1)⟩,⟨(R u96 Z1232 96),Z4529,(R (R (R (R Z7680 u21 21) u85 85) u118 118) u123 123),(R u96 Z1232 96)⟩,⟨Z2010,Z5265,Z2010,Z2010⟩,⟨(R Z2756 u50 50),(R (R Z6245 u21 21) u85 85),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3810,Z7329,(R (R Z483 u2 2) u9 9)⟩,⟨(R Z1408 u123 123),Z4749,(R Z7824 u118 118),(R Z1408 u123 123)⟩,⟨(R u98 Z2179 98),Z5459,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R Z2993 u114 114),(R (R Z6469 u21 21) u85 85),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z721,Z4017,Z7455,Z721⟩,⟨(R u32 Z1574 32),Z4926,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2329,Z5724,Z2329,Z2329⟩,⟨Z3180,Z6708,Z3180,Z3180⟩⟩,⟨⟨(R u4 Z992 4),Z4223,(R (R Z7572 u21 21) u85 85),(R u4 Z992 4)⟩,⟨(R u4 Z1828 4),Z5132,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u48 Z2459 48),(R Z6036 u74 74),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3384,Z7060,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3647,(R (R (R Z7229 u21 21) u74 74) u85 85),(R (R Z298 u66 66) u69 69)⟩,⟨Z1287,Z4587,Z7709,Z1287⟩,⟨Z2028,Z5304,Z2028,Z2028⟩,⟨Z2821,(R (R Z6304 u21 21) u85 85),Z2821,Z2821⟩⟩,⟨⟨(R u67 Z558 67),Z3848,Z7350,(R u67 Z558 67)⟩,⟨(R u96 Z1446 96),Z4778,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2233,Z5505,Z2233,Z2233⟩,⟨Z3056,(R (R Z6490 u21 21) u85 85),Z3056,Z3056⟩⟩,⟨⟨Z762,Z4053,(R Z7482 u118 118),Z762⟩,⟨(R u96 Z1606 96),Z4971,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2346,Z5775,Z2346,Z2346⟩,⟨Z3232,Z6942,Z3232,Z3232⟩⟩,⟨⟨(R Z1040 u68 68),Z4279,Z7612,(R Z1040 u68 68)⟩,⟨Z1886,Z5173,Z1886,Z1886⟩,⟨(R u112 Z2482 112),Z6098,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3428,Z7099,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3697,(R Z7261 u74 74),(R Z326 u3 3)⟩,⟨Z1335,Z4661,(R Z7777 u118 118),Z1335⟩,⟨(R u112 Z2065 112),Z5362,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2866,(R Z6382 u118 118),Z2866,Z2866⟩⟩,⟨⟨Z627,Z3869,Z7387,Z627⟩,⟨Z1504,Z4811,Z1504,Z1504⟩,⟨(R u48 Z2260 48),Z5585,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3114,(R Z6584 u118 118),Z3114,Z3114⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4101,(R (R Z7506 u21 21) u85 85),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1651 96),Z5051,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2378 112),Z5825,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z6979 u21 21) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z1147 u118 118),Z4361,(R (R Z7639 u21 21) u85 85),(R Z1147 u118 118)⟩,⟨(R (R Z1923 u69 69) u97 97),Z5204,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6140,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3464,Z7125,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z160 4),Z3540,Z7157,(R u4 Z160 4)⟩,⟨Z1201,Z4483,(R (R (R Z7668 u21 21) u85 85) u118 118),Z1201⟩,⟨Z1990,Z5252,Z1990,Z1990⟩,⟨(R u113 Z2718 113),(R Z6190 u74 74),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z395,Z3763,Z7307,Z395⟩,⟨Z1377,Z4727,(R Z7811 u118 118),Z1377⟩,⟨Z2139,Z5434,Z2139,Z2139⟩,⟨Z2965,(R (R Z6452 u21 21) u85 85),Z2965,Z2965⟩⟩,⟨⟨Z676,Z3985,(R (R Z7430 u21 21) u85 85),Z676⟩,⟨(R u96 Z1546 96),Z4905,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2310,Z5692,Z2310,Z2310⟩,⟨Z3153,(R Z6668 u123 123),Z3153,Z3153⟩⟩,⟨⟨(R Z958 u51 51),Z4177,Z7548,(R Z958 u51 51)⟩,⟨(R Z1787 u3 3),Z5083,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2430 112),Z5867,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3339,(R Z7037 u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z261,Z3596,(R Z7194 u74 74),Z261⟩,⟨(R u96 Z1241 96),Z4543,(R (R Z7684 u21 21) u85 85),(R u96 Z1241 96)⟩,⟨Z2016,Z5274,Z2016,Z2016⟩,⟨Z2789,Z6252,Z2789,Z2789⟩⟩,⟨⟨Z519,Z3823,(R (R Z7335 u21 21) u85 85),Z519⟩,⟨(R Z1412 u123 123),Z4754,(R Z7828 u123 123),(R Z1412 u123 123)⟩,⟨Z2203,Z5467,Z2203,Z2203⟩,⟨(R Z2998 u114 114),(R (R (R Z6474 u21 21) u85 85) u118 118),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z736,Z4027,Z7460,Z736⟩,⟨(R u32 Z1578 32),Z4933,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2334,Z5741,Z2334,Z2334⟩,⟨Z3191,Z6892,Z3191,Z3191⟩⟩,⟨⟨(R u4 Z1008 4),Z4235,(R (R (R Z7576 u21 21) u85 85) u123 123),(R u4 Z1008 4)⟩,⟨(R u98 Z1846 98),Z5140,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u48 Z2467 48),Z6048,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3395,Z7068,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z304,Z3661,(R (R (R (R Z7233 u21 21) u74 74) u85 85) u118 118),Z304⟩,⟨(R (R Z1306 u73 73) u81 81),Z4613,(R Z7713 u118 118),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u48 Z2035 48),Z5309,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2828,Z6325,Z2828,Z2828⟩⟩,⟨⟨Z568,Z3854,Z7367,Z568⟩,⟨(R u96 Z1456 96),Z4793,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2239 u123 123),Z5524,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3077,Z6500,Z3077,Z3077⟩⟩,⟨⟨Z770,Z4065,Z7487,Z770⟩,⟨(R u32 Z1627 32),Z4983,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2350 48),Z5787,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3251,Z6951,Z3251,Z3251⟩⟩,⟨⟨Z1112,Z4303,(R Z7623 u118 118),Z1112⟩,⟨Z1893,Z5184,Z1893,Z1893⟩,⟨(R u112 Z2487 112),Z6108,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3437,(R (R Z7109 u21 21) u85 85),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z334,Z3704,(R Z7265 u74 74),Z334⟩,⟨Z1342,Z4683,Z7786,Z1342⟩,⟨(R u112 Z2073 112),Z5381,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2885,(R Z6394 u123 123),Z2885,Z2885⟩⟩,⟨⟨Z634,Z3876,Z7407,Z634⟩,⟨(R Z1514 u85 85),Z4819,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2274 112),Z5603,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3125,Z6602,Z3125,Z3125⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4111,(R (R (R Z7510 u21 21) u85 85) u123 123),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1655 96),Z5058,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2388 112),Z5834,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7001,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1167,Z4383,(R (R Z7652 u21 21) u85 85),Z1167⟩,⟨Z1934,Z5211,Z1934,Z1934⟩,⟨Z2672,(R Z6150 u118 118),Z2672,Z2672⟩,⟨Z3489,Z7139,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3498,Z7145,(R u1 Z14 1)⟩,⟨Z1181,Z4399,(R (R Z7657 u21 21) u85 85),Z1181⟩,⟨(R u98 Z1955 98),Z5224,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z6162 u123 123),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨(R u67 Z345 67),Z3719,(R (R Z7270 u74 74) u123 123),(R u67 Z345 67)⟩,⟨(R Z1357 u74 74),Z4695,(R Z7792 u123 123),(R Z1357 u74 74)⟩,⟨(R Z2105 u9 9),Z5404,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R Z2892 u118 118),Z6408,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R Z644 u9 9),Z3881,(R Z7418 u118 118),(R Z644 u9 9)⟩,⟨Z1519,Z4848,Z1519,Z1519⟩,⟨(R u112 Z2285 112),Z5630,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3133,Z6618,Z3133,Z3133⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4123,Z7521,(R (R Z906 u2 2) u50 50)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5063,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2403 48),Z5853,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3322,Z7006,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u4 (R (R Z165 u2 2) u3 3) 4),Z3560,Z7169,(R u4 (R (R Z165 u2 2) u3 3) 4)⟩,⟨(R u32 Z1212 32),Z4501,(R (R (R Z7673 u21 21) u85 85) u118 118),(R u32 Z1212 32)⟩,⟨Z1998,Z5258,Z1998,Z1998⟩,⟨Z2737,(R Z6212 u74 74),Z2737,Z2737⟩⟩,⟨⟨(R Z405 u68 68),Z3771,Z7316,(R Z405 u68 68)⟩,⟨Z1385,Z4736,(R Z7817 u123 123),Z1385⟩,⟨(R Z2158 u34 34),Z5439,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2976,(R (R Z6462 u21 21) u85 85),Z2976,Z2976⟩⟩,⟨⟨Z694,Z3995,Z7437,Z694⟩,⟨(R u96 Z1557 96),Z4912,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2316,Z5704,Z2316,Z2316⟩,⟨Z3158,(R (R Z6684 u118 118) u123 123),Z3158,Z3158⟩⟩,⟨⟨(R u67 Z968 67),Z4189,(R Z7560 u118 118),(R u67 Z968 67)⟩,⟨(R u67 Z1798 67),Z5104,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u112 Z2435 112),(R Z5887 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3355,(R Z7046 u74 74),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3617,(R Z7201 u74 74),(R Z270 u2 2)⟩,⟨Z1254,Z4567,Z7698,Z1254⟩,⟨Z2021,Z5289,Z2021,Z2021⟩,⟨(R Z2808 u51 51),Z6272,(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3829,(R (R Z7340 u21 21) u85 85),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1425 32),Z4768,(R (R Z7848 u118 118) u123 123),(R u32 Z1425 32)⟩,⟨Z2214,Z5480,Z2214,Z2214⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6481 u21 21) u85 85),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z741,Z4039,Z7470,Z741⟩,⟨(R u96 Z1599 96),Z4946,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2339,Z5746,Z2339,Z2339⟩,⟨Z3207,(R Z6909 u74 74),Z3207,Z3207⟩⟩,⟨⟨Z1022,Z4247,Z7584,Z1022⟩,⟨(R Z1869 u68 68),Z5146,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u112 Z2475 112),Z6066,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3415,(R (R Z7083 u21 21) u85 85),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z315,Z3670,(R Z7240 u74 74),Z315⟩,⟨Z1317,Z4633,Z7731,Z1317⟩,⟨(R u48 Z2045 48),Z5337,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2838 u115 115),Z6348,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R Z614 u74 74),Z3859,Z7373,(R Z614 u74 74)⟩,⟨Z1479,Z4802,Z1479,Z1479⟩,⟨(R u48 Z2247 48),Z5541,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3101 u123 123),(R Z6526 u123 123),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z775,Z4077,Z7497,Z775⟩,⟨(R u96 Z1644 96),Z5001,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2361 48),Z5811,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3260 u123 123),(R (R Z6971 u21 21) u85 85),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z1133,Z4329,(R Z7630 u123 123),Z1133⟩,⟨Z1900,Z5193,Z1900,Z1900⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R Z6122 u21 21) u85 85),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115)⟩,⟨Z3454,(R (R Z7114 u21 21) u85 85),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3505,(R Z7150 u123 123),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1194,Z4415,(R (R Z7661 u21 21) u85 85),Z1194⟩,⟨(R u98 Z1968 98),Z5231,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2681,(R Z6175 u74 74),Z2681,Z2681⟩⟩,⟨⟨(R u4 Z354 4),Z3741,(R (R Z7284 u74 74) u118 118),(R u4 Z354 4)⟩,⟨Z1364,Z4713,Z7802,Z1364⟩,⟨Z2110,Z5416,Z2110,Z2110⟩,⟨(R u113 Z2936 113),(R Z6432 u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z660,Z3885,Z7422,Z660⟩,⟨(R u32 Z1523 32),Z4868,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2295,Z5668,Z2295,Z2295⟩,⟨Z3139,(R Z6636 u118 118),Z3139,Z3139⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4143,Z7540,(R (R Z930 u66 66) u81 81)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5067,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u48 Z2407 48),Z5858,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3326,Z7013,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3572,(R (R (R Z7176 u21 21) u74 74) u85 85),(R u1 Z201 1)⟩,⟨(R u32 Z1219 32),Z4511,(R (R Z7677 u21 21) u85 85),(R u32 Z1219 32)⟩,⟨Z2006,Z5262,Z2006,Z2006⟩,⟨Z2750,(R (R Z6226 u74 74) u123 123),Z2750,Z2750⟩⟩,⟨⟨Z478,Z3794,Z7324,Z478⟩,⟨Z1398,Z4745,(R Z7821 u123 123),Z1398⟩,⟨(R u98 Z2167 98),Z5448,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z2985,(R (R Z6466 u21 21) u85 85),Z2985,Z2985⟩⟩,⟨⟨Z706,Z4009,(R Z7442 u123 123),Z706⟩,⟨(R u96 Z1561 96),Z4922,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2326,Z5712,Z2326,Z2326⟩,⟨Z3175,(R Z6702 u123 123),Z3175,Z3175⟩⟩,⟨⟨Z989,Z4207,(R (R Z7569 u21 21) u85 85),Z989⟩,⟨Z1818,Z5122,Z1818,Z1818⟩,⟨(R u48 Z2456 48),Z5951,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3373,Z7055,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3642,(R (R (R Z7215 u21 21) u74 74) u85 85),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1280 u9 9) u57 57),Z4577,Z7706,(R (R Z1280 u9 9) u57 57)⟩,⟨Z2025,Z5299,Z2025,Z2025⟩,⟨Z2815,Z6294,Z2815,Z2815⟩⟩,⟨⟨(R u67 Z546 67),Z3842,Z7347,(R u67 Z546 67)⟩,⟨(R u96 Z1440 96),Z4773,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2226,Z5500,Z2226,Z2226⟩,⟨Z3052,(R (R (R Z6486 u21 21) u85 85) u123 123),Z3052,Z3052⟩⟩,⟨⟨Z748,Z4047,Z7478,Z748⟩,⟨(R u96 Z1603 96),Z4959,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2343,Z5751,Z2343,Z2343⟩,⟨Z3222,Z6932,Z3222,Z3222⟩⟩,⟨⟨Z1037,Z4257,Z7608,Z1037⟩,⟨Z1879,Z5160,Z1879,Z1879⟩,⟨(R u112 Z2479 112),(R Z6084 u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3422,Z7091,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3680,(R Z7258 u74 74),(R Z322 u3 3)⟩,⟨Z1327,Z4645,Z7773,Z1327⟩,⟨(R u112 Z2058 112),Z5359,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2852,(R (R Z6356 u21 21) u85 85),Z2852,Z2852⟩⟩,⟨⟨Z621,Z3864,Z7377,Z621⟩,⟨(R Z1490 u21 21),Z4808,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2254 48),Z5563,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3107,Z6574,Z3107,Z3107⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4093,(R (R Z7503 u21 21) u85 85),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1648 96),Z5030,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2375 112),Z5819,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6976 u21 21) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z4351,(R (R Z7636 u21 21) u85 85),(R (R Z1144 u85 85) u118 118)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5198,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2647,Z6134,Z2647,Z2647⟩,⟨Z3460,Z7120,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u68 68),Z3531,Z7154,(R (R u67 Z139 67) u68 68)⟩,⟨(R Z1198 u85 85),Z4445,(R (R (R Z7665 u21 21) u85 85) u123 123),(R Z1198 u85 85)⟩,⟨Z1984,Z5242,Z1984,Z1984⟩,⟨(R u49 Z2692 49),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z377,Z3760,Z7303,Z377⟩,⟨Z1374,Z4721,Z7807,Z1374⟩,⟨(R (R Z2134 u73 73) u97 97),Z5431,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2958,(R (R Z6449 u21 21) u85 85),Z2958,Z2958⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3979,(R (R Z7427 u21 21) u85 85),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1533 32),Z4900,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2307,Z5681,Z2307,Z2307⟩,⟨Z3150,(R Z6656 u118 118),Z3150,Z3150⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4167,(R Z7544 u123 123),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1765,Z5071,Z1765,Z1765⟩,⟨(R u48 Z2411 48),Z5863,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3333,Z7018,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z247,Z3591,(R (R (R Z7190 u21 21) u74 74) u85 85),Z247⟩,⟨(R u96 Z1235 96),Z4535,(R (R (R Z7681 u21 21) u85 85) u118 118),(R u96 Z1235 96)⟩,⟨Z2013,Z5266,Z2013,Z2013⟩,⟨(R Z2757 u50 50),(R (R Z6246 u21 21) u85 85),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3813,Z7331,(R (R Z484 u2 2) u9 9)⟩,⟨(R Z1409 u123 123),Z4750,(R (R Z7825 u118 118) u123 123),(R Z1409 u123 123)⟩,⟨(R Z2185 u74 74),Z5460,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z2994 u114 114),(R (R Z6470 u21 21) u85 85),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z723 u74 74),Z4019,(R Z7456 u118 118),(R Z723 u74 74)⟩,⟨(R u32 Z1575 32),Z4929,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2331,Z5727,Z2331,Z2331⟩,⟨Z3181,(R Z6710 u123 123),Z3181,Z3181⟩⟩,⟨⟨Z993,Z4227,(R (R (R Z7573 u21 21) u85 85) u118 118),Z993⟩,⟨(R u4 Z1837 4),Z5137,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u48 Z2461 48),Z6038,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3385,Z7061,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3649,(R (R (R Z7230 u21 21) u74 74) u85 85),(R Z299 u66 66)⟩,⟨(R (R Z1301 u73 73) u81 81),Z4605,(R Z7710 u123 123),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2029,Z5305,Z2029,Z2029⟩,⟨Z2822,Z6314,Z2822,Z2822⟩⟩,⟨⟨(R Z561 u73 73),Z3849,Z7352,(R Z561 u73 73)⟩,⟨(R u96 Z1450 96),Z4779,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2236 u123 123),Z5507,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3066,(R (R Z6491 u21 21) u85 85),Z3066,Z3066⟩⟩,⟨⟨Z763,Z4055,Z7483,Z763⟩,⟨(R u96 Z1607 96),Z4973,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2347,Z5776,Z2347,Z2347⟩,⟨Z3234,Z6945,Z3234,Z3234⟩⟩,⟨⟨(R Z1041 u68 68),Z4297,(R Z7613 u118 118),(R Z1041 u68 68)⟩,⟨Z1887,Z5181,Z1887,Z1887⟩,⟨(R u112 Z2483 112),(R Z6102 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3430,Z7103,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),Z3699,(R Z7262 u74 74),(R u67 Z331 67)⟩,⟨Z1337,Z4671,Z7778,Z1337⟩,⟨(R u112 Z2067 112),Z5368,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2872,(R Z6384 u118 118),Z2872,Z2872⟩⟩,⟨⟨Z628,Z3870,Z7394,Z628⟩,⟨Z1505,Z4814,Z1505,Z1505⟩,⟨(R u48 Z2261 48),Z5586,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3115,Z6586,Z3115,Z3115⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4105,(R (R (R Z7507 u21 21) u85 85) u118 118),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1652 96),Z5053,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2385 112),Z5827,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z6980 u21 21) u85 85) u123 123),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1148,Z4363,(R (R Z7640 u21 21) u85 85),Z1148⟩,⟨Z1924,Z5207,Z1924,Z1924⟩,⟨(R (R Z2651 u50 50) u51 51),Z6142,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3465,(R Z7126 u123 123),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z161 4),Z3542,(R Z7158 u118 118),(R u4 Z161 4)⟩,⟨(R u32 Z1203 32),Z4485,(R (R Z7669 u21 21) u85 85),(R u32 Z1203 32)⟩,⟨Z1993,Z5253,Z1993,Z1993⟩,⟨(R u113 Z2719 113),(R Z6198 u74 74),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z400 u68 68),Z3764,(R (R Z7308 u21 21) u85 85),(R Z400 u68 68)⟩,⟨Z1378,Z4731,Z7812,Z1378⟩,⟨Z2140,Z5435,Z2140,Z2140⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6457 u21 21) u85 85),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z677,Z3987,(R (R Z7431 u21 21) u85 85),Z677⟩,⟨(R u96 Z1547 96),Z4906,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2312,Z5694,Z2312,Z2312⟩,⟨Z3154,Z6670,Z3154,Z3154⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4179,(R Z7550 u123 123),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5089,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2431 112),Z5869,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3341,(R (R (R Z7041 u21 21) u74 74) u85 85),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z262,Z3613,(R Z7195 u74 74),Z262⟩,⟨(R u96 Z1242 96),Z4547,(R (R (R Z7685 u21 21) u85 85) u123 123),(R u96 Z1242 96)⟩,⟨Z2017,Z5280,Z2017,Z2017⟩,⟨Z2795,Z6258,Z2795,Z2795⟩⟩,⟨⟨Z522,Z3825,(R (R Z7336 u21 21) u85 85),Z522⟩,⟨(R u32 Z1418 32),Z4757,Z7829,(R u32 Z1418 32)⟩,⟨Z2204,Z5468,Z2204,Z2204⟩,⟨Z3005,(R (R (R Z6476 u21 21) u85 85) u118 118),Z3005,Z3005⟩⟩,⟨⟨Z737,Z4031,Z7462,Z737⟩,⟨(R u32 Z1579 32),Z4936,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2335,Z5742,Z2335,Z2335⟩,⟨Z3194,Z6893,Z3194,Z3194⟩⟩,⟨⟨(R u4 Z1009 4),Z4237,(R (R Z7577 u21 21) u85 85),(R u4 Z1009 4)⟩,⟨(R u98 Z1847 98),Z5141,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u48 Z2471 48),Z6050,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3397,(R (R Z7070 u21 21) u85 85),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z308,Z3663,(R (R (R Z7234 u21 21) u74 74) u85 85),Z308⟩,⟨Z1307,Z4615,Z7714,Z1307⟩,⟨(R u48 Z2038 48),Z5312,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2833,Z6327,Z2833,Z2833⟩⟩,⟨⟨(R u4 Z579 4),Z3855,Z7369,(R u4 Z579 4)⟩,⟨(R u96 Z1457 96),Z4794,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2240 u123 123),Z5526,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3078,Z6502,Z3078,Z3078⟩⟩,⟨⟨Z771,Z4067,(R Z7488 u123 123),Z771⟩,⟨(R u32 Z1629 32),Z4985,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2351 48),Z5788,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3252,Z6952,Z3252,Z3252⟩⟩,⟨⟨Z1114,Z4307,(R (R Z7625 u118 118) u123 123),Z1114⟩,⟨Z1894,Z5185,Z1894,Z1894⟩,⟨(R u49 Z2500 49),Z6110,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3445,(R (R Z7110 u21 21) u85 85),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z335,Z3706,(R Z7266 u74 74),Z335⟩,⟨Z1348,Z4685,(R Z7787 u118 118),Z1348⟩,⟨(R u112 Z2074 112),Z5389,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2887 u118 118),(R (R Z6401 u21 21) u85 85),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z638,Z3877,(R Z7409 u123 123),Z638⟩,⟨Z1515,Z4820,Z1515,Z1515⟩,⟨(R u112 Z2275 112),Z5624,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3126 u57 57),Z6604,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4113,(R (R Z7511 u21 21) u85 85),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1656 96),Z5059,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2389 112),Z5835,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3317,Z7002,Z3317,Z3317⟩⟩,⟨⟨(R Z1169 u21 21),Z4387,(R (R Z7653 u21 21) u85 85),(R Z1169 u21 21)⟩,⟨(R Z1946 u34 34),Z5213,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2673,(R Z6152 u118 118),Z2673,Z2673⟩,⟨Z3491,(R Z7140 u118 118),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3500,Z7146,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1184,Z4405,(R (R (R Z7658 u21 21) u85 85) u123 123),Z1184⟩,⟨(R u98 Z1957 98),Z5227,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z6164 u123 123),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z346,Z3733,(R Z7271 u74 74),Z346⟩,⟨(R Z1358 u74 74),Z4697,Z7793,(R Z1358 u74 74)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5405,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R u113 Z2924 113),Z6414,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z647,Z3882,Z7419,Z647⟩,⟨(R u32 Z1520 32),Z4854,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2286 112),Z5649,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3134,Z6620,Z3134,Z3134⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4131,Z7531,(R (R Z907 u2 2) u50 50)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5064,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2404 48),Z5855,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3323,Z7008,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),Z3561,(R Z7170 u123 123),(R u4 (R Z166 u3 3) 4)⟩,⟨(R u32 Z1215 32),Z4503,(R (R Z7674 u21 21) u85 85),(R u32 Z1215 32)⟩,⟨Z1999,Z5259,Z1999,Z1999⟩,⟨Z2743,(R (R Z6214 u74 74) u118 118),Z2743,Z2743⟩⟩,⟨⟨Z471,Z3773,(R Z7318 u123 123),Z471⟩,⟨Z1388,Z4737,(R Z7818 u118 118),Z1388⟩,⟨Z2159,Z5440,Z2159,Z2159⟩,⟨Z2978,(R (R Z6463 u21 21) u85 85),Z2978,Z2978⟩⟩,⟨⟨Z695,Z3999,Z7438,Z695⟩,⟨(R u96 Z1558 96),Z4915,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2317,Z5705,Z2317,Z2317⟩,⟨Z3163,(R Z6686 u118 118),Z3163,Z3163⟩⟩,⟨⟨(R u67 Z970 67),Z4195,(R Z7562 u123 123),(R u67 Z970 67)⟩,⟨(R u67 Z1800 67),Z5107,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u112 Z2436 112),(R (R Z5906 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3357,(R Z7047 u74 74),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z287,Z3618,(R Z7202 u74 74),Z287⟩,⟨Z1255,Z4571,Z7699,Z1255⟩,⟨Z2022,Z5290,Z2022,Z2022⟩,⟨(R Z2809 u51 51),(R Z6276 u118 118),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3830,(R (R (R Z7341 u21 21) u85 85) u123 123),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1426 32),Z4769,Z7850,(R u32 Z1426 32)⟩,⟨Z2215,Z5483,Z2215,Z2215⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z6482 u21 21) u85 85),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z742,Z4041,Z7471,Z742⟩,⟨(R u96 Z1600 96),Z4952,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2340,Z5747,Z2340,Z2340⟩,⟨(R Z3208 u118 118),(R Z6910 u74 74),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z1028,Z4249,Z7598,Z1028⟩,⟨Z1871,Z5147,Z1871,Z1871⟩,⟨(R u112 Z2476 112),Z6070,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3417,Z7086,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z316,Z3672,(R (R Z7243 u74 74) u118 118),Z316⟩,⟨Z1321,Z4635,Z7769,Z1321⟩,⟨(R u48 Z2047 48),Z5353,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2839 u115 115),Z6350,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R Z616 u68 68),Z3860,Z7374,(R Z616 u68 68)⟩,⟨Z1485,Z4803,Z1485,Z1485⟩,⟨(R u48 Z2248 48),Z5547,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3103 u123 123),(R Z6528 u123 123),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z777,Z4081,(R Z7499 u123 123),Z777⟩,⟨(R u96 Z1645 96),Z5007,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2362 48),Z5813,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3261,(R (R Z6973 u21 21) u85 85),Z3261,Z3261⟩⟩,⟨⟨Z1138,Z4333,Z7631,Z1138⟩,⟨Z1905,Z5194,Z1905,Z1905⟩,⟨Z2628,(R (R Z6123 u21 21) u85 85),Z2628,Z2628⟩,⟨Z3455,(R (R Z7115 u21 21) u85 85),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3506,Z7151,(R u67 (R u65 Z128 65) 67)⟩,⟨(R Z1195 u85 85),Z4417,(R (R (R Z7662 u21 21) u85 85) u118 118),(R Z1195 u85 85)⟩,⟨(R Z1974 u118 118),Z5235,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u49 Z2682 49),(R Z6176 u74 74),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z356,Z3756,Z7294,Z356⟩,⟨Z1368,Z4715,(R Z7803 u118 118),Z1368⟩,⟨(R Z2130 u97 97),Z5417,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u113 Z2937 113),Z6434,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3886,(R (R Z7423 u21 21) u85 85),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1530 32),Z4870,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2301,Z5669,Z2301,Z2301⟩,⟨Z3141,Z6644,Z3141,Z3141⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4147,(R Z7541 u118 118),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5068,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2408 48),Z5859,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3327,(R Z7014 u123 123),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3574,(R Z7180 u74 74),(R u1 Z205 1)⟩,⟨(R u32 Z1221 32),Z4519,(R (R (R Z7678 u21 21) u85 85) u118 118),(R u32 Z1221 32)⟩,⟨Z2007,Z5263,Z2007,Z2007⟩,⟨Z2754,Z6242,Z2754,Z2754⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3799,(R Z7327 u118 118),(R (R Z480 u2 2) u9 9)⟩,⟨Z1400,Z4746,Z7822,Z1400⟩,⟨(R u98 Z2170 98),Z5453,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2988,(R (R Z6467 u21 21) u85 85),Z2988,Z2988⟩⟩,⟨⟨(R Z719 u74 74),Z4011,Z7443,(R Z719 u74 74)⟩,⟨Z1572,Z4923,Z1572,Z1572⟩,⟨Z2327,Z5720,Z2327,Z2327⟩,⟨Z3176,(R Z6704 u123 123),Z3176,Z3176⟩⟩,⟨⟨Z990,Z4211,(R (R Z7570 u21 21) u85 85),Z990⟩,⟨(R u4 Z1825 4),Z5123,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u48 Z2457 48),Z6030,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3375,(R (R Z7056 u21 21) u85 85),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3644,(R (R Z7225 u74 74) u123 123),(R (R Z295 u66 66) u69 69)⟩,⟨Z1281,Z4579,(R Z7707 u118 118),Z1281⟩,⟨Z2026,Z5302,Z2026,Z2026⟩,⟨Z2816,(R (R Z6301 u21 21) u85 85),Z2816,Z2816⟩⟩,⟨⟨(R u67 Z555 67),Z3843,(R Z7348 u118 118),(R u67 Z555 67)⟩,⟨(R u96 Z1444 96),Z4775,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2228,Z5501,Z2228,Z2228⟩,⟨Z3054,(R (R (R Z6488 u21 21) u85 85) u123 123),Z3054,Z3054⟩⟩,⟨⟨Z749,Z4049,(R Z7479 u118 118),Z749⟩,⟨(R u96 Z1604 96),Z4961,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2344,Z5764,Z2344,Z2344⟩,⟨Z3226,(R (R Z6934 u21 21) u85 85),Z3226,Z3226⟩⟩,⟨⟨(R Z1038 u68 68),Z4259,Z7609,(R Z1038 u68 68)⟩,⟨Z1881,Z5164,Z1881,Z1881⟩,⟨(R u112 Z2480 112),Z6086,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3424,(R Z7093 u123 123),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3684,(R Z7259 u74 74),(R Z323 u3 3)⟩,⟨Z1329,Z4647,(R Z7774 u123 123),Z1329⟩,⟨(R u112 Z2061 112),Z5360,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2864,Z6358,Z2864,Z2864⟩⟩,⟨⟨Z622,Z3866,Z7379,Z622⟩,⟨Z1498,Z4809,Z1498,Z1498⟩,⟨(R u48 Z2255 48),Z5581,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3108,Z6580,Z3108,Z3108⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4097,(R (R Z7504 u21 21) u85 85),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1649 96),Z5043,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2376 112),Z5820,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z6977 u21 21) u85 85) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4353,(R (R Z7637 u21 21) u85 85),(R (R Z1145 u85 85) u118 118)⟩,⟨(R (R Z1920 u69 69) u97 97),Z5202,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2648,Z6136,Z2648,Z2648⟩,⟨Z3462,Z7122,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z158 4),Z3533,Z7155,(R u4 Z158 4)⟩,⟨Z1199,Z4457,(R (R Z7666 u21 21) u85 85),Z1199⟩,⟨Z1988,Z5247,Z1988,Z1988⟩,⟨(R u49 Z2693 49),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z382,Z3761,(R Z7305 u123 123),Z382⟩,⟨Z1375,Z4723,(R Z7808 u118 118),Z1375⟩,⟨(R (R Z2135 u73 73) u97 97),Z5432,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2959,(R (R Z6450 u21 21) u85 85),Z2959,Z2959⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3981,(R (R Z7428 u21 21) u85 85),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1534 32),Z4903,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2308,Z5683,Z2308,Z2308⟩,⟨Z3151,Z6658,Z3151,Z3151⟩⟩,⟨⟨Z936,Z4171,Z7545,Z936⟩,⟨Z1770,Z5072,Z1770,Z1770⟩,⟨(R u112 Z2428 112),Z5865,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3335,Z7019,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z249,Z3594,(R Z7191 u74 74),Z249⟩,⟨(R u96 Z1236 96),Z4539,(R (R Z7682 u21 21) u85 85),(R u96 Z1236 96)⟩,⟨Z2014,Z5267,Z2014,Z2014⟩,⟨(R Z2759 u50 50),(R (R Z6248 u21 21) u85 85),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z512,Z3820,(R (R Z7332 u21 21) u85 85),Z512⟩,⟨(R Z1410 u123 123),Z4751,(R Z7826 u118 118),(R Z1410 u123 123)⟩,⟨Z2189,Z5462,Z2189,Z2189⟩,⟨(R Z2996 u114 114),(R (R Z6472 u21 21) u85 85),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z724,Z4023,Z7457,Z724⟩,⟨(R u32 Z1576 32),Z4931,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2332,Z5733,Z2332,Z2332⟩,⟨Z3182,Z6887,Z3182,Z3182⟩⟩,⟨⟨(R u4 Z999 4),Z4229,(R (R Z7574 u21 21) u85 85),(R u4 Z999 4)⟩,⟨(R Z1839 u34 34),Z5138,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u48 Z2463 48),Z6044,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3393,Z7062,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z300,Z3651,(R (R (R Z7231 u21 21) u74 74) u85 85),Z300⟩,⟨(R (R Z1304 u73 73) u81 81),Z4607,Z7711,(R (R Z1304 u73 73) u81 81)⟩,⟨Z2030,Z5306,Z2030,Z2030⟩,⟨Z2823,Z6315,Z2823,Z2823⟩⟩,⟨⟨Z565,Z3852,Z7362,Z565⟩,⟨(R u96 Z1451 96),Z4784,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2237,Z5508,Z2237,Z2237⟩,⟨Z3067,(R (R Z6492 u21 21) u85 85),Z3067,Z3067⟩⟩,⟨⟨Z765,Z4057,Z7485,Z765⟩,⟨(R u96 Z1608 96),Z4974,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2348,Z5784,Z2348,Z2348⟩,⟨Z3235,(R (R Z6947 u21 21) u85 85),Z3235,Z3235⟩⟩,⟨⟨Z1095,Z4299,Z7614,Z1095⟩,⟨Z1891,Z5182,Z1891,Z1891⟩,⟨(R u112 Z2484 112),(R Z6104 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3433,(R Z7105 u123 123),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u67 Z332 67),Z3701,(R (R Z7263 u74 74) u123 123),(R u67 Z332 67)⟩,⟨Z1338,Z4679,Z7781,Z1338⟩,⟨(R u112 Z2070 112),Z5374,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2873,Z6386,Z2873,Z2873⟩⟩,⟨⟨Z632,Z3874,Z7398,Z632⟩,⟨Z1511,Z4816,Z1511,Z1511⟩,⟨(R u112 Z2269 112),Z5592,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3120,Z6588,Z3120,Z3120⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4107,(R (R Z7508 u21 21) u85 85),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1653 96),Z5056,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2386 112),Z5832,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6981 u21 21) u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1154,Z4367,(R (R (R Z7641 u21 21) u85 85) u123 123),Z1154⟩,⟨Z1927,Z5208,Z1927,Z1927⟩,⟨(R (R Z2652 u50 50) u51 51),Z6146,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3467,Z7137,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z162 u2 2) u3 3) 4),Z3553,Z7162,(R u4 (R (R Z162 u2 2) u3 3) 4)⟩,⟨(R u32 Z1206 32),Z4489,(R (R Z7670 u21 21) u85 85),(R u32 Z1206 32)⟩,⟨Z1994,Z5254,Z1994,Z1994⟩,⟨(R u113 Z2724 113),(R Z6202 u74 74),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R Z401 u68 68),Z3765,Z7309,(R Z401 u68 68)⟩,⟨Z1379,Z4733,(R Z7813 u123 123),Z1379⟩,⟨Z2142,Z5436,Z2142,Z2142⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z6458 u21 21) u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z678,Z3989,(R (R (R Z7432 u21 21) u85 85) u123 123),Z678⟩,⟨(R u96 Z1548 96),Z4907,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2313,Z5695,Z2313,Z2313⟩,⟨Z3155,(R Z6674 u118 118),Z3155,Z3155⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4181,Z7551,(R (R Z960 u3 3) u51 51)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5094,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2432 112),Z5870,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3351,(R Z7042 u74 74),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z263,Z3614,(R Z7196 u74 74),Z263⟩,⟨(R u96 Z1244 96),Z4551,(R (R Z7686 u21 21) u85 85),(R u96 Z1244 96)⟩,⟨Z2018,Z5284,Z2018,Z2018⟩,⟨Z2796,Z6262,Z2796,Z2796⟩⟩,⟨⟨Z531,Z3826,(R (R Z7337 u21 21) u85 85),Z531⟩,⟨(R u32 Z1419 32),Z4760,Z7831,(R u32 Z1419 32)⟩,⟨Z2205,Z5469,Z2205,Z2205⟩,⟨Z3006,(R (R Z6477 u21 21) u85 85),Z3006,Z3006⟩⟩,⟨⟨Z738,Z4033,(R Z7463 u118 118),Z738⟩,⟨(R u32 Z1580 32),Z4937,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2336,Z5743,Z2336,Z2336⟩,⟨Z3203,(R Z6902 u74 74),Z3203,Z3203⟩⟩,⟨⟨Z1016,Z4239,Z7580,Z1016⟩,⟨Z1852,Z5143,Z1852,Z1852⟩,⟨(R u112 Z2472 112),(R (R Z6053 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3399,Z7073,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z309,Z3665,(R (R (R Z7235 u21 21) u74 74) u85 85),Z309⟩,⟨Z1312,Z4623,(R Z7718 u118 118),Z1312⟩,⟨(R u48 Z2039 48),Z5314,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2834 u115 115),Z6334,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z588,Z3856,Z7370,Z588⟩,⟨(R u96 Z1458 96),Z4795,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2241 u123 123),Z5531,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3092,Z6508,Z3092,Z3092⟩⟩,⟨⟨Z772,Z4069,(R (R Z7489 u21 21) u85 85),Z772⟩,⟨(R u32 Z1633 32),Z4996,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2352 48),Z5792,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3257,(R (R Z6959 u21 21) u85 85),Z3257,Z3257⟩⟩,⟨⟨(R Z1116 u21 21),Z4315,(R Z7626 u118 118),(R Z1116 u21 21)⟩,⟨Z1896,Z5186,Z1896,Z1896⟩,⟨(R u49 Z2501 49),Z6114,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3446,(R (R Z7111 u21 21) u85 85),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z336,Z3708,(R (R Z7267 u74 74) u118 118),Z336⟩,⟨Z1351,Z4689,(R Z7788 u118 118),Z1351⟩,⟨(R u112 Z2076 112),Z5391,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2888 u118 118),(R (R Z6402 u21 21) u85 85),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨(R Z639 u9 9),Z3878,(R (R Z7411 u21 21) u85 85),(R Z639 u9 9)⟩,⟨(R Z1516 u85 85),Z4822,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2279 112),Z5625,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3127 u57 57),Z6606,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z883,Z4115,(R Z7517 u118 118),Z883⟩,⟨(R u96 Z1657 96),Z5060,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2390 112),Z5836,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3319,Z7003,Z3319,Z3319⟩⟩,⟨⟨(R Z1172 u21 21),Z4389,(R (R Z7654 u21 21) u85 85),(R Z1172 u21 21)⟩,⟨(R Z1950 u34 34),Z5214,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2674,Z6154,Z2674,Z2674⟩,⟨Z3493,Z7141,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3501,(R Z7147 u118 118),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1192,Z4407,(R (R Z7659 u21 21) u85 85),Z1192⟩,⟨Z1959,Z5229,Z1959,Z1959⟩,⟨(R Z2679 u115 115),Z6166,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨(R Z350 u69 69),Z3735,(R Z7279 u74 74),(R Z350 u69 69)⟩,⟨(R Z1359 u74 74),Z4707,(R Z7798 u118 118),(R Z1359 u74 74)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5413,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R u113 Z2927 113),Z6418,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z648,Z3883,Z7420,Z648⟩,⟨(R u32 Z1521 32),Z4862,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2287 112),Z5658,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3137,(R Z6622 u123 123),Z3137,Z3137⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4135,Z7532,(R (R Z908 u2 2) u50 50)⟩,⟨(R u98 Z1749 98),Z5065,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2405 48),Z5856,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3324,Z7010,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3564,(R Z7172 u123 123),(R u1 Z195 1)⟩,⟨(R u32 Z1216 32),Z4507,(R (R Z7675 u21 21) u85 85),(R u32 Z1216 32)⟩,⟨Z2002,Z5260,Z2002,Z2002⟩,⟨Z2748,(R (R Z6216 u74 74) u118 118),Z2748,Z2748⟩⟩,⟨⟨Z472,Z3774,Z7319,Z472⟩,⟨Z1389,Z4742,Z7819,Z1389⟩,⟨(R Z2162 u34 34),Z5441,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z2979,(R (R Z6464 u21 21) u85 85),Z2979,Z2979⟩⟩,⟨⟨Z697,Z4001,Z7440,Z697⟩,⟨(R u96 Z1559 96),Z4916,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2318,Z5706,Z2318,Z2318⟩,⟨Z3166,(R Z6694 u123 123),Z3166,Z3166⟩⟩,⟨⟨(R u67 Z979 67),Z4197,Z7563,(R u67 Z979 67)⟩,⟨(R u67 Z1809 67),Z5110,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u112 Z2437 112),(R (R Z5907 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3359,(R Z7050 u74 74),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z289,Z3619,(R (R (R Z7203 u21 21) u74 74) u85 85),Z289⟩,⟨(R (R Z1278 u9 9) u57 57),Z4573,Z7702,(R (R Z1278 u9 9) u57 57)⟩,⟨Z2023,Z5291,Z2023,Z2023⟩,⟨(R Z2810 u51 51),(R Z6286 u123 123),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R u67 Z543 67),Z3831,(R (R Z7342 u21 21) u85 85),(R u67 Z543 67)⟩,⟨(R u32 Z1430 32),Z4770,(R Z7851 u123 123),(R u32 Z1430 32)⟩,⟨Z2217,Z5484,Z2217,Z2217⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6484 u21 21) u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z746,Z4043,(R Z7472 u123 123),Z746⟩,⟨(R u96 Z1601 96),Z4953,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2341,Z5748,Z2341,Z2341⟩,⟨(R Z3210 u118 118),(R Z6916 u74 74),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z1030,Z4251,Z7605,Z1030⟩,⟨Z1873,Z5152,Z1873,Z1873⟩,⟨(R u112 Z2477 112),Z6080,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3418,Z7088,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z320,Z3675,(R (R Z7246 u74 74) u123 123),Z320⟩,⟨Z1324,Z4639,Z7770,Z1324⟩,⟨(R u48 Z2048 48),Z5355,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2840,(R (R Z6354 u21 21) u85 85),Z2840,Z2840⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z3861,(R Z7375 u123 123),(R (R Z617 u68 68) u74 74)⟩,⟨(R Z1487 u21 21),Z4805,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u48 Z2249 48),Z5548,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3104,Z6570,Z3104,Z3104⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4089,Z7500,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1646 96),Z5015,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2363 48),Z5815,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R Z3262 u123 123),(R (R Z6974 u21 21) u85 85),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨(R Z1142 u85 85),Z4335,(R (R Z7634 u21 21) u85 85),(R Z1142 u85 85)⟩,⟨Z1911,Z5196,Z1911,Z1911⟩,⟨Z2645,(R (R Z6124 u21 21) u85 85),Z2645,Z2645⟩,⟨Z3456,(R (R (R Z7116 u21 21) u85 85) u123 123),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3527,Z7152,(R u67 (R u65 Z129 65) 67)⟩,⟨(R Z1196 u85 85),Z4419,(R (R Z7663 u21 21) u85 85),(R Z1196 u85 85)⟩,⟨Z1977,Z5236,Z1977,Z1977⟩,⟨(R u49 Z2686 49),(R Z6178 u74 74),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u4 Z365 4),Z3758,(R (R Z7295 u21 21) u85 85),(R u4 Z365 4)⟩,⟨Z1369,Z4717,Z7804,Z1369⟩,⟨(R (R Z2131 u73 73) u97 97),Z5418,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u113 Z2939 113),Z6440,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3973,(R (R Z7425 u21 21) u85 85),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1531 32),Z4875,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2302,Z5671,Z2302,Z2302⟩,⟨Z3143,(R Z6646 u123 123),Z3143,Z3143⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4155,Z7542,(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5069,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2409 48),Z5860,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3328,Z7016,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3579,(R (R Z7183 u74 74) u118 118),(R u1 Z207 1)⟩,⟨(R u96 Z1229 96),Z4527,(R (R (R Z7679 u21 21) u85 85) u118 118),(R u96 Z1229 96)⟩,⟨Z2009,Z5264,Z2009,Z2009⟩,⟨(R Z2755 u50 50),Z6244,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3800,Z7328,(R (R Z481 u2 2) u9 9)⟩,⟨Z1407,Z4747,(R Z7823 u118 118),Z1407⟩,⟨(R u98 Z2176 98),Z5454,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z2991,(R (R Z6468 u21 21) u85 85),Z2991,Z2991⟩⟩,⟨⟨(R Z720 u74 74),Z4015,Z7454,(R Z720 u74 74)⟩,⟨(R u32 Z1573 32),Z4924,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2328,Z5721,Z2328,Z2328⟩,⟨Z3177,Z6706,Z3177,Z3177⟩⟩,⟨⟨Z991,Z4221,(R (R Z7571 u21 21) u85 85),Z991⟩,⟨(R u4 Z1827 4),Z5127,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u48 Z2458 48),(R Z6035 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3378,Z7057,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3645,(R (R (R Z7227 u21 21) u74 74) u85 85),(R (R Z296 u66 66) u69 69)⟩,⟨Z1284,Z4583,Z7708,Z1284⟩,⟨Z2027,Z5303,Z2027,Z2027⟩,⟨Z2817,(R (R Z6302 u21 21) u85 85),Z2817,Z2817⟩⟩,⟨⟨Z557,Z3847,Z7349,Z557⟩,⟨(R u96 Z1445 96),Z4776,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2230,Z5502,Z2230,Z2230⟩,⟨Z3055,(R (R Z6489 u21 21) u85 85),Z3055,Z3055⟩⟩,⟨⟨Z761,Z4051,(R Z7480 u118 118),Z761⟩,⟨(R u96 Z1605 96),Z4969,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2345,Z5765,Z2345,Z2345⟩,⟨Z3228,Z6937,Z3228,Z3228⟩⟩,⟨⟨(R Z1039 u68 68),Z4275,Z7611,(R Z1039 u68 68)⟩,⟨Z1885,Z5167,Z1885,Z1885⟩,⟨(R u112 Z2481 112),(R Z6094 u123 123),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3427,(R (R Z7095 u21 21) u85 85),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z325 u3 3),Z3688,(R (R Z7260 u74 74) u118 118),(R Z325 u3 3)⟩,⟨Z1333,Z4649,Z7775,Z1333⟩,⟨(R u112 Z2064 112),Z5361,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2865,Z6378,Z2865,Z2865⟩⟩,⟨⟨Z626,Z3868,Z7384,Z626⟩,⟨Z1499,Z4810,Z1499,Z1499⟩,⟨(R u48 Z2259 48),Z5583,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3109,(R Z6582 u118 118),Z3109,Z3109⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4099,(R (R Z7505 u21 21) u85 85),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1650 96),Z5046,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2377 112),Z5821,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z6978 u21 21) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z4355,(R (R (R Z7638 u21 21) u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R (R Z1922 u69 69) u97 97),Z5203,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6138,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3463,(R Z7123 u118 118),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z159 4),Z3536,(R Z7156 u123 123),(R u4 Z159 4)⟩,⟨(R Z1200 u85 85),Z4467,(R (R Z7667 u21 21) u85 85),(R Z1200 u85 85)⟩,⟨Z1989,Z5250,Z1989,Z1989⟩,⟨(R u49 Z2698 49),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z383,Z3762,Z7306,Z383⟩,⟨Z1376,Z4725,(R (R Z7810 u118 118) u123 123),Z1376⟩,⟨Z2136,Z5433,Z2136,Z2136⟩,⟨Z2962,(R (R Z6451 u21 21) u85 85),Z2962,Z2962⟩⟩,⟨⟨Z671,Z3983,(R (R (R Z7429 u21 21) u85 85) u118 118),Z671⟩,⟨(R u32 Z1535 32),Z4904,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2309,Z5684,Z2309,Z2309⟩,⟨Z3152,(R Z6666 u123 123),Z3152,Z3152⟩⟩,⟨⟨Z941,Z4175,(R Z7547 u118 118),Z941⟩,⟨(R Z1786 u51 51),Z5077,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2429 112),Z5866,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3337,Z7033,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z251,Z3595,(R Z7193 u74 74),Z251⟩,⟨(R u96 Z1238 96),Z4541,(R (R (R Z7683 u21 21) u85 85) u123 123),(R u96 Z1238 96)⟩,⟨Z2015,Z5272,Z2015,Z2015⟩,⟨Z2787,Z6250,Z2787,Z2787⟩⟩,⟨⟨Z518,Z3821,(R (R Z7334 u21 21) u85 85),Z518⟩,⟨(R Z1411 u123 123),Z4752,Z7827,(R Z1411 u123 123)⟩,⟨Z2192,Z5463,Z2192,Z2192⟩,⟨(R Z2997 u114 114),(R (R (R Z6473 u21 21) u85 85) u118 118),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z735,Z4025,Z7458,Z735⟩,⟨(R u32 Z1577 32),Z4932,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2333,Z5738,Z2333,Z2333⟩,⟨Z3184,(R (R Z6889 u21 21) u85 85),Z3184,Z3184⟩⟩,⟨⟨(R u4 Z1005 4),Z4231,(R (R Z7575 u21 21) u85 85),(R u4 Z1005 4)⟩,⟨(R u98 Z1845 98),Z5139,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u48 Z2466 48),Z6046,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3394,(R Z7066 u123 123),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z303,Z3654,(R (R (R Z7232 u21 21) u74 74) u85 85),Z303⟩,⟨(R (R Z1305 u73 73) u81 81),Z4609,Z7712,(R (R Z1305 u73 73) u81 81)⟩,⟨(R u48 Z2032 48),Z5307,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2827,Z6318,Z2827,Z2827⟩⟩,⟨⟨(R u4 Z567 4),Z3853,Z7364,(R u4 Z567 4)⟩,⟨(R u96 Z1452 96),Z4785,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2238 u123 123),Z5521,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3073,Z6498,Z3073,Z3073⟩⟩,⟨⟨Z766,Z4059,(R Z7486 u123 123),Z766⟩,⟨Z1624,Z4979,Z1624,Z1624⟩,⟨(R u48 Z2349 48),Z5785,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3236,Z6948,Z3236,Z3236⟩⟩,⟨⟨Z1107,Z4301,Z7619,Z1107⟩,⟨Z1892,Z5183,Z1892,Z1892⟩,⟨(R u112 Z2485 112),Z6106,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3434,(R (R Z7107 u21 21) u85 85),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z3703,(R Z7264 u74 74),(R u67 Z333 67)⟩,⟨Z1340,Z4681,Z7783,Z1340⟩,⟨(R u112 Z2071 112),Z5376,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2876,Z6390,Z2876,Z2876⟩⟩,⟨⟨Z633,Z3875,(R (R Z7399 u21 21) u85 85),Z633⟩,⟨(R Z1513 u85 85),Z4818,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u112 Z2273 112),Z5597,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3121,(R Z6594 u123 123),Z3121,Z3121⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4109,(R (R Z7509 u21 21) u85 85),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1654 96),Z5057,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2387 112),Z5833,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6983,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1165,Z4375,(R (R Z7642 u21 21) u85 85),Z1165⟩,⟨Z1932,Z5209,Z1932,Z1932⟩,⟨Z2671,Z6148,Z2671,Z2671⟩,⟨Z3488,Z7138,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z163 u2 2) u3 3) 4),Z3555,(R Z7163 u118 118),(R u4 (R (R Z163 u2 2) u3 3) 4)⟩,⟨(R u32 Z1209 32),Z4491,(R (R (R Z7671 u21 21) u85 85) u123 123),(R u32 Z1209 32)⟩,⟨Z1995,Z5255,Z1995,Z1995⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z6206 u74 74),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩⟩,⟨⟨Z403,Z3767,Z7312,Z403⟩,⟨Z1380,Z4734,(R Z7815 u123 123),Z1380⟩,⟨Z2143,Z5437,Z2143,Z2143⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6460 u21 21) u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z680,Z3991,(R (R Z7433 u21 21) u85 85),Z680⟩,⟨(R u96 Z1549 96),Z4909,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2314,Z5697,Z2314,Z2314⟩,⟨Z3156,(R Z6676 u118 118),Z3156,Z3156⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4183,(R Z7557 u118 118),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5095,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2433 112),Z5871,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3352,(R Z7044 u74 74),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z267,Z3615,(R Z7199 u74 74),Z267⟩,⟨(R u96 Z1245 96),Z4553,(R (R (R Z7687 u21 21) u85 85) u123 123),(R u96 Z1245 96)⟩,⟨Z2019,Z5286,Z2019,Z2019⟩,⟨Z2797,Z6266,Z2797,Z2797⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3827,(R (R (R Z7338 u21 21) u85 85) u118 118),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z4762,(R Z7832 u123 123),(R u32 Z1420 32)⟩,⟨Z2209,Z5470,Z2209,Z2209⟩,⟨Z3009,(R (R Z6478 u21 21) u85 85),Z3009,Z3009⟩⟩,⟨⟨Z739,Z4035,(R Z7466 u123 123),Z739⟩,⟨(R u32 Z1581 32),Z4938,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2337,Z5744,Z2337,Z2337⟩,⟨(R Z3205 u118 118),(R (R (R Z6905 u21 21) u74 74) u85 85),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z1017,Z4243,Z7582,Z1017⟩,⟨(R u98 Z1856 98),Z5144,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u112 Z2473 112),(R (R Z6054 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3412,Z7074,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z310,Z3666,(R (R (R (R Z7236 u21 21) u74 74) u85 85) u123 123),Z310⟩,⟨Z1315,Z4627,(R Z7724 u118 118),Z1315⟩,⟨(R u48 Z2041 48),Z5330,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2835 u115 115),(R Z6342 u123 123),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z3857,Z7371,(R (R Z612 u68 68) u74 74)⟩,⟨Z1466,Z4799,Z1466,Z1466⟩,⟨Z2242,Z5537,Z2242,Z2242⟩,⟨(R Z3099 u123 123),(R Z6516 u118 118),(R Z3099 u123 123),(R Z3099 u123 123)⟩⟩,⟨⟨Z773,Z4073,Z7490,Z773⟩,⟨(R u32 Z1642 32),Z4998,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2359 48),Z5794,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R Z3258 u123 123),Z6960,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R Z1119 u21 21),Z4319,(R Z7628 u123 123),(R Z1119 u21 21)⟩,⟨Z1897,Z5187,Z1897,Z1897⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z6118,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3451,(R (R Z7112 u21 21) u85 85),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u67 Z343 67),Z3710,(R Z7268 u74 74),(R u67 Z343 67)⟩,⟨Z1355,Z4691,(R Z7790 u118 118),Z1355⟩,⟨Z2083,Z5393,Z2083,Z2083⟩,⟨(R Z2890 u118 118),(R (R Z6403 u21 21) u85 85),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R Z640 u9 9),Z3879,Z7412,(R Z640 u9 9)⟩,⟨(R Z1517 u85 85),Z4843,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u112 Z2280 112),Z5628,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3130 u57 57),Z6608,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z894,Z4117,Z7518,Z894⟩,⟨(R u96 Z1658 96),Z5061,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2401,Z5837,Z2401,Z2401⟩,⟨Z3320,(R Z7004 u118 118),Z3320,Z3320⟩⟩,⟨⟨Z1173,Z4391,(R (R (R Z7655 u21 21) u85 85) u118 118),Z1173⟩,⟨(R u98 Z1951 98),Z5217,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R Z2675 u114 114) u115 115),Z6156,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3495,Z7142,Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37893 ok37893)
