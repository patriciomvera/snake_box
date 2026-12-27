import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s33496 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3342709) (lf 111061815083046) (lf 1138823)) (node (lf 1433647) (lf 837756400565698590) (lf 1433647) (lf 1433647)) (node (lf 13893197967) (lf 9150548944137946316878) (lf 13893197967) (lf 13893197967)) (node (lf 16175161519) (lf 1157560359734657128) (lf 16175161519) (lf 16175161519))) (node (node (lf 96217938911371) (lf 7895963147455695224848) (lf 9002920917566147346454) (lf 96217938911371)) (node (lf 12819292327) (lf 9150512894450206359592) (lf 12819292327) (lf 12819292327)) (node (lf 135804653068439) (lf 1157562552315494408) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905775456441) (lf 9002758780282980319240) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1270064576834273307) (lf 8043492068447412797464) (lf 9224317882944665042980) (lf 1270064576834273307)) (node (lf 16980091037) (lf 9298276000423524368428) (lf 16980091037) (lf 16980091037)) (node (lf 8389369941) (lf 17248600134) (lf 8389369941) (lf 8389369941)) (node (lf 3449251) (lf 1098962979258581004) (lf 3449251) (lf 3449251))) (node (node (lf 819750800968704134) (lf 6863008536317934354460) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1035941177416278150) (lf 8855401025763917086774) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16577781959) (lf 765703206922960934) (lf 16577781959) (lf 16577781959)) (node (lf 3506497) (lf 6272631653468280750094) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122313) (lf 3391869) (lf 115462009143366) (lf 1122313)) (node (lf 11745419407) (lf 7379472340983537303592) (lf 11745419407) (lf 11745419407)) (node (lf 14027448525) (lf 9150666042126304673878) (lf 14027448525) (lf 14027448525)) (node (lf 16175177937) (lf 945830694041518088) (lf 16175177937) (lf 16175177937))) (node (node (lf 26939175837705) (lf 7379481334988652527632) (lf 8707610884998695272474) (lf 26939175837705)) (node (lf 8120639513) (lf 7379481350381815316524) (lf 8120639513) (lf 8120639513)) (node (lf 8120901705) (lf 141300532297740) (lf 8120901705) (lf 8120901705)) (node (lf 67627146502203) (lf 9224263824355973709832) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 85837127663781805736280076) (lf 918817895323631640) (lf 9224317884044176670758) (lf 85837127663781805736280076)) (node (lf 12819292319) (lf 8855401021365870575662) (lf 12819292319) (lf 12819292319)) (node (lf 6376087631) (lf 747686058896179222) (lf 6376087631) (lf 6376087631)) (node (lf 3375385) (lf 1062940778772611084) (lf 3375385) (lf 3375385))) (node (node (lf 97318121824393) (lf 7600977378459460927516) (lf 97318121824393) (lf 97318121824393)) (node (lf 15638012041) (lf 9298077849736501100602) (lf 15638012041) (lf 15638012041)) (node (lf 132506789159081) (lf 1157562554328760358) (lf 132506789159081) (lf 132506789159081)) (node (lf 3293515) (lf 8560181040999756775438) (lf 3293515) (lf 3293515)))) (node (node (node (lf 900803498022609030) (lf 6420151563962208682000) (lf 137453047332946) (lf 900803498022609030)) (node (lf 16174686383) (lf 7896017203845363302440) (lf 16174686383) (lf 16174686383)) (node (lf 120410953392339) (lf 91270270689318) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028021) (lf 111059801817096) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 47832447049751) (lf 7527109330774125920272) (lf 9224416956638909235226) (lf 47832447049751)) (node (lf 12685107371) (lf 6863008545114027376684) (lf 12685107371) (lf 12685107371)) (node (lf 67626072694859) (lf 738678859104550926) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329366109) (lf 891790796242665484) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8191210140627843104918) (lf 9297870667660967264284) (lf 7748542331546732412970) (lf 8191210140627843104918)) (node (lf 1548473) (lf 7527172400960118521908) (lf 1548473) (lf 1548473)) (node (lf 778329) (lf 1157518573057687578) (lf 778329) (lf 778329)) (node (lf 3195173) (lf 1062960569982205964) (lf 3195173) (lf 3195173))) (node (node (lf 1342130966160048171) (lf 6346436652957855711262) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 981897982156300426) (lf 1135009369135480890) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 15906726091) (lf 945864784204152902) (lf 15906726091) (lf 15906726091)) (node (lf 3318163) (lf 84672461881366) (lf 3318163) (lf 3318163)))) (node (node (node (lf 42334217707533) (lf 8043483056850111528976) (lf 8560027923010472411158) (lf 42334217707533)) (node (lf 1387172460931514421) (lf 7527172394363048755240) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 65426781003847) (lf 747672307484598280) (lf 65426781003847) (lf 65426781003847)) (node (lf 1684415537855774774) (lf 7748326140072920563720) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 963870386419851398) (lf 9150548910053085855760) (lf 9002776810074652622884) (lf 963870386419851398)) (node (lf 8389107771) (lf 918828890439909420) (lf 8389107771) (lf 8389107771)) (node (lf 138003407855819) (lf 1157559254183215118) (lf 138003407855819) (lf 138003407855819)) (node (lf 14093889002893577273406) (lf 16509747212) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 99517413531813) (lf 7895981168451274506268) (lf 9224317901636362715206) (lf 99517413531813)) (node (lf 1630279) (lf 981883683269722164) (lf 1630279) (lf 1630279)) (node (lf 1777873) (lf 765702107411333156) (lf 1777873) (lf 1777873)) (node (lf 3391789) (lf 93468018163726) (lf 3391789) (lf 3391789))) (node (node (lf 59926403964965) (lf 6862999530218191224862) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695823) (lf 1080973870188331080) (lf 1695823) (lf 1695823)) (node (lf 139104396091627) (lf 1157559258209747018) (lf 139104396091627) (lf 139104396091627)) (node (lf 3309929) (lf 129752707727386) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 303117) (lf 3342711) (lf 134151559610406) (lf 303117)) (node (lf 34637770711055) (lf 8043699237328807100446) (lf 34637770711055) (lf 34637770711055)) (node (lf 14966972559) (lf 9298140911126400680014) (lf 14966972559) (lf 14966972559)) (node (lf 15772278959) (lf 1108015258624950305) (lf 15772278959) (lf 15772278959))) (node (node (lf 113810124955783) (lf 6420241635954756255760) (lf 6125057707475405668378) (lf 113810124955783)) (node (lf 16577388711) (lf 963862687690440744) (lf 16577388711) (lf 16577388711)) (node (lf 9076798002144061571222) (lf 2105356) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854497302006923448) (lf 7453250292487068925960) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 102815008776331) (lf 7600815246673852039192) (lf 8560054953404329705510) (lf 102815008776331)) (node (lf 4228341791) (lf 8043591159733843034158) (lf 4228341791) (lf 4228341791)) (node (lf 8389369885) (lf 17248698450) (lf 8389369885) (lf 8389369885)) (node (lf 3383707) (lf 765702099425329164) (lf 3383707) (lf 3383707))) (node (node (lf 1035927981531652230) (lf 7379535384781250838556) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729796874311) (lf 9150666024534118629430) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642313) (lf 909818394999078950) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211591) (lf 8560027918612425900046) (lf 3211591) (lf 3211591)))) (node (node (node (lf 22541666230281) (lf 3506557) (lf 135253218738246) (lf 22541666230281)) (node (lf 3288719405) (lf 8043555127638289121320) (lf 3288719405) (lf 3288719405)) (node (lf 14027432137) (lf 1135024762298269782) (lf 14027432137) (lf 14027432137)) (node (lf 16174948529) (lf 5534662808028219293704) (lf 16174948529) (lf 16174948529))) (node (node (lf 82209907429036952849055752) (lf 9297942718657935556624) (lf 8560054946807259938842) (lf 82209907429036952849055752)) (node (lf 16711622839) (lf 8043564137036567134252) (lf 16711622839) (lf 16711622839)) (node (lf 14564384969) (lf 141301337702412) (lf 14564384969) (lf 14564384969)) (node (lf 139105067032763) (lf 9224281838754483224584) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 120958896832669) (lf 6198817663272125448220) (lf 9003074048749571244070) (lf 120958896832669)) (node (lf 516153) (lf 9298140893534214635566) (lf 516153) (lf 516153)) (node (lf 8523604055) (lf 1157533965952270358) (lf 8523604055) (lf 8523604055)) (node (lf 3490073) (lf 909820588183601164) (lf 3490073) (lf 3490073))) (node (node (lf 128104984289445) (lf 918820094346887196) (lf 128104984289445) (lf 128104984289445)) (node (lf 1486246156383649867) (lf 8043744288718243676218) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1080992019110232232) (lf 1157536166317735978) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3490125) (lf 9224263827654508593166) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10403045515) (lf 7895891089861657165840) (lf 135255768875116) (lf 10403045515)) (node (lf 11879653521) (lf 7896026211044618059816) (lf 11879653521) (lf 11879653521)) (node (lf 14631485651) (lf 88519812939784) (lf 14631485651) (lf 14631485651)) (node (lf 138555110105268) (lf 134149546344456) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 100615985504407) (lf 9297996761853464100880) (lf 9224480007033692536858) (lf 100615985504407)) (node (lf 12819325099) (lf 7527109346167288709164) (lf 12819325099) (lf 12819325099)) (node (lf 104576584825608357357961242) (lf 765700456868823054) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658288700) (lf 1098956382188716044) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270367) (lf 7527028272577902870556) (lf 9076707904856236048426) (lf 270367)) (node (lf 1515697) (lf 7896125296833490157620) (lf 1515697) (lf 1515697)) (node (lf 1056861) (lf 1157533966220705818) (lf 1056861) (lf 1056861)) (node (lf 3260711) (lf 1062964968028782604) (lf 3260711) (lf 3260711))) (node (node (lf 96218878664843) (lf 7895963155152276619294) (lf 96218878664843) (lf 96218878664843)) (node (lf 1679437) (lf 918844283602698312) (lf 1679437) (lf 1679437)) (node (lf 1925291) (lf 1157554859894734918) (lf 1925291) (lf 1925291)) (node (lf 3473761) (lf 108861718052886) (lf 3473761) (lf 3473761)))) (node (node (node (lf 42334217805837) (lf 6420178585559972954128) (lf 9224110709665224228886) (lf 42334217805837)) (node (lf 12685058213) (lf 8043681228427855724584) (lf 12685058213) (lf 12685058213)) (node (lf 65426780905495) (lf 765686712101060616) (lf 65426780905495) (lf 65426780905495)) (node (lf 136356019618006) (lf 6125057697579801018376) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 10330573028833030774792) (lf 1134986279391297552) (lf 7748524313849688014884) (lf 10330573028833030774792)) (node (lf 4094009373) (lf 8855364991469339918380) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956933029675210) (lf 1157562552718147598) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056893) (lf 765694402843820044) (lf 1056893) (lf 1056893))) (node (node (lf 12081004709) (lf 6862972507520915324956) (lf 9224317903835385970762) (lf 12081004709)) (node (lf 179225630408775) (lf 8855337975369133785142) (lf 179225630408775) (lf 179225630408775)) (node (lf 1712289) (lf 1157533966891794468) (lf 1712289) (lf 1712289)) (node (lf 3391797) (lf 127552879132686) (lf 3391797) (lf 3391797))) (node (node (lf 90673421238059478307651620) (lf 7896026205547059920926) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232104501263) (lf 8043708269816829296716) (lf 52232104501263) (lf 52232104501263)) (node (lf 139104127639725) (lf 1044950573076250706) (lf 139104127639725) (lf 139104127639725)) (node (lf 3285391) (lf 91270471270436) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 13355786375) (lf 3473785) (lf 111062083518506) (lf 13355786375)) (node (lf 11879702695) (lf 9150548917749667250206) (lf 11879702695) (lf 11879702695)) (node (lf 7583965263) (lf 9298276019115222040654) (lf 7583965263) (lf 7583965263)) (node (lf 131957100495022) (lf 1157562559563251828) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 7600770206283894702214) (lf 7527046280379342618640) (lf 7748371185964799000602) (lf 7600770206283894702214)) (node (lf 3825655861) (lf 981877086199955496) (lf 3825655861) (lf 3825655861)) (node (lf 1777753) (lf 90162369667084) (lf 1777753) (lf 1777753)) (node (lf 69827377979483) (lf 9076563770976462258184) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 837756402579759242) (lf 7379472332187444281368) (lf 7748524314949199642662) (lf 837756402579759242)) (node (lf 8523341879) (lf 8043618181331607306286) (lf 8523341879) (lf 8523341879)) (node (lf 14832853149) (lf 16375881844) (lf 14832853149) (lf 14832853149)) (node (lf 3440913) (lf 1044925280483049484) (lf 3440913) (lf 3440913))) (node (node (lf 57727112241161) (lf 7896044218846057807900) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027399367) (lf 1135007170112225334) (lf 14027399367) (lf 14027399367)) (node (lf 1621361844068098120) (lf 1044926383820439590) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3342663) (lf 9224110705267177717774) (lf 3342663) (lf 3342663)))) (node (node (node (lf 92918464454791) (lf 3408255) (lf 129755928952906) (lf 92918464454791)) (node (lf 3288702993) (lf 7379481348182792060968) (lf 3288702993) (lf 3288702993)) (node (lf 14027399313) (lf 9298276025712291807322) (lf 14027399313) (lf 14027399313)) (node (lf 68727597867061) (lf 7748272096877392019464) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 936836693155233928) (lf 7600869285471334072336) (lf 9224137733462011756570) (lf 936836693155233928)) (node (lf 12416524441) (lf 6862999537914772619308) (lf 12416524441) (lf 12416524441)) (node (lf 16711885013) (lf 141303619682316) (lf 16711885013) (lf 16711885013)) (node (lf 138555311210682) (lf 9076743914961557405704) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 52228882915351) (lf 6862900449926877265948) (lf 9224471006431507546150) (lf 52228882915351)) (node (lf 466993) (lf 1080959576537169966) (lf 466993) (lf 466993)) (node (lf 14967070935) (lf 1044923634303172630) (lf 14967070935) (lf 14967070935)) (node (lf 3293467) (lf 1098971775351734284) (lf 3293467) (lf 3293467))) (node (node (lf 6789194545579406164104) (lf 8043744272225569259548) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 113813212455051) (lf 9150566947541339553850) (lf 113813212455051) (lf 113813212455051)) (node (lf 8255283307) (lf 1157552658992398378) (lf 8255283307) (lf 8255283307)) (node (lf 3277139) (lf 8560235084195285319694) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13624369291) (lf 6346382602065745772560) (lf 6051225692985136201750) (lf 13624369291)) (node (lf 12483739828) (lf 7379535391378320605224) (lf 12483739828) (lf 12483739828)) (node (lf 1531287651155116117) (lf 10805641224) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 2023543) (lf 6051207670890045292552) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488007) (lf 900799098767605776) (lf 8707610890496253411364) (lf 100615985488007)) (node (lf 12550758555) (lf 8043618180232095678508) (lf 12550758555) (lf 12550758555)) (node (lf 121510733439131) (lf 909815644944941070) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067180253) (lf 11140382732) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1319071) (lf 756690507761254428) (lf 9224434979833511772202) (lf 1319071)) (node (lf 2105521) (lf 7896134304032744914996) (lf 2105521) (lf 2105521)) (node (lf 1827033) (lf 1157552657918656538) (lf 1827033) (lf 1827033)) (node (lf 3457321) (lf 1099008059235991564) (lf 3457321) (lf 3457321))) (node (node (lf 102816082649227) (lf 6862963501421172195358) (lf 102816082649227) (lf 102816082649227)) (node (lf 100344827939109294114947084) (lf 8043744296414825070664) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 1157562556476244038) (lf 1941613) (lf 1941613)) (node (lf 3162467) (lf 137449020801046) (lf 3162467) (lf 3162467)))) (node (node (node (lf 43433863553039) (lf 7600770206279531741200) (lf 9076545764274534137878) (lf 43433863553039)) (node (lf 1098981675520925860) (lf 7600977385056530694184) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 119311441649815) (lf 945844441561317384) (lf 119311441649815) (lf 119311441649815)) (node (lf 135805122822326) (lf 8707601867903835865096) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 7969822190145161576584) (lf 7895909108658213191704) (lf 7748542328248197529636) (lf 7969822190145161576584)) (node (lf 12685107373) (lf 8043744281021662281772) (lf 12685107373) (lf 12685107373)) (node (lf 9224362949183415074970) (lf 17248239642) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2105593) (lf 1125982378402168844) (lf 2105593) (lf 2105593))) (node (node (lf 161631296618535) (lf 8043564128240474112028) (lf 9224480033421971603530) (lf 161631296618535)) (node (lf 127007486189767) (lf 918834387998048310) (lf 127007486189767) (lf 127007486189767)) (node (lf 1917158) (lf 1044925280483049505) (lf 1917158) (lf 1917158)) (node (lf 3359035) (lf 137448483930126) (lf 3359035) (lf 3359035))) (node (node (lf 103915460059301) (lf 7527109338470707314718) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858300559) (lf 9298140910026889052236) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057627309) (lf 1098993765584617505) (lf 132507057627309) (lf 132507057627309)) (node (lf 3457393) (lf 115459727441956) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 11208417415) (lf 3219847) (lf 134151828045866) (lf 11208417415)) (node (lf 11745452199) (lf 981871588641816606) (lf 11745452199) (lf 11745452199)) (node (lf 5436448785) (lf 8855419057754612645974) (lf 5436448785) (lf 5436448785)) (node (lf 13577380161132188794928) (lf 738665108095467528) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 7600842271574514024582) (lf 8043555114444149587984) (lf 9224110711864247484442) (lf 7600842271574514024582)) (node (lf 3825639449) (lf 1116985075021316136) (lf 3825639449) (lf 3825639449)) (node (lf 5973401625) (lf 141298384551948) (lf 5973401625) (lf 5973401625)) (node (lf 68727731871803) (lf 8560181037701221892104) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 981886983952621706) (lf 7896026202248525037592) (lf 9002920926362240368678) (lf 981886983952621706)) (node (lf 12819325111) (lf 8855337970971087274030) (lf 12819325111) (lf 12819325111)) (node (lf 16980353229) (lf 16778535034) (lf 16980353229) (lf 16980353229)) (node (lf 3211543) (lf 1125990074983677964) (lf 3211543) (lf 3211543))) (node (node (lf 97318121824421) (lf 9297996768450533867548) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595147913) (lf 9150485882748046737466) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404873) (lf 1098969579348983846) (lf 132506789404873) (lf 132506789404873)) (node (lf 3539273) (lf 8707628892800135020558) (lf 3539273) (lf 3539273)))) (node (node (node (lf 110511187435657) (lf 3539327) (lf 127557442535506) (lf 110511187435657)) (node (lf 7583703057) (lf 9150368779262130241576) (lf 7583703057) (lf 7583703057)) (node (lf 1522266157846528083) (lf 1117024657439916144) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1675407239156768820) (lf 90169080578056) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1237015) (lf 810727106220032016) (lf 8707809043382299934746) (lf 1237015)) (node (lf 67624059232283) (lf 7822230229749414133804) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711884953) (lf 10805690382) (lf 16711884953) (lf 16711884953)) (node (lf 68727732084845) (lf 9224479997138087886856) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 87421577519247) (lf 7895918118056491204636) (lf 8707755008982864412714) (lf 87421577519247)) (node (lf 1564857) (lf 7527109350565335220276) (lf 1564857) (lf 1564857)) (node (lf 14967038111) (lf 1125988427595989014) (lf 14967038111) (lf 14967038111)) (node (lf 3473693) (lf 945864778902454284) (lf 3473693) (lf 3473693))) (node (node (lf 1400875) (lf 981870489130188828) (lf 1400875) (lf 1400875)) (node (lf 129207314800843) (lf 9298239979323086733370) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255266859) (lf 1157560355573907498) (lf 8255266859) (lf 8255266859)) (node (lf 3424597) (lf 9076861011850404134926) (lf 3424597) (lf 3424597)))) (node (node (node (lf 3020038157) (lf 7526974222785304559632) (lf 6272631657866327261206) (lf 3020038157)) (node (lf 1523894) (lf 8855274917277769089064) (lf 1523894) (lf 1523894)) (node (lf 16443449557) (lf 725164211529007112) (lf 16443449557) (lf 16443449557)) (node (lf 69826975031351) (lf 8559964864919107715080) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 819742003801809030) (lf 918813497277120528) (lf 7453250307880231714852) (lf 819742003801809030)) (node (lf 9224227824150619963546) (lf 900814491930394668) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610245066907) (lf 1157552657113350158) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445872513899808129212) (lf 14093533196) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1351717) (lf 7379472334386467536924) (lf 9002920943954426413126) (lf 1351717)) (node (lf 14228750536) (lf 954862085505450036) (lf 14228750536) (lf 14228750536)) (node (lf 1810649) (lf 747687700647411745) (lf 1810649) (lf 1810649)) (node (lf 3244331) (lf 82472901722126) (lf 3244331) (lf 3244331))) (node (node (lf 1053944578930204810) (lf 774706005782396958) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 15906480331) (lf 963880279876485192) (lf 15906480331) (lf 15906480331)) (node (lf 62129722466349) (lf 1157552661139882058) (lf 62129722466349) (lf 62129722466349)) (node (lf 3309923) (lf 108861986488346) (lf 3309923) (lf 3309923)))) (node (node (node (lf 96216999387275) (lf 6420223621556246741008) (lf 9224137731262988501014) (lf 96216999387275)) (node (lf 12416639143) (lf 918826691416653864) (lf 12416639143) (lf 12416639143)) (node (lf 122609976631447) (lf 1098966828892192776) (lf 122609976631447) (lf 122609976631447)) (node (lf 113643749955258445950943288) (lf 7453232278088559411208) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 50029859676187) (lf 6420178589958019465240) (lf 9224281854147646013476) (lf 50029859676187)) (node (lf 12685058205) (lf 963864886713696300) (lf 12685058205) (lf 12685058205)) (node (lf 6241869901) (lf 11408850977) (lf 6241869901) (lf 6241869901)) (node (lf 3285391) (lf 891797393312530444) (lf 3285391) (lf 3285391))) (node (node (lf 96218610196615) (lf 7527082315773431414812) (lf 9224480052113669275756) (lf 96218610196615)) (node (lf 127007083520135) (lf 9150512902146787754038) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638257831) (lf 1157554857613033508) (lf 15638257831) (lf 15638257831)) (node (lf 3375425) (lf 6051225688587089690638) (lf 3375425) (lf 3375425))) (node (node (lf 846773498580123812) (lf 8043618172535514284062) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 122609439695047) (lf 1117004866230616140) (lf 122609439695047) (lf 122609439695047)) (node (lf 1080994218401956012) (lf 1126015366369067090) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3178869) (lf 135250937036836) (lf 3178869) (lf 3178869)))))) (node (node (node (node (node (lf 1130630) (lf 3211639) (lf 115459861659686) (lf 1130630)) (node (lf 26941189349415) (lf 8043681222930297585694) (lf 26941189349415) (lf 26941189349415)) (node (lf 14966972615) (lf 9298122896727891165262) (lf 14966972615) (lf 14966972615)) (node (lf 16175128783) (lf 1126027460996972648) (lf 16175128783) (lf 16175128783))) (node (node (lf 113810124955787) (lf 8043537100045640073232) (lf 9076707893861119770646) (lf 113810124955787)) (node (lf 12819292311) (lf 927833890671411240) (lf 12819292311) (lf 12819292311)) (node (lf 135804116066455) (lf 88520215609356) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445854497302812360920) (lf 9076545756577952743432) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1270064576834289691) (lf 6420223625954293252120) (lf 9076861023945032040484) (lf 1270064576834289691)) (node (lf 1564735) (lf 1116987274044571692) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 13557309514) (lf 6241820701) (lf 6241820701)) (node (lf 3482023) (lf 1107970178647539724) (lf 3482023) (lf 3482023))) (node (node (lf 1035927981531660455) (lf 7896026204447548293148) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1035945575462789254) (lf 9150548930943806783542) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16577781927) (lf 1157518573862993958) (lf 16577781927) (lf 16577781927)) (node (lf 3522881) (lf 7305649321597894688782) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1677860873) (lf 3416479) (lf 127556637229126) (lf 1677860873)) (node (lf 12819226767) (lf 7527046293573482151976) (lf 12819226767) (lf 12819226767)) (node (lf 14027448521) (lf 1080981566769725526) (lf 14027448521) (lf 14027448521)) (node (lf 16175177905) (lf 1062924286097981448) (lf 16175177905) (lf 16175177905))) (node (node (lf 44531361882121) (lf 7527055287578597376016) (lf 9002758790178584969242) (lf 44531361882121)) (node (lf 12416639157) (lf 7527055302971760164908) (lf 12416639157) (lf 12416639157)) (node (lf 5973286937) (lf 111061479538700) (lf 5973286937) (lf 5973286937)) (node (lf 13946297033705294348346) (lf 7748542312855034740744) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 10478164998020239958028) (lf 9150548914451132366872) (lf 8707908129171172032550) (lf 10478164998020239958028)) (node (lf 12819226783) (lf 9150548926545760272430) (lf 12819226783) (lf 12819226783)) (node (lf 8523604059) (lf 1157516373765963798) (lf 8523604059) (lf 8523604059)) (node (lf 3408153) (lf 1098969576328445964) (lf 3408153) (lf 3408153))) (node (node (lf 101716168335497) (lf 7822338307344378200092) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262142083443769480) (lf 7896134307331279798330) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835670185) (lf 891806195512819754) (lf 136904835670185) (lf 136904835670185)) (node (lf 3342667) (lf 8707754993589701623822) (lf 3342667) (lf 3342667)))) (node (node (node (lf 900812294115631238) (lf 6641512492847125954576) (lf 129757942218856) (lf 900812294115631238)) (node (lf 11879686313) (lf 810740300359565352) (lf 11879686313) (lf 11879686313)) (node (lf 119861130461395) (lf 141303082745889) (lf 119861130461395) (lf 119861130461395)) (node (lf 136905641074869) (lf 115457848393736) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1252047979033067543) (lf 7600896307069098344464) (lf 9003074042152501477402) (lf 1252047979033067543)) (node (lf 12685107355) (lf 7600878308063751618604) (lf 12685107355) (lf 12685107355)) (node (lf 50033349713947) (lf 1157515273717448718) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727329366077) (lf 909805195020582924) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8191210140627843104910) (lf 711654511487467548) (lf 8560199070791429079082) (lf 8191210140627843104910)) (node (lf 1548465) (lf 7822320306140008218676) (lf 1548465) (lf 1548465)) (node (lf 778321) (lf 891797393312587802) (lf 778321) (lf 778321)) (node (lf 3326245) (lf 1107996566926999564) (lf 3326245) (lf 3326245))) (node (node (lf 1342130966965354539) (lf 6715371534432717832222) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1053955576194228362) (lf 8855355999663247949896) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 15906726059) (lf 1157540566243360838) (lf 15906726059) (lf 15906726059)) (node (lf 3375457) (lf 90170020102166) (lf 3375457) (lf 3375457)))) (node (node (node (lf 3020136461) (lf 702640715162943504) (lf 8707601875600417259542) (lf 3020136461)) (node (lf 11363716799950966136868) (lf 7600959370658021179432) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 47834326425623) (lf 747686057956655112) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775440055) (lf 9002704737087451774984) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10330428900450345598984) (lf 981863892060422160) (lf 9076563786369625047076) (lf 10330428900450345598984)) (node (lf 4094074925) (lf 7822347323339725979692) (lf 4094074925) (lf 4094074925)) (node (lf 120410684874907) (lf 1107974028549603342) (lf 120410684874907) (lf 120410684874907)) (node (lf 14093889002893308837950) (lf 16778215436) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 98967590600869) (lf 8043555121041219354652) (lf 9224434995226674561094) (lf 98967590600869)) (node (lf 47834058006599) (lf 1080962875072053300) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105561) (lf 1157518573728776228) (lf 2105561) (lf 2105561)) (node (lf 3457325) (lf 108861181181966) (lf 3457325) (lf 3457325))) (node (node (lf 59927477723179) (lf 7600869293167915466782) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535523139655) (lf 9298276015816687157320) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507057873101) (lf 1157560357721391178) (lf 132507057873101) (lf 132507057873101)) (node (lf 3342697) (lf 134150754304026) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 9597689991) (lf 3408249) (lf 135251071254566) (lf 9597689991)) (node (lf 11142112670088899641358) (lf 8043708244528061857822) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 8191291231262545068174) (lf 981897976920883278) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15503843503) (lf 1157560360003092588) (lf 15503843503) (lf 15503843503))) (node (node (lf 113811198697607) (lf 6641602564839673528336) (lf 6272631660065350516762) (lf 113811198697607)) (node (lf 16577388695) (lf 8855419032465845207080) (lf 16577388695) (lf 16577388695)) (node (lf 9076770979996205891734) (lf 141297310679052) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445854496202495295672) (lf 7748398197666958622728) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 120407194820747) (lf 7822176175558769311768) (lf 8707628905994274553894) (lf 120407194820747)) (node (lf 8523341883) (lf 810743598894448686) (lf 8523341883) (lf 8523341883)) (node (lf 14832853205) (lf 15570575464) (lf 14832853205) (lf 14832853205)) (node (lf 3293455) (lf 891802890870751244) (lf 3293455) (lf 3293455))) (node (node (lf 1384489) (lf 7527109337371195686940) (lf 1384489) (lf 1384489)) (node (lf 57730333745223) (lf 1080963974583681078) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642281) (lf 1157536166049300518) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227975) (lf 8707601871202370748430) (lf 3227975) (lf 3227975)))) (node (node (node (lf 40133852274697) (lf 3539325) (lf 137452242026566) (lf 40133852274697)) (node (lf 3288719377) (lf 9297933724652820332584) (lf 3288719377) (lf 3288719377)) (node (lf 16174948557) (lf 9150666044325327929434) (lf 16174948557) (lf 16174948557)) (node (lf 9445818463007429755056) (lf 6051171642093026263048) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 97316511015049) (lf 783705508455759888) (lf 8707628899397204787226) (lf 97316511015049)) (node (lf 12416622761) (lf 8855220876281263800364) (lf 12416622761) (lf 12416622761)) (node (lf 16711885015) (lf 141302814277644) (lf 16711885015) (lf 16711885015)) (node (lf 138004481663163) (lf 8560235080896750436360) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1302559) (lf 6346391615862070296604) (lf 9076861025044543668262) (lf 1302559)) (node (lf 516145) (lf 981880384734838830) (lf 516145) (lf 516145)) (node (lf 6376054815) (lf 909815645481811990) (lf 6376054815) (lf 6376054815)) (node (lf 3522841) (lf 945849385739436044) (lf 3522841) (lf 3522841))) (node (node (lf 101716168319113) (lf 8043708243428550230044) (lf 101716168319113) (lf 101716168319113)) (node (lf 1486246157188956235) (lf 9298122885732774887482) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1117020816129196200) (lf 945849391041364010) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3457359) (lf 8707773007988211138574) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11476787339) (lf 684626316653428752) (lf 137454792163436) (lf 11476787339)) (node (lf 16174686377) (lf 8855256902879259574312) (lf 16174686377) (lf 16174686377)) (node (lf 1744981) (lf 141296371073032) (lf 1744981) (lf 1744981)) (node (lf 136355885252788) (lf 135249057988616) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 118208171548823) (lf 7822320286348798918672) (lf 6272640672762163413028) (lf 118208171548823)) (node (lf 12819325083) (lf 7600896322462261133356) (lf 12819325083) (lf 12819325083)) (node (lf 104576584825608357357895706) (lf 1157518572252381198) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672121417788) (lf 10066509836) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270365) (lf 7600815248872875294748) (lf 9224281857446180896810) (lf 270365)) (node (lf 1515681) (lf 8043699249423435006004) (lf 1515681) (lf 1515681)) (node (lf 1056857) (lf 1157536165243994138) (lf 1056857) (lf 1056857)) (node (lf 3309863) (lf 1098993765584617484) (lf 3309863) (lf 3309863))) (node (node (lf 102815948431499) (lf 8043537107742221467678) (lf 102815948431499) (lf 102815948431499)) (node (lf 59928820162635) (lf 7896134315027861192776) (lf 59928820162635) (lf 59928820162635)) (node (lf 16846250187) (lf 1157559257941311558) (lf 16846250187) (lf 16846250187)) (node (lf 3490145) (lf 111060741341206) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1171471) (lf 6862900443329807499280) (lf 7305658333195195957270) (lf 1171471)) (node (lf 16443220149) (lf 9150485872852442087464) (lf 16443220149) (lf 16443220149)) (node (lf 103366625961301253300994070) (lf 891801246032773128) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136356019617974) (lf 6272631650169745866760) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 119307280507017) (lf 5829873772398985314328) (lf 8560181053094384680996) (lf 119307280507017)) (node (lf 8389107757) (lf 9298086849239174463532) (lf 8389107757) (lf 8389107757)) (node (lf 8191345281055680184474) (lf 10805755926) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056889) (lf 891795194289242124) (lf 1056889) (lf 1056889))) (node (node (lf 1368103) (lf 7527055294175667142684) (lf 9076861044835752968266) (lf 1368103)) (node (lf 179226167279687) (lf 9150485880549023481910) (lf 179226167279687) (lf 179226167279687)) (node (lf 9445732885817342951584) (lf 909817295487451172) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3424565) (lf 129751902421006) (lf 3424565) (lf 3424565))) (node (node (lf 90673421238059478307651596) (lf 8043600158137004769310) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12322848423588720623686) (lf 8043735291414593568844) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 130307900154029) (lf 1157552661676752978) (lf 130307900154029) (lf 130307900154029)) (node (lf 3375473) (lf 93469494558756) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 10134610055) (lf 3506553) (lf 115460130095146) (lf 10134610055)) (node (lf 11879702671) (lf 8855419026968287068190) (lf 11879702671) (lf 11879702671)) (node (lf 5436465169) (lf 1117005965742243918) (lf 5436465169) (lf 5436465169)) (node (lf 131956832059566) (lf 1157562559697469558) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 7600842263877932630150) (lf 7600833256674315042832) (lf 8560027925209495666714) (lf 7600842263877932630150)) (node (lf 3825655833) (lf 9298239969427482083368) (lf 3825655833) (lf 3825655833)) (node (lf 5973401685) (lf 90170758299660) (lf 5973401685) (lf 5973401685)) (node (lf 69827377979451) (lf 9224137723566407106568) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 981871590655615114) (lf 7895981166252251250712) (lf 8560181054193896308774) (lf 981871590655615114)) (node (lf 4228243487) (lf 8855274920576303972398) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 17248977012) (lf 14832804045) (lf 14832804045)) (node (lf 3457297) (lf 1062939679260966924) (lf 3457297) (lf 3457297))) (node (node (lf 57727649128485) (lf 8043618171436002656284) (lf 57727649128485) (lf 57727649128485)) (node (lf 14564270279) (lf 7896107285733515526202) (lf 14564270279) (lf 14564270279)) (node (lf 1621361844068098088) (lf 1157552658723962918) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3424585) (lf 7748380186566983991310) (lf 3424585) (lf 3424585)))) (node (node (node (lf 110510650499207) (lf 3441023) (lf 134153975529546) (lf 110510650499207)) (node (lf 7583703085) (lf 7600842277067709333544) (lf 7583703085) (lf 7583703085)) (node (lf 16174948497) (lf 1117012562812010586) (lf 16174948497) (lf 16174948497)) (node (lf 66528305913909) (lf 8559928836122088685576) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 936845490254913678) (lf 7822230214356251344912) (lf 7453376403172240179226) (lf 936845490254913678)) (node (lf 16711622825) (lf 7379508371979579588652) (lf 16711622825) (lf 16711622825)) (node (lf 14564368537) (lf 141303753916428) (lf 14564368537) (lf 14564368537)) (node (lf 1135045110511911098) (lf 9224317867551502254088) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 52228882915343) (lf 7379409283991684235292) (lf 9224480013630762303526) (lf 52228882915343)) (node (lf 1056825) (lf 1116988373556199470) (lf 1056825) (lf 1056825)) (node (lf 14967070927) (lf 1157552657650221078) (lf 14967070927) (lf 14967070927)) (node (lf 3375389) (lf 1107978974740693004) (lf 3375389) (lf 3375389))) (node (node (lf 8560118009301034123428) (lf 8855419025868775440412) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 129207314784459) (lf 9298140900131284402234) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315742795) (lf 1157554858015686698) (lf 7315742795) (lf 7315742795)) (node (lf 3293523) (lf 8707908115977032499214) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13624500363) (lf 6420169578360718196752) (lf 6125012669280108625942) (lf 13624500363)) (node (lf 12483739828) (lf 7527109343968265453608) (lf 12483739828) (lf 12483739828)) (node (lf 14564368595) (lf 17248092168) (lf 14564368595) (lf 14564368595)) (node (lf 69827109511255) (lf 6124994647185017716744) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 118208171532423) (lf 7600977371862391160848) (lf 9076545771971115532324) (lf 118208171532423)) (node (lf 16845856939) (lf 9297996777246626889772) (lf 16845856939) (lf 16845856939)) (node (lf 138003542139083) (lf 1157536164438687758) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067180221) (lf 11408850956) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1319069) (lf 6420241642551826022428) (lf 9224471008630530801706) (lf 1319069)) (node (lf 2105505) (lf 8043708256622689763380) (lf 2105505) (lf 2105505)) (node (lf 1827025) (lf 1157554856941944858) (lf 1827025) (lf 1827025)) (node (lf 3506473) (lf 1108015258624950284) (lf 3506473) (lf 3506473))) (node (node (lf 837765199746654346) (lf 7527046288075924013086) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12249124504285802504204) (lf 8855401035659521736776) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 68727060930667) (lf 945866983227408458) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195235) (lf 90170288537626) (lf 3195235) (lf 3195235)))) (node (node (node (lf 43433863667727) (lf 7895918111459421437968) (lf 9224119716864478986262) (lf 43433863667727)) (node (lf 1499191) (lf 7896125290236420390952) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 1157540562082611208) (lf 135804250415255) (lf 135804250415255)) (node (lf 2039929) (lf 9002749773083725561864) (lf 2039929) (lf 2039929))) (node (node (lf 972878685320454280) (lf 8043483061248158040088) (lf 8707773020082839044132) (lf 972878685320454280)) (node (lf 12685107357) (lf 8855401020266358947884) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956382669815962) (lf 11007172644) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105585) (lf 738675003700232204) (lf 2105585) (lf 2105585))) (node (node (lf 161631833489447) (lf 783712105525526556) (lf 8707908153360427843666) (lf 161631833489447)) (node (lf 113812943986823) (lf 7896134305132256542774) (lf 113812943986823) (lf 113812943986823)) (node (lf 1908967) (lf 1044925284308811812) (lf 1908967) (lf 1908967)) (node (lf 3391803) (lf 6051207674188580175886) (lf 3391803) (lf 3391803))) (node (node (lf 130303739125925) (lf 7600896314765679738910) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448519) (lf 9298239989218691383372) (lf 14027448519) (lf 14027448519)) (node (lf 139104127393965) (lf 1098993766457311314) (lf 139104127393965) (lf 139104127393965)) (node (lf 3482023) (lf 127554355527716) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 13355901063) (lf 3244411) (lf 135251339690026) (lf 13355901063)) (node (lf 12819226795) (lf 1080950780444147742) (lf 12819226795) (lf 12819226795)) (node (lf 7583965257) (lf 9150566962934502342742) (lf 7583965257) (lf 7583965257)) (node (lf 13577380161131920359472) (lf 747672307484426248) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1187857) (lf 774698309201002512) (lf 6272640667264605274138) (lf 1187857)) (node (lf 8120639541) (lf 1134999473530830888) (lf 8120639541) (lf 8120639541)) (node (lf 5973385289) (lf 93469293232140) (lf 5973385289) (lf 5973385289)) (node (lf 69827243630683) (lf 8707754990291166740488) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 33537051025421) (lf 819738703521300504) (lf 8560235097389424853030) (lf 33537051025421)) (node (lf 12819325103) (lf 9150485876150976970798) (lf 12819325103) (lf 12819325103)) (node (lf 14832738461) (lf 17249026170) (lf 14832738461) (lf 14832738461)) (node (lf 3277079) (lf 765703198936973324) (lf 3277079) (lf 3277079))) (node (node (lf 101716168335525) (lf 837755301054070812) (lf 101716168335525) (lf 101716168335525)) (node (lf 15638077641) (lf 7600977394952135344186) (lf 15638077641) (lf 15638077641)) (node (lf 128108608430249) (lf 1157559255793827878) (lf 128108608430249) (lf 128108608430249)) (node (lf 3195211) (lf 9002776797980024717326) (lf 3195211) (lf 3195211)))) (node (node (node (lf 110512261177481) (lf 5829855753602429288464) (lf 129756465823826) (lf 110512261177481)) (node (lf 11879702701) (lf 783718702595293224) (lf 11879702701) (lf 11879702701)) (node (lf 185823237144659) (lf 1135039055949430896) (lf 185823237144659) (lf 185823237144659)) (node (lf 1675405039931916340) (lf 91268592222216) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 30238650343447) (lf 7896026197850478526480) (lf 9002956948562189631514) (lf 30238650343447)) (node (lf 67623924883483) (lf 7896017206044386557996) (lf 67623924883483) (lf 67623924883483)) (node (lf 1794139) (lf 17248141326) (lf 1794139) (lf 1794139)) (node (lf 68727732084829) (lf 9529573388) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 122606218043535) (lf 8043492070646436053020) (lf 9002902914162754109482) (lf 122606218043535)) (node (lf 1564849) (lf 7600896326860307644468) (lf 1564849) (lf 1564849)) (node (lf 14966972575) (lf 1157562553255018518) (lf 14966972575) (lf 14966972575)) (node (lf 3490077) (lf 1044943972181000204) (lf 3490077) (lf 3490077))) (node (node (lf 32438747504683) (lf 1080949680932519964) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410416439435) (lf 1080966173606936634) (lf 120410416439435) (lf 120410416439435)) (node (lf 7181262891) (lf 1157562554597195818) (lf 7181262891) (lf 7181262891)) (node (lf 3539285) (lf 9224434964440348983310) (lf 3539285) (lf 3539285)))) (node (node (node (lf 5167521805) (lf 7600761199080276983824) (lf 7305649325995941199894) (lf 5167521805)) (node (lf 1482805) (lf 9150422822457658785832) (lf 1482805) (lf 1482805)) (node (lf 16443482325) (lf 738665108095639560) (lf 16443482325) (lf 16443482325)) (node (lf 1684415537923154006) (lf 9076473698983914684424) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 963857191877664902) (lf 7896134284241535614992) (lf 7748398213060121411620) (lf 963857191877664902)) (node (lf 4094124085) (lf 7600977387255553949740) (lf 4094124085) (lf 4094124085)) (node (lf 138003676356811) (lf 1062938032275816462) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445872510601273245884) (lf 15570108428) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 29140078370853) (lf 7527046286976412385308) (lf 9224281872839343685702) (lf 29140078370853)) (node (lf 1671368) (lf 8043744285419708792884) (lf 1671368) (lf 1671368)) (node (lf 1810641) (lf 747687708901818404) (lf 1810641) (lf 1810641)) (node (lf 3260715) (lf 84671925010446) (lf 3260715) (lf 3260715))) (node (node (lf 1053944579064422538) (lf 6862972508620426952734) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 15906513101) (lf 8855419050058031251528) (lf 15906513101) (lf 15906513101)) (node (lf 68726792233005) (lf 1062960573539254346) (lf 68726792233005) (lf 68726792233005)) (node (lf 3342691) (lf 111061009776666) (lf 3342691) (lf 3342691)))) (node (node (node (lf 113809185431691) (lf 6641584550441164013584) (lf 8560181045397803286550) (lf 113809185431691)) (node (lf 12416639127) (lf 7896134297435675148328) (lf 12416639127) (lf 12416639127)) (node (lf 135804116164807) (lf 1157559253780561928) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950812216) (lf 7748380183268449107976) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 50031738724379) (lf 6862900447727854010392) (lf 8707809048879858073636) (lf 50031738724379)) (node (lf 16980091061) (lf 9298140892434703007788) (lf 16980091061) (lf 16980091061)) (node (lf 8389369947) (lf 11409825834) (lf 8389369947) (lf 8389369947)) (node (lf 3318163) (lf 945840589646282764) (lf 3318163) (lf 3318163))) (node (node (lf 100616656707719) (lf 7600869292068403839004) (lf 100616656707719) (lf 100616656707719)) (node (lf 118211393151111) (lf 9298086854736732602422) (lf 118211393151111) (lf 118211393151111)) (node (lf 2023655) (lf 1157560355171254308) (lf 2023655) (lf 2023655)) (node (lf 3408193) (lf 8559982882616152113166) (lf 3408193) (lf 3408193))) (node (node (lf 8707709976289488486564) (lf 8855274911780210950174) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893198023) (lf 1135019264740130892) (lf 13893198023) (lf 13893198023)) (node (lf 1135037413930401964) (lf 1157562557281550418) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3195253) (lf 137449960325156) (lf 3195253) (lf 3195253)))))) (node (node (node (node (node (lf 106505) (lf 3252619) (lf 127554489745446) (lf 106505)) (node (lf 26941189349391) (lf 9150485867354883948574) (lf 26941189349391) (lf 26941189349391)) (node (lf 122609439662223) (lf 963883578411368526) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175128751) (lf 1157562558757945448) (lf 16175128751) (lf 16175128751))) (node (node (lf 113811198697611) (lf 9150341744470226436112) (lf 9224281846451064619030) (lf 113811198697611)) (node (lf 16577454263) (lf 8855401018067335692328) (lf 16577454263) (lf 16577454263)) (node (lf 9076798002144061571270) (lf 141296773742604) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812360888) (lf 9224119709167897591816) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 102814874558603) (lf 6715371531134182948888) (lf 9224434976534976888868) (lf 102814874558603)) (node (lf 4228341815) (lf 1135001672554086444) (lf 4228341815) (lf 4228341815)) (node (lf 8389369933) (lf 17248632906) (lf 8389369933) (lf 8389369933)) (node (lf 3514795) (lf 1125984577425457164) (lf 3514795) (lf 3514795))) (node (node (lf 1035923583082487942) (lf 8043600157037493141532) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1035945575865442438) (lf 9298122883533751631926) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15503777959) (lf 891803996489564198) (lf 15503777959) (lf 15503777959)) (node (lf 3547567) (lf 7453223274187839537166) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4899086345) (lf 3441021) (lf 129755660517446) (lf 4899086345)) (node (lf 7010555477762724118670) (lf 7600833269868454576168) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16174948559) (lf 9298276023513268551766) (lf 16174948559) (lf 16174948559)) (node (lf 16175145169) (lf 1125974681820692488) (lf 16175145169) (lf 16175145169))) (node (node (lf 82209907429036952849072140) (lf 7600842263873569800208) (lf 9076545766473557393434) (lf 82209907429036952849072140)) (node (lf 12416639145) (lf 7600842279266732589100) (lf 12416639145) (lf 12416639145)) (node (lf 8120901657) (lf 141300800765964) (lf 8120901657) (lf 8120901657)) (node (lf 13946306040904549089338) (lf 8560199052099731406856) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 990895282853224602) (lf 1080947481909264408) (lf 9076843010646034153510) (lf 990895282853224602)) (node (lf 860289795624386718) (lf 963865986225324078) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6376087583) (lf 765700457405693974) (lf 6376087583) (lf 6376087583)) (node (lf 3424537) (lf 1107976775717404684) (lf 3424537) (lf 3424537))) (node (node (lf 128104447402121) (lf 7896125283639350624284) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663051) (lf 8043708259921224646714) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465800) (lf 1157533967294447658) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3391821) (lf 9002902898769591320590) (lf 3391821) (lf 3391821)))) (node (node (node (lf 900812294652502150) (lf 7379382255796850196496) (lf 137454523727976) (lf 900812294652502150)) (node (lf 11879686289) (lf 7379517376979811090472) (lf 11879686289) (lf 11879686289)) (node (lf 14363033811) (lf 134151224172660) (lf 14363033811) (lf 14363033811)) (node (lf 139104664330421) (lf 127552476479496) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1252047979033116695) (lf 7896044212248988041232) (lf 9076861018447473901594) (lf 1252047979033116695)) (node (lf 16845873339) (lf 7896026213243641315372) (lf 16845873339) (lf 16845873339)) (node (lf 67626072694811) (lf 747686058359308302) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792889672658419804) (lf 945833992576417804) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8191210140627843072142) (lf 6346436651858344083484) (lf 8707773023381373927466) (lf 8191210140627843072142)) (node (lf 1548449) (lf 7600977391653600460852) (lf 1548449) (lf 1548449)) (node (lf 761945) (lf 891801247240732698) (lf 761945) (lf 761945)) (node (lf 3211559) (lf 1126010965704917004) (lf 3211559) (lf 3211559))) (node (node (lf 1342130966965370923) (lf 6862945487022662680606) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1053962173263995018) (lf 9150503904843137646664) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 2056427) (lf 1157552660871446598) (lf 2056427) (lf 2056427)) (node (lf 3408225) (lf 91269531746326) (lf 3408225) (lf 3408225)))) (node (node (node (lf 5167620109) (lf 6198817656675055681552) (lf 9002749780780306956310) (lf 5167620109)) (node (lf 12416622757) (lf 7822320299542938452008) (lf 12416622757) (lf 12416622757)) (node (lf 65426781003799) (lf 1157516372826439688) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775308983) (lf 9076491713382424199176) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10330573028833030774806) (lf 1080943083862753296) (lf 9224137738959569895460) (lf 10330573028833030774806)) (node (lf 4094074909) (lf 7896134299634698403884) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855771) (lf 1157560353694859278) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105473) (lf 738672804676943884) (lf 2105473) (lf 2105473))) (node (node (lf 11544101029) (lf 9297933718055750565916) (lf 9224471024023693590598) (lf 11544101029)) (node (lf 1468220762757857351) (lf 1135006070600597556) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1777825) (lf 891802890870751265) (lf 1777825) (lf 1777825)) (node (lf 3506477) (lf 111060204470286) (lf 3506477) (lf 3506477))) (node (node (lf 59926403964941) (lf 8043591150937750011934) (lf 59926403964941) (lf 59926403964941)) (node (lf 52232104534087) (lf 1117002667207360584) (lf 52232104534087) (lf 52232104534087)) (node (lf 132507057873069) (lf 1126010968322555978) (lf 132507057873069) (lf 132507057873069)) (node (lf 3178861) (lf 135250265948186) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 10134560903) (lf 3424633) (lf 137450094542886) (lf 10134560903)) (node (lf 97318524510375) (lf 8043735266125826129950) (lf 97318524510375) (lf 97318524510375)) (node (lf 5436465229) (lf 9150666037728258162766) (lf 5436465229) (lf 5436465229)) (node (lf 131957100691662) (lf 1126029660020228204) (lf 131957100691662) (lf 131957100691662))) (node (node (lf 113811198828687) (lf 6862963493724590800912) (lf 7305649328194964455450) (lf 113811198828687)) (node (lf 105015642742935) (lf 9150566937645734903848) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061472918) (lf 88521021014028) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056315) (lf 8560054936911655288840) (lf 2056315) (lf 2056315))) (node (node (lf 120409073901723) (lf 7895963151853741735960) (lf 9076563787469136674854) (lf 120409073901723)) (node (lf 4228309039) (lf 7896026214343152943150) (lf 4228309039) (lf 4228309039)) (node (lf 14832853197) (lf 17248878696) (lf 14832853197) (lf 14832853197)) (node (lf 3375377) (lf 909817289648668684) (lf 3375377) (lf 3375377))) (node (node (lf 22542605918217) (lf 7600896313666168111132) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259986953) (lf 9298276005921082507318) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129453998121) (lf 945847192018108454) (lf 62129453998121) (lf 62129453998121)) (node (lf 3260743) (lf 9002749776382260445198) (lf 3260743) (lf 3260743)))) (node (node (node (lf 40134926016521) (lf 3359103) (lf 115462277578826) (lf 40134926016521)) (node (lf 7583703087) (lf 774711503340535848) (lf 7583703087) (lf 7583703087)) (node (lf 14027432081) (lf 9298239996915272777818) (lf 14027432081) (lf 14027432081)) (node (lf 2007157) (lf 6124958618387998687240) (lf 2007157) (lf 2007157))) (node (node (lf 114908697059465) (lf 7379508356586416799760) (lf 9002776804577094483994) (lf 114908697059465)) (node (lf 12416622745) (lf 9297942734051098345516) (lf 12416622745) (lf 12416622745)) (node (lf 14564384921) (lf 129749620105228) (lf 14564384921) (lf 14564384921)) (node (lf 138555311341786) (lf 8707809033486695284744) (lf 138555311341786) (lf 138555311341786))) (node (node (lf 17044242358287) (lf 6420178592157042720796) (lf 9224434977634488516646) (lf 17044242358287)) (node (lf 499769) (lf 9150666020136072118318) (lf 499769) (lf 499769)) (node (lf 8523604047) (lf 945844442500841494) (lf 8523604047) (lf 8523604047)) (node (lf 3244315) (lf 1044928579017981964) (lf 3244315) (lf 3244315))) (node (node (lf 128105521160357) (lf 927827293601644572) (lf 128105521160357) (lf 128105521160357)) (node (lf 1486246157188972619) (lf 963872583295090746) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1117024664621220008) (lf 1157540564364312618) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3195219) (lf 9002920913168100835342) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13624270987) (lf 5829873768000938803216) (lf 137455329034356) (lf 13624270987)) (node (lf 16174686353) (lf 9150404808059149271080) (lf 16174686353) (lf 16174686353)) (node (lf 64327672045651) (lf 725157614459142152) (lf 64327672045651) (lf 64327672045651)) (node (lf 138554908508340) (lf 137448081276936) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 118207768879239) (lf 7896107262643771342864) (lf 7453232293481722200100) (lf 118207768879239)) (node (lf 16845889723) (lf 7822257251347178405932) (lf 16845889723) (lf 16845889723)) (node (lf 121510733439179) (lf 891801246435426318) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792886373586534460) (lf 10334978060) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270361) (lf 7895963154052764991516) (lf 8707809052178392956970) (lf 270361)) (node (lf 2105529) (lf 918833288486420532) (lf 2105529) (lf 2105529)) (node (lf 106390194915959185433296928) (lf 945844442769276954) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326247) (lf 1126015363751493644) (lf 3326247) (lf 3326247))) (node (node (lf 129205167038635) (lf 9150341752166807830558) (lf 129205167038635) (lf 129205167038635)) (node (lf 59929625469003) (lf 8855365006862502707272) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250155) (lf 1157560357452955718) (lf 16846250155) (lf 16846250155)) (node (lf 3514795) (lf 115458787917846) (lf 3514795) (lf 3514795)))) (node (node (node (lf 25840603766799) (lf 7379409277394614468624) (lf 7748380190965030502422) (lf 25840603766799)) (node (lf 16443154597) (lf 9298059825442386935848) (lf 16443154597) (lf 16443154597)) (node (lf 119311441748167) (lf 1157533965012746248) (lf 119311441748167) (lf 119311441748167)) (node (lf 136356019486902) (lf 7305649318299359805448) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 972865490711134344) (lf 6862891440528599253016) (lf 9076689887159191650340) (lf 972865490711134344)) (node (lf 8389107741) (lf 927836089694666796) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029675162) (lf 17248206870) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056881) (lf 909809593067159564) (lf 1056881) (lf 1056881))) (node (node (lf 30239724216359) (lf 7600842270470639566876) (lf 9224434997425697816650) (lf 30239724216359)) (node (lf 179226167328839) (lf 900819989488533558) (lf 179226167328839) (lf 179226167328839)) (node (lf 2900074) (lf 1157536165915082788) (lf 2900074) (lf 2900074)) (node (lf 3506485) (lf 134149948997646) (lf 3506485) (lf 3506485))) (node (node (lf 90673421238059478307602444) (lf 9150404802561591132190) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12322848423588720590862) (lf 8043744298613848326220) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 139104396091597) (lf 1062964971585765458) (lf 139104396091597) (lf 139104396091597)) (node (lf 3408241) (lf 108862657576996) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 11208351879) (lf 3539321) (lf 127554758180906) (lf 11208351879)) (node (lf 105015105904807) (lf 9150566932148176764958) (lf 105015105904807) (lf 105015105904807)) (node (lf 5436448841) (lf 1080980467258097748) (lf 5436448841) (lf 5436448841)) (node (lf 128658297176238) (lf 9126903816) (lf 128658297176238) (lf 128658297176238))) (node (node (lf 7600842271574581174410) (lf 7822194185559232315408) (lf 8707601877799440515098) (lf 7600842271574581174410)) (node (lf 8120639543) (lf 1080956278002286632) (lf 8120639543) (lf 8120639543)) (node (lf 5973401673) (lf 141298250317836) (lf 5973401673) (lf 5973401673)) (node (lf 68727732002907) (lf 7453376393276635529224) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 981886983952629915) (lf 7600842268271616311320) (lf 9076689888258703278118) (lf 981886983952629915)) (node (lf 8523341871) (lf 9297996778346138517550) (lf 8523341871) (lf 8523341871)) (node (lf 16980353237) (lf 16510099574) (lf 16980353237) (lf 16980353237)) (node (lf 3490065) (lf 1098968476816801804) (lf 3490065) (lf 3490065))) (node (node (lf 57727112224777) (lf 8855274910680699322396) (lf 57727112224777) (lf 57727112224777)) (node (lf 15638012103) (lf 8043681238323460374586) (lf 15638012103) (lf 15638012103)) (node (lf 1621357445551554600) (lf 1062940782329954342) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3457353) (lf 7453250295785603809294) (lf 3457353) (lf 3457353)))) (node (node (node (lf 110512261111943) (lf 3473791) (lf 135253487173706) (lf 110512261111943)) (node (lf 3288670225) (lf 8043564134837543878696) (lf 3288670225) (lf 3288670225)) (node (lf 1728595) (lf 1135026961321525338) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 82472499068936) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7674638256168252850312) (lf 7896017190651223769104) (lf 7748524308352129875994) (lf 7674638256168252850312)) (node (lf 16711622809) (lf 7527082324569524437036) (lf 16711622809) (lf 16711622809)) (node (lf 16711885001) (lf 137449758998540) (lf 16711885001) (lf 16711885001)) (node (lf 138004414546106) (lf 9224416946743304585224) (lf 138004414546106) (lf 138004414546106))) (node (node (lf 52231030431771) (lf 7526983236581629083676) (lf 7453376411968333201450) (lf 52231030431771)) (node (lf 96718788214909369626001440) (lf 1135002772065714222) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070879) (lf 1157554856673509398) (lf 14967070879) (lf 14967070879)) (node (lf 3391773) (lf 1125993373518610444) (lf 3391773) (lf 3391773))) (node (node (lf 8560118009301034123400) (lf 9150566931048665137180) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 120410282221707) (lf 981886981804605498) (lf 120410282221707) (lf 120410282221707)) (node (lf 7315742763) (lf 1157559256062263338) (lf 7315742763) (lf 7315742763)) (node (lf 3342675) (lf 9224416950041839468558) (lf 3342675) (lf 3342675)))) (node (node (node (lf 909820593553129611) (lf 6641530507245635469328) (lf 7305604289999667413014) (lf 909820593553129611)) (node (lf 1491124) (lf 7600896320263237877800) (lf 1491124) (lf 1491124)) (node (lf 14832804051) (lf 725162012505718792) (lf 14832804051) (lf 14832804051)) (node (lf 69827109511223) (lf 7305586267904576503816) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 118209782210711) (lf 7896125277042280857616) (lf 9224119724561060380708) (lf 118209782210711)) (node (lf 16845856923) (lf 837764097147093036) (lf 16845856923) (lf 16845856923)) (node (lf 122610245066955) (lf 945844441963970574) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445872513900345131196) (lf 13288128524) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1319065) (lf 6641602571436743295004) (lf 7748542346939895201862) (lf 1319065)) (node (lf 9445588753034933305504) (lf 927840487741177908) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105567) (lf 1157560354500165658) (lf 2105567) (lf 2105567)) (node (lf 3522857) (lf 1126029657402867724) (lf 3522857) (lf 3522857))) (node (node (lf 1053944579064430763) (lf 7895981169550786134046) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14027432139) (lf 9150548940839411433544) (lf 14027432139) (lf 14027432139)) (node (lf 68727060930637) (lf 945866981079924810) (lf 68727060930637) (lf 68727060930637)) (node (lf 3228003) (lf 91269800181786) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1216014783430656015) (lf 8043492064049366286352) (lf 7305676347593705472022) (lf 1216014783430656015)) (node (lf 65424633159703) (lf 8043699242826365239336) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976631495) (lf 1157552656710696968) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528440393833) (lf 9224110701968642834440) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1269787) (lf 702645113209454616) (lf 9002920925262728740900) (lf 1269787)) (node (lf 16980091067) (lf 9150548925446248644652) (lf 16980091067) (lf 16980091067)) (node (lf 1810525) (lf 11141390374) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 747682203089190924) (lf 3219847) (lf 3219847))) (node (node (lf 161631833538599) (lf 6862999529118679597084) (lf 9003074072938827055186) (lf 161631833538599)) (node (lf 127008023060679) (lf 8043708257722201391158) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577798375) (lf 1157552658589745188) (lf 16577798375) (lf 16577798375)) (node (lf 3440955) (lf 6272568603073497448462) (lf 3440955) (lf 3440955))) (node (node (lf 130304007577765) (lf 7822257243650597011486) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858267791) (lf 1080976069211586636) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135039063399416012) (lf 1108000967859552338) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3506545) (lf 129753378816036) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 13356032135) (lf 3277179) (lf 137450362978346) (lf 13356032135)) (node (lf 11745452175) (lf 6420241649148895789096) (lf 11745452175) (lf 11745452175)) (node (lf 5436416017) (lf 9298140915524447191126) (lf 5436416017) (lf 5436416017)) (node (lf 111225898279994892218925104) (lf 891787497707765768) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 9346855575561) (lf 6641611572038928285712) (lf 7305658335394219212826) (lf 9346855575561)) (node (lf 3825541145) (lf 6641611587432091074604) (lf 3825541145) (lf 3825541145)) (node (lf 8120901717) (lf 141298653020172) (lf 8120901717) (lf 8120901717)) (node (lf 69827243630651) (lf 9002902895471056437256) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 51129237069837) (lf 8043618169236979400728) (lf 8707809049979369701414) (lf 51129237069837)) (node (lf 12819325087) (lf 7600977388355065577518) (lf 12819325087) (lf 12819325087)) (node (lf 16980353181) (lf 1157509776696098838) (lf 16980353181) (lf 16980353181)) (node (lf 3293463) (lf 945847186716147724) (lf 3293463) (lf 3293463))) (node (node (lf 92919941079177) (lf 8043681221830785957916) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027399305) (lf 8043699252721969889338) (lf 14027399305) (lf 14027399305)) (node (lf 136905372803273) (lf 1107976778603741222) (lf 136905372803273) (lf 136905372803273)) (node (lf 3244363) (lf 9224137726864941989902) (lf 3244363) (lf 3244363)))) (node (node (node (lf 110512261243017) (lf 6198790635077291409424) (lf 134154512400466) (lf 110512261243017)) (node (lf 11879702697) (lf 7379508369780556333096) (lf 11879702697) (lf 11879702697)) (node (lf 185823505580115) (lf 1135043453995942008) (lf 185823505580115) (lf 185823505580115)) (node (lf 1675407238955171892) (lf 93467615510536) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 47830836387863) (lf 9150404794865009737744) (lf 9224317877447106904090) (lf 47830836387863)) (node (lf 11585104751533025091610) (lf 8043591158634331406380) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 67626206978075) (lf 1157507577135939598) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727732019261) (lf 738668406630367244) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 7010483411371519295630) (lf 8855148809891132719132) (lf 9076689890457726533674) (lf 7010483411371519295630)) (node (lf 1564833) (lf 8043618184630142189620) (lf 1564833) (lf 1564833)) (node (lf 1004422578034032798) (lf 1157515274522755098) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3359007) (lf 1126008766681628684) (lf 3359007) (lf 3359007))) (node (node (lf 1342104577880981547) (lf 1116978477951549468) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 129207314768011) (lf 9298276008120105762874) (lf 129207314768011) (lf 129207314768011)) (node (lf 1941739) (lf 909835987185123398) (lf 1941739) (lf 1941739)) (node (lf 3473751) (lf 9224470993237368012814) (lf 3473751) (lf 3473751)))) (node (node (node (lf 24740957921293) (lf 7822122127965194256400) (lf 7453223278585886048278) (lf 24740957921293)) (node (lf 1387141674337476644) (lf 9297996775047603634216) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 1098999269854716114) (lf 738678858701897736) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1684415537923153974) (lf 9224047651573859532808) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 963870386419859607) (lf 8043708236831480463376) (lf 8560054952304818077732) (lf 963870386419859607)) (node (lf 4094124077) (lf 8043699245025388494892) (lf 4094124077) (lf 4094124077)) (node (lf 122610245001371) (lf 1157554856136638478) (lf 122610245001371) (lf 122610245001371)) (node (lf 14093889002893577470014) (lf 15838576652) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 3020234789) (lf 7600833263271384809500) (lf 8707809067571555745862) (lf 3020234789)) (node (lf 1736904) (lf 963869284760207412) (lf 1736904) (lf 1736904)) (node (lf 2105565) (lf 1157516374705487908) (lf 2105565) (lf 2105565)) (node (lf 3309867) (lf 90169483231246) (lf 3309867) (lf 3309867))) (node (node (lf 1417261) (lf 7895990176750040891422) (lf 1417261) (lf 1417261)) (node (lf 15906611405) (lf 9150566955237920948296) (lf 15906611405) (lf 15906611405)) (node (lf 13429788193594314407980) (lf 1157554860163170378) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3178857) (lf 115459056353306) (lf 3178857) (lf 3178857)))) (node (node (node (lf 96216999387271) (lf 7379454313390888255504) (lf 8560199059796312801302) (lf 96216999387271)) (node (lf 16577405111) (lf 8043708250025619996712) (lf 16577405111) (lf 16577405111)) (node (lf 118211661586583) (lf 1157560353292206088) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955257345633878072) (lf 8560036922513145774088) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 50031738740763) (lf 7379409281792660979736) (lf 9002956954059747770404) (lf 50031738740763)) (node (lf 12684992669) (lf 981879285223211052) (lf 12684992669) (lf 12684992669)) (node (lf 6241869853) (lf 17248370730) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 1044919782924828684) (lf 3350935) (lf 3350935))) (node (node (lf 127005875314855) (lf 8043591149838238384156) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035945575865450695) (lf 954863185017077814) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1892551) (lf 1125990077601628196) (lf 1892551) (lf 1892551)) (node (lf 3440961) (lf 9002704740385986658318) (lf 3440961) (lf 3440961))) (node (node (lf 1062952877965025450) (lf 9150422816960100646942) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 14966972619) (lf 8043744299713359953998) (lf 14966972619) (lf 14966972619)) (node (lf 1135039063399170220) (lf 1157554862176436328) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3277173) (lf 93469628776486) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 303113) (lf 3277175) (lf 129753513033766) (lf 303113)) (node (lf 25841409253391) (lf 7600977379558972555294) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893165199) (lf 8855419053356566134862) (lf 13893165199) (lf 13893165199)) (node (lf 16174932143) (lf 1157559260491448428) (lf 16174932143) (lf 16174932143))) (node (node (lf 96217938911367) (lf 756683910691487760) (lf 9224434968838395494422) (lf 96217938911367)) (node (lf 12282290327) (lf 9150548923247225389096) (lf 12282290327) (lf 12282290327)) (node (lf 8191327264458147414166) (lf 1318924) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854497302812229816) (lf 7305676339897124077576) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 120407060603019) (lf 7379454317788934766616) (lf 9224480012531250675748) (lf 120407060603019)) (node (lf 4228341807) (lf 7527082325669036064814) (lf 4228341807) (lf 4228341807)) (node (lf 6241755165) (lf 14094180434) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 747687700647411724) (lf 3547567) (lf 3547567))) (node (node (lf 1035927981128999046) (lf 819740902544556060) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1646665) (lf 981884782781349942) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 1157533967026012198) (lf 1908841) (lf 1908841)) (node (lf 3162439) (lf 7748371179367729233934) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4899151881) (lf 3473789) (lf 134153707094086) (lf 4899151881)) (node (lf 1450033) (lf 7895981175048344272936) (lf 1450033) (lf 1450033)) (node (lf 14027448465) (lf 1117010363788755030) (lf 14027448465) (lf 14027448465)) (node (lf 16175145137) (lf 78074452492296) (lf 16175145137) (lf 16175145137))) (node (node (lf 82209907429036952849072136) (lf 7895990169053459496976) (lf 9224119719063502241818) (lf 82209907429036952849072136)) (node (lf 12416639129) (lf 7895990184446622285868) (lf 12416639129) (lf 12416639129)) (node (lf 14564384981) (lf 115459526115340) (lf 14564384981) (lf 14564384981)) (node (lf 139105067163867) (lf 8707773004689676255240) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 990895282853224602) (lf 1134990677437808664) (lf 9224416963235979001894) (lf 990895282853224602)) (node (lf 516157) (lf 8855419035764380090414) (lf 516157) (lf 516157)) (node (lf 6376054863) (lf 1157518572789252118) (lf 6376054863) (lf 6376054863)) (node (lf 3473689) (lf 1125991174495322124) (lf 3473689) (lf 3473689))) (node (node (lf 97318121808009) (lf 8043699236229295472668) (lf 97318121808009) (lf 97318121808009)) (node (lf 50033081294923) (lf 8043735281518988918842) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117024664621465768) (lf 909820594022334506) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3457357) (lf 9076689875064563744782) (lf 3457357) (lf 3457357)))) (node (node (node (lf 900812294652559497) (lf 7822104113566684741648) (lf 134156257230956) (lf 900812294652559497)) (node (lf 16174686381) (lf 7600878305864728363048) (lf 16174686381) (lf 16174686381)) (node (lf 14631469267) (lf 137449759055994) (lf 14631469267) (lf 14631469267)) (node (lf 138555110105300) (lf 129751499767816) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 87421443301511) (lf 8043618164838932889616) (lf 9224434971037418749978) (lf 87421443301511)) (node (lf 138001394393259) (lf 819749698637578284) (lf 138001394393259) (lf 138001394393259)) (node (lf 67626072629275) (lf 1157516373229092878) (lf 67626072629275) (lf 67626072629275)) (node (lf 114852675792889672658419772) (lf 1062927584632881164) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1318945) (lf 6862945485923151052828) (lf 9002920928561263624234) (lf 1318945)) (node (lf 2105533) (lf 7822338320538517733428) (lf 2105533) (lf 2105533)) (node (lf 761937) (lf 891797397272313882) (lf 761937) (lf 761937)) (node (lf 3227943) (lf 1044950569250865164) (lf 3227943) (lf 3227943))) (node (node (lf 102816082665643) (lf 7379454321087469649950) (lf 102816082665643) (lf 102816082665643)) (node (lf 1053962173398212746) (lf 9298077857433082495048) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1925323) (lf 1062958374515998790) (lf 1925323) (lf 1925323)) (node (lf 3440993) (lf 93468555034646) (lf 3440993) (lf 3440993)))) (node (node (node (lf 5167751181) (lf 6346391609265000529936) (lf 9076536757075279380502) (lf 5167751181)) (node (lf 16443187381) (lf 7896107275837910876200) (lf 16443187381) (lf 16443187381)) (node (lf 65427317907479) (lf 765700456466169864) (lf 65427317907479) (lf 65427317907479)) (node (lf 135805189939383) (lf 9224065665972369047560) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 84628054252200188107210760) (lf 1116971880881782800) (lf 7453376408669798318116) (lf 84628054252200188107210760)) (node (lf 8389107765) (lf 8043708252224643252268) (lf 8389107765) (lf 8389107765)) (node (lf 138003407790235) (lf 1125988427059118094) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056895) (lf 747680004065902604) (lf 1056895) (lf 1056895))) (node (node (lf 12080971941) (lf 774704906270769180) (lf 8707809069770579001418) (lf 12080971941)) (node (lf 1468220762757857351) (lf 8043618185729653817398) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105553) (lf 891802896977936420) (lf 2105553) (lf 2105553)) (node (lf 3522863) (lf 115458251046926) (lf 3522863) (lf 3522863))) (node (node (lf 59926403915789) (lf 6863008537417445982238) (lf 59926403915789) (lf 59926403915789)) (node (lf 43435743043599) (lf 1135017065716875336) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127639757) (lf 1157562556744679498) (lf 139104127639757) (lf 139104127639757)) (node (lf 3244397) (lf 137449289236506) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 11208302727) (lf 3449251) (lf 108863060230186) (lf 11208302727)) (node (lf 11879702699) (lf 8043744273325080887326) (lf 11879702699) (lf 11879702699)) (node (lf 5436465225) (lf 1080977168723214414) (lf 5436465225) (lf 5436465225)) (node (lf 131957100691630) (lf 1157562559026380908) (lf 131957100691630) (lf 131957100691630))) (node (node (lf 6420178585566483398790) (lf 7379472327789397770256) (lf 7453223280784909303834) (lf 6420178585566483398790)) (node (lf 9076653869361651826838) (lf 9298140890235679752232) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 141297579147276) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69827377979499) (lf 8707628889501600137224) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 120409073868939) (lf 756688308737998872) (lf 9224137740059081523238) (lf 120409073868939)) (node (lf 4228309023) (lf 9150404811357684154414) (lf 4228309023) (lf 4228309023)) (node (lf 16980353243) (lf 17248911468) (lf 16980353243) (lf 16980353243)) (node (lf 3408145) (lf 945846087204503564) (lf 3408145) (lf 3408145))) (node (node (lf 57727112241189) (lf 7822257242551085383708) (lf 57727112241189) (lf 57727112241189)) (node (lf 12101532535098593320968) (lf 1116992771602710582) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 66527500509225) (lf 1157540564095877158) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293511) (lf 9076536752677232869390) (lf 3293511) (lf 3293511)))) (node (node (node (lf 40134926082057) (lf 3383707) (lf 127556905664586) (lf 40134926082057)) (node (lf 3288703017) (lf 6641611585233067819048) (lf 3288703017) (lf 3288703017)) (node (lf 16174948553) (lf 1080983765792981082) (lf 16174948553) (lf 16174948553)) (node (lf 68727597867093) (lf 6272532570977943535624) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 792721505079378056) (lf 7527082309176361648144) (lf 9076563780872066908186) (lf 792721505079378056)) (node (lf 16711622837) (lf 783720901618548780) (lf 16711622837) (lf 16711622837)) (node (lf 14564368585) (lf 141303082745868) (lf 14564368585) (lf 14564368585)) (node (lf 138555311341754) (lf 9002956938666584981512) (lf 138555311341754) (lf 138555311341754))) (node (node (lf 34636696870935) (lf 6641539521041959993372) (lf 9076897053841562697766) (lf 34636696870935)) (node (lf 499761) (lf 9298239972726016966702) (lf 499761) (lf 499761)) (node (lf 8523603999) (lf 1157540563022135318) (lf 8523603999) (lf 8523603999)) (node (lf 3277083) (lf 1062942977795899404) (lf 3277083) (lf 3277083))) (node (node (lf 128104447385737) (lf 8043735265026314502172) (lf 128104447385737) (lf 128104447385737)) (node (lf 120410416455883) (lf 8855419042361449857082) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925227) (lf 1044928582843695146) (lf 1925227) (lf 1925227)) (node (lf 3227987) (lf 9224281842053018107918) (lf 3227987) (lf 3227987)))) (node (node (node (lf 11476885643) (lf 6198808649475800924176) (lf 137455463252086) (lf 11476885643)) (node (lf 12550856885) (lf 819747499614322728) (lf 12550856885) (lf 12550856885)) (node (lf 12544308438262711230546) (lf 1157503178686709768) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1135043461982617780) (lf 5682272789415183171592) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 118209782161559) (lf 9150485859658302554128) (lf 7748380198661611896868) (lf 118209782161559)) (node (lf 138001528610987) (lf 7896044227642150830124) (lf 138001528610987) (lf 138001528610987)) (node (lf 138003542139091) (lf 1157533965415399438) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245805) (lf 11006148620) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270353) (lf 8043537106642709839900) (lf 9224317886243199926314) (lf 270353)) (node (lf 1450145) (lf 7822347327737772490804) (lf 1450145) (lf 1450145)) (node (lf 1827037) (lf 1157540563290570778) (lf 1827037) (lf 1827037)) (node (lf 3424553) (lf 1062977062656868364) (lf 3424553) (lf 3424553))) (node (node (lf 129204227498123) (lf 6420241643651337650206) (lf 129204227498123) (lf 129204227498123)) (node (lf 59928551710733) (lf 9150512912042392404040) (lf 59928551710733) (lf 59928551710733)) (node (lf 15772246187) (lf 1126008769299300422) (lf 15772246187) (lf 15772246187)) (node (lf 3539297) (lf 135249997512726) (lf 3539297) (lf 3539297)))) (node (node (node (lf 43432789811215) (lf 7526983229984559317008) (lf 8707610882799672016918) (lf 43432789811215)) (node (lf 134702591025317) (lf 900812292907139112) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748119) (lf 1157536164036034568) (lf 119311441748119) (lf 119311441748119)) (node (lf 1117028512710705334) (lf 7748371176069194350600) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 972878685320454294) (lf 7379400274593406222360) (lf 9224263839749136498724) (lf 972878685320454294)) (node (lf 12685107381) (lf 954857687458938924) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029609626) (lf 10805788698) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105597) (lf 1107967979624251404) (lf 2105597) (lf 2105597))) (node (node (lf 1324087980348211239) (lf 7895990175650529263644) (lf 9224471026222716846154) (lf 1324087980348211239)) (node (lf 118211393167559) (lf 9298077847537477845046) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925351) (lf 1157540563961659428) (lf 1925351) (lf 1925351)) (node (lf 3424567) (lf 135249460641806) (lf 3424567) (lf 3424567))) (node (node (lf 97318390292645) (lf 7379535385880762466334) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448523) (lf 8855419052257054507084) (lf 14027448523) (lf 14027448523)) (node (lf 139104396091565) (lf 1157554860700041298) (lf 139104396091565) (lf 139104396091565)) (node (lf 3441009) (lf 111061680865316) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 13355835527) (lf 3187075) (lf 129753781469226) (lf 13355835527)) (node (lf 96218744414351) (lf 9298140884738121613342) (lf 96218744414351) (lf 96218744414351)) (node (lf 7583965261) (lf 1135023662786642004) (lf 7583965261) (lf 7583965261)) (node (lf 1974385) (lf 675614712372756488) (lf 1974385) (lf 1974385))) (node (node (lf 7600842271574581174406) (lf 7895981161854204739600) (lf 9002749782979330211866) (lf 7600842271574581174406)) (node (lf 3825639465) (lf 9298275998224501112872) (lf 3825639465) (lf 3825639465)) (node (lf 8120901719) (lf 91270269943820) (lf 8120901719) (lf 8120901719)) (node (lf 68727732002875) (lf 7748524298456525225992) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 981886983818403978) (lf 7379508360984463310872) (lf 8560199068592405823526) (lf 981886983818403978)) (node (lf 8523341855) (lf 837765196658720814) (lf 8523341855) (lf 8523341855)) (node (lf 14832803997) (lf 17248993398) (lf 14832803997) (lf 14832803997)) (node (lf 3522833) (lf 1107975676205760524) (lf 3522833) (lf 3522833))) (node (node (lf 89464347826477860678565896) (lf 9150422815860589019164) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 13490512009) (lf 8855337977568157040698) (lf 13490512009) (lf 13490512009)) (node (lf 1621361843598065704) (lf 1157554857747251238) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3490121) (lf 7748398200965493506062) (lf 3490121) (lf 3490121)))) (node (node (node (lf 92919001391241) (lf 3506559) (lf 137452510462026) (lf 92919001391241)) (node (lf 7583703081) (lf 8855220874082240544808) (lf 7583703081) (lf 7583703081)) (node (lf 50033618231379) (lf 9298276037806919712880) (lf 50033618231379) (lf 50033618231379)) (node (lf 1675407239156768852) (lf 84671522357256) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 936845490254913672) (lf 8043591143241168617488) (lf 9224263834251578359834) (lf 936845490254913672)) (node (lf 1531963) (lf 7600869300864496861228) (lf 1531963) (lf 1531963)) (node (lf 14564270233) (lf 141304022384652) (lf 14564270233) (lf 14564270233)) (node (lf 2072701) (lf 9076861008551869251592) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614550798358) (lf 7600770212876601507868) (lf 8560181056392919564330) (lf 86441664369572614550798358)) (node (lf 1564861) (lf 819754096684089396) (lf 1564861) (lf 1564861)) (node (lf 14967038159) (lf 1157560354231730198) (lf 14967038159) (lf 14967038159)) (node (lf 3440925) (lf 909835981346619404) (lf 3440925) (lf 3440925))) (node (node (lf 8560118009301034107016) (lf 9298140883638609985564) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 129206375243915) (lf 9150666026733141884986) (lf 129206375243915) (lf 129206375243915)) (node (lf 8255266891) (lf 1107978977626996778) (lf 8255266891) (lf 8255266891)) (node (lf 3391829) (lf 9003074035555431710734) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1946296333) (lf 6862891436130552741904) (lf 6125057705276382412822) (lf 1946296333)) (node (lf 1523892) (lf 8043618178033072422952) (lf 1523892) (lf 1523892)) (node (lf 16443416787) (lf 1157507576733286408) (lf 16443416787) (lf 16443416787)) (node (lf 66528440148023) (lf 7748308125674411048968) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 118209782145159) (lf 8043699229632225706000) (lf 7305676355290286866468) (lf 118209782145159)) (node (lf 138001260044443) (lf 7527172396562072010796) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003676356819) (lf 1157540562485264398) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445872513900345000124) (lf 13556596748) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319057) (lf 6862963500321660567580) (lf 8707773038774536716358) (lf 1319057)) (node (lf 14295867593) (lf 8043735278220454035508) (lf 14295867593) (lf 14295867593)) (node (lf 1826977) (lf 1157562553523453978) (lf 1826977) (lf 1826977)) (node (lf 3195179) (lf 1126035154961088524) (lf 3195179) (lf 3195179))) (node (node (lf 1053937981860438154) (lf 8043555122140730982430) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14832738507) (lf 9298122893429356281928) (lf 14832738507) (lf 14832738507)) (node (lf 68727060930605) (lf 1157540566511796298) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260771) (lf 93468823470106) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1216014783430770703) (lf 6346436645261274316816) (lf 7453250300183650320406) (lf 1216014783430770703)) (node (lf 11437512784544570728486) (lf 9298077839840896450600) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 135804653068499) (lf 1157554855733985288) (lf 135804653068499) (lf 135804653068499)) (node (lf 66528306077785) (lf 7305658325498614562824) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 32437673631771) (lf 6198817661073102192664) (lf 9076707901557701165092) (lf 32437673631771)) (node (lf 12685058221) (lf 9298122878036193493036) (lf 12685058221) (lf 12685058221)) (node (lf 6241869909) (lf 17248337958) (lf 6241869909) (lf 6241869909)) (node (lf 3252619) (lf 765696601867108364) (lf 3252619) (lf 3252619))) (node (node (lf 100617059377319) (lf 7379508363183486566428) (lf 9224435001823744327762) (lf 100617059377319)) (node (lf 118210990497927) (lf 8855364996966898057270) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257863) (lf 1062939679260966945) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 8559964868217642598414) (lf 3350935) (lf 3350935))) (node (node (lf 130304812884133) (lf 7896044219945569435678) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027448463) (lf 9298276018015710412876) (lf 14027448463) (lf 14027448463)) (node (lf 1135039063399415980) (lf 1157560358258262098) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3539313) (lf 134151425392676) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 7305658333200028598407) (lf 3375485) (lf 111063962566726) (lf 7305658333200028598407)) (node (lf 12819226791) (lf 6862963506918730334248) (lf 12819226791) (lf 12819226791)) (node (lf 7583965201) (lf 981902374967394390) (lf 7583965201) (lf 7583965201)) (node (lf 16175177961) (lf 909801896485683208) (lf 16175177961) (lf 16175177961))) (node (node (lf 26939175854089) (lf 6862972500923845558288) (lf 8560036932408750424090) (lf 26939175854089)) (node (lf 8120639529) (lf 6862972516317008347180) (lf 8120639529) (lf 8120639529)) (node (lf 5973385241) (lf 108862456250380) (lf 5973385241) (lf 5973385241)) (node (lf 69827243499579) (lf 9076689871766028861448) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10478164998020239958042) (lf 7822320290746845429784) (lf 9076743931454231822374) (lf 10478164998020239958042)) (node (lf 12819292335) (lf 9298077843139431333934) (lf 12819292335) (lf 12819292335)) (node (lf 6376087639) (lf 1157515274254319638) (lf 6376087639) (lf 6376087639)) (node (lf 3326231) (lf 1044926379994693644) (lf 3326231) (lf 3326231))) (node (node (lf 128104447402149) (lf 900805695837372444) (lf 128104447402149) (lf 128104447402149)) (node (lf 14564270217) (lf 8855355991966666555450) (lf 14564270217) (lf 14564270217)) (node (lf 136905372803241) (lf 1157560355305472038) (lf 136905372803241) (lf 136905372803241)) (node (lf 3260747) (lf 7748524301755060109326) (lf 3260747) (lf 3260747)))) (node (node (node (lf 756688309946753158) (lf 6346364587667236257808) (lf 135254024044626) (lf 756688309946753158)) (node (lf 11879702673) (lf 7600869298665473605672) (lf 11879702673) (lf 11879702673)) (node (lf 185823505596499) (lf 10805583884) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104933028053) (lf 108860778528776) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 47832447000599) (lf 819734305474789392) (lf 8707908122574102265882) (lf 47832447000599)) (node (lf 94905178124558541550600218) (lf 810742499382820908) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52232909905995) (lf 1157509776159227918) (lf 52232909905995) (lf 52232909905995)) (node (lf 68727731888189) (lf 765690004797243404) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 8191075032088930599054) (lf 9150296715071022415900) (lf 9224263843047671382058) (lf 8191075032088930599054)) (node (lf 2105535) (lf 837768495193604148) (lf 2105535) (lf 2105535)) (node (lf 778333) (lf 1157516374034399258) (lf 778333) (lf 778333)) (node (lf 3178789) (lf 945866977925742604) (lf 3178789) (lf 3178789))) (node (node (lf 10994736881380318609451) (lf 1134992876461064220) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1053962173398221003) (lf 1116994970625966138) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16846266603) (lf 1157536168196784198) (lf 16846266603) (lf 16846266603)) (node (lf 3391835) (lf 9224480000436622770190) (lf 3391835) (lf 3391835)))) (node (node (node (lf 42333143965709) (lf 7895909104260166680592) (lf 7748371183765775745046) (lf 42333143965709)) (node (lf 11363716799950966136868) (lf 837761898123837480) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1761367) (lf 1157515273314795528) (lf 1761367) (lf 1761367)) (node (lf 1684412239320891446) (lf 6125012661583527231496) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 963870386017198214) (lf 8043744265628499492880) (lf 8707628904894762926116) (lf 963870386017198214)) (node (lf 4094124061) (lf 9298077842039919706156) (lf 4094124061) (lf 4094124061)) (node (lf 138003676356763) (lf 1098966829294845966) (lf 138003676356763) (lf 138003676356763)) (node (lf 115457138711704186634616894) (lf 16375513100) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1315079681447624741) (lf 7822194192156302082076) (lf 9002956972751445442630) (lf 1315079681447624741)) (node (lf 1736908) (lf 8855419039062914973748) (lf 1736908) (lf 1736908)) (node (lf 1810593) (lf 765702099425329185) (lf 1810593) (lf 1810593)) (node (lf 3326251) (lf 91268994875406) (lf 3326251) (lf 3326251))) (node (node (lf 24741897609229) (lf 8043564129339985739806) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472298815690) (lf 9298239987019668127816) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 13429788191944845393964) (lf 1098989370558283850) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3211625) (lf 127553684439066) (lf 3211625) (lf 3211625)))) (node (node (node (lf 113809185431687) (lf 7527028265980833103888) (lf 8707773012386257649686) (lf 113809185431687)) (node (lf 101717107859607) (lf 8855364989270316662824) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164759) (lf 1125988426656464904) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775554793) (lf 8707610875103090622472) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1270046982769180699) (lf 7600770210677578252312) (lf 9076743930354720194596) (lf 1270046982769180699)) (node (lf 16980091053) (lf 1080958477025542188) (lf 16980091053) (lf 16980091053)) (node (lf 6241820749) (lf 13288874054) (lf 6241820749) (lf 6241820749)) (node (lf 3416479) (lf 1062934181702746124) (lf 3416479) (lf 3416479))) (node (node (lf 100617059360903) (lf 810733703289798684) (lf 100617059360903) (lf 100617059360903)) (node (lf 963883583378350214) (lf 8043744286519220420662) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1892519) (lf 1157562554194542628) (lf 1892519) (lf 1892519)) (node (lf 3473729) (lf 9076491716680959082510) (lf 3473729) (lf 3473729))) (node (node (lf 1062952877965025444) (lf 9297996769550045495326) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 122609439694991) (lf 8855401038958056620110) (lf 122609439694991) (lf 122609439694991)) (node (lf 16175161551) (lf 1157559260223012968) (lf 16175161551) (lf 16175161551)) (node (lf 3309941) (lf 108862791794726) (lf 3309941) (lf 3309941)))))))
set_option maxRecDepth 524288 in
private def p33496 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f2e41187b68e0b1c143e5854ca54315343e187098e1220b491c47a985d61ea294fc373003d1ea628285db03da0f4c3b287cd0f514a763bc929b905e20b238cc8190e314a6688084c321f14a5e4118768a52b06d400e83a2a527098c19a876910461dea948c4b50d114a3e1348168a51b040c3d7872d900a1cb2945c21503b54a26166928785020962942c5a30d154a0e2df85f8a50332546498354a4ff090c17b816103f135f66be8d7f06a949f60aa925b0ac60d5293dc12304c61cdc3b5c80f0ed549e62e68570a4ef15e42b8527585ee090c1aa413d82a204f2939c5bf0ae149c63828780a4df33d467b8354a4db146436d526b9b02360c1aa5269803a000a933c5bb0381463638f918d0ad949962dd85b3202d33f667d8cfd06a9498e2dd83a9237f46fc0e152618b6a070a92fc5c524bb15fc2b8525b82aa03c292cc5b521e5495e2da81c4a4ab054418e813ca4a7007c00151f5a3ea1d12928d1f10f5d47e623191f906d5493e2be8570a49b173c2b8524b8b9215c2924c5c92451491e2e39228a48b173c1e352438af619c2920c5c70ae11dc64178770a47f172416981daa47b17142b8523b8dce14b437152398dce1b8a91bc6e90a120cd4091877b246b208c39a52338dda186c918c3350fe21fcc3bf479f82061cbc37c879f075948be402881aa45b0e541be522b856e0962914c57b0ae11f9640b87e4a44f09b4129521da37e0eaa90dd1dd02e148263e9856c986b15ec33745498ed21dac37f87010ef61cdc19a854902452f063a4871b8fd21c6a52cc4c523f91a862b3835306a202ca34ac6ef0d2a1a5c34e86a11869294637986f114b629442c48a588d2b1bbc9048bb50d2a2f02904c69b0d1e2eca37ac16b0de61bbc1a8833f0b8a1abc16986f50c1a183c11280850116000a901d20906d11e763e0878e8deb171437786af05a60adc2b9879d1a82354490186f50316063c69e91cba39605928cec6f72339480e37786af05a635042dd85b51a96476c6a946f58af61e746aa921b0b8a1bbc35686f3243a352c2708d4f08c2489c3ab86f50e8a1e240b8920306d9489e2bd879d1aaa171437786ad243a352c2708d4f2436118435782d31a820adc25d86f3244232fc2008611040205c437ec74d087e1bf43da5221840e071290ec79d0b8a1bbc35782d31a820adc35684bb0de6487c90e4cb39c160794659521f8de61d5c3ae86f50df61d143d08171075a480e10083e10c211e762e286ef0d5e0adc90186f30f3a18441009221244e1d6437b87d5243e15b2913c6f30dde07140de85bb0b6a07742fb8ddca443171437786af05a633f23cec5c50dde1abc1698cfd24060f842e286ef0d5a12ec35782b70de6488437b87590f3a487c0e183ad03ba17dc6ee81e519494896001800b0369487e901921ea4470d441a381f8a4431f542b6921f8b76341290ec1c5040218441f091c0a407486c2b9857d0af6171437786af05a60adc35684bb02d61bcc2b1855506a20cfc2708485243a487c910846123fa10fc1f087ad0f5e184437a86f7044a1d143c4872d02ea05c41b5827304ea47fc9018d32a3ff1bcc37891fea44312ec90f82b702d61bcc1a8833f1b7238049108611044a0134911922506d6118c8d38d36a44b0e348d28c7ca4471e243c786f50df61d5c3a581bd02e2077490652218de61bbc1f083af0bea481470583690b6a1e440e2875f8dfa1d7a90fc6f3040218441f0840123fa36e41038ce4a43b171437786ad09c21abc16982b70de636b490e8201040e18442008cd6a43b36b490e85b523b637ba90ed19b1b59486e2e286ef0d5e0b4c2be8da5056e1ab425d921b233616ec2da8dbf23b6372290dc57d0de608041038611199e0f842008dbf0b76470290cc3ad237e071290bd1ad06d1485637e874ca4271d341b692118dfa1e42907c47d00360382906c18b031e05946bd51f387ce47ca905c17124131e3c3e0874aa40f15cc2d25205870e0d6a901c013020604ac0704b898de61bc42c6858f171148068fb836ca3ff16342c78c20a3fb11848fdc36d23f310fc8fbc78923eb20643d651f38b6647028f8c8050f391d0e37e8742a3b71bcc37791daa3c71bcc37791e2a3df117c21f51ed874647ae0068002a3d300340da47b38f821eca3ebc7d70ad9479e2b6843d0faf1f5c8f2c7e90f61478e0f985f6a3c3158c2aa838106fa006c24451df872a16928eec56d0e8a20643e951db87b217d28ecc18f02e5475e1e791b8a39f0f3c8e751d58006072c0b451d38fae15b28e8c8170e7d473e2d991b8a30f461c3ce51cd806602d28e5c1dd2393462c0e151c7879246e2599c6591665471632c8c138cae304a8e1c6f10dde09b432451c1a36a0eb2597d1bd07592aae37986ef165e2aaa8dfc75d237b1f043d051bb9ada063c6ec51b9a36a0eaa8dbc7570dea1d140b851b5a32e1e728d9c27302e946c61d691af86da46b68cf879aa3571bc423d8668965f1bcc37785d90bb62cba555caad0baa2aaa8d4c27502e5469e0098002a34b002c00151a38ada0db48d0c7d3233f20643c4519d8eb2070a8cdc56d231207128ccc8050eb146168c281c4a32f1bdc8cac7d50ad9464e0f283cf15b94646334918f8516121a8c6c6fd0fb5462e2b691898eb2461e40287d4a30b05d48c1c757230320643a2517f8de60864307517d8bee365a8bdc5830cd5) (ReplayFast.packedGroup 6 0xd1c98a4b7d9232000a5b8c6f317161bc45c7864f16da1d462c48d0c8c9f1d445b8864f0042159c1a98351016e4c5c45f47518ea2293c32780210ac60d4c1a693088ea31d446bc8b7d1c0e0d5c37886ef0c8d2df63788b8f0dde2e44317835716f91d463778b91260a1bc45c786e506ae2df4317849d0a021d442c3867d10161bfc3db84508ea31bbc5c886f31716193c01085d7158e35e42b3856306a20d341a383a3036a00742c28189043207f2327cd790de22e3c3798b8b0dde2e441a8834d0ea2161c2c58a4f25d631dc0db85d70baa2b1c5b8816106ae2cdc327863118f54bae3798b8b0de22e3c3a8858b149e00ec45f92eb16e24c5e3798b8b0dde2e442ea8d79195e017c98d52eb8de62e2c3788b8f0ea2162c527803b117e0d5c98b92eb158e017498dc6fb130d4c660288002a5d71bcc5c586f1171e162c5278d790dde0d441a381ff25d6058432753178dde2e443788b8f16fa18bc6bc86f317160d441a38caf1962175c3278ac7262b05840ff4751a60a4c5c3a853058de22e3c2b18353069a0a8498d93048ea31bc45c78b7d0dde2e4431787510c8e31ea3a8c6f1171e2df424e86ef172218bc372867d10221c0c3a886f317164c542eb8ac71af20d441a3931903fe0e840ac8dff032e193c0b08a4ea62b35e498a531b853e0a84527803d12354c6611b8239149e00ec45f53179af21bcc5c586ef17220d5c5b885d5262b31dc1d08dfca627131c6eb53118472107c30e530f85ce1b32986c2ed0a1219f4366880b2617208c4105309a5f222fc014930581e6246a97cc56706a60d4405b4d798b7a35e42b885731a19463e2cd85709af31bcc2de86ef1af2463c2fb52eb8dde2e443788b8f16fa18bc689518f8de62e2c3788b8f0b16293c1a68347231e47860b082708e571c1c395518f8de22e3c3778b91166e18c46894d798de61bbc2de85f517161bc45c7858916da0d5c3234c439a2e19d46864bed81f62bc634c8d568c2736cc65781df1af11846309856f0c2124662b18353069a03bc00680f28df715741a9834702511b8e16a825880fb041403e8ddc820b1bcc37785bd0be901f697586fb0de61bc42b1855d0aaa0d441a38db31bde16ec97c8c43260a32bc0fe93091c1e13a437189190c26088403e86f90cd6463c00b8381072e001463b407d809232bc2b385630aaa0d4c1a8807d002e0e148f08489072e04e405b809080fb382c2b18555090a01f460f8af117da1a4c0348ba9020a26c248cc5bb0de61bc42b185550ade15ec2bf857d0ae6365c2428dfd1832307c60d858b0d262462984c6f30dde15742aa85c525c61834308857b0afe15f43568e0b00fa13ac983c10f00054c1637784bb0982383c981c5c50d594bf62bd860ca5c71bbc2e286aea5a70b540884c4388be1be4705846508c234d46e480130e5f15f41c246f98de21bde2bd86688dc71a346d98c430de61bc43728347067e354c16c82bb038a2ed45d88baf173a1d643ad852d0822141437b86f90f5e1cbc21f81030ca64b8c18b92d30dc54be637d8def0de615742aa8cdd07ce37242be860d0c26171497f8e0f09d20e0426092f8a5f746643d752f99c1e33742b3835306a20d1c19f8caf03fa02cc1cb8c77013a238c46b88990d2601a44638861020a0b6290fd1dd02e9246690f81c48df71bcc3778351067e1bec2b7857b0afe15f42fa86111c1608946cb8dc900fa4bf43c7c6ef0d5a139437a407d9b92365c1a8834d068e0cfc009800b00fa34d463b927d12311bee37986f106a20d341a3833f0c1a184c2e285bd25f634d497c92ff1b920f9c66e8015001601f46cb8c7724fa246470586690cd6117c13981750e961bec3c79301a40a0daa48cc5630aaa0d3419f865108d209d4246828f123205d445d802b24231d34908836aa5ff0d4419f801d002e089297cc6f30c1a16f430985c51b6616bc1a88347067e000c97c8225195e07f48c581c503820adc0ef8d7904b205dc0b252fd87ce337400192f99b66383c2ae855506a60d441a3833f25f14bee6d98e0f0aba15541a98351068e0cfc97b800325ea37241f38cdd25f3012403c8caf03fa049c6a982d909de131c15d8993118e017456852f786a20cfc00c801304494bd623e8384a5e707043ac86f70faa4bba978c04900054bbe2dd856ca5db07748c452eba5d21bcc6ee85c90c1a18442be821d1b920f9c66e52e98de61bbc2e185f482130c740848142a5cf167c34552e5848605840d84965a5ca0b8416e8964a5cb255c1758998a5c71bac24b85290a994b8637584970a3e153296fd2a502454ab62aa92aca5bb0cfc2aa8142820b041400152db82a604a296cc31b063e0962951d2a30a994b5e2a692a308a14b562a686df25a74a6c3e152d182a6049a967c2f90a2f054c28b8128a59b18242b852cb8ae6492a964d29d247523e6038806f11f14b1e11d81fca58b1e241b552c3895e1172958c4230a664af495892b2a58312bc1af462b8de610bc31552bf8de618aa958d2b1095e15aa95ec50b0a1a0d7a95dc3af081524562e4860e91ff23fc0368914a5731dec19a51898ada46240e052b7840e05c2959c423256615aa94ed29d06694ad6190831d04b14ace1c9840aa5630ebc1af52af86e6000a956c40b0b8e183a955c45d06bd4aa638387cea54f1c0440652a58a9a1cd441187c48ec3208c3b052a38f8a)) (q (ReplayFast.packedGroup 6 0x1bbc3798c3b05da00dc37f88210a121b9436685d10216002c2b3855d22fe1c5c1ef829b809a000a04dc6f3013601741828afe84c718c414d8262860b05840218919008d042e379810b0de6159c1a88353016e23943778c3b0a12052c01b86ff0e6a4c8402f8717019a0d5c60a410b97c21bcc2b3835106a602dc4728563069a03cc629802b1249033637987b70dde30ec28486f11872032e317849d08a10326379856706a20d4c05b88e50ac60d34625802b01e6249201bc6f302961bc461c8723006e249425282a101c900de2b18353069a03bc37886f31872159c1a983510192239405b9343006e00e49a440c98de21bcc61c80cb18462e3c5b180cd01920a7c0858a9481931bcc5c78b630196308c3bd814b0dde1bcc61d82ed0dca033419a87c5021624641a9834d0ac603cc04d804316fa1bc43798c39092e1bbc61d850902961b942b385550192286c29583130a9a2cc420c84130e2e303c04283b1072e102a064c6f30aaa0d4c0648107060a0c345dd8b3101020422085c353069a158c079802112321bc43798c39092e1f1438786ef187614240a586e5007a2f8420e854d25c2029c2958c2f00d6286c96e810b000503363798235046208ac54a8aff166249fc0e48b7c81971bcc3bd86ef18760bb40a586f118721b9406580cf019a286c0838295061e0cd43798b8f16c61bc461c856306a60d340799345268e239401b9343269316b468653478de608d4118822b152a2bfc598927f0392000a9a2c6f3007200f4472823515294d0e01b803926092e3e37886f318721bbc61d863104b62e3c68953418de61c5c1ad805f00722392578c0f915e1310e6218d12a67f1bc42c182890cd54c5e0a69316a67b1bc437784570c8d1df619a80e70efa1c964078724a6771df419a49158de615f448a52ad8de6159c9568610a40f1bcc3789206a6631bcc1a8833f02f208942e4860ca55f000437986f10aaa0d4c1a8834d067e006c00b801d028a06d450d85772662169461192af017a303c0378cbca673053407480a9266f1c944078710a66b159c2b18351069a06d41d1927aa6671bcc2b18555069a0cfc246828f184602fc08353318de6159c1a9835106f600441bb8c0f016a2f84472802b00de313a997c353069a158c07752a5a54a0482996c46318454cae150867b265303a4409c813264f1f343945325845a187220dc04d08354c8e379857f0442183a990c2ed02454c3e318930ea613169401a85a6a60b1bcc982858926114c16379930517c12fe62c58bf8a63f153498ec725101e1f1a98dc7030e25031e2b1855506a60d3419f80c724b6002c0a2473d905e1cf298bc0e9149e048a401c819100522fe45f917ea5d737246f784611c1545fe37986ef22fe4bac61d5315816e2392984c58f15294c162c58a6ea5f31bc43778c3d0cae30a2975c5d916092b1e37986ef06a20d1c56385fca2ff1bcc8bf529585424c3293dc6f30de216b461c8925152a2f842c7802f18e945fe2ea85db15fd31ee20f861a97eb0e841ad49218de61bc42bc81a50b4d1c5e08286f317ea1bbc5fd834706a224840ff8ae10bae343a383c7070e2d2fe60148c7486cb0d945e4d1a10ad92e3e37886ef0c912dc60a5927a9243056408286f117f21bbc5fd86f317ea159c2b18351069a0d1c5b885870b12162c5e48a7918ee236463d814f171e07f40b08b4d05ce24841d181b50b0a45fa490c29b004200f449084a501d2489613192970e4545fe2e4917ea30f159c2b18351069a00d494a4d79803a06d25c7c6f117f21bcc5fa8b710b122f242c58a7918ee236408286ef17f615741a98347171d31ee3788bf90de62fd45b885891792162c53c8c7711b204143778bfb0aba0d4c1a38631169a05845c7cae110222e3a63bc56706a60d4401d80b6971f04a44d44b719a1a1bc4379855d06a60d1c09489a916e22e2e2b985a696e32dc45a68d0d020a1bbc5fd86f317ea159c1a9835102c206bc57080b7102223625c3c6f30de215e40cf85a696e3470c3778bfb0de22fe414d82e70c62096c68681590dca097c3b486ff101619f42508bc902ce166c3788bf90dde2fec3188cb11a1a1bcc2d381af000a31ea5b6c7d10ad92cde2b6918707512b1e97481f8949f1cd441187228fe31c0c3f84987869a0d1c48dc62d04e122fe1a8834703fd20462eb805d195d1e563f9879488370054001423386a20d3491241078de61bc437786e517222e2c5c7864f16da106c2508589020e2b1c11985d70c3a1fbc3808793117d1e660ac827085d71bcc37881610b59041e17586f1171e1bbc5c888110c622cdc083891b05421bcc5c5864f16da1624250841b1af20d441a381ff02b205841c78a4f0f3208dc0cb87558e0e1d52408c6f1171e041c48d82a10de62e2c3278b6d0b12128420d86e50cfa20443818795117f0e3c175c1071236193c5b6802100564be445f4107820e35e41a8834716fa09640e581fc820f041c3798b8b0de22e3c3278b6d0b1235e43778b910ac60d4c1a68347158e175c6fe8e070c622cdc13880f3024b06bc0b241078de62e2c3788b8f0c9e2db42c484a108361bbc5c886e50ac615741a9834d068e18b45b88ac70466175c175861d0fda1fbc37f870110422034366867d0a1213ec1508987170e246c09280f301de041c8f54b7196e21bc437786f30c9e19242d68d7906a2) (ReplayFast.packedGroup 6 0x1bfc029831307620edc13143138de61bbc38b85fd22fe0c4a37fc5670aba015437f83df0e2e45fc68746ff8de61bbc2e185f683d300cc37886ef0dca0d441a689bd137e218c4b3899b128625940a7841f0472175c184876912a21edc41088270dfe1c0c3bd87ed0ec60cd430e81e90542161c2c4815911ea06dc01e899e8f6f1bbc4df86e50aba155436686c709f61a3427789b88ed3162c14f8735a46218722cdc59b03922452380c0330de22efc2c58a5e8d5703ec07b8a188b37032437986ef06a20d1c02a81fd0b8217d41d88262820b04144b9452b8576070a131c6f30afa1832082c6ef166a2cac5f68b168193159c2ae835306a20d1c1318049009e02cc09480c90e2e0414189446782da364a189c351068e32bc0fe80cb8196218c034889a8197017c030896681930d1c2ae8051009e159c1a886f30dde0f7c2de85f7018f470c0fc40338de615741a98347006604a44dd40338de6159c1a98351019202dc47280330e2e017c64440338de21bcc61c8351067e0d1c1a680330172032493e89250ace0d4c05b88e50dde30ec06380cb0c5e18c460a8b6306ae2f8493d802b189601748f08afe8197344c063c567018e15741ef85d10de21bcc61c8351067e0d1c1a680330172032493e8925054212941a980b711ca1bbc61d82ed0a12052c37285630aaa18b499e86cd10421bfc3e2880b0cf619442448c2308ca119c6548c7301461532064c6f30042032c60a8769124a1bbc61d850905da0c4c3788c39094a032224ecd4b079e323a189c0c7006602e437985630aba15541a9834d067e03d40a08a1b01ee03e45dd8c2f09de1aac18940cb818e00cc05c86ef0de630ec17685090de230e4372855d0aaa0d4c19f862f093a032c07a8141143603e461784ef09d61a3421a86c9104a033638087b9089d032e37886f318721bbc61d803301720bb4284856306a60d34295849d0193052c15080e9149e047a063c0c701921bcc0658c2f09c6014401980b90de6158c2aa8353069a0cfc001800b002205142438a1b184602f429540c78de6032407a80cd018e3052066c6f10de630e41a8833f068e0d3401980b924fa249425286ef18760bb4284814b0c5e047c0668736818f1bcc1a8833f068e0d3401980b924fa24942b38353016e239406480cb185e138c02885630aaa000c39a87b700522a548c392af0b36121c0638c23017a286a3dbc6f30ace0d441a980b711ca312c02f83570e2d1cd63798351067e0d1c1a680b924fa24942b38353016e23942b1855517c249ec01592af18e6121c9968c6c81970324028803301721bcc2aa8353067e032c2908525181e286c0a280890005032e06480f50195199e0fc85f6818f155405c833f06a6051437986f10ac6031c00b8015124a121c3349332839f0a541868334819700cc05c86f30ac60d4c1a680ef01963222064c03301721bcc2aa8353067e050450d80c9185e03e42928c8f0ed2032e49286f10de630e415084a50dde30ec176850902961b942b3835306a2047c39a86ff0e461f14074854d0042028c98a40c999e21bcc19f8555006602e41a9814114360d1c07b8bbb0196199c60a81cf0d1a0b6402980c88ed300cc05c932e8ccf1bcc19f8555006602e41a98141143603dc5dd80cb0ac60d34189c3130a5703bc49240c98192000a189c6f3067e155401980b906a6050450d8563017a02ec611810708821224187c6670ae1073e37786f318760bb428486f118721b94317849d0d922094066c7010f721142065c347067e173c2e582d881931bcc19f8555006602e41a98141143600cc0968cbb01721bcc1a8834d068e0cfc0058017002a49f44929335266600de2ba857080671bbc3798c3b05da14243788c390dca0d341a380370dfe208401980c90ba24c3c366891b16c503260658033006e1bfc37985670aba0d441a68347067e07fc1ef8aff039e0c3c645928103c2327402991eb019a032460a835717c10c3e0e786f3068e0d4401981ff15fe15742b380cb07be0d4c02e81e503ce23946b18d1f016e0bae02991ea839f1bcc01980370dfe20843778c3b05da14243788c390dca4c3c366898716c5032e01986f306a20d1c38b80cb03fe2bfc8bf8069195d032e0198ac68137002c18240338066041437986ef18761bc461c82ed006e1bfc41085090dca00cc2e886cd0c5e30541ab809a8067026c01b86ff0f6e1bbc3798c3b0a121bc461c803306ae032c60a410b80a6000a019c10b01361c5c37986ef18760d441a382eb0066322c657800d0d7245fc0018cb703fa073c0e586ae80671bcc2b3835306a20d1c02f806911ca2bfc059803303fa0c16025800285d7042c04d83a1006e1bfc17587170042208439a86ef0de630ec176850902961bc461c86e50ace15742aa835306a20d1c36486cd0d1a45fc0fe830500be0f3c9a088e5124a1294059804b023e4cac07a86511886341422b85cf09da0f12182d1c319610bae37786f318761bc461c8c150c5e12743db850908a1026e04d835c84c717442b3855d06a20d1c027805103fa0f7c8bf87168137042c37986f11872026c3168263035e1bc42b1855d19da1174621847f051619b2131c6f30de24c149a4409b8216159c1a883530de61bbc61d8509029600dc37f873526421bc461c82ed0ed205641318b6301362394059830505d605849828d0c860b))) (q (q (ReplayFast.packedGroup 6 0xf7c2aa84ef0de61bbc6428cd3197e33a466e84c7079e261a4b3c6f30dde15bc4b38db30bea0f646d483c906a20d341a3833f0afe250c93580491a821bd46dd899f898e266e2db91b892cf327437986ef0ace15742aa8351069a0d1c19f85d103fa15fc93589671b520f7c4a183cf0092350437a8dbb09de131c4c3cbf117de175c56e496786a20cfc1a683470afe49ac2be8da50ade013402889250dea0f841d88dbb06b616c41c389518ada46841b449438ade159c2aa8925124f15f420549258de60d4419f86110c1a15fc112491b8dce1c84417882d0dc124560a5829d01d123d6015823100ba4ce2474c2450165239e5878b33164523961418259063a0362180c3010db122fe21092ba90c710a4286856a8c371bb430d4431886202ca410c22d0c31204e32285150dad203637782af0c821a1a405c1c7258d1fbe12281fc8fdb038406e800d055a03ca3dcc2ed0d951cee2a7855307bd1c562548537084615aa389c5bd0c2919ee009808e8ccf053c02f8507024512860a582e900ba048a078c2a1094a153498e80e48157002c05581a70085031e25086ef0de61bc42b3855d06a20d1c33d80f10096013433380c68cf3159c2ae8351068e07f41ef83128ccf0e842d6835b0b4a06bc1ef856f0ccd031e25080f11912031c68986ef0aba01241a38353024e26fc02586f1187a159c2b18351069a02dc0798c5311d2249c014802b00be017454d8be717f62c141ab927f0cf103c6001834d0942004c00a867b0ef61bcc378833f01e209cc14785750b4e169439d818b070e117c67b8d010dff48440b940f18dde0d4c1a684a10026158c00580f1124e19ec3bd86f117221bfc37885630aaa12342ba866a8e07000c00583a28cf73434381867b0dde1bc461e80330ace158c2c4858b17ce2a6c1d1803500051c0e33d84a100d61bbc3788c3d00660d4c2b385630aba0d1c0248127137e052c68685890b162f9c54d83a30076008438a803d11d2249c20f82a1094a029c38987f30e4e03a233dc6ef0de230f4019867b0e051ede10b81da8cf70e5c37786f1187a00cc686858b0cf62a6a3bdc6f30de215dc8ef476999c2336433a8ce48e530a7c0cb46fb8b0246aa33dc0c70dde1bc461e8351069a310c99f81b489431bbc1a9856706a2128405a88e91912314c04e8cba89431bbc3788c3d0066008433d85890b162f9c54d8715007a00ec49388e90542129420f93390dde00cc3788c3d0cf616245f3858b153600ec474803d0e2a00843b48033083e1bbc3788c3d124e1294150814d018e1b9407487290f9a1fd430c86fb137e128402f8b0517f605841ab8b65182e18cc689476980661bbc3788c3d0cf6162c54d858706a20d340d980c70dde1bc461e933f188519ee33d83a11a191d4628193168e2b00cc377823704722a6c01d88e88cf7481c686467996ca18cc60b44178f9a1c5214ac3530ace0d448e641058472107c05240c780661bbc063810511d208e437286f1187a18b448c8927054219e42c384a50cfa203440787ef18f504161a9856706a202dc00580b2818f19e406383a1240e19e2063c6ef0dca18b433c858706a60d342b180f3124e1bc461e80c701720a52063c0c70cf61bbc3788c3d0c5a0d4c1a6856301e6249c15086790b0e1b94252867d101a203c3f780330de6155419f933d090e470c323835717f6105c39d810517220a3c2bc85a702ee2cd499285d1117d1cee37885750cd119ee378834d0cf21bcc1a885ad0b4a15e48e181b08cf30d1c2ae835302521bbc3788c3d00660d4c2b383510cf6246449386790e762f9c05b918711d22fe454d46798dde1bc461e89bf006619e4381473b8dde1bc461e8751006519ee37786f1187a00cc33d87038ea22f9a33dc6ef137e159c2b18679018e0e8a33cc6ef0de230f433c829f05422a6c01e89268cf30e5c010933d0c5a1bbc3788c3d0dca19e449384a50e7619ec68487031a011cee37786f1187a12940a593288cf30e5c010933d029618b437786f1187a00cc3728039007a23a454d8239083e162c6f58dc50e0619e44068647101e0d5c3888bfb00be02a2381c6ef0ac615543288461090a30a237fc66d02091aae37986f10ace1554205857306e616922fec1e11ae9098e284932104c61b322cdc47d01b5128601986ef0bae01744df43b7872e0d6a082c6ef25f204146144295829a0a8425280e5102619f2131c82903d31f3439d41cf872e0112082c0bf1a6d032606489b9133603f44a140c98d56280407c8bb4818f000c1a88347076e012c06380c8819f080430840c9876e0134025806b0aba0d1c1a980c9024e18b437986f10dde155419f82630ade191c2cd85d10bfa16fc1ab84ef05b24cf41c0838300f6020c042810503d2073c0678ca5193a323c65481bb09862ed2067c0330de21bbc372856306a60d3406780f300ba239c47488d1109616242509294839f1bbc58289d915fa2bc456a40cf829600cc11686f10dde1b942b18353069a008402080ef019e041c14a841f00ba029c5828b030e2a0bb493881ce852b00cc37886ef0dca239c47488d1052a1624250930c83d3259c0f481bb1335166e025804d0ace15741a9835107be0c4c05b807b072e0e02131c04d009615741a38353024e159c2cd83df062601ec131459b8de61bbc2fb43b78aba0d1c1a980c9024e159c1a880b30b36) (ReplayFast.packedGroup 6 0x47ac0da4b1f999e339437986f10ac6155465e848d04ea11a45c18b811627162c2c486fe961f09cc1478b05161b47740b94b0580ea0644581d1eb189d1c2e3858afb95f6332a57fc01315a52bee2bf857d0af615cc6d880750466469c6d28db906a20cfc1a6834724d61bcc37885630aaa349c246828f04ea11a4578cb8115bb29242c58b8295ab1a4c348921894ff29fc540858914c52a66378930515312b4e03a800291cf1bc44738ad30caa194c5864ad38de2239c083865716492b1e009813901312a6e90981748e1715cc2bf89430e16080454d8de71b1616e45634ac98b122a1a563c9d324352aa660e8693183d2a6e4a1870b040215fc2bd85bb152a0adc8cd4a9580ea0d3419f8926930f1f6c2b6470b8afa250c2bd857f0ae61bcc30883e10e16379c6f18dbf0b72261c8d18a9388be11842248dd6930f379c6f185b91b1612ec4c389d3149f15b43e987d5103220143c4874510360db40b986590d49274e6ec807503224694637498780ea0d3419f82b7124f0964469d1a7051d1c2e379861107c215f44a1857f0ae601d42dd870b124e234c4c3823313a64bbc3e987d90faa20643e088050f121e843ac83ad0752070c2608703149e37246f7844908be0db2527c6f30de21bbc2ed85d9143730dc549858f17bd1c0e03a85670ac61c0a4e9c8112391261e2b786f30dde17d42fb83c903ba498a469c5bb11a6259e34f8699018d249e2dd84bb11a7261c1d6481183ba37f40f081651ae91c2e2b786f30dde46d41d483c90bea26fa093c5bb166d0206377871717421a445ce40778b6a472203ac08100d6234c4b3856f0de61bbc1a985670aba0d441a3833f0afe250c492860b00a20ec41dd80b3024e17d435681fd05b20c4c49389bb040e01d45898969162a204444f40758102234c4b3857f00d6250c37986ef0ade24941d885f50c1601441dd86ad06a20d1c0fe833f05b20d4c2b380b30aba049c18989271376081c1f0825904e605d43a587c10e1601d403b89d301fa1a7c6ab49d38de61bbc5938b29102225c24ddcc9903ca365a493c35300d64b74493820715462aa44e78a9f155603f46a949278dde36844e98d3e8d2b081c8c4408191a6259c2b786f30dde0d4c2ae8555068e0cfc0408927143601240268083024e32946a5857f1b161bd416c84ef1bce1a5406482bb0bee37740f289ba8d2b286c026855d11a60d1c0ee80490102249c6a589670aaa0cfc16c84ef1bce1a5415d91c89437020449388d312ce15bc37986ef06a6159c2ae8351068e0cfc669805107620eec0598c85024e32fc2fa86ad03fa337467482d9062607944e9c2bb137727643488ad2924f0f8446983a51286012403d8083010a234c4b385bb0ade1bcc377857f124e17dc4de86f50d5e1ab464c8d97056e12ec1e781e5137526f61d2855d068e0d4c09386790ace0f7c37986ef0aaa0cfc16c84ef143626f44e9849d1182262c5cf8811174112761d2849d098e26fa4e9c6f30dde293a4deca1b0ace0e942ae83df0dde06ec4de8b1f0d26274a50dc3a50aba155427786ef143612744df84c713b1286e1d2855d0aaa13bc2b383df14be274a4dec3a5093a0aec4df492791a6259c2dd856f0de61bbc1a8834703fa17d41e48b3681030204493804d0092352c46989670de615742aa8347067e15fc3088d8b04021bd416c84ef1bce1a5415d81c50eae206412c87452365249e469856f1249020649389bd009215bc37986ef0bee234c4b385bb0afe184410080790102286c37a86af0d5a32646cb82b709760f3c90e81c494370e942ae834706a6049c33c856707be1bbc2aa833f05b213bc50d89d314be2a54348869f17412a5637986ef17de269c5f8881111ad297e564869f15b9274e1d2855d0aaa13bc2b383df196e355c707919303ca2b2407e89d294370e942ae855509de0d1c1a981270de61bbc4df8a1b093a0aec2638a4f975e264c5d98811118d127624e8d52943716ec97949d995a21a4c57d49bf996e0f3c70749bd874a234c4a149bba43a070a4c3c5bb2369249e0ee88d312ce16ec379861104024bca469c5670aaa012c0298927130e15bc37786af0de6074430848a39146234c039886e930f0d4c025804f25ba0d442b380b300a615bc37986ef0aba155427785730afe15f42058611040207240e885f707be261c4de89bb1bce362c6ee85b10ada1f4c40c874502e2062c0b291ba937715741a38353024e26ec4df89d9098e226446b806910c126f6025804f00a61bcc2b385550afa102c30881c90ade1bbc2fb89870aba0f7c0e882010afe13bc1a992dd137a062c50d8de71b163774515c5b12435286e2ae834706a6049c50d89bb995e323c65b89bb1941286e4df89d9098e286c57389ab00d22fa24eccdd11c1e0f9c1e78be9134203e450349bf9aae35246a983e7079e1c5c5f4869f173526f6025804f00a61bcc2b385550afa102c30881c90ade1bbc2fb89870aba0f7c0e8857f0ae613bc1a992dd068e049c0b289bd137e352c6f38d8b1bba35b406491bb03ce28ac3498a1e937f15741a38353024e26fc4ec49bd937a32824dfc6f30dde26fc2638a1b180e30244d5881115cd286e1f3806f1b920f3c50449bf86a20d341a3833f1ba2383c4df8d7c93b3323c6a48d531a7a26fe1f383cf03ce2b6a4deccaf191e329465b89bb898e47ca4c3c5670aba)) (q (ReplayFast.packedGroup 6 0x35a46e58bab031e19d454644118d2e1c0c3d88dc51b2610446ec47038aaa15742768a990e062f4214fc3530d2e01ac96e855506a20d342b981b30ac6121414f88cd81ba2464070429f96321a5c14f8d931a66376413a8dc508230f9c54d429f8de21c2c5998add046f15542ae84ed0de22b2432a8bab183503461a8834d0d2e01ac19f8bb70ae606cc30582010ac6155424286f10dde071c971825904e60a3c59580d109761a8411b829f0822361c6e28dd11ad2292c0c7865314a21da63498a9688230d441a681b30de20d8c2308dfb1bd6363c6b78a1b031e1624540429f86a20d340d987b11b2629346f5423786a20d340d986f1046e10442308d871b8a0a7c6b4441186a20d340d986f11bd6363c6b7829f9496063c53542378de61bc43778bcb17b22f4c5eb8bd514ce2e4c46684110b160a7c11b830b05c2053c91940d180ea49143b4811901a2000a3b4c351069a06cc3788b7d0ed22a4c6c38dc51ba235a45258bab031e194c54647698ed21ec47024b7d86a20d340d9869717762a4c6c38dc51ba235a45d58b7c95272a4c5dfc4611bf52eee3b48bcb1ba20f9c6f34ac99b4209d469d47b18de21ec48ff8ac89637281458d806d119d2ede03a856f03ae155434b806b0de6159c3088bb708152cb63788a4b0caa196459644678de22eec525846714dd2eee32a865917a91a5e2bf8696976f15bc1a8834723b607fa5d6c7b117aa162c53346978afa1a5a5d5cbab2626353a5d5c4c50982352a5cfc6f1006630cc2c58a90972f1bcc3778033185a1a4c5d747039aae37ec2618de68d2f1a5c3818b918ade1bbc16986ae8eb319d45c147038d2e1d642bd8702971f12ec21f4b5f8b6215b2582c6f30de21bbc6168a8b16be30ac3188dfe95ff1bbc6018c050d222ff254cc6ef17b22f443488bd693a7480c0ba47698dde1da44b38bad0d222eaa381c21d153201d42b781db05a21bcc2b986110e060f8420089d31ba2370c6a48dbf098a16dc8e049d38aaa15742768b0515fe274a5bec18f14d12a4e3788a9308c237ac6a78a4b098e194c58fca8b17ba163454649d380ea08cc54a89d31b3e2c4e6c78a591a7d2c167098dfb1aae379c581c4c323f92a6654c844900ea15bc379855d0aaa087430881db08020b442774a9980ea158c2aa91a70919274e1b6878910321e6c3e98a991496274c34d856c93a72a64525856d0dde16dc34789d3151d2aa62db856c953335446ec87e38b6e131c1d647598af6333c5c7875919ca335c2308cc719d21a5c37986f10aba15542b98cd90fc60b4465f84ed098a307c60c8c1b0caa2c4a3f1cce508c2331c1a6833f16fa0a3c12c47698dde2aa45d44759971e331c66786970de21bbc1a9834d067e15cc66c875905a24b7454c8273051e093c5828b030c9205cc3b4874d0eee1f8c2cb4a9986a6158c58f87ed04a91d662b98cd919ca331c378834d067e09643ac828f164e2cac5828b03153229ae3298a6a971f33946678cc70ac6155422f8b7d09191a963528b89a32e206a5bec6f10ae62cac66c8b0516061bfc5938a4b0caa29aa581c075071a2c0a3acc69700ea15bc0ed8259040209cc3ac817496d713145874a8b8de61bc45ed8c2b0b1e2a2a51bc6f30de228da5b4c58b1731234e00988d295f72a5457d8dcc952b2a1454a4b658402487a3acc74d0eee2024672865f267a1da234bc6970eb215fc2b786ef0d5e0d4419f834d068e49ac16a86f48eb315ec2bf875896c71bc40198c270b122f6259acb730caa3002599c6f30de2308432a8b80965b47fc5434b19950a2bee6e184651a512a1623084691a5d1ec63798a848f430a1c07047598d2e2bec2b786ef0d5a12ec35782b70de615f416a86f51b3e361c3ac84e10802363c3088461040210fc3d887e90eb607140de85b503ba45f23acc56f0dde1abc16a86f50d5a12ec15b8d8b0b7615b42dd86f30fb21f543e088050f421d641d681c5019f0f840674afb8ade1bbc34b86ad198e1bd427389429437292c37986f114361a4c5288bb70b1e2e5a50dc6f30de21bbc50d4a959bee118c69b4a898f3a0db2542ca8523fe2f4a525c6f100664c1454c858d17c920462c5858d163506fe2b786f30dde37141b6878910321d5c0df81dd0bee204251bcb2d146e163c58c492789c61122469c13901c11c2e3788033184e162c544469d84e6096234bc70b15f5031e34b869d018d1c2e2bf857d0af615cc38580750ade1bcc52584010c220f1c10084bb124e138c54a810d11a636846cf8d871b1e16e4598c461161f1f5c21f48d38ac61554242870300ea08cc2b783c709762cc45998dcd11a609cc13a8b0f1a512cce2b78075078e12ec4698273161e1bcc3788b3304ea34bc23086fd02e247fc5e9858b17a92cce69b8df708c61bf421f81710f5a47fc40c92c491a701d41a6833f11a6291637986f1148a2e245b4858b16d52cc62b18555090a38046e28deb08c21bf40ba827304ea34cc587c01301c1249e03a857f0af60d341a3833f05b2249a527ce051aa216e415d9184949b1bf40ba4a4b8afe15ec2b9856f069a0cfc6748cd9198e24942dc83e1161e15f4667857b19ca15fc663857319b21bc43778259056e2c7c5828b2716562a645228655152e1a445274a458de61bc45258a4d0b122912595c57d0ae62ca603a85670ac647b2593c57f0ae62c9603a8351069a) (q (ReplayFast.packedGroup 6 0x1d343bb87db092a0f9c5548dd0892b379c5af8ddc88d7031c2ae856f0f1e155427784470896292c34b86f104aa291412d865508d60f9c6e88d49098e2c7a235c0c70ade1e3c6f38ddd0b6215b43e987d11032205c3a287f902e218ec8dd91c31bc10fae34b806b052a182c063856f0f1e1cfc5258a690a5a15ec2be878701720d4c96e84350de215742aa87b10892194c27783a50d42233c1b1840f092a0fac23587ab0fe61ef2467ca0500de233a534c6f314d22a2c2c7858b17992a2e37986f1181a16345e747879496158c2aa834d067e1234147864f8c9e1ec239fc0c70afa15ec03a856f0ac615742aa8b2b091a112422284ef06ae0f0a14ac57d052a1e1c39f82950de6158c2aa85730af618447008a8b15251cfe14a873f0f0f15ec6cf473f8ae61cfc14a80750de60d3419f857b0c220a3c5438a928e7f0a54063825504b615bc3c7807503ae077437985630aaa15ec3088e011b9a384c1f08a9308be12341b68b290f0e1e245228817103205b439f87d3152b15bc0af856d1af616c48f18e0a952737341f080c70ade1e3c709869700d6155422488bf25d248147058369151b16c45e442958afa0a52473c4e3078d0a562b982950ca20d3419f88e7051e2cac14f8d0c91cf19442b1855511ce3434545c48d16560a7a14ac57305292a168f580b4852b15f414a49cd818e15bc37784e10d590a563798611052a2732403c7e9100d27366c380c70ace1a5c035855508160f84542845f08d2112469188bf13992a165c88da11b0e0db43c488190fa62a145af8d96950b15bc8ed4295852a343240ec7e910391c2e5af8dfc852b0d4c34b806b00ea15bc0ed82d125ba031c37986510c2215541a6833f0e16117c22488bf052a0a3c4e6cb2b06b50a5614a8a4b0c9f196452242958d2e01ac03a86f100060a544e686530cae193a4e6c88502da27b403688bc910b273403688848e17155432880750ac61c2c2468b2b150a2a1e06b8002950b292c34b806b0de20d4c2b38351148a05b432a89cd00da221405a800d15a51c2e32886f1069a0cfc3d8870b16560a3c51c816d0caa2a1a063c57d0afe031a540cb351809119e3788c0518022dcc23386551c1529fe038807310e50a7e378829e94d31bcc3788a7e94a32a046dc4a398de61bc45784a378de22da452848df8316486a408cdd1177e384a233c6f30dde2ffc60185d715c9031e2bd80c6846f16e491040d1868e0cfc37a82d8818f158c2aa848501a2373406386971b3e36e41038351067e01ac112856f0de215cc4928e0107c208dc54a8b2b164a0a7e51b88111472162451842378de61bc45908b2306da162c90540c781a22e447098d9f1b9a158c2aa84850de21bbc2b98e01046e2a545958b251496237c100829f04e605d43a687770fb6119c50d856d018e1a3c528858b1779119e7008b911c2637dc37886ef0aba155416881c7049e13b46aa920d0c9213142338b0491bf15cc7008b911c2637dc34b806b00ea15bc37883530aba15540ed82d109da4b746aa84c50d422a2c233858b0b1a2c6a233ca8d0b1229a211bc0d10ae638046e685630aaa121411b846716562c943d844679722384c34b80750ade15742aa834d067e0a3c233860b11be0f9c6f183c709da29ae168825891bf1bbc2ae8555180a300c57f869309da0b445d144679a6e1a5c035855506a60cfc0a280750ade076c4ee82d1025a355211bcb911c2637dc2b18555090a1a5c03580750ade0d4c2ae820103b60b4427692dd1aaa13143508a0f00da237a068c0d10d2e01ac2b18555090a15bc2ae8573124a0f8411b8b2b08ce09cc5928a6b15022a1410381750e8a20643ab8a9323862462549ca810ade1bcc37792230bee4bac2da81c103c235bc2308d68950b361c2308d8e950336b42308da494d71ec4526c6971b8a364c3ac8a9a8f631bc43d88bac88cf2cac2b98351067e1a5c035822511ce2c9c3ac8a45165a119a3accdb1040e364a11bc69700d603442b7892507c2158c2aa84850dde0d3419f828f046e1ab437184bb0dea361c8fe8d8e846f09641a8833f0d2e01ac11288e7163215cc37882b7149a470c52c8207046e36c43ac8db494b30d441a68347067e49ba526c351067e1a5c035822511ce15bc49283e10ae61bcc37886ef069a06cc91185f7149a2b145c08b85170629242eb858b1bf9293634b8411149a0db48cf8756949b2b2411b8d831aba365c2dc81e1038508de10382751a4d034606891c30ac6157411b8b2b123311741ae48cd849e05a214fc69700d60d4c2b1825504b20b4496e87ec846f0a7c3058b9101a2158c2aa8485069a0cfc1478b190ade478c03a82590de61bbc2ae855505a2071c2769245046e2b145c08b8516fe175c5d58e0e846f15542ae84ed159208dc5d58c1e853f15cc2b780d100ea1bcc1a8834d067e076c30883e1053e0a3c12791eb0e0706d40b3429f86a61a5c03580750ade076c16892dd06a2159c06880b3247e470c8f185630aaa121447388cd06a61a5c03592dd0ac6155424286f10dde1c0c083829f0ca62a149758b8d1ba21ae46e547039592104458982751a5e296468e44119b0e09d4694429f917601b44f440d18ac6155424280750ade1bc4377855d06a20d3419f8bb7040215cc30581b301a2076416982d109da491414f8273051e093c595864908222a4c6c38dc51ba2) (ReplayFast.packedGroup 6 0xa4416d8775057a19d43b88779032608b42c9477585b60af43ba876b04c123e6261843e91eb0f9c1b64823887e12ec35a4821837226f240cc14b25bd205e20e88f481e3053407842638296098a407c2e516e101f61f0807c8a93052c2a44805829648da3a8c49f0ea11ff647c88fe8ff301d452847f3893e24523f4c6ed104100ce59980328f731ba43dc47e78dd64c3a3e6c03126611f0637892e68f2f0aac93a47858de24a1233ec6eb0cf904860a58120823f052c08f41238296048a36fc6e70dbd1b8637386e08dbb1b9c36e46c78dd21b1a054c14f015102960a780a48c3b1bb430e40e9829a03a2072c14d01c9038e0a680e281cf053407346c98dd21b22366c6e90d991b1637486c48d971ba436546198dda18623b3c7850ecd1dde3e687968e3f1ddc38f47318f821cc238ec7c10e391eae3f987aa8f4f1fcc3d347638fe61d8a3c9c80f0f251dbe407876e8f7f208c3df47a590461e923b9c8230ee51f7e3f487fc8fbb20143f347d990321f7a3e7c8170ff11f2640b87dc8adb1f642b6454d8f9e15323e3c7c90a991f163e3854c8f871f142a647818f86153219ac78106691dfe3bf833493d31bcc018860c826f052409b40a7829e029a45fc533117d204e3778812939b1bc494843018dde0c02474c15711d110c60ab843090170bc44054105829e04124a1c6ed2621249600d92f491cf00c4956410982a2042245ec2ab25c92216377926c816f055c05b40b182ae02c2057c157015d02d60ab80b48167055c059414582a205120a0c151028120be2dd83aa81e7055407940ed82aa03b2077c15501dd1b6e37786da8d171bc434546898de21a22343c6f10d0d1a1637886848d071bc4341413f82a204fa0a1c15102851b6637786d88daf1bbc36b46d58dde1b52416c0532489206e03a8da48e9f203c3a747db8d6e1aca3c1c3350a9a4aa43c147d589860eb225fc38706d1078e25d84bf0d6a1b8415b882d038620bc0f187798ef20cd23e9c3350f0a1e0a3e8c18f16191ede09c80908f4315f4203801707091e262e286b48f0f16dc2dc85b122891da60248ac68e8311843a047598dde041c5bd869116e91d366f184611bad1d1602587b68e8313048fd470b88c6468a14ac0310de2158c2aa8294837f06fc3788a808d4300643d04697a35a0eb2327c04b0131163663280051931119e636800519410d4e0c58170853f11a41b64295a32219aa094c64f1495031e262843e80eb00c4925406b93d201bc45d4031818e04a434b806b00ea15bc37986ef0ac615541a8834d067e15cc2bf857b0afa2c940d981b5051e12348e1825504b211240018161006200d42fb835b117e249430882951a2e0a7c6c9870b1b890a7e2aa8563091a01ac1a9833f028a0d3414786f1053e041c5b184110cae0d8c5f2429f8de20a7c621873e853f195432c8a1100de238214ac5550ac612341a6833f051e119c68b81bf8de206fc6098106837f194c32c8b78825315fc2be80c702520a541a8833f0d2e01ac11286f30ae618444a18d931b621d641f089cd1c0a16e414f892708be29340df846b84e648aa14fcdb101a21a7452741298afa11ac094858706a20cfc14a869700d6089406385630aaa15ec4a18db91b3e249c103848d16520a7a235c2950d2e01ac2bd8943139a11aa094c2950d2e01ac4a1857d139a194423580c70aaa19442b18927091a01d406384e3124e0d4c2ae83470006034c094811288d7161c1a8833f052a1a5c035822500ea0d4c2b3834d068e4b7416c8259051e2ca414f858d150a11aa2c6cdbb040e3682235c29f0de2286c23585890b1a2212235ca1b14961bc437787d316350a562bf829487d7003c00142958d2e01ac14a857307d6364c2bd8d9f0afa361c30580c700ea15bc37886ef06a62e442358da114961e1c53483e71b16239c96e8741148a1d1450d86a10e9a16342c487688e9b286c52586f10dde1f523a2cb911b42182c23585731b2615ec6cf857d1b0e01d42b786f30de21bbc0e3824f0bee19246cb91eb1b361ae46328675071a2f8a3a0c6970ade01d406382950c160fac2be8d870ae6364c5c8846b14d20f9c6c583c70af6367c52586590f7a1ec21f5c0c70ade1e3c34b806b052a15ec1f58e130afa37342b98e010c16080403a86f10dde0d4c2358a4b14d20f9c6f188e725ba1e240ee81c70d42096412b8a1b04e6096c0ba874d0e8a1ddc40c87db0e821f443eac8cf0fa728dc2c5869314d91f462c68a948f13031c2b7878f1c261bcc37785f7241a28ac70547698ed2296a39fc9ed00de22f21f5c57307d63432385c0c70ade1e3c7028697040201d437986ef056e071c2fb8dfd0e1616c43e987d5103220143c48745103605d40b882751a661cfc1f38dd9078e47ac25d8c750d46063435c8d75238637fa39fc6f1238a0db2235c57b069a0cfc595873f051e29aa1f5c0c7067e0a542be857b0ae6182c10080750ade0d341f582d111ce0964139828f02ea2ca43a68a690eee1f6c2358a870f6111ae52580c70ade1e3c34b865308d637445548dbe88d71bc437783e706c6379c5cc869317c50fae063856f0f1e0a542be857b0c1601d439f878707d611ac543825888d70fac14a860b018e15bc3c7873f14d215f42b9820100ea1bcc37781c70bee11ac1e387bd88820d7224ac6750cbd11ae063856f0f1e1a5c235827302ea))))) (q (q (q (ReplayFast.packedGroup 6 0x163e3ce8173179a004c0058ff30322163c7284bcd9f120644715800d1ee6163e234858f06d52e367c48f73171a0034715838d0322165a5c6cf890cea3e325bed0eb16fa09d482d801316f63e0a5bec17302ea06441038e6d00163e0a4f6cb5f16da1f3c90487d9230215b43ce91950fba47c48cc819316e22df491e85730b8a1e3c2e883a517c227b475e8f11171a05cc139825504b62f34225845716563c525e6c44706b212ec1e4882e971b324c0c581911c320114021835b06ba12cc05685130e7615aa4f6cc93070e0dac22f84450892112c22984570976135c78a882f073627b47884b7da32a46648f887dd16e228440c98f0a96f7081c5c69220818746543ee91f12332064c0618f0f16e317145bd4b5f832617148ca919923e21f745bd8f06940b117c1b5458f8b1e197a1e6c19102e50f2e22a835e832728145e68b7f17ba064c0f09195233207041038b6d23a248248c083cb00162df47b443cba32a47c48cc8b6d23a21f740039209230215b43ce83cb00260f345be85c516be0f2472c846926010f360038e5517a63a621e5c1e10382081c0038b7d1c65064e5ee91952332482440187dd23e215b40c985c516bd064e3ce819300163ffc5f08f5e83270f2c1e683c90f3a1a340c98be1000e39f46308e2d0026394c234829f06d60f941c3838b06b22dc422b86751d012f861f391f306da2f7e25d845f08912f7600b801b00222f742bb923c97bb07845ee9195241246648c081c1000e081c7148bd31c652f760038e3a979b28140618bdd16fe07840619195233207045b691d1241246042b6879d179a001c1038b7d1f62002c7554bcda2222f34005800d1f262c148364bdd802e00440f09195233207045e68207000e38c25edc2b30d0d28165bf8a0497b30f241af4795871e1e543e34a0597b228140f091952332070c15b87dd23e217145af8b7b07922f6a2eec5c50bba1aba5edc5c50f1e001c3c4835b06be12bc70a839d09ae05541a78157069606cc01f44d7899e135c2b54a0597b217148ca87dd233247c45af83c906b60e1c2e291950fba46648f88b5f07922dec5b687cf24121f645e5835f0896281478f4bd9818646548cc8b6d23a248248c087dd23e217148018b7d16f63d1a2eec6b70c22185c2ee4bd7872a0d6a5e9c27523b12f462ee8bcf8fca2db25e6c0071cf52f2e22b835e952b2a5421f4a8987ce2a225dfd25108792eee35b86b09533130c54c4bb787420d72061d25f01852eb613a80c497571d7c0e04ba3872e0d725ccc39107012e4e210835a96bf07845af4b91840e09d40ba4b8d856e1a740ba40c396fe030a5c1c3e123612e06103817496ff15cc91e4b7597922bfc1ae8af188962452569cbc906d52aa62258a87872a0d72101c35d06b6129c289856a83c712ac3434193800e39da061c5c5146e064c10192090ada46545b6919f23021ecc8cc91d116fa2a1c47c80c31552078c13986e315e2004c82841e395522a1c90488032302467c90f81730cbe081c2c7836b20b6004c7c140c3a32a46642b687b32412200c38c85c50d1a09d406280c303c6487a543c46108ca2aa456e8013001a3e0c5438e6c9553005c00d80111ee63944543c2070322486a101ca87040519861c3829188960d72101c56d232a1ecc8cc88f904060a44849420383c22b4c0e141e38cc2197c21f8149062e0a8410186e703c52a1e2308465150e2aa4875801303c21a547d04a87802e006c00890611eee3964103818d2435064e5439209230246548cc8b6d23a217142b691bd0fba2dec3d988030fb2467c3468b7f11f215c42be8b75166a064a5bac6e316ea09cc1b5865f0b1e05ca5bfd209230246548cc8b6d23a22df42e2856d237a1f745bd846114223c2a5bec18f03c247640af81c304e6096c15b8252832742346a38d43031e07848ec815f0382064c0e14b758dc609cc8ec8f0a950f2a1c2e28b7d0ada1ecc5ba4b35966a0daa5bec4610ada46548de91990fba2dec79d4a878b8a15b48de87b3150e2dd647c8b7496f707941e78b5f96be12ec1d54b7585223f7a543c57d08be0e0c397839707c20ea41e78a8696e7081c0e04a87950e3c425b8c65f0cb62da6373831114b61b82442c2fb11092d8e1c6836a96bf070c2ef82b70fb52cd61c38b2196420d72515c7b3237a130c515882e8b2b07742ca8b33831605922cac3c90bb20d6c1c38594965b0a1c12a4b2b8cea18ea48ac9150ad92ca61f391af07512c9e1af8387164b112c1b58b23a3ee10ea590c44b08752c7e162825696370f8459b4b198ebe0adc0e14b138afe08440cc8184960b0f9c14f4aff870e0daa578cf7911ea423256ec46108ca416a569c2b710452b262bf81850c2a183c212824b257d2b1e00e872e95531184232907a95330eb492888f8952f130c47c8a95a4a220ba549c22103092a2e17f86da950f001c7224a818cea293e90488030cbd28de5278a3715012a1617881fc950315b43d98a6d91f23f5251bc56d0f6646f42308a11213a130c51b4a5b8e0a20da527ca4f0b8a15b43d9829094a309cc3714a4f88c217149278ffe949b07941e785de946f0eac515c43d14370f24225835e942317149274a059e4627b633a86370baa16424dec2d504ad24563d9843a91ff1f5c47c47758092469a3b8c3a90b270e1c1e4835a857b0e5c008804085230b544114193861a) (ReplayFast.packedGroup 6 0x32742ca8cb70b8a31843074595879e32742d98ca90b291d362d98075195200c437986110c1a08042e2874d079e26fc64e8595a4121fac3ec85950c251d362d980750b0e159c2b1874d07462c9464e8cb7232a46e48cc896703892c962d98b250d722fc46dd4b2586a20d1c65481fd0de61bc4377834d067e2fdc56f8bf30b1607943098c09243649aa3fcc07506a20d1c65481fd0dde206c6508dd103ca0f3c35c8ade819f18e414a85b3019e1fe431c80cf052a2b5e1e78cb08ff301d46da80310de6465459b919923e20f84667860d0b8a38423a6cca90de61bc43778351068e2f0c5e38bc518ea18c42c58ad70e9a2d0214acca91a1d033e6548d0f179e033c40d80750de21bbc99e8dad052a191c3fc8b24819f4cf40674c758de61bbc5e185d7178d033e14a8639019e1bc43778647089607842d991c31ad235ec6b78a0588c22452408c2010c1d033e99e86ef0c7216cc5e786f3232a48243f5919923e2467c0e081c3019e080415b84bb0c221ac41f08dd106ce33a4408474d98ea298231ccbcf00ea36a46548ddd0b6a34741f08a051bc61bc43778351068e48248e987d90fbe27a42e28de70e9a378435c86750c72165c12d818b02ce07ec6b681e116011d365e78a051952377403a8da90b6a48248cf8dbf06d64cf43a64a059b7e2f3c68f80310de228143344d1f80ea36a46548ddd0b6a2f2268ecbcf1a390d9632983649a3b01d46d48ca91bba16d44a88dbe9a2700741c14d0980621bc43354d01806248f2534c58719ae29a2630c2010b761bbc4c3856d0ebe46f40e28c61075933de18b86e0992b194436f46138c2633dc6b181e5192933de0f081e7193933c602f92a499c3003c6704ced87be0d6a674d33d052933860ce804499bb381c33a8e0a99af00c41a8834d070200446bc4cd380164bc2625c8e708161f324f6c6930b6e1bcc625898707c21d7c4f64b1b8b922c6c4f44ccf8b6e1bcc1d4882f07c2259c4f6c9ed0c212f3e1c3835b1952159c2ae83de8bbf2f3c2ef47eb8b6e261c8ca875f23e21fac067c6f30382033c1d64cbf87c2184265dc7cf16d931d60b081fa977b16ec3778bbc97c3063c0b84bbd8d5a1abc25d82b724312e7e63a800519552d7e2ae8555088213a252ec5bb14b92a3e0c58be094bb2d7c1d4470194ba1c044b38b9e94bb1bcc37886ef151e259c3488bb9177a162c52e4a8f8dde2e5c618858b151e1a4c52b4c318de21bbc6188693176117ae2f58570995300c4652c5bd0ae11d363a68dbe98df31bc30c4c9996460db232dc6750cb5324e0088382991f170c2b84bb5976a312c5d94c8ba6161f0a597cb2f0eb93226260843e990b13045874591a40a164232ec65d100e474a3f5c96703851fa616881da8d7f00740d8422d845a1fa43f587f50fee4a6c3e987050d7e1b8263dd2090fb2165a639d217075131be3f8883498cb0e8c1ad4c6189760adc3584c53833a310a625c6912381310e00781848f571eac41a4233802a08ca61ecc3d18ea063c6324c3d831a06546c94c3b8b820f0a61cc2a90d1130de11f80b29867053c3e387c526361c94053833101d130be00080b3016209240224c2d8a1613ba17ec2fd03f930ae00e818898530c8c0a14c27807a0ac40794c23895e129c1be4c1f89ca111a60ec0990122306e11f80b6983311841b64c17a33a1e2a60acd331a620d52609c4ad01e5237e10388de981f07948e445dd8b8a17745f2c5730ae12cce27284488e3b077459945dd8e3a177406185c50ba219445f29195233207040e281dd056e300c0b44be584da115c1ae81670c960acc4e645dd84021744061919523e246645f285dd03ba05945ff86108bbb1744061919523e246645f287dd03860adc2ee4c0d85ee08ec1aa4c09833a059251bc57d07011c760618a370e3a237a601c6b50d5e143c2c74a37946e300c0f2923d0afe3c72603cca9194e0d52602cd4f1a9a0d52601c71d25e5300633a859697f719143594bf98cea18e21a9c35302c9237e46f8bf8946f28dc38e8bfa97ff2eac125835b17fb10ac95f4bfb91be030c5fcd2ed02c92fc60f2918897df09a458f4bed83ca2a8a51bd25f146d2f9e25980ee97c3096c0b34bada32a15b48f8879d03252dd60d781668e93201c3a44b7188c22dd2590c57917c11c76508871d232a46648f887dd16e23b62095c12b01892bfe0ee81c28e3b497c38e8a36952f2a5c47c83c90f5a0d6c8cf8afe8e3b030c10382010ba246542b6919923e21f743ce871d0f6628ac5b88be517ce2eb45f68b21070e2fa477c4bed88c23be25d6c0490eea02640958bad1dd62cd62308b34975b11945d64be7a32a46648f887dd16e215b43d9879d17da0d742258be697db0e1c7608be988c20daa5f3c43b08c23b025f2c5c507c20ea41d683c909760d7c35a86ad056e0bd428a81c30db60774322816897c710941c04be1833e06125eed29d0dc12f4e15581b4979b09b412a4bab8c56092c1238164971b09bc0b34b7d885a23a25afcbab0f4527b610081c48f1f0fcc5cc47718d6a1ab417a86da8b1f0bec36d446f85521a1a061d25f0185064e1f3877106d1030e0618b5f1422064c4f6920910061f648c0856d0f3a46548cc85c50f1e48f42b98b7d17c2163c13a846f0026002c8308e51071a06441b586570b2d11be6608b8d1ee6115c222844706ba0d7c237847910c5)) (q (ReplayFast.packedGroup 6 0x77403a8db10bfa30245cf406b94b21bcc01886f10b4a0e1c03a8d0512422e1c30889e90b8a080411085af00d6206c2ca8cca80d701d4654861300ea0d1c1a88ca903f6341403e806b189e0f9c636407d99521bcc3778a5d15d22bb457585d5178901ae68280071ad20f9c661403380621bcc3788351069a0d1c19f803300d601f403a80cf24d636c400a808a80fb01ac0198351069a0d1c19f801d24d601f437c837b010d01f6035801d002e331c2b38351002202d42aa833f0036051401886f30de20d341478d9f00fa0dec1bb85a519ae364c5e78a691496291432a88ce80fb01ac00e834d067e006c1478033068e0d4493580310de61bc403f85a700fa0dcc043407f803a0d3400b80110de60d440da86ab020d01ae01886f30de201ac2d385a500fe005c1b981078f9a184203fc6f300621bc403585a5070e169c0c5803300ea206c03f80131a4e02fc6dc86f91a12117c13986fe817f11a413a86fe80ff1bc4379803100d6169c2b38555189501ae019806b00ea033c6d8406b82d600cc68285670ac615541a8834d067e006c008801724b6051405a81b500fe0e1c1b983770df20a3c03580bf197a313c672819104ea270c52480bd120902fe1a6833f02d61be414780bf1472041c0c88c7d04ea315a083c9c914f601bc44040bf869a0cfc0b5828f0ac6496c6548107017e34d462b8d370b66064432b8c7a817f09d406080bf18fa064447b41078de61bc40838b77148e162c5bc4107820e1bc439f86531b72021e2e489e880d70d3419f816b0df20a3c2aa81450de20d441a38cd9182a38040df8275020e01ac329873e80ff05ac03f86f906f60d4400b80310de60cfc2b886110b92089203fc351069a05ac00881b50ace005c05a801b00663414018833f051e01fc1bd8087179e29a45258a450ae204a42e48db88253155419f81450de209d432a88cf1979021e6548351069a0d1c19f8db11bfa305470085b304ea327203fc351069a05ac00881b5002e155419f801b028a00cc03f80751b6101fe1a6833f02d60a3c5e787b10252291469b8c7d018206444e3407d9b2604a46cf403383720d441a38ca903fa00cc03f801d00fa021c0b2407d80fe0074067803300fa00c437986f10bfa022e2d3808782f2239a03fc03300fa06e401886f30de20d441a6833f044a021c22f807f0116169c2fe80cf00361be4147814902520dcc308414999522e82045c0310de61bc41a8834d036205240d9408780fe00cc03e80310de61bc404580cf010e4c242fe4149806a1692045c1b906a20cfc11286f30036004435f80870c220dec94f87b080ff06e40198351067e0894379834d02ca2c140dc803306a20cfc11288e6806701f468285bb000200c437986f10ac6155400a80170026002c067808702ca062c119807f0b4a0e1c019848d0cd609cc11640338df2345c569834d067e1be4147803319521bbc6e484110bae2e12043c0310de61bc41a8834d0bfa06c42d3407f810e005c3798013002a117c37c8afb00fa34142dd81b9195215741a3861107c201fc22484bb075a4b6c4dd879b0cf24604044865902e502266548cb2810f004c00a845f0df20d3419f828f00fa34142dd8ca9040226ec12c82b7236e071203ecd050b76000465480310de61bc41a6833f138205940c5817f002a005c009800b0466169404482010116021c0e089e90eae1d743ad85c5230246f440e814908be1be41478afb088a112499e835709760eb41d58259137e0adc351807d0d722b5a0a4c563069a496c01886f10aaa0524335848d13aa2be457a8913158a02ec32a8d36829309cc0b7858c811305fc00580170ac61bcc01886f1000227040b282330b4a0e1c1a6801324b6033c00a818b1a0a2aac30786110b8a0f84044807f029219ac334827308be08b62c686ff08cd05262dd85630aaa0d3419f848d051e052457d844909760eb412c8b190f45052637986f10dde1b944ea889715f22bdc57a8af312262b140a483170a5e107c11c84a5054248cc05d822d0d7a34ea555cd05155e1bbc55685bb195200c4379860f0c2217141f08a5d15aa2aac707417f938205940dc86f306a20d340bf801d25fe2c1600881b50d5618424e0c1b900621bcc37889c1160a05fc661801d25fe004435f8d5d18be169c1038d7503222872582c0310de61bc41a8834d002a005c00580cf0362169c6ba49c180621bcc3788351069a270400a80170016033c0d885a71a1927060dc80310de61bc42b3855506a20cfc0bf801d00364bfc00886bf028a02d42d38c3d138221dc50e806d000e313a0bfcd050b7606e401886f30de20d441a68347067e033c4738201044a05e497b817f0382169c60a866b0eae33646e28e01233e2c123dbc0490f6d327601886f30b922d943074c75976603dc4db4b898d722e243514c61809e04625f9c47d089117662ec89d897e3131c8dc4bc7850e03625e2cad51c1d2f0e00e818694ef1bcc37886ef17e629dc2c58bf68d7f0d441a680110d7d17f665485fd1bf92e8670581e11af52d062328b0e964b46340624a018d222802408c05303b11fe602981da8fd717642eb8ba08e9b00ac99c46398b662cda2cac3e712a10a561f38c72819f033c14a863900ea2f3c65480310de6159c2ae83df0e9a0f842ca881b19421fe41e781e50b8a204452e45958b6631cc01886f3079e) (ReplayFast.packedGroup 6 0x5a415581648f6306ac0b3479780261e162248447094e1232304c01d0c111dee0ce875a8ec300542bf822103111d6e0b282f702cd120e24180de8eb3067c0b2474580a60f0a39fc2ef02d11c5e335867109561a2a38ac5851855184e33a86130b2d1bbe26086ee8bfb12dc61342178096085c00a85c90afe17f43a2470183b60bc40eb46fb841a092c12381850002075a37cc21903ad1bd62bf81a518851bce2e4857f0c291bc6254833e8ddf0eb4372d251087d17f60c281d7063209fe15286bc81ab0c8406a8539028904262e482190afe1bbc2fe831d021205140eb80190312061413f86bc8bfb172410c857f0dde17f40ed83210dc91bbe29d86148dcb013c0a146bf8b9e204235ec24305e206fa355c73b09d11a7621783a28cc7055c0aa800f0cc519e60a88155178d19b60a8815305a20442331c19d007d19660ab8151042e023a32bc46323f519562fb85f905f6146436b46138f3a1f82304c585070117f610c857f03b600040c445dd818a0db438f87908bb7129c2ecc5370389166627083c48b2b0c7429a810d028116368c0919f06d6195c0b9458b88de198c939456b8cca11ba2b3c4ab0d11158e25384410911157623f84448aab0acc3c241eb8a124c2c91a87610d96048415d81ea89af025c049853901aa0c840248140893b16d40e0446787b230ea208c2ff0be61b621bdc4b9095a19b21b9c26b04a50d9e302857086ab4afc36c859924790d4630f85730c190d362868513088d00c60188c0c840700c410143478062135a19fc03110c50c4e0188714853f00c4958423380621e5a116c03125650716018856a837f00c41aa417f88c20d9a0bcc4bb105905be22591e6829331d450b403381f22662018c03300624902094cb15162e1a4458840339a0200ca083c52f062e4b52068c939017623c2067d29b0dc102d64d38a0901ee2e72019c0331a3502262d985dc810f24ac4eb80fb13a1021622084ea810301bc0368a5c80eb4c6c39c406b8316165a019c0330ef601aa019cca9006200cc03a924b1b6501d60428033010201d499e8db4810b00cc03580810df634345e78d050b6e1ae403a8db90cea48248e987d90fbe165c5fc818b04b6059c65486f10dde0d441a381fb1ac6056c58040819a0a16dc04080b50b6e32a41a8834d068e0cfc6f791d7180d020665480331a0a16dc1a8834d068e0cfc2608dad1bde301c1e78b1a8067341404289670b6e46548cc81c31a1a021465485670aba0f7c03583b701020d4405b81b9068e07f41a6861302ca06d401992db062500ce0dc8351068e32a40fe861302d234141d385670aba0f7c4b384bb006600c437886ef0d2202241278087031215c43048c10811332a437986ef11922ee403087eb195d021e0dc8351068e32a40fe861302d200cc018824f267e06242b880890c1219543ac408183720d441a38ca903fa259c25d86f10dde0d3438b80810d2229dc5fb8adf036e06d40b4933f049e022432a8b6e810b0214346806b006600c468285b7010e46548f883ad07c20e145af8bd8816b34140358033006246542b691f10f660eb41f091ef070902160dc806b1a0a32a42b3855d06a20d1c04383c9076e07f405b80b5056e033c96d80850625033e2db807e816b0d442b3806b010e0f241db80b703720d1c65481fd0dde15745cb92db06261764042408793363412042cd0d1a0a32a41a8834d010a0adc3808c31036e06d48e1933f19b902162db919513da48bc351407fa32a01f691791990386176c351406b819e01ac68280751b6216ec8c580cf00d6341403a8db10b7646d468280cf00ea01ac6d8807f1c0a01f4667406b80d600c437986f10b4e062c0438201010a0f8430685af2435022e15d81c4810f1bcc65f8085811601ac03f8087010a1bcc01886f10b4a0e1c03a80d10b4e062c6e883690f22485434e817281173414035807f010e021437980310de216941c3808b0aba155427780b50f1616ec03a80d10dde041c15d84c71769041e1b48d48816b341403f8087010a1bcc01886f10b4a0e1c04585bb195247c41d4849d0759022e03a8ca9103636cc6dd8d4106d216cc2638696810f01ac0b580750de6159c2aa8351067e102c112861080ff021c2b38555081601fa043c06b0dea02160248033000501ae03a8d0500621bcc2b3855506a20d341a3833f00d60f8420580850b8a4c8c307926b04022ef2042c085010e36844908b871902001c6bf408581161bcc01886f1010e16942d385670aaa01ac2058075006632a41a883470d1a02145c38c7703f64bc465485670aba0f7c3468d050dde15541a3833f05b213bc968831314be12744ec40858de600c437880870b4a169c2b3855500d6102c03a80331a0a32a41a8834d068e0cfc9358c77000607f4041808500922082045c08700ea32a41a8834d068e0cfc04589bb24d5022e03a8ca9170e184a043c06b019e364c06785670aaa102c01980310442062468280751b6216ec6e283e106a20d341a3833f00fa0ea43cd919f267e0a1c700829f182901f66548dfd1a0a0f3c655406b819e01ac03e8d9280ff17144f4407d810e01f465480cf1bfa01d437986ef0ace15741a8834700fe07ec5758ae90baa0f7c56d4087819e371468286f307ce18441108cd880ff01d46548351068e01fc0fe8c0880ff32a42b385630aba0e8c676407d819e))) (q (q (ReplayFast.packedGroup 6 0xc2c36046dd82a2140407b815710ea0d94094814702a60d142af88150dba0ca414982a1053227ac50a89e51902284c20f80c9141619443328a0f0a521b7c41b87051202296e32086da9417054407b815710ea0b7c2b2834b101a1a242378901142e161c31686c9104e1fc452f46dd82a2054c36e89df8616032236ec50101ee20540ab815110ea04a40a38153068a157c36e822b0472277c5098601136e181c5018a0b01921ad420e852d0db21b844808a5a97771b2450b46dd828e140407b881505be4cec39283650dba03a2575c02301d126de2b4834f0b424afa4dac02b01d120560a886ed0dd6284c6408a148dbb14040a880f706ca055c01188748d8300a411a8aeb01d114060a98501136e157c1a287890db114060a8815312760c241b282e10a0226d415084a517761ba40a9815710c2054449d8129028e15a41a78e0d019214bc3608587257e26cc11c8bdc8d8305440a9893b0a5e1ba40ab8861028e1b744d98239083e1f4c3c188150d8219f236ec15102a624ec29786e902ae21840a386e1106620dc41c92a70fa619f411586c112e21c1430384131355140617086e90d6e05440a9893b0612055c4308365025215941a581470ad20d3c35880c919424afc344868b1366194431682390dba20c441c930b0fa61b2414c850112fa32a632189ae994304a40a9815710c2054449d8ca118fe00ac014899d0b46253a650c15702aa328465485a3007d32a60ab815500813286005800d19ce04b469c4c9d808e00a463f46b38b8a1aca649c15702a221ac11c89fa991b05440a989fd01f2265a019c15102a600ca476c15102a6055447680f911f530ce4da80f71429240607b8509142d0d960a8815302aa240407b88f28253157c1a2868d0db2055c0a881530ad20d3c0aa80c90dce31f463b89f9118e2ecc4c9891d0a5e14241b28239046a08ac5d78a5702524afc2cf85a10c0e2ec45ca8ba5094a00ac20e806f18650d960a989930abe0d1434686d917661424176815113f214bc18b8155123a055c46386e7028e15a41a78c8d066a1f4c41c8815247219446498baf257e161c1b28bb10b3a2e5420e84a30f050d960a989930abe0d1434686d917661424347815113f214bc0aa891d02ae231c37381470ca612945d487050cfa107420986b9172a0d945d2836f1b8d324e0a387d30fee055448e8157118e15941a5841f14be1e0c2c384a50d122ec2646c15113f214bc18b8155123a055c46386e70aca0d2c0a3829d05260a8414c8a5716ce2ec459e8c81175e107c6468689189619443328ba724722ea42498a5a991b161c2d1861b172a1fd42518704990315a41a7859f257d31f60a881530d3e1a4c0a44c7782a2054c3488033806627fa636c2a3051d317e11d81fe85870b0c12b4c57855a12cc0794c4f80120f4a3a2c5cf0e89312e15786430d15091612280b6987b116422d81c498770f641e24b9f8b922e7a618c38308460e12615c8e9084e10cc3084c2785fe08ec0fc4c158b7e1ad2608c0c7098a4a32606c3c508420f1a5fbc5bf0d9e1aca5f1c50d07bd2f3e0f283cf0e792f1e1cb8c92978b0b4435f4bbd8a1a0d7421488e6977309b43264bb584ae2e8615182588fc3170c3f047718b961dc21dcc3b9075e0eec464427f863205a413f8166973f08740ed45db88420d3422485db088d2e5e2e383c6970f0b345c2c28504b12de62b787450c161fe25bbc4670a660f125b7c577072a16a25afc26d02cd2c6e06c80dd0036121258cc01301212bee57d8dc0960b31c41c68de896030e1c0204afb89c6351257bc34b068a0d3c19e8c0709c6323257ac3990365166e0a881550b352bce35c85de8e7b20bc2dd91be826f047c09b873d0e652bae392933a95d30bb43644075824201d40524adf8aca155c2c1858509192b5e0ab8155031600a40238c4895ab0b143574ac5854e061a39fc2ab0546061a04bc56f035606fc0f8873f03b1021628585310109025604a8001012d2ab616181be95570444288c51125b52a4e1cc8011070129de43980bb109129a6151816694bf08e420f861a891f0a8425280e7266e029a245c48f0aa2122a52cc4a90909292e00680e09493292c12c9255063a050c23c8a4894970c8406a8143149314d4224443d898a10f2523c56f0312061c12a8259063608f4155826b037d291625784a7070528e60fb81f5037d27b617d881293d30dbc467835b0a260d72315c62b17c64afa4ecc0150afe2a4a4ebc5c708020f0a146c019051a06224eac463087527461228164938315fc007819d1812314c5898167043e270401849c9833a003c2bc8b2102ce30244e1c187063e0a8c01849c1801e27041568166938300fc2188ce0937f143c36c49bb8db219324ccc1ef133108560ec81db03e207bc10a81be9337067c000816503922c824ccc1f10af2067c0e381830632059c15181be92cf109430381d703de07cc95f4921896a12c41ae49058b9e0c7c18c87f88fd7014c2e787cd02d205940ec82ef0fd523de02985cf11921d12306c60d0c2a23c612092be91cf14c40e284a9094e0d72467c3130a6e0d7425381c491930d7c1e2835b095e14cc285842303891bc629886f090c714e461448218d7218f240dcc8b0d911f8600081d903ae05940b487cd05de1f82408c5c903ad1fae2e786bf03ae1f8618d823d037d146e28d92da8f9b) (ReplayFast.packedGroup 6 0xc241b2862d028e0ae463e864112fa0a6495c929704c126060a88153136603dc509492f8d922262496c029053a02a408d87d2913315941a586890c3e041a409c35510262ec20a4c35502a2054c0a4483783e60752409c15102a630ca402c35502a2054c5b389e701f226023f9cb6d0f331f3c31e47538cea065463d47299132017c4b146e580962e7a364c5bd24511b0e2de8be48cfb10045cb46358fe2186230dc5e10ae1175e12c857108920a1c56f454384ae204c2234107820e0d560a88153022a33ba173c6e5075507ee26091b8826b16c4579412982521a643498a18825328044fc41078aca0d2c0ab8151028e054c1a2855f02aa04a4083813501fa03ec475884d03f624f43768239083e0b9c064878906161b643708941106220d494d84fb05c24c2c3f887810d92186c252862d0b0e1a2c49f42e782a6041c0a8849883f7041c0a881530932041c09a80fd01f60d54173815102a615a41a792bf03f6250417084fb0dd2161c0ab884d02aa23ac09481470e0a1f1441487530f261b242a1893300560e3a2a1c62d02a2054c2b4834f257e07ec4a0858702ae21340aa88eb06960d142eb89b7127e24a43188029046a1ca43cc892e86ab05440aa815311d6128c25289330bae24fa173c13502a2041c07e80fb02a615a41a792bf03f6250417086e902ae21340aa88eb0252051c2a18413083a24dc49986070bae0324496893f061608ac1508bdc826b041c094815702a2051c0a983450ad2157c1a788ed026a24c443587f305ce323415086350a86107c209841d13f627cc4f7860706aa03244ed8033062a08ac1768bdc8c6b041c47682e7191a12940a3815102a604d449884fd0fe60324291854d0542055c43580230bab1cac07442e78fe6054409a810702a618d417385d50933148c06442e782a204d40a98931020e23b42b2834b093e126425189f513ee27bc06485d7192619f436186890d16312c332863f13c2279c01982e705320c4440246c38bae324c0a889fb0c6a055c43585870b46271401480a9082e1fd430d467d82a2055c43581531262017c1ab89f08baf15a41a785d68c6b05440ab886b0ad20d3c20f841d13f627bc2ebc59d257d1756083815102a604d449884fd02ae21ac47681470ad20d3c382854d10521d4c39585d513f64afc640859d138a27bc14e89b48bab041c0a88153026a24c427e815710d623b4094856506960d142af8617047219f431686db0d161a1c01985870aea1ee42ea85d713e2021c31a89f50d86278414c89b506ae27ba361c345069e07fc0b083570b5118d60a8815710d60d141a7863513c207fc0ac8161138a00a414e81968cfb05440ab886b02a624c41a2855f15d227fc36d864113c20a64575413582ae054c08380f910ae19f44ca841f0472054406486e7026a149447681290aca0d2c0a383450abe1b8441a88370fe2186c2c387890db200cc27d8705094a3234345862d10624c2c41b814702a613ec364870505ce127c4ba8643131d19f60a8815301921b9c09a8157020e03e442b852511da04a42b4834f02aa4afc2c381fb0dc200cc3588833106e20e427d8e0d254e19f46468c810b3a32744a3467d82ae054c42b81470542129433e87050d86104c3e9898d0456181c4b445018046029a09ac15302a23282083c15102a614044fc8ca102a614044c9815113f215a41a78135175e4afc0fd8c7505da14240aa891d020e2ec425282a10fe6055c4638129028e032429786e1106e20e438287d3082608ac40dcba50c0e2c4236ec52f19ed07ee1a2855f16fe1b6209ac1550a0224740838bb1094a0a843f981531326055c463815113f20d2c0a383450abe0d3c11c841f01e231d436c8cab020a0b94174811b167a2b4499c80210052295c0b088bd036e07ec2bc9278820b04d420f82390f060cd408e8417264e041409680e4826b08e409a40f18472129415082ed01e204d609a8131066a4c9c07240f185da142420f8239094a0a843c1812f01e1041e3f9850102aa24740a9899302ae231c0a889f9025215941a58147068a157c52d86dd053a0a6452b8b3d19022ebc064841f0a5e206c36d86870aaa31d43288b950a12128c083481b82aa24740a9899302a227e40a3862d0c8619045d38c750a06127c40d47f382a2054c3a7c6e701911b762808cab14b61b740aa891d02a6264c0ab88c702a227e409485650696051c1a2855f069e0cd495c933b264e2854985874f172a2eec52b80290fe62e9c4e586db0d1631d42c3859d0a121ee40cb8baf02b2175c0ff8ad0977714046558a5b0dba055c463812919022eec20f8bae995705444fc815319430c5c0644a5b82a614044c9815113f20d142af82e505da2cf452d8c749777055448e81531326055c463815113f215940a3833525724c9c9858a15172a15544e58ba70a06127c3c1813101c9285699384a31369272e316863f18ea142436446dd82ae231c11a823914ae32045d745018252055c0a8814702a60d9428080f705be21d436e85410a96151424f84a3094a28345018a15102a03244ef8a5f0fa608d411c89cb136e284a52fc56502a20a7414c89cb13ca190c2aa49df8aca0d2c0a8883910561b7c32886870c5a18fc5dd481582a2054c4ef46dd82a2140407b81530dba272c40a80c88d830a74360481586ca0a740ab815101ee21d416f81470dce)) (q (ReplayFast.packedGroup 6 0x19440918813091e04c436f80c8824703c40a980e51326054449d8309028e07ac0f6833505b6048a0f6c15306aa05443a741eb82aa054c07288f30532048e08d897c81e302d40a980e513260d540a8893b0612055c43080f10a7e04a4064812303da029c38681eb253632520f6c15502a623cc0ab802310c107ae094815301ca264c0a482e10dd2054449d830902aa23cc08385d10aca0d2c0a3870f082e4c2c19a86c7054218b43438812824703940a981511276055c430806f135601b44b88355019204a405a8993020e174430386dd18de2602078c15301ca264c0a4815106aa048c078412982a2054c1aa814901ca264c091c693019103c60a980e513260b8437480b502a224ec184815511e60d5408385d10aca0d2c0a386cb103e20a4415929b0fa60a8414c881312fa032429786df0e0a194424f8ca90d0d02d60a980e5132605440ab886106aa041c20c841f082602d44c089ab0bc60472072c35501ca048c094881501e104a60ab815106aa039407b8875020e1bb43748981142e17b4504805f187d048e0ab815106aa039407b88750472260408381530462021c2f88a0900be17bc0a486b1025232d2078c15106aa039407b82df06ca051c0a983450abe03c42a08545093e12942518a0d1026280c52f80c90fa6277c3468c7d0c7e1b5a078c15106aa039407b8365020e17440a980f105260a8414c89eb10262794064811b0292240463e87b91052207c94d81230a52283c332889914162602091c15702a20d5407280f710ea051c382841f0dbe260432888988237041c1a2855f0c82041660a86d681e3055c0a8835501ca03dc43a82df06ca051c0a9877f0fa64ae419a87630f4e1fc44158a15140603c408287830a0e140c05a8357141904161aa80e501ee054416f81070ba214fc30c8981020a052409486ca820b055c0a8835501ca03dc43a82df020e17440a985ef0bda021c504805d189e07b2078c15702a20d5407280f710ea0b7c08385d102a6106420f80b5130217b42f88149010e01740f540e586aa041c0ab8151028e054c0aa89f9123a231c08d80f10246204c37584a501920c5c0828baf0b7a03945d2811d8c0615c2072c14706aa05444fc8157118e055448e812310261bac25280f10236054c08380c9062e04145d7852f01ca1744209806f023a08c456885ef0292142438288290d9904763bf878326360474052412381e2039408d8157118e055448e8355020e17442b2834b028e32ac0918c450d16161c39a8baf0f82167452b8047005231e2091c355195603c4072811b02ae231c0aa891d02a227e408385d1028e054c06486e702462ebc11c81050fa6151424f882b174e1b3431f8bb2824724bc08340f181ca046c0ab88c702aa24740a889f906aa041c2e8814702a60ccc150829910262cf4064852f01e219043218149174e142424f86cd04c620a402e805f0e0a2b4405a841f0be22eba078c155123a0a844098293100a0a7452b8331020e15941a583450abe1f042c58baf0dae03c40a440e582aa24740838565068a157c316862f17661b5c0728293054220142c5881281cb055c463812315a208c408d8355028e03942a58545094207a4655833481cb055c463812315a2055448e835502a2054c40b8b9501ca141c28180b506ae2e9a072c157118e055448e812315a2205c5ca805d046218b408d815113f20d542b2814709424c5c39b81e900521c9452b80e50aaa04bc40986eb066918be33388130c5e2e9c3188b3d02aa2474150863502ae231c0918ad100ba08c4316811b020e17441a5834504e205641ab81ed172a28543b246678c5a055c463812315a208c40788baf0dd2046c0aa891d06aa15941a581470d1632ac3e0859d14ae2e5414e8a15066918d63168157118e048c568823101e22ebc02e8155123a15941a58b9d0c6a204c34587c10b3a2b5c52b463582ae231c20c812315a20174118862d06960d143188b3d04e205643d441238c5a055c463856506960d1409181490c6a08d411c8a57175e1f04409863123c22cf231ac1230292055c463815113f2041c0788baf0be22e7420c805f0c6a4c6c052806d00de206a31ac157118e041c091814901e22ebc2f88b9d02361ce433340f18a121ba40ab88c702aa24740a889f906aa041c2e885650696051c0a980f1083e204c3458cab0b0e250c3fa87f70fe2105c4968a570aaa2e5406484a30a5e1f1a091c11b02ae231c08385ef0be62ebc5ce805f0a0e18d439c81228c6b055c463841f0472041c2e8863482370d54083832d065e0ba408d82e505da2b4459e8bb30bde2ebc4da8157118e107c0aa891d020e17442b280a92672105c24f84a50fea2e9c409861d0b0e312a4dac157118e0554011891c8f871b3420c8c8a8e6b08e420f87348f77054c0ab886113260d5408382310472258c2f789808f4b17b463b43d18832017c3e187a507a1028e0a8815306aa041c5fb89b70d8a03e406485230dce055c43584fd11da18b40a3863f0c8227d405189e08d8b0d544db88ed020e2fdc31685d102ae05440a3815310ae24c429280c90dce1b1431f8641131e25d427b80a3893e0a6468c84c5089e1eec3e58c870e561f0c05180e88d8b05440a98931062e14940198c7709f626d436249b7820e2fdc1aa815102a6032434f8d18936b033c40f49b382a2054c1aa80c91276) (q (ReplayFast.packedGroup 6 0x215c05d8995083e08e405188ed054212942e880a7025a039c393931b00b202a2082c15302ae008c42b40a782ae054c42b841f0472029c20b87f5128616241ab89888143055c0a9809f06aa02f407c88570176265420f82390a4a028c47682a1094a1bac0a3854d0e0e008c05080a68177054c04f8355017a03e429280a311da129437581070ba205440a3811b020a251c05d87c70e0a1e9c414813312ae04c44c585ed025204bc01941338236054c2e8834b068a17bc01987e723c225d2098c15702a6215c03083d28253046c2e881530be217b44b286cb006502ee04f8355017a03e40a9815710ae028c47682a10dd6041c0a88419131617c44ab823101920c5c05d80e4820b041c1aa809f01f2046c0ab815310ae149405188ed054212943758151028e041420c898b0bda00cc094812f8d220322094c0f902a6055c42b814711da149408d81050832262c2f680330be2259401482350ba20394365812f104a1c94073411b82a613ec27c80330bda262a082c029046a03c6050854d0e0e029a072c15702a6215c2e881470a8e10644c585f10bda259401987d310561b2a05ec355013e041c0ab815102a621ac49880c9017a02ec20c841f13e227ec2f885ed010e1ac4071c05d196902f61aa809f02a2054c06480bb0a4624c427e80a311da129437581070ba2051c1a2855f0e0a20a43dc8105006502ee1a2855f0d1a1b5c63b40b5805610742ea854c8147027c1aa81070ba215941a5815702a2051c0a98155016a03e427e80fb10d623ec4fe80e30146155434587c113de161c05e89fb09461bb44a187f509321c12051c09f06aa02d407c815101f627f427e81070ba2054c31680a3019200cc2918c7705da1b3440f929b01760cac37040bb8c5a02d41aa809f01f603e40a889fd014600cc17684fd020e174436688270fe2207c94d8153019231dc29180e302ae21ac2b2834b01760ca436f86510d12161c2cf80bd0c3a27ea05dc62d016a0d5404f80fb01f205444fe80a300660bb427e81070ba21b3441480e302a2055447d815710d615941a58a1513de168c05d40e3813e0d5405a80f902a203ec4fe810702a627140718bf70146032463b8d1881c70d5404f80b501f605540a880f911f6055c4358029046a27f408385d10aca0d2c0a986870d1615d405e80e30152017402f80870bd627c2071c15102ae21ac1a585650d1602f42c3815511f600a411a8711082e1e4c3fa861d13f6167407889ee817b107c20e89fb0b3a27ba05ac09f06aa041c2e885650696055c0a980bd0d8a1a2c05a80e511da215c071811b083e10744ca859d1311046e0ab815310ae251c01482350236029a071c15702a6215c4a38029053a0544498834b0aca1a2c2c385d1025a187c4ca89430fea4c9c071411b82ae054c42b8947005208d41a585650d16161c38884170f261fd430e89950b3a2624078c4a3071d03961a58565013e1b14345858706aa041c0a8815301fa24a4072861f127903960a8815502a60d5404f80fd11d6055c4268029046a0a7408385d1083e250c3fa87f7082e1d540548009032d02d61aa809f017a0d2c2b286c50d16161c08385d1016a1554078815702a623b442b899501ca2622078c34b0aca027c362868b0b0e0d5408385d102ae05440a9815501fa2134475893d1266039620f8943094600ac3fa8777071d02f60a88153191a03f449f40b5813e15941a58153016a265c36287c0816b027c1aa8565069605440a980fd127e26dc3e0409f86aa041c2b2834b02ae054c072899310c202d411a8239129e260404f88130b3e02ee3648688813f041c07280b506aa054c4c9815710c208e44c0809f0462258c2f28235129e08ac4b8833102a224ec0aa88f306960cf425280f101ce02e405d80bd130a26c40bb830f051d03c607280b50f7605240a9815710c208c44b1810706aa264c11c89810be2269c282832f0ba21c8c98581290d9502860968133263e039a04fc15302ae218411a894f045625c40aa88f306960d3c010802b0142027c4ce85a1036a088464140b582a2054c072893b02aa23cc0ab886113260d54083834b069e03c405a812d03d60cb416e82db12c625f42f4811b1026129409880e7004200a4015894f133a05848c781b68263054c07280b502a224ec4c98355019204c40998309123507ae0a8815306aa039407880b5127603243738131026604b44c9830902aa23cc2b2834b028e07b4131881303d61de499d929b0e4a1b7c0738651093e1a1c31f89ae84c71294150877c83db054c072815710c2055401188f28263054c0ab80e510c2054449d80b506aa04b40788993061205544798147068a157c34682b90dae032437389b310261294150933b0e4a048e01180e6816b03c405a815301ca264c1aa815112760c240aa88f302ae21840a383450abe048c34682b90dae032437389b310260a843bf931b0a01048e0a980e502aa23cc0ab8861004603c405a815301ca264c0a8893b0612055c43081070aca0d2c0a380a7082e048c09888130d0e07ac4068bf712fa311c16d83348263054c0ab80e510c202d4053841701e2264c0a8893b0612055447981070aca155c1a58147067a1bac150848f066a02e405d80bd05ba26144d88963051e12242f485d68247054c0ab80e510c202d4053870d2536105c4c9815112760c240aa88f306aa) (ReplayFast.packedGroup 6 0x10ee230843a82f305e421f477f8af21dfa40ac67f0c8d175e2d885d69027154c276480d8b7a17ea402c80522b616ec89f48058b7216dc89a47f98af649323fbc4c522b5031e23080c68faf118406385b70fad1fd623284f28fe70a1491347f1825a30423f4c57d19491f9e2dd85b720f1135e26b861f0ec91f86367864c8fa713ac01946f98b7a07cc37c47cba1e216dc88047c78f8645042db914e8f8716e42dd91688f8304b408147bb8f721e1c8a847b98b7216ec8b647a789862efc29f47a59c9a16dc72047a1a01a16dc800479f8caa05a23cbc27301b91cae39588388ef7198c3bd47938cfe19a21d5c4c70755039632580e50c911e062e585708ef71dec629819d1812061c0b3823b063e1cfc0df477f9642067c0b389c302c91df639f80308eef04b43cf4765880e088430847638c9a191c15785668eab07840e04405880a0fd40e2474fa3ba2e02363c5b30e9d135e3d0840704421d844ec87550d8e135a3aac7a1080e08843b089d909ae00ec1c0474f8b6a40423a4c31f0449193e2ca864e85530aa4345469787ce1a5c47a473988be23d239ac2cf03b51c9e2dd87d68e4b0f9c54c444f889e37cc6f892a28e4716c481b471583ca4982379c12d0de51c4631a91f713a91c3e2da8c0e8e1b16c45c44431807e10c40224707848e4afa382c2730ec11c060da81628de711a406246ed8b6a16e488246eba16216c485546e98b6215b236fc189054a0612363c2490d8d1b760ce89d88d9b0f8432c46cb8f221ed427846c7830a062415281b68d8b001c72146c1800e3902358c2d303b11a461c689508cdb118c26191fa8ccf001c71a465988c648044ea463588c60daa318c219031118be2a78559090d18762998c2c8c3311f41c145eb855e1a2a2f4c5b916d9179610881828bc70bbc12c45db8fbe18f22ecc6b90b621fca280c289030513ee27d85b30a01175e35c86a28bab09c41698ba08b470a2c371459b863e00c22ccc0291159163618c81be8b170c6418d87148b131aa417a86d68ad70f1c60685d88ac70c6c0c44555801e068c0c3454d9f4e19d47d0454b854e03ba2a3c3230289151610c87008a87102c2998537089115060ee82b70d7d14fe26183aa8a5f0a2412a43c58a16144c1e24509831e13ca282c4b10d0514062dd8f9889f73eac2da8f9489e709d40b987490929123e2478f6489e30db425ec3e1171e0f1a252c2d304ad0a8627082a10bb60f1a1ccc01107320e0a24cc2d104ad123e2dd8f60891312242db85b11f5512267d785b31f75114626085b723cd109e7d485b11f45107e339866e82f30f840bc4411882216e42da8fba88233e742d88f9887a7154427643d18b76237a03ec5b500f90ea60a786c0871f0c645564365802e1e5a1aac66313810d4646483c2818716cc06143338b662932198c4a3102d032621080c8865f0a94534432d87b22dda18bc5c524510c3e2e188368143190405043098b8230ea180c5c525f90bb60f987e0842f085c3b042e18a62158a15cc5bd06a10a862e585988527012c32c426383ca1272084c151021108e610c86f2846b0b4463042318b760ea2115c04f0fd1073e00881ce83db12c462541eb8036166a0cbc577152505262c28d128267198c4e44131809e19b2097c4b50aa904a6255856a82471464208411b8b9e1fe2083c51d060104162c6859681fb118459140f183e605a2073c4270165039617f85150db10326211835a817b13cc2a784f0817715fc00c80b584220622053c46906d5028e145825481430bec15786d70ab21a2a04fc50f0dad021e11d822480b315bc1ea835b08460f0a019c15102a60d5406480a306aa027c01980fb02a205540a980fd11d60a842528157109a1bac08385d1028e1a7c291830b00b2250427d82e10d9620a441587050fa6106420f8231126a24f42f8808680b300cc185809f0a461a7c051835501f605440aa815301fa23ac1508157109a1bac083814700b213e449a85ed0be624f4043823905ba2f7202cc10706aa027c01980fb01fa028418585230d3e028c0a8815502a623ac15084a50dd6051c1a287810a9a4a6c39586df0ca2194c49c805902a205540a988eb02ae21342b28557091202e409140a182a6055c0a8884d0832107c49a85ed1279016660a85428067028c375809f06aa055c0a8814702a623b425282a1006603e427e886b0192148c05a809f02a2054c1aa810700b22fdc01980f90192148c0ab886b09fa028c47684a50dd617440a380a100be0f442638cb48143027c1aa803301f205444f788ed13e202840a8835500b2027c01980f909fa18b405188ed05421294053835713e9029e07484510f961c8a050c15102ae008c435403386aa027c476815702a6215c011815102a60d5408380590192027c498852502ae215c31680a311da0a8425286eb0ba2051c05080a7132a02ec197823112ae17c42f7898b0f8600ca05dc153028e23b40ab885702a224c429280a7132a0c5c078841901ca1e944c540a78472107c07840a186aa041c02c8bf7013e12f468c405981460d5404f88ed05421294375810702ae051c0a980bd0a4a03e442b80bb132a08e420f805912ae028407884fb09f200cc2f9898a8143054c04f8355017a03e40ab8857004623b202cc09f06aa02f407c88ed020a041c1aa809f014202f407c815309f2262c27b898f02ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x371c1038bec86cf0a54681436599a2473c66d433582ae0544039809d114501ce0ab8151066a0d941b3806910ce01cc444436782ae05440a9885300e621321b2c15102a60184037805f12550cd619a805f12d90cd60ab8153112601a442d430785121d82043c087068a0d3c0fe82058afe329205fc19f0af2060a043c08700022854506815702aa0814183803f02c206bc19a80bf1a5636f46c483671ba502fe50a8cff142a021c0008205141a05540ab8307007e058419a8041070e062c1b28d2d1b1a02fc6fa857b14250d961838a0d010e05540008157007e06bc1028a1502c20cd412b82b700820e1c0ee836519d60d9e231817104e609521b2cd811a4216ec60b8634866b15942ab815102aa036c0518484860f283450a82050aca15a42af833508ba0c1c1d1835c866b0d2c1a78b5f036a0c1e2b98a1284630a2c06c42059a06284c5068573069615ec0438a15068a0d3c19e823104e608149374231942628342bd8573010e000450a81dd0aca155c0ab81510ad2055406c825504b212340b082b7089200fc25d83a306b633ec1e4873c840b0d2c0008151067a055414780db19fe117c2b281570ad205540b88167007e093c1d187bd006505c61a58157069e05540c581b516021bfa0a3d1831701023e10389d2810f055c0a88087011e19ec0a38a0a811f286450a8cff010e340c0478205046233ec0a8815302220adc25d8a0d03ba055c1a2834f0b761cf40e183c90eae1d748c091bd03fa0eb42de83e1012a08040b8818b060e0d9c2fa4307868a157c3548b5f0dad08c60478205010e002c681834b067a0de42e285710ae615ec1478231245616ec1bc84bb03ba055c0a88345069e1cf40e183c90eba46f40fe83ad07c2025430289db0d520962118cd2518ce36bc4d98db6840b021c0058a15141a15942ab834b02a2054c2b4855f069e044c1bc85c50ae215cc2bd81b507460d945af8918811f021c0ab8151011e02440a3c60b259902a60a88155233e46041b6817508be1e5a043cd03142e28542ab856908160cf40438a0d197202a41f38cfe815316ec0ee88a512da12fc9318a5d0462020416f8307040e08143cd8d85233e015c0a881550ffa0da4620815702a2051c0aa83870056107463180a9008e105c0b083350532278a25fc96d02aa05443fe81dd00be325c64f8b73040e1d5c8cf9181097d25b60a8815312da01b449b48a582ae22941038a1986960d141a7833d24dd285e50a85570ad2102c19e80871b4e368c6648a191b460f9c0a9815710b605441a2834f03fa326c50b80651145286650c83e702a2054c1a2834f00da24dc0fe8c9b00be285c5034a1987ce2862526c00d008128660ab88a502a625b41a2834f03fa326c02f8b1d142f17c430844bf82e212fc56b43798aae0d142af833d06f128562be8a13994a0d141a781fc86f30b64277803286eb05440aa837506f2036a0e0cb2f038128361a2834f03f11f4e2ab855f0396013c3e94a0b82ae054458c4a09800a321a0cac1950322356a423c02f108d120e00d84829407090c0da429b80160a6a500c397072a06d24ffc51308b927f60cd826502cd05f60be825493f702d40c48323037d27460d389d1008d27c64f880ee93f3059c35e81688bc70a242f1852e8a03160c28049f78892111c2538537091915262c182890169133e36a86db099e1454223425d8a9209724fac4b1088927ce156825493e312b4259844493df45ec4b289eb895617aa05bc249016d279e36492be93cb0c8406f813e93c3003406c47f793c242cc3fb915493c3277c8b084c72169277e26184c1216d0fb61b183ec93b715bc2fa49cb939635dc0ef8cac939707840f28c90847f08fc30849c9854a059a28ec51d25b527162e481da938708fc0eb49c183de26de0d3816485fb090c17e49b585f24b6a4d9c191071a02fa2c6c2a30b1926c62de86230ca9166e15183990b3648fa4cec6cf0b7e1aba146c21f0519265e1cd85a8932b173435a420f8436083a37dc5c90afe1bec307498f9312426484884c1211d262694c84c7098a43c24c2cadd08c643b24c0c5cf00a60b24945456b878a15aa4bac0530b9e075a4b8c28b0ce115762ae847f0516028c5258c5701b9259e157866a92cb0a242c1867092a309646368256928f425435c909687a7142c1e9845c92874af4276494184f60ab406c493f8c2a184449ec573257d24ee088832104b124be0f8928e9253066449442db85b624ba498c1ff0b86076a497c2970ef124b600c8287030120e6168804f03a51d9e3b38838925307bc0b2427f84da095413f82568de31bc4222491d833e059a300c19f0af218040c1491b8c9a191c25a82af0d11240630f88fb8bf217d417f85150dad23ce22b84448ad7129c2b548ed8a16129c29881c48de31bc41ae453f91f2494429f46f186be1bc422348eb8a660712464c5b50e9d226635c8798812f069c04b44d78afa135a3bdc00f0ef50a862e582a08f732ef41af452b8b7214aa358c5b50f7118c62bf86308a8b17242a2408b8b72022a1ccc5cd0d610cb62e0832c852715dc1cc4217842e00541494679803219e2336c3e70cd921d600e85850ef521ae10c857f030920de2dd85b522ad20ae4b3860e841f083c0df4829849618aa413c6cf0d59209687a85bb21c1207e30f85a49037489407445ab8ce616aa40bc3870c69) (ReplayFast.packedGroup 6 0xd3c1a281f900660cf416c85cb077e1e0430185f882e70d3c1a281f9069606c40ab81731b0236546318d5b1b22325c0f08195013a21da0b9c3e107f608dc03981730e961d1c3ce919906da368c6e3820724ad098e51888790056240a0b8c34b069e2f94381410f806e00cc19e83450006014416c85cb01c60efc1f0815102aa036413980db08be043c33c85650aae055c1b3803f070e0dbc8c78485088e115c67f817106d236746c88d990f1a201c24a42379892002462e41bd8b962f92071c003076200dc019833d068a014416c85cb069e01b433c822517ca0d3c2b483d901af4afc3084073831a06446b9406d82ae0544036403782ae054425f803700db004c0268401012100de25f8679068a0cf401b84e309c20b6412c854300da003406b807280db32e401b8543046e19e425f843503d61384271833d068a0b6412c8273037a0d3c112833500060ed41dd8cfb040e2e043a587470f3a46641b580e304c601b41d781dd0b722dca1d7ce0d18fe1b0c1c68e02866b150c11b80370cf212fc21a81eb09c2138c19e834505b209641398335037908de33c84bf006e05440aa845f01b600340398a18837b368c57d8ccd1b9e0aec11b407389c60cf41a284e105b2095c22289ed069e089467d84e3067a0d1427082d904b209cc65c84e3067a0d1427082d9040e2e043a3919900e6038c0de800518fd06f60ab82bb18b2027445486931155038e270843515ee022c65a4073840e055c0a98b17162a227c4b49221037a1a3c07140378cf205440aa803708be037406d828b003601cc6c68d9d08c23612039c15502a200dc22f80db001a006c00080dd04e619e425f80f700e508de6e785b90f7903de0aa815108be036c00d80dd051634542308cfe80e70d3c19e82251b563354638820717021d1c8cc80f700e631c46e085650696055c1a28569069e0cf492b8ded0d86301c1d18b05013a228207bc15102a6139c0888df9056e08da039c34b02ae05440a98345069e0cf466a8c07180a081c04e885301ee21a201bc4bf02aa15942ab8151006e09cc9238b1a806f12fc0a8815500e60a2c24189e1006d0dd60028c4c806f15942b483750746171c01b43758af615c41d9835a80e70d3c19e8679044a01cc65c84bf068a0d3c0fe85c10aca155c0a88155075e0ef406d8003090a15c41da837506b50ef60008466875f05542b2855702a22c6c25f867909760f841dd800323d6006c06b83af077a2a6c10391fb1b550ef60ab87971b450ebe6c691fb1b0901ce0aa85650aae054458d834f067a19e411284bf02ae054c0398cc5192e0ef41d783bb000647ac06b8c63013a217c44b806911a90ef633c815702a201b41da800323d6035c63186fd013a29fc46d407382aa15942ab815116360d3c19e8679044a12fc39380db000612141de83bb0afa1852036c15702a2054c03988a300da2a8c02e896a80db01b40388a068e4f0d3c19e8679044a12fc0ab815102a6006c00680d700de332464d8c670dfa027453f885f112e236c03483af11a901be0ab806f199a320c62686fd0e4e225c0dd81df118a2334660472782aa1c9c489802b00521bfa393c1530376077c02e8cc1119a264237ec15702a625bc453805d154d01be0ab815102a6081c4b789dd114e2a9c037805d1536327a25fc6790976155c0a881530abe055404384bf09d613a496986e30002012413980db08be1bf43d1844b06960d141a7833d19fa12ec683872708711e8e25d87a31b1a36045ec8a948f470d3c19e822509760d2c1a2834f067a32e467e8c87170216ec3a591bd105e0eb41f080728dfb374c6d38d8919a21bf45c044bf9a0633ec0f58cff0a8605440aa84bf0026036413980db0882117c2dd84bb02ae1e8c5c180948f4708040ba874b0f3a0dac1c3835c8a8719e467a44bf8b7607ac0a880870cf212ec2b4834f067a05542a1822519721e8c6c2869708be036c00684be8f4716ec0f584bb040e1ff43d1882f00e6327a3d1c79b0f464604433c75f16f51ff625d83e7075a02a43cd47bd9b0a051e0a392208f2f327c6358207013a229a36bc1df23911aa60ab815110fa01bc4e3468b87b20d6a33dc2b70bad19be66a8c711b1a0d842b2834b02ae15a41a78de9160a0e8c0da819110fa027465344bf992e0014631436782ae0554526433582ae055401f804103160e1c37f412f82ae055401f8041074205c2047c08702ca023c2bd8ca5062e05442ab855f02a60de408984e9022215a40438be302d209b4127812f08820d7a097c66f025e0d6a047c087000205a40b2826d021e023c0cf8231851227ba087c15102aa08c2047c31706f20124043816904da157c2b4857b194a0f7c0b280010aca155c047840b25560d2c1a7847b14020e0a047c08702ca00041a5834f011e28041c0408f869e0cf41bc8049044a021c0b4826d0abe15a41ef85710b5e05940c585650aae0d2c08784bf066a0d9c22f808f09d200cc127866f0d1604946358c5508c631c225fccd11992339c66d8cdf082f0f3c1b24367810e01cc25f8087082e2ca46d38ddb1bbe37941b2c1e50269043e64b8c831936081c90d408f8abe15a41bc83df0092112425d810f06b609641c3827306ca325c6518c83193e326c1f3808e86cb0d3c19e8225010e0d940398367097f36246c08d951b0a0f9c0f28ada86cf021c1b384179b46)) (q (ReplayFast.packedGroup 6 0x41ac838846120d913ce16f82e905ca2ac2273c15b101d12fe29c89e109150fce1f98150890b10ac2d2448393ca050a15fc121057e07940ef9104819b147c21b8493019a1f1221cc585158e30c42998150868b14cc2858453068a05440ab8b92880b157423f8103021a11221fdc01b0c310ef629a85390891068e0ba8bc1018906860d081a3026d0eee21083b987360d6a1d9c53706b610840d843b1888a187422443af88ae0dba1c7c4a709090de626091c084ff1ac43c387bb0b66452a011c02304fd0dd6011877c841f008c1074371804615aa1b7c0230de10d9e011859a86a3008c476434f804616321a6c02313f10d2e01189fa868f008c3bf434580461012150c02305410cfe0118c3c867b008c1c740978046025a10ac02304290cd60118a3885db008c176431380460ee214fc0230f7108de0118a468467008c4f4422d80462662104c0230d79080e01188e683f3008c46741eb80461faa0e2c02311ed06fe01183508063008c01841b18046080a0cac023068d0636011833e82e7008c189417180461fb20abc023053d0556011823282a7008c11641518046071209bc023037d04c61c883d506b504be2db84c105cd040e145825881ff013433e40d182ca059c1ad835d0be216a42d685750962190c1578686818307d4125816481530134196409d816623a44e1408f81b60a9c079405b80460e5c23e837f0706016c1ae8bf3069a108422988ea80e7160c2b840658aee48b202dc37106b5015e2dd83ac8067198421c402780020102012c3d90b8217d2011c023026e01cc0ab8155074206bc0234023806615942ab815702aa04dc0118c87000a314415e8027004a1232013c00518a205540ab82bd19fe02a4013805708d2009468a4057800a3144331803306960cf402b8025051d015e0ab81531306015c45d40278152055c0a8815302aa0304068805714ed00962bd92490ae2171c0474023826e016c0118c8718a201941ae835b0152055c0aa82bd0cc6011c020818b0002002c01284571a1633fc67a8cb91a220274279812f1a2a110401383e107ce2e5c68140278aae15a4013857b2482102a04eccff08be0d8c01388bf089101960ab815102a621b402b8932804f055c0a88153126e015c438402582aa055c15e80a9006615942ab848701fe04ba011c15102aa009c011802511f9016e04e8c87000a016c1ab806481ff33fc2318d0680cb117c054815702aa11146288d07057a118c67f405b82ae05440a98065109a016c49a406582ae0544032805710dd02761c38137015200cc2b2855702ae05440aa8c87000a04bc62882bd090e123467f836b0f161e34396871b018a09cc12c82b7013a33bc08180ff0976019402b844706ae21ba04ec09d0262023a09bccf30012321a097c15702a2054c43980571271043e02689d6821716dc37740f98b8217ea07bc2191021038e2258c98813b05440a9809c815300cc6754037809600da04ec4e3010f0144089402782ae05440aa886d004e20ea040c1f302c901b61698258806f087491f403394123144019838706cd00ce504806d0066020401b82368103327c0048d66806f006c33c834b02ae0d3c0aa836715ea00fa019c0370262155c0a8855f02aa33fc0f5801b01b2042c00184eb0fa62334019406d82a20554036827313c201ce5048c5080db19e467a815102aa020422f80db002632e40aa81510102117c06d806d00420d842b28569010e1e441b4809d01c60e8c03981910d5102762c38072810f48541e68072810301b437f819100e700dc9658d0a80db05440aa806d08be01cc06d406d80da01ce0068c5080db314433c812f19e900de64380370cf201b40aa801301ee0d2c0ab834f06ce00fc1d081b280db03dc004800518b900de0b8837502e203dc0368087006e02e41a5815702a2054c1a2834f067a19e411281b100e649ac6338d61031a0274441884f10ca21e443b84fd05d203e42928209026d01ce1a780f7069605c433c81b1067a0894087806d010e00dc01982b702ae05540408d5b18ba02a4103809d1ace21e4420802f00e60e54450408182ae05440a981df000a318c1038889139e254c02f808082e303dc1a58157069e05540068367007e0e8433c81b2821f03dc03680091ad503de0368087006e00cc0a8815302aa05a407b824f01b200040898b7f06f102a62dd83e7040e4884054875681ef01b4043816902ca00dc019815102aa038c12780d881c70d2c1a7801923d101b601b8033069605440a98345069e0cf433c80e30002003408982d90b962f940da806d061201be0fe816480db038c00080370612038c000803700660cf41a2815102a6044c16c85cb141a159400d8569001a01b42ab8be507460d3c33c82250abe043c2bd835d0d5a1dc4322845704aa121413980f7198a33246718cd5199a118403740f7806e00cc19e834502a2054c071800102260b642e5856900360f1c356855f0aca00345f283a306ba1dc4322825504e6115c33c82b701ed043e0718001006e00cc19e834502a2054c089878105b103de0b9810f01ee3702087c06d02a2054c01b80e30002044c019833d068a0b642e58be5001a19e407b866e81c719e40368037006605441a2833d02aa036c06c8273049e000c02882d90b96038c087817117ca00cc19e834505b2172c1df845f056e06540b98cb8832b) (ReplayFast.packedGroup 6 0x21fc02e80ca819f1b9c5838b49168e22bc5a28315019b124c20992a0814b0ba414b815b04be1db40f4811e80d301a4052407f89f2269c5a58a75117e235a034c07f00d1029659c8a53131622fc460407f8dce0c2c34f923b10624a6c91a877301f62524067897880d329c44d08b4517360a5c18582de80bf13e40b1865100fe017c0528069074e03344618b3b131a048452a40cd874e148c373830b0d3e48e4418929b246a1dcc07d80cd019e25ea07dc2dd01f60afa034c25d00d2018442b8855109e1a7c0ad90f8814b05b4052830b062a2c42052c6e7247620c4052923513261284463416d91ba26ac5a98a7d0243018427340a5906a4c6c94d840d0242033c4a78883014a28d2090c40d12fa22dc58480a580d201c405240cf82b60b6c4e58d5e80bf1b9c328805f12c62b4455e8a2915ce052c185852d0e120b6a02fc6510a46017c332816d019e04820b6c88d15962b0450f8a9f00e20c440b6820a8243148c185869f247220c441987bf0ede132c1d38ab7144a2a94561829702da09da02fc5230dce017c185869f019e48e441887bf099613241d38ae5086e2b8a02fcacf111a255c5668493083213cc02f8818819f148c34f80fb12aa2514428814f019d01fe27c81630b5e194415b82d901ea111c12a866500fe048413085230376257c4b0895d086e0e9c79f41bb8dce052c0dd8a9d156e2aec55c8315081a124c950426192c62af40ddc2e5019504860dd8729074e04820ddc95d00be224a090c5af00122f44879407f80fe01a4030885d10be218442a884f10b610dc0ad83a721e101fe373825d00fe04840dd897d16ae2d6c45b814b05d2124c29487ec83771b9c29183a712f62d445a788b102960ba424987ec82430b8c0ad80cb019901fe78c8f131e123c3c260807e819b253c1d3894a81970484399873725361dac1308329052e48e491d852914f501d627c82550cca111406680750195033653c89a9119a2d32065c0cb019a06ec12e88cf074e26e42738a9084bb097479441bb967e2d845858b550376231203ac4f9056e0b6407a8075157e2d345b08b5916ba22e44bf8b55092610dc28f814f05d20e9c6ea87ec80eb13e403a8a791352233646c8ae1117f0a5c0ad880f80ba203a03ac0cb119a033403a8a3b052e22fa066c89b15fa2be45778aed029e106421b83a71baa033203ac07504ba0e9c467c9ad1506139e14b84e684bb3d040f08f0c80eb0b8c60589b91522238c206829702b601c403a825c919b3cd47948f2b09821a92462c3a71e5122fe55784e712e522ee45f86890ab215c42f092bf0686171445d48bf8692186c95f40cf8dce0c2c06782da9177329436c45e78a32179c36c44338866093449e418d831a136c39d48ab80320a1c45148a98aa6158424348a78b960efa452c3d502a1209e2df88269147158c12a473f88ae111a054c0a9009a0cfc1f88466816b02d40c4873f06e90a8602682a0913f1124223887988ea11540a8487399762caa1ddc38307020eec14942918c6a0e1c14889d486f316dc1bc43f388060fca438c42d185d21be2898150901316dc1f38378828f095412b82b704e6051a24ac495018a1c7c404486d90da3a242da8ea690db16ec2d98e8e90d314c42774865843e2b22429c67517a9049e1f0812688e7234c06c847301e521360d4816487870a3c0cc8136836b0cec14081b4834b099401841938f3a46f40c94079834a01e2046c535109a13b405e804d011a14341e1484d8a6a30a241dc449070b11141c28c310a66142c52281508ffb12dc259835c869f0bbc1a747ed883233c23f5c5330842054225ac4b50d0d0a4e29b81b0832f0a4c5db83b7032e129c2898537077605423e9c3950aee11ec1be8a87068a1122104c31902d2059c15282088f2715d43c947c581920e4451b40798af2310c00783a117ea010c21683eb00f230da3dec9f10966152c4f947bb866e0d0c112467d8af619f23dcc2d30d7f095c35f825885e7138c1ea83d700a2114c0a882f30a72249a179c11902260bcc28d47a3847a089419c81b48f2f19d463d46bf8546046c35f890500611e2e0228be706b91dfe027877d8b8607cc04081d903ae18360b487cd047a0dd2180c5c5060218343148bfc8ecf16b43a6c3d9021d08ce3048149084208ca393cc2901c11c0e0898327022d1bfe2db91528c730f9c31c463b997618ea1b8c44906e2111a2aec4051492157237ec3cf02691bc612b8bb500611bbe02786e306ce126235ec24b0d530a9409b469987860efc02884fc8d1f05140a18679801a4c6216fc5230dce052c16f86788b3f092c2cf89e68cfb171430746798d3e2f72105d2390ece082a337c2cd0d69198e2fa8c270bf1198625481508c870c64104461d89364b5a283c59d139908fe126823e89fb14d40a144f989fa13e44d184f7134d13e627c84ff135d13f6281850709fa2faa195c111022a01442744327863a051203ac32b064e01d2122c42d04890fb629383ec8c330a64074441d883a0a643a645fb88ee11222b1c189016a1cfc12c837585de0c6c09b417d82d2059c128817d0ac608220c2c01d0b0a06145e1816702ca0c7c1ba45ad88ce0c240ab868a8b37114c0a8458d83d607c4494898113fa04da2b5c1e5066615a634c81c28acb2f245f4455f82ea460c9334423884605422abc18f1c75150e29b86148a4b))) (q (q (ReplayFast.packedGroup 6 0xcdc13844b989aa13342cd844489571b4c56a44a380a60dc2250c68104e1127e1578270892316e42db8f28890f133c17d8b1e88730b44372441d88c22daa20cc44704ae4b3c08b44158b721d3a209c3e70e81101e23086ca818b04b423180c487db1eec9634099802602621e6c2ff0be6317a1e1c04901310aae15282ab04a90eee2548486848b014c07f810f08021b9410e85951022091404a43a98342310a1d3c6750cb90e061ff815086eb0e4c236838286cf0aec3864363a3ba0f321aac3fd02a10d468cc852b206d0cc61588ac486530f243d34315899a0542188c6490c9a12c461c4105871a06443ec81048617189c5c543018002037a174c50d0e7613ba14ec50b148a0a72172c19f17850b8e12b820904a90b7e00e858505272f1c1cb878f05260e02050c5c901410b762bd830085b70a941e141fb8b6e07ea167c0b913090afe2de8900849b09340b442b58b6a1d520dac33903690a7600e843885330b2c49d4297802a135a146c6dd06a9016e008805a841b083437d42778ae6207a131c2a50c8501fe203807e84c314343f5425f8a1e162212ec57f0519042610b8108849b0d7c4f6880c84970a6c0018c2f0081017e2bb805e848322a41a841df8ce219ac31788a90a7212ac0a840d181a2077c0f08ec68477077c0f38f98838316ec0e041e9812210240f442299fca40d4261903e844f1494113911508c6447a113c46508d24442105caf10c99080e1ce83db06b507b60ca844883d30fdc0a841bb83d206ec30192728377080c3f081bb05ee1b3c32382af03d2091c09b85bf03da167448d857b0e25080e0dd81e90be20d620f6c31b0d5d07a636181e880630c6c01841e98d9e07a448d835c83d31f843678647055e16fc0f486af06ea19f20f4c1bb047619f20ecc50d0a6205420ddc5bf0d9e1abc3f082ef0d9e191c2df85f7055e0b3431181368367227c0b6c4d902a1056e1cf835d096601020a7c1c507aa0f5c10181f91059053629782890b06158a0a4c255088a30d4338857503d90486298848d0ab213ba036c06d06ce129208fc04f05a208ac37881d8820f099c135813681f7139460f89bd05aa17145fd40e98b9613841df40d19d7a07947c540cf87b24b0434540cd808e032e1568be6814f0b3c09b40a585a21afa050c21d0096075c122809280ff005c51b407585a20942038c019068d01a60d783a101a101862bb83950b4a12c4543405f872a0eea02ec529005f1b9c950402b80be15ec07d8107005605b2016cbc9014d00ae0158107019615ec07d80cf019a089c1a18349048e090412685670d121a140b1804709220184016851d0c5a00bc03a805d0b32245a02ec29700ba244442288ef02b6140c407405d852e00a446888a1111e1b9c18a82e302b64a4a017c62d005e21144568071111d00be01780691686245c4bb829d05d201743a8406982b638e2017c91115662b6455089590dce0c5417283a8805b15ec1a486890d0a18b42488559020e032c066824d008e033c12381630ace00ac07d802f005a15fc72285571c7100be123824d00c209041a18069053a00bc0528071117222cc44e88b50a520c5437380e901421c84457929b00fd029644a888b1112225c44d86190dce14a418a872125360284448807f8bda029436c4071853a0b8c0ad881a80d3093412082470686089c4248843107e210414b82e30c46212c36c8529062a1a340dd4061829e0534421883f108a056c6b88c5b071a06446b281491ab100ae08380cb0af603ec06780cd00fe06cc1a4824d0ace1a242ac802b029e053441e402b849a09041238343044e047c034802b144e24345208061110101a61a18247049a01c4513890d14e6290414c851b00d101c61268241048e0d0c113802b8c46058c36c86030afa1a34090802b145e28fc521807110f500ae346820b0242047c0f48a2d143a21dc18a802b0dc21cac30c420b824224244878903107a01c62078071062a0fb43d586e083d30b8c023811f053207a4541888706c600ac20e8e9b03ce39b20f4c1210d1a011c0dd831504c628cc1b18e3e83771b9c5ee41b38af603ec083816da57e17b41ac414b864204da090c5270a522a0a08fc49b0946242a083c57b01f6141c1a492bf0bda0d7a065c57b019e092c95f85ef0afe032a03fc57b019e03344838a3d029a0a6403f8a610bda2ff447882270686091c5188603144229bc53182e30dce0c543bc929b0a321b6429680a58d1a1b8203fc57b019a241c07d8a65093e053406784ff014a4afc30185ef0c0a01fa07dc63f0a09033e15786410d09033625c82b50d11032e1598169036501fe5108a6314de28c451e89070a5a1034373831504520a6403f40a5844e0d241238241049a092c2b386890a0e28c45108a67092212e451e887d120e0a64171814f083229bc37383150a521e0a050c41509fe1872030c061083901fe171878280eb01d442388ca80eb00b4014891e80d3243453388810662253202fc05f062e22ea02fc05f0c364afc1a186d480bf028445d86510d6e185c316863f13ce167c2b8833b044e0d0c1238241049a16bc2f085e702c6041c4df9249248e17fc03a86e700be01a45518ab512b6288c56d831502960b9414b92c880d31b9c27c865100fe148c03482d901ea095433280a512d6268c42c89a1134a0c540a780cc814b052c17480cf014a) (ReplayFast.packedGroup 6 0x3f947ed86e7006608dc1c1843108c215b43d98c891fcd10c64ef8b4120a90e0e14387550e660f9c3b08f5a846f10d47ed8033211a422c84c898f08c2104c7bc8761050e41448fc85931529039e7f2805f00f600cc0738fd31fb61b9c45582370862003c45182731f823f64234870885532a242b6423780f210c2073c05f00f600cc7ee84570cb9017e7f28033003a3f6c03d86e701ce3f4c11b805f07060e5c5e38fe70552182211bc07b01ce3f4c7ed86e700660a4c92e82370a95039e7ed807b0dce00cc2ef805f01cd177e1d782930e5e42421c1c5df0ada1ecc7f38383070e3f7c3a98e368e670de47f3454b8ada1ecc0038e671c9e119464440e79fba007414e88a308be09cc384405f803a017a03dcfdb1fca49cc3994041803a228c1ba83970006152c3048041008a092403d80e68e133f947ef8a811fc5159e00e807f0eca159c4ec4501851205342f18259001e0b6419c833b063606dc280465d91561c222b8c273150105560aa81d4899f0f8415c4197832e479a019c0331fa911ee2608451032f112c8e3835e806700cc91e81971fb5056e1d7847b088a114c15340339fa615c47ee815b00663f6c32e87591fbe063c58682730292133c12a46cb84e62c32353c20306de1154229815108ee0a9a32ec317006515c61d78fdc86932f7c47a41978ede3f9a0adc6a700663f6c2b885af062e3f4c8e991e5032e056c7f38c891f82118c7ec4197832e0d2432e44a187421282353c0330d960c5c3538ca525963f5c7f38fe31fc20784003876b02691a9e2b886a71fb9056e051810305160bbc0ad46a788ae1cfc47985310d4d1b2e18b90911fb642641d786cb2596422a365c6c9212a251c2f487e50ea115a612a852d02b511fe23f86ca806700cc7ea434995521142019cfe50e6e0d247e98fdb0eb21db42b484c100651dbe0fd8a1b08a100ce8e991e50eaa11840198ad28edb0a4c218472b8e562eda3b5ce370bff0f245fa456996e242da218c0071c6d0d267e987370ad217fc7ed87592412001c8c08e37069247647ef434984e609d412a82590a5a3f04138833906920aac15682d9001a026c2184759994a1bea2ffc7371fa615a42ff8fdc8b57062c2d545699fb63f9c36184cb000e1d7c71b8bf507924b2c7eb85691fc11d560048ef88ad316dc2b691bd0ad220ba030cb6f23be01845ed45ff88ae23cc39f85ff10d11d461998ef28e6f3f947ed927324f21cce7f080c31fad0a4e00882928e5f001c73045df800e398a2b4c1e10ad2177a395c44b08a11ca62308c8887070e0c22f8c888e4311846424709888e048422246fb8b6e16cc86346f18a5a0b6419c82708dcf16dc2dd90b08dc316ec58646d58b6616ec85540df81b2218c06f467f866a1e7a119c23306b508de00c8236877722a41dd81b08c3b0a2445144a18c3a11c6075850282b715d4335867f0941036e2b083de810700341cb8ba30a0611c40ad84b306fe274406d808301cd184e230838d0c262d8a065cb75176e032c0d78bf5074201a439d859b085a011a365c28b248506060ce800f181200c40c040bf817e00c43ac4485873612141ad46a7902a111c28786a709dd0e165f78136862311f400d838517e50b6e1368bcd062206d414382db05ea095a34fc46115011a168cc921516f51a062d991d28ce3136c269835d08470e7c21144af896612bc020466987be115c3b84665884221ba330c5310cc1046655581188cbb001c73344839eea41d41f39076885f120c06d42a988be0f8408542a78cd20aa4338408f88fa006c04740ed81e603b4153920e87e3100c39743ef8b8e0efc1aac3ef06a9027e217868a804b17040128309013e17e21c0c5c111f50bfe1f88380813f0bfc04f44a9895e12a4222464d8a9e154422e464188aa0c540a885370891110e22a887903da06cc1d8837c8727186c1af835b072217bc224408f811e03820b6c64108520d5c1c9816d0885166e289859a8c8f188c3448341055e26ea311c64b0c46191a321c0130f6d19062868513088518fe224844509b2166a1bfc01106fd17be22983148247048c2f786d88c5f409481586b9204d188e17d86d885ef0bdc0fe461d801a011230dc47508da17cc30d839106b5186e23a846d0be621e41af41e783ca079c787424384862a1230cc00b073a02b402045ff8ec614645e545f78ab6158422e839106b9108e1ce815081d317cc22a80e908460d6a2f9c3d7114903be2a589f301dd14de2988537077d17be17d8168823b04742fa45eb88ae06ea2f3c3dd07950ee61ed83b88bc305440ca8479089116962ea82fb15a9167e2de85f9066a167618f8610853b1614222829d0891166690a88668b2b171c92745898012001471c45678b4220a22b1c27104a9155e12a85eb0cd514b612c82ef04a9079e0f381e11e5514a629491770b724532294c5b10b6a453a18ac4d50629149676580091f85148e7f4851f80123b4211dc84d026d03460688ebf04763e0228ec31f06320cec19b893103a5141e0cc819b026d08de1438236815301341ec80cf06120d7c95e80a908b914162f688848a070d744ff835a89ff028c081826502770b2409b4099809a043c07f84010a1a1da404c813b09d913e623088f489e70f14257815089cf0b0417b81d489af07840af44cf93d619aa14ec01d0539132e2db89868993095c12c89510546)) (q (ReplayFast.packedGroup 6 0x154001837706fa2eac3084563a58e1e8c0b2437788a611541f983fb14220ddc251835b0856158c16c831b0c21158e12c859d12a1110e1d282dd06eb15f4008839717461f141ba8442853b161400e88a3030a0a0428340d584b2035408a41d98afa007414e87c506ea227c25181d906bd0a3e147856286331bc418c828f06820b62378c6f104a90d9e26383668b13189476842dd85ba16243aa47ed800a389a3f5c7eb000e389a3f5ce2b000a3af23f0ce35000a3b2a3e9ce53000a3b9a3dfce4d0f77001477147b79d0a001479347b59c96001477047ab9d061d660028f248c83397c0028ef48c4b001471d447d875e01821f8cf19000a39d202dc57d08fa006c1f8805a8b073dec4398f7e8b033dbc4398f688a3b059c5018168857b00441cb83b7057a21c4001415b8fa6056a17ec16705fa05a20adc58102b5142e13a85b70fa112660038e2e87f715f49254311823e15bc1888498875316ec2db90e481db1664265408f8b6616dc882405b924a0fec00d847d00b60dd4047842f01da1d6407943918b6616dc84340658b6616dc8bc406180c22a1c032862509450196030862500c908d6168804f046a24bc555438596260e12108c13704220ea20b6c7c502d90cf613c828116260cf409b826904ad0d162be8449088a0d14224844506fa142c26c8c2307220542288c5c9023d12661688499009e14744a8841904d2144414c4577865e0a3a28ec2d114d614744a8456b8b7616dc88745678b763a4a16dc19f05b514662298640823b16f408e417d93fa05f2073c58501cd079e0dc81e6804b0f6401240618aee0182268c3d506bd128e22988788247146409144038b0a159a07cc3d901f10f2e2e784a28483110412042e58af20b921d5c5b7075501ee2c1807a80af056402b41b38b6e15aa032c06517ae100c2cd8a86823f29ac08f831f045505b60d984d1113d023e00d847d00b60dd40b6808f0a760f2a2eec4c723810f2e1e581528a1339bc0028f0e89c304b42ee43f580ae3fc20bac19309c101fe1fa8b9880af01fc0ba805700121eac1d78edf0a121d1a3d5cb7f1db51e9e25483a282eb05d40048eca82eb06f402b817500123b5c23f8ee10eaa18540618edc80af015c397475188ca46a48fa88f88dc3130c0cb44258c32054202bc057006e01fc21280091da600243a385bb16e101fe39b80070012015c70a839700fd1b4e5288470890f118447f4329976e0ca45fa417580ae002401b8ed280af06f402b84710dc609cc0ba86d3031e3d9437084868da72dfc7b444878dde3d820bac05708e20024243818f0da6081c3d381748da700243778ed2890f06f402b84710dc609cc3698b7f090e1bbc80a46d396fe40ba359cbc909f1121e2dd874e85471d445c840fb89ca03ec4de86e305aa1acc15182710da6121a3a8d1830ea11e0e18b90348e7315f4149450988d2142230ac2030bce17561b784530bc1015e0048ebb0f06015c17dc4a505a617341d785d505f61aba2eec46904ea177224ac46904ea125202bc6150f0606f40048ed71da6015c27084bb0f3a1ce422447a78b76486a3c1c76d00123b6430a842507ce130c8fe831703830024770405787ce081c02b415d80123b5a02bc1c100ae05743cd9181256d195e1f386568c1318242704735800e392a36dc20f0e6a04da33ec5c50a1f1e24357850f0db519a60038e3c8c2b00245088ed4884b00240bac1bd1dad00ae1398175040219f430a84250056102c299930289c316ec3ae44079806095a194c44b065106f60de824589c2111c22984550cd20fba050c24500261004050810e87333b940028e50837b1e0c0de839885bb162476741bd809a469c0de8407053616247888e191dca043c4d983d905ba3c5a3c7c56d09e31ecc3ce846109e11a1678480051cd511ae8ca8685130d0e662038ff1080e3d743c1840707321e9c3c782070f5616d423588c88f5711843d58f128f4f1e0c20387a7062e3fe23d3c399080e11843d38ff50f570f64593868a8f4f16d43cfc1e50d290e661cc84071fd51e3e18b8f168f0716542038fec88d711ac8cd475d8e961d745bd47598672050a3a3c3171dc1101e3a38009080e0a8476c4407837a10d40048747009a1d642e58edb031e469c76584071dc202a416e47798612119c25d83e123f91dce2da903a85bb043c20082dc8e8f0e643a34407880e48548d443cd8f3a1ecc59a439980a6172c3c082d3073248fc5bc83cd0d5d1d1e3a3876d80123aea3a3c1bd0eb21d4c004876d040e3b6c3a38be08edb0c5c1038edb17c248543b28ee08ed7136c1f747658f6a1e4459a466987aa144c1ec84e10cd11d1e3a39199056a3b640748edc8de709d437947598b2a1cda3aac0071c291d4e0048ed28ea3081c15a473780123b52399c387180114de26d882c81d313842248447094e172c1ec853701d11cbe0048ed88e1311541f7465d80960874408427b84f6095230ec6cb04b115a62bd85688c1346f402b45df8afe426a018c0311259038e23080e3037516963c6856f23ca208a2b4c57f214911be2378fde8a9715bc25283af0b4914062bf857d213911c67e980091d9911be2b980328863012c8d34383836e060a157c03d08e100ce9258032846f1a1c23782af04a9017e2318c848067017c019925f051215a428040e7803a187203dc0190c39017e03d805f01ce) (q (ReplayFast.packedGroup 6 0x198435041ff80320a1c31841558432172407b85450456097c10681fe80db01b400092890b8a0864169886b02aa1292379d0e5095a436214bc07f21b2439414b90da8a7f1dac21143a98a7e0ea486c46f18c420e8a348c4c70eed023e04790f90b6243ca226c6ed21ca16c486f43a98a7e16cc86f407f875201fc2dc90f887d316c4348438b8b9e12f21c4c4610aca281434f8c190cb60e2c1c4844d07d22da2375cbad20591b1e2b681930d7b2dc47a1431584060c52336cf2b1e663cd420e8ef68ca3194479785b11e6919462dc85b51ea9190e2dd860880b7016c8a085b522cd18e63b990128c5b0f3c31c4061874a16ec0304315819e0f641af83150e11186e37585b50b72431a307c04f23d50afe15f835e84c7013c131460987ce0aa45ef91c08bf33ae42d88eb68bbf3e6435c8f9c8baf15fc92045ab800e00243628e1f0cda385a256c3e70fc50cc60c480df066203cc2a884ad0e4d098e2e4821910d618c407b826303b5169e02985ac8b4b156c961459d83161cca255c0071c99042e085859d251208842bf8761095627622cec10b0b8a088400a8ac916fe042a255c5c50c1e12ac35e443d88c615b448a879d087915760048edc8a7f16ec92c443d8896205c1ae407783c201da1bac43d25f614aa183c0091dc50a5e02f9058825715fc019410b842e0a5c00a814d060e4084183900f060e106c402816b044215fc3b0810b06ea1fdc14390292056407c7e484650576322429f8a990f5e01f41f087132049042e3b08273002a088420d8307050e40ac814901f1f921194644810b0f5a0f8438c812a860f0c1c2ae872f1fe115761e1841b02d615742ce901120361f5c80e459d8bbe00ca2aec41b078615742bf80330b3a121c0e0459da06e16e420e9034890f16ec243455d8786106c2bf876100660a1c7f783a90aba017c7fd455da0d210748334541871a2b4a280c1e11ea512f623191d30e16479425e416d82da16a2266c55b0ac21172264c3350bf10ffe276804d0aa60ffc60e44b9857a12cc28144a3a5860d7a1f9c3f30ed112562e780530f1d11f627886e888ef001473444758e1a150409a43498b3218243c8834888db003c0a64467820e0952216c04d234d098621682610c85115e2318724888716ec5d6441588ee18fa1fcc241091a14e408943c588ee05421e1c01525e1029623083d901490e4e1ec8bca865b1bc412c4025804a3fba184c5a517d103f60c88612804b00947f440a58d160d7c1c3844b01fa0daa012c0a5061200942dc85b1037a16bc7f580530a22097c7fa4025875e0094184c1bd1ff500962d781bd0b6216e47fa8ca507861a141ec80530e8a180c012425f87b20c2419684ed078a0d7a052cfed1fde029412f85c724522dc486940a584be02945b892471f1e09f614d82dc814b261c05285991fd502960de85c71ff602947e9841d24523fe2133c27d04cd097e7f98fe904be3fac1c9829b130e16647ae439384be3fac284846b07260a7e07f810f07aa17bc14f8444872738ac2e3839308d9097e20a81bd04be110c1fc829b1f0d0fe620a81bd0886424402991eb20be474c38d86f307f1110e02991eb0d7e0f2c1d7829b056e12ec2d6856d23a61cc440e845708863e447c685d71f15110e22187c120c61c348344457a132251c3514443a12e1f04832425f8a12028402981bd0d7e0f2c15b84bb088618b412f84670726492422b44679cea1c342338e7088af06f4883870d0b5a440a221c3cb099a1afc16080a100a606f42218ff908ea115c479876309a219844df83d906b111d61c98e7288cf0f6408e846688e704b424a446da4523e3a221c55d24a510562e382e11fe10fe692390fe8273028c14580130272250423943f39836190a17fc4e3088e1124253805108aa0bcc17f43c387b2080c28c835e8727041490442ff85fe0f021c2ca8d16c50df62db8196852f0a5c2014377a4361c7434a43758a0200ca1b8c3cf03f50c168a385b922dd0046008830480b716ec2d9914c808305a40f98054802f0dbc2be8041002e016c251883a82b70e1c0ad4345832a19ba18cc4c705762f3a133c26704a90c460f0852a8547124479a429d91f60d7a0adc987242a09d48d485ab149d04ae09583c280ff0ea486c40618dfe451a02dc01700fd01062ca80611eca0104030805b053a0ebc171815b06de420412d908308fa112c83e88730b5e493a14ec061053a056c81a429d8ca211f41fd8a1100820dbc1718269053a112c12d83af00c215f4652827f054644644399116854709d43a79010851f1b1c81841cfa10a16c483f413193fa0e12077cea9000a3d12020c041026203bc3f5413180c23d94020c59500c23fbc2ca804081df0e4c30d8131072e0dfc1ae83f90b350106020815b00c240d2020c15b08fa01040ad80610afa016c6528fcb00ae0ebc0b5827501de0c44151827f082a2c340c7914281df015c0b584c906320b24160828f055603bc22287bd039d03be23680ef039f073c360404180c201041a28fee808301041a2c1310c3612e4224404180c2400403085851156010436042e189c601441b842a3a2da0a8c8a541d9857643e20b6c4b50b4d01861d2805b08860dbc171815b08aa114c4da8061068a05b423a82e100021c0a030c57d194a0e941ba844307f607641718269075e056c030856306de114c22a83f300b6) (ReplayFast.packedGroup 6 0x23c2268b70828f43ec86d81e70d2902f606f807b028e01fc05e8bad21e1051e87f90f7020f202488340df9ff201ec036836101be0e94012808f1fe212547fa85b11ff5037e0838fee80f701ec06f412b87fa20b203dc07b0b8e0e9400b806d0211023e1ec82be80f701ec17d806d00f6051c2e4812b011e2eb20a3c1470a9649ca0a3c5c90256041e5d680fb8b6e3fea03dc06d01f60c5c03d806d01f615ec65283a9020e436487c90f3028e166412d8801075e0dbc87a844b1041041e1d4860880f701b407d857b194a0ea4036807a81f703ec1d481070c124362083c0fb075211ac08340fb820e16f4095813d16fe17ac22190e321ba438407d847108e6416430a8684827b01fc5d6412b802e04265f28024820f432c32190cc81cf173436d402d88d2056c01640bb8b6e182203dc609219901de2dd83e7069101ce2e382e080db01cc036807706e63e0203bc06d00e606e405d80771f0e01ec0738f731f06081492f844d087902ee0ff925f00da01cc05d8f791f220aec2eb806d00e63e447bc82051f1615fc4558f8507d6131c3868f8c817701cc03682051f1616d407d85d7075e3e447c28f8d0d722db43f283331d7901b6039806d00ee039c7f6806d00ee01cc923846d24be3fbc1f3850906f20fc2036c01700e602ec0ff806d21ae15fc455820500da41642eb90e308d243641d482a88177005c0398fed00e602ec2eb8fee817701cc92f80ba81bf005c7f640bb840a1bb4304407780e601dc7ae40798b6e017a03bc07300ee01e487485d721e2497c3e58bac80f301e40398ff880f301dc03980790176497c083807f1fda02f63598fee817701dc03c8073020e497c02885ad089a171c02880730f1e3fb203cc0bd0afe02ec03c8073041a0e6205ec57f247a01dc03980b9059e122c06f812b131e02f4096843f141e1eb43d7810924aa467c8f881e1175213e40ec86f281bf15fc05d923d00f2057a05dc0770afe01cc09e925f02aa003c2eb81a1050e097405d81870312119c15780de82ab01cc03b813d24be15fc0aa81a100320a1c05d8187031206dc15880de8343416c834841320b905562bf807302aa0814226820d20b6414420e9068827b01dc03980b924be04f416082b5025601fc0f08457052e068487c42b580e607845b880a50899078684690d7034243ba09ed25f00ee02e42458073059e15fc0f0812b131e02f40968a0f027a0ce419d82810705078692f815f80e6055434283f103423f4a03bc2df05b901ce039846d02be1faa039c57f040a01cc0dc815f24be10448ca919916da47440af8f6b03c201dc24e82b70402095c12d84d70316310c3f5406d820e175c036407382be01cc0838f6080e70ad41d2815f00e601b47b042b582be0ad42eb81071f290ad6039815f0bae3e54036c06d0721057e03981ff00e60ad42eb820501f6120c358815f0c12057215ac2b50662120a1f5c01709210cc62eb81b90afe22ac1f58666856b120c2bf815f040a175c095925f0d620ad423490350662413a15ac6b1025a0ad400788a304e62c9215ac6b1000e1b0415a8e4c87d701541f54383843e0e0a241c073090607fe144852f0bc615fc0ff866a890701cc2bf88ab02be120c07d85d7020e127c330860920ed127e241810702be127c234901a893f127c241810700e6175c0af857f0552452401684cb228601e436044cb871a3a2400783af114615c48a3449f8906041c03985d701f6127a241c0730afe22ac00b925f0996175c095839120f2198424185dd20ed0e462bf88ab002e08642e4839102420ec411c4391802e11242a18784839f0e440e744cba4be057c03985d70256132c22f8469076208e480d44cb86e6127c8088697098e407224fc20504fd124639f812111e50cc61f382bb0d210ad62638696854717041ec835f0702027c28c415f80e6057c00b82a282bf01cc198849124be15fc0048007093e078400b84cb00ee1d0c3af82b7056a095c100825b02be062c6218e3e893f005c79e417b850209e40bd830b026d124600b900f06e715fc925433180e6005c2eb901e8547081481241ff875e127a0d0c2bb08c9041e10c85c9045501ce2b38073020e3d9c2b38073020e07fc160925f0f8e1baa083c1ff020e11b416084fb24be15b43d98f651ee21ca47b7410783fe0024083857f05821b2491e86c709220a8c2dd8f44820f07fc03c800f0afe0b04198828924be15242aa8189030e09fc10f810703410cc60ff82c1001215fc363923d04fd01ce00480731db1082e5b88f6e80e7159c0ff8009001e0cc42d383d90b821a2c039835f070e112c388857f041648f47778ee91de216e45b84331801e4c642bf82c10b8e1e043288073130e1d7c3368b711e0614047ab41ff83fe1b1217ac4691cad07fe3f5800703fe01ec924925f248e151436083e70e160de472e41ff800e175c92f81ff0a8a2dc439a41ff8bae08642e481ff045616ac095420d850e0064198420b8b7a15fc143825d041a0622083c9650e2e117c1b9810705ea082a160c00f0c6221ac10c85c90502068416084e704ad13ee10284fa8cc31f9c83b4501857614ac36b85008acf159c39b446588ca1fc2303c47b2055159e16f925f0d8a165400386c10ede39322a2c5450b6e159a2a2cea90b723a220aac05302a9097e29a8144841b0f64331809f0c0e0efc3458699257a))))) (q (q (q (ReplayFast.packedGroup 6 0xbc819806100ba038c80c405d8046017480c8319208d017626380231e623d4415d919500fa46e2017c05d05c6096c1b7844b025200bc81b819104fe0b8c132826904b60dbc2258023203a411403b88731ee2413c23f800b082227c409b81a7007d00be02e82e304b60dbc225802f011640bc808839910e60c6a045c36f08960b8c12d805d025200bc2db8149202a21cc045901a829316dc01780e3a32a267c8cc83c90a560774126408b8af6038a017c05d05c6096c1b7844b04fe00bc04590312022032e15d870e81170dbc22582e304b6008c22983a10196410c1398873020e4122017c9870ada2db431d875f237a1f3c31e86bb0d7240c47a78cad1e5e131c3f188730cee0aec198808b0d4a0f941f1830d005d04a602e82e304b60dbc22581290292064680e9045073221cc364904e829304a402e8149205e39048088191071a0e643cb831b8d9240d20a4c2e306de27b4229801702910bc61ad869d13b505264cf85bd079217d4378835a82530174171826904b60dbc225816b07e209fc19d82f104b209cc0948e4d06c64112094c4430197405c15d833080bb008c03786c300ba413480c8edf208e0c64819406f80860034065405d8d86017481b901d1dc6412c0f282e304ca09a41b7802300ee3dc40a4825904e6157c100806f026e06a4185862702520ec4308414985b20c6c037c33b029201ba181c3ad1c790526229845502920d6c39d859b0cca0de20a4c39b0b42088c0a8405d8f0e0b8c134825b06de112c0b5856d16da18ec3ce91bd0f9e19cc31e86bb0d7240c4263899f0fc60f24206835b070e0dac02e825904e62c340c582f702c9017624b845f0f0e0adc16c824f0d4a0c0c0a486531c1201720c3c187041e0c3a236cee30e1a3b72233c137066a26da22dc7a90d45115e109823f847e02521f8c1fd07e1113689d913d10e644da221c89916d910ae1418341859a0962178c2d906820b6413482f0835f0a140d74331930e2c343af818b0661107e0dc827f05c6096c1b7844b16da237c3e7863d08261ae47d988731f71104e7df88731f69088e11184090c2110462bd82850e2d03b6171825b06de112c0118017082245948ac80ed1f49104646f854d0c75101e81590270c5e1e642f443a18d720e821f9d027203e409431783a18bb61a020d7c2cb04b1049666983af1f7901a61af835d073e17ca021c069008503360d7812516ea0e845fa8bb716fa0332021c1af024a0e843ad87ef00850fc65e9816487d7001476c43dd91be3d9a0ddc3d11d76105c7b5409f8802043c07f81bb07e5023e1ec80cf011e1a2c1af83a3013e0e021e2c3dd08b60d7a17bc8bd06160bda1d6c0051da50e662dc85bb206d0e462ca900e868740742db901085e30d0c1788700807f05943ad87ef007d0e0e3a2893f06f310ac30843779fb616dc73343738b6616c48b442dfa17a16c485c406580ca0b7a0e9c1ef02ca08f40e942a78aa214c41534353878a07b21a4c00b01110cce2bd871686632bfc0b24305906e44e42d9913485f7261c3af8715056e17148ca87dd079e46e419984bb0fb50b8615782b484770cd411d42db85b616cc2db916285bf45c42d8916a85b7455c2d8915a859f0b3c75642d7975a3e5a167ce211d5e3acc37e8ea28583237c7cf42bf8a52237a15ac1af0742002c3c542af835e128214bc6cb04a10a3e1e7899e84c33c1412ec0051ccd084604d80a0841b15ec90487d9233e450c89a8e8903220d8c1c68b630b2e09cc22f841e840f08041a941ff840e16d41bb41878b9a061a0cec19d05b5079e00b85f683c3499414741d982ba3fba0ddc56104c1068600b878483131cd47fc406180c20c120afc57f0421056e3a98fea82ab1cdc7f6413d802e27da085c10b00d9041e2bd855681c70ebc35340bd87961afc25d867a805b15cc016402b9eba00ac7f6857d00f5021616a840680f70a4c16e402b80f63fc4015815a80ff16c45b8402b817a01ec0aa807f005602141f3810701c61aca083d0e30b7605d2042c3e7010a47f47fc40e3874a16ec1d480e321c5021625d84c308e20b5c4ca402b80f602f40aa807f074a15ec083813d0cae00ac2dd83a920b206ec41389710b46021209ec4bb09861e2416a8470820f01ec0aa815f00fd00ae2bd85c507ce0e941b083ad0d2e1e6c22f91810dee490c3c9802a80ff04f40c483a500fe1acc08341898b920f9c1d2810723fa047c4c7413da4920e9409e415582aa06220bcc7b30f3a05e41b6418986c201b40c481a1004a06dc87b807f21b20f343ae41b78ae649020d0c06d06c24b2c0124189a48e3fba0c3c2d3080d057e2bd927882ab06f47f740bd817a01ec036815507ea433a0aac15502b701b47f44155830e01b405e81bd02b6057c0aa85bb104a438c5bf846109f243743c6867523ca201c32f88f90da5055635981551e2d061e03680bd02b6057c7fc80bd08c213e43c691e511f21bbc238415f862e02f20adc36116fe00920aac3e7130e1acc59b875f21c6019c5b94147801a12bc4ff40bd82aa02f42bd806d028e4904364844d130e48543af815b219a2dec86c415b930e1d7c90a83e706f243545bd90e4828f055405e857b00f601b4867910121b616e4652814682ab492405e40df87ce470205ec06d1fd2037c036836100f602f41d28025011e11340a381552206438c3cf8f1682ab) (ReplayFast.packedGroup 6 0x3b6006802f06de145c1718c5700ee01f422a80ed049a0f6c092863e81db003403e802f06de145c1718265066a03b414c4125802e0034017836f0a2e114c1fc80ed809203b2037c2e304b60dbc011805d002e04940379134824b005c225840680bb00341b7845500ba138c02882f308920d6c0b983c0820f080c31f812503ea052202ec00d00ba00bc1b78517020d01f6171826506de11540d78335049a0f6c20a859a80df0b8c12d836f0896008c0fc405d84fe01bc171825b06de112c011800d00ba334c03e9147175a3e6a03ec27f23a61f7c31e85df0c12452c2ec914480bb0dbc229802300fa08dc13f82e304ca0034017816b00ba0bdc0b2818b035204dc165861c80bb0dbc229845505c600bc00b81b307e2054402e86290eea158c308842102a60d6a03ec27f00de0b8c12d836f0896008c0068017080a01f43de8195041a07e680c901d0742405a037c00d005e0dbc28b810700dd07d61658466830f08ec1dc82cb029218fa03bc2e304ca0dbc22a81250c7e0f6c1268077066904963ba82e304ca0dbc2298455088211e406a815105960f6c19a824c820f0dbc17189ed04ca114c22a8023005e005c3618187194a04dc95a82cb022a13640a8820307b60bc2037c06f03e901de95a828301b901be13f810700460034669806f083e11ac7db8fad1d9201dc09241f586de114c0118107046e0b8c132800d005e145c22a816b03ea0bdc2b98165035204dc95a82cb022a1364242815083eb09fc083836f08a611541718023001a00bc00b816b07e206cc02e877508d6107c7d68ec91f7a01dc7db405d802e123402e41b38aa61cec632405d8676254400b84490c7e0434983805d003d041e171826500460dbc006802f035e04dc083823b066a0304126867f07b615bc094859a820f00341b784050f7a041c0cac02f05c609940d7813706de11544e8839d082a108a083c2e304b60dbc01181068293005c1208419020b012406a40cb819604140a441078896041c0c8c0ab1dbd041e08380ef0bb240c20a4cf410bb23d12083c107000a393420b8e46820f032c082c7bb07423b72065ce230bb2389203ec6c90af600bc1718265035e04dc1b784550352189c0b28997258e18fc0fc861080ef0f3c5b6919523721f948cc81b280bb0fdc22b402f84d20b0a006c2e3004609a4132802f00ba00340118017204e00bc122800d05c6096c1b7844b002e01dc0658191201e407c2dd810480ef005c0068077005e091418282e304b60dbc2258317020901de5bf802f801a0b8c12d8023005e01f400b808b06de112c1f9402f801a008c00b9027001a0b8c12d836f0896008c00b8077054600ba03bc00d05c6096c1b7844b002e201403b86c30d9204168118873205101de006801705c6096c1b7844b004600be203913f0bb244e2006c2e304ca09a4011802f00ba0034017808b05c6096c011807d00ee3f8a045c08b06dd01de1b7844b1fb61bec9659249020900be0068023005e09147ed8107215a3c042dd80771efa052417d90c2820f00bc122800d1fb60b8c12d836f08962dfc18b810702923f5c2dd80770b05041e017831716fe09140068fdb05c6096c1b7844b0daa06540fa810710e60bec862410785f642fa017c00d05c6096c1b7844b004600bc08382a31fc6186c1118873248e43242ec90c4844743042ec90be820f00340118fe3001a3f6c373802f05c6096c1b7844b020e1b247ef88731fc907d68548873215d065677e88731e05061e0fa89b0820f00347ed86e7005e0b8c132826904b60dbc22984550896008c082847f020e10442bd89f104e604dc0948187084627420c3cfdf06c638da094c2a70bf5041608290bf10e64312082c3a10c76432433a90c0805f00340118fe30d860034171825b06de112c7f385d91fc10036171826504d2008c017800d00bb0b4c0c3400d805e0914011800d20662dfc80c8edf00ee3db40a4805d01570014724400d805e0914171825b06de112c05580cb0322052402a80030252405480d8f61165611cc3fd8fc7020a003471e4129825216ec247902f0f062cac23987fb1f9604140068e40825304a403b858083230b8c132826906de114c22a8b87026e0cd4060928307b60d4a0a4c5bf05c60994134836f08a611540a4862107b60fdc264859f068105260a88195077a10243378457026d032e2df82e304ca09a41b7845307720d1411d40ab805e02ac12281e105c6096c1b7844b062e04a4065901510e6406a094d02f10e61e0a065c31706de112c171825b048a0784065807702523dbc02e87b4825321cc17d904281973b6c439874681572dfc017405d85c60994134836f08a6115402e89f10856178409b839d01550176005803f0c322ffc0d38151044604da017c36f005e0174045c0530796493402c85ee80bb008c02e904d00ba008c01782a320323b7c065904680bb0dbc011802f05460b8c12d844b00ba407482585b5036e491c045405d86de112c171825b0bb200bc80b85b9036e491c02e4061801a0332017c023005e01f4030904d206616dc76f9047079e2fc2030c02f00fa0b8c12d836f0896018481b904b0b664b2c924808ba08a21cc827407d85c60994134802303e6170c64786550182181409b82c9061d01861b7844b0bb240c41b7844b0b6e0e84965924900bb410c4399048805f008c017904d0046)) (q (ReplayFast.packedGroup 6 0x13840968a7f034506be3fe80f2827f29641c7835c81db0354052c2c90dca04fc192409f887a1f8203fc07f001a007c0e283c903d607741f58eaf1d5a04d4759407f813e01fc00f800d01da45548ae82db1e7206bc8e781dd0fee261c41c9215040d01fe006807f014906562e48194835f45548ae915f1e721bf48b041ad85a206b203fc00d003e05ac03f816517a608f441c83eb1d4638847568eb3051e39820d6c04f022d06560ea83fb005901fe006807e830f07bc0e68175826e05ce1418258813f027c092d2cb003d027e006809f014b01fc0b4409f84ca09a40068361003e172410780d5005a075403fc1dd07d60b3a016c26504d2083c2e482c9026e07bc0eb816500962ffc30880c90815007e011802d003e027c03f901d0722049480b9247014a406a092c3910b621ba43ce87b30522491c7e3901b0cf210747eb407f813e00b42ca801f011e491c80e8391202e01fc80d409f801a007c80940918b7216d4825401f804600b42ca809120560494006801f005a491c01f904f1ee207fc052904a8123003400f8125005a491c01f85b911be3d8c7b7843d083a3d6433c8f5a807f02a4026800b01fe100497883d312860d7429a8091007600e401f401f803e1654016408d8b8e027c07f810f0132143404683fe803f007c3df41519c7e04060028ed4803f007c016800d02ce05442e0868b07b204042d0829c82a316e40b3818b00fa0a5a086c4a306b5007e0169247036e09a42dc816b011e0fc419d801f05b209641398577085a237c71383631ed1007e92385c70b7205ac0289319037e007c1e4842d11be3aec7b583651ed9007e19d8577003e096407f84010426043411f41278ab212c436c8bb8824b008c0069041005a00342dc903d1db2049405483dc824b410481d82bf03ca3d9c083c1350792043a080c68b07b2033c1d185a506bd038e2628fda819709943d8405d84ca06b40b3402d805a1ce402e8302805b0174016900e80bb008c0658739020e032c02e800d01c60e5c1db8ba30a060f24253812706fd03b60f38395150e2f5c2818513124209dc1ef40e38f7e16ec23d40cb80ba00b44028607203d018e74d8e1d06e23a8202ec023001a40b4016800d0f8602ac02e8fdd2042410426391c7076d01760068cd305820e5c25c8ba2805b008c0169011001a00b4031805d20263f5c1a186e080bb334c065805d2039032e3e382d680c700b4181405d90123d82016c00d005a017481680cb00164bc47ed8ed7206e0e6426282bb232a03b439680630201032e02e839902a1017602e802d0196038c2dd86e10b7611ec7f340e381960f442dd8cd31ee2130436491b91ede164c2b240cb8b7600341e890411ece002c97880e31fb900b6083805d005a02ac0928fe31fce38dc3648fe501fa1d042678fde81570034037c3eb1c8500b602e806f07a200b406587e10eea1fb2016c5bb07a201740068e431ece1b243ba903f1f9a26cc016903880df0034055806f1d9a049654b84610d921ed2055c00d07a201bc7718ebb00f21dd4765405d801a09fc02e80ab1fb63b5c07681e5206103b61a89194815703b409280ab0dc23f82055c6e11fc6105c7f3405d80ba09fc66980ab02a103be15780cc81570f440778f6d1ed6105c7b8405d84fe003402e80ab020f041c76b40ab81da04940558153800a391a055c0ab082e1b8413040ed81da04163708ecc80bb017413f8775020a054646f8f64820b03bc05583d103763dc2077c0ef11be3b0a077c3d11d75017613f800d00ba04140a88fdb02a603bc26282bb20661c348184153800a3a8a0a8c1250fc2118c54b807904b90496092904102930c6481d4125a17a42ec20b90b8820b041479f843d1dd9041607687e108c601e454b8f0481db3d347a58f4906ce3bea03ec1690486059a03bc2fd05f2034a02ec27f00ee003406a811302d600bc069805d04b20454190857680bb0174017827f00ee05ac15b82cb0aee095412d8265026e041c1b0800d00fa112c1af835d08520f7c27a8559020a0e8c0ee884c80bb00bc069827f00ee00341b0816b01da05d475d8049053215dc12a825b04ca017409b844b06be0d7421484b507be15641d181a9061503b635e8f3e80ef003406a811300ee00bc06980ec82274af4274407785c609940178361056e0b2c09b807708960d7c1ae842907be15641d181a923950416225835d070e070c3ab919f06d20dac293849306be0f2439e83e3086e113c8208417207501de03b8105020f0014720410585c6096c03b800d00f903b612c8117022a0a14024814481ab193439d835e80ef0b8c12d800d00ba01dc22592bd0d560d7a069c5170a360d7a03ec7e1015601f4065c079000a393203ed0410bb240ea03bc361001a0b8c12d805d08960d7c1ae842907be15641d18387079201dc0248ebb0eba0a543ce806f0c6a3bb203bc575089600bc1af851b05c60d8400681170226093c0ef406f87d6388202ec0cb1dbd0036006802f00de017408f82d1046a29ac2d78bb5256a09cc09b81ef16ca20e2037c2d5183e139459984190a2e041202ec00d005e0dbc28b805d09c60bfc02893190892035408983bd01a60c9a02ec2e304ca0034017836f0a2e11540378107001a01bc03e805d002e2014171825b005e0dbc28b844b0046315c03b812501da1132092c2e304ca0dbc22a802f030d) (q (ReplayFast.packedGroup 6 0x19c00681d9019600243e882bb098e3b7c76d86c308d9019e00681b9065a09cc033847081b700347fb4067801a076406582bb098e4654586899f23824724917840d00ce08bc22d40d599a60332062d247062e031202dc25b00b50316364847f01aa0dbc0668bf50e76031206ac3af08fe15ec09480cd19a60314223844505d2117c1ac838701a700345698154819b003416e40cb860e3fea062c7bd08aa114c21240c183d607c40f781c507ae0f5402980e704de2e34159864b08b20cfc1aa8536815f0cfc31140ab800a3912052c1c50022027e1ea859b00d102162d9872281070ac40b1405b88961762008c4d502550036008805b00c60034169892f03e60c3c12c8165054a083a031c26d0d9e19244ce82cd02ce0acc1a6401f84ca09ea006c01100b616fc006801f07b2043403192bd0da219bc19a80f8803f016c00f80830021007e181801f0022016c041c00d00fd007e02d86c30fd2021400f87b5010616ec80f902f206603f472040858022016c00680ab00ff032c3f485bf17de119c166866f04ae096435792bd063e01fc275864d0a660d7c282861080ff4af41018cd309be102c21186110bda0d6a031c265065e095202dc01100b6018c1698053125e074c03a922716be2414354406380c60176136805c80c701fc02d8011248e2dfc2ca85cb00c6017412d8085014a16d41c89019202a027c80d40a58b96410c82390252092027e1e687ff16562fe422586b700d2136c35640858022016c923859516fe01fc031868d0ada4824042879d1006027c46f8cf90722406480a83892035027e1058f62810b03fc25d816f0ce1018e04180630b6a054c76e40838f6a2dc40a8407f80b6004403f85cb1806017203fc00d00220adc16682c500fa099409b901300de26dc0ee86392391016e008805b05a601fc136825680ff004402d80758b9a0b4c497850e80cb06a41858627096a16a202dc05b16fe004202dc02300b5018e0318e3c80bb05a40b3824304ad016e171805b00ba019480881e10dc23f5a032c05d002209a413280651422016c37182732036078480c90150d3e403a02ec01104d209940328a1100b6017403a903503c22dc480f40758b761b842dd8fe105f63b3202dc07504ca09a40088065001a016c8098011001a237c81f902d00fe0bec81d407f9e920d2476240758156017403a81e1015d01d6720886d1c7a004472382fb1c29019633e824f0665018e80c900f203603f480a405d80221714042401f862e00460928011003e017413680f11382032c0b481f101ca04dc09382c90fe61a2202ec01104da007c078816b02d2059c28e82b301c9006e15a80cc8023007c008801b005b07cc065816904d2119c164821b061d006e008801f0b8607cc0b580f102ca1954060861f17a5004600d801f0196004402e892f041d004600d800d002203bc00680650022035400f8075019627040168c2900c647ac0e481d102d2040c134813f026e0c7c5254063801a019400f80750022018a032c397076e2e8c281851301b5018e006801f2492018a016c00d003e0354016801100ea032c4e0809f00020194041813f085e03ac28185fd02ca1d6c0e5817480cb018c5d18be70579018e031807f039e019424482db0eca09d438f80c50df63f6a03fc07f0fee065c80f407f8ada1ecc904919f00fd018e031837305be073c032848905b645d4239917280c74084031856c813f007c06589c1125e04dc16489c480ff2cd421e8fce80c740b40c98f66805b032c4e082e304d204dc1648b848023032c00682e1001a007c00880d5125e270437282c9005a018a03ac9c1046a24bc05240638f6204da00dc07500c6006c03f405d925e25d408d81ef0275006e00f892f03d607bc00d805d026e0b24107811a8037006c00f821b003e07ac00d81c703de24bc0d2813702ce0a94129401b803e07ac0f7892f001a046c15b82c9026e09940b3820903160ac43fc801b013e16542e7805301a608442e7805302021ed40768427000a3bac2328f3c82033f940028ef91dfe11f478240d381a617e4076c4f10e9646a43f0409f801a007c0f581ef125e046c164813704ca059c10482b10036165404f401b83d607bc497813704ca053c216801b01ba13f429d882c813f007c08d81eb03de014c49782c9026e09940b387f90316173c076809f020103b606984bd0259034e74e8e991caa1fd474f4075803e018c49785cf046a2f1411581ef064604dc0d289c900e9018e031807e814b0b445358bb50295018e00f806302ca05a43e6818b04d202940d48137041e0b240ea85af0c39029600680d500c605a40b5816517a6007c11e819480c704940b5806302ce14741528254803707bc0f884ff04a2072c8ea91a70036050c09f80dc80c7007c0f88265041e099400f81ef03e204dc164817300c6007c0f781f104ca04dc052828501a6073c03283fb05b60f344d990450dd2410a069c01f03e2003406a811301a606b403180af800a041476b40a5803e003406a811303e2034c0d681ef04ca029409b4063803e07c4132820f015e018c1fd801e80c7018c74a40af84ca06bc00f81ef03e204dc00680d50226034c0d68361015e07bc0f881370592040c0c38283027e0c040ed40af86c20b2406a83bb01da0a1419080ae825b2dc472d40af84e61b94057809f00ca12240e7837708c2) (ReplayFast.packedGroup 6 0x448c894838d08c2214a014c57f006a01443b3857300ba00ec02c856f037e0f5c2f98921015e01142bd802701da0e1c01484bb078e0f8401e846102fe1e348cf8807241200fc8919129225a1a6c32d403f8b621eda01ed1251d0644ac1f491328053017401a803b00a201643b3856f037e0f5c2f98921015e0f242bd857f00523c94895912f226604d423a81e5221900a602e80450af600d401d805100b21d9c2b781bf07ae17cc49080af01da0e1c8fc84b70afe15cc2be813f004e118401e8b31007e39fc891912920de184c33a808d124602c401488e0807f16c40028e84807b3c7c70d8f27070a3c8201ac02700ba15f42b9803507b21a2c067808f078a0fbc40983a2806b009c02e80ed008a15ec2b9857f006a15a472f909f2142429c2308384806b00d43db80e70f5500d606d8e7e804f017407680450af615cc2bf802706ba0d7c034839f07920f5c1ec812307fa191c3418bab007600d40ee803d007e12ec2988047200e039c09a912e808f44cc893912d2262118433a8b0f1842174c612403f81fe20b41f68610807b428c8508135214d00ee1fe805109ba2e5a01ac02706ba059401d8035007a26dc0f5805d008a15ec2b9835f07b20f5c1cf8bab0afe01a41fe83870ade1344076803f01fe18442be857b0afe08943a48323097e14f201fc3fd097614d429883b523f224fc0f4874901ba41bc829907101ce41ca013c02300ba15bc01383d9019e0e0430180b2804f193402e857b089603b42be8573027e13340138101008e059c0b2875b259e1c1c01f861108020c4c347807d010e0b6203ec0270202011c0b280ed089601142b984cd0e0e18442008c2b07c219642bf81c5028e3f1201fc339067600fa023c027020213342be857b027e011422580ed0ae615fc2b781a703562ffc01f807d00a6024c0e2809d028e18443668fc4807f01142be857b0afe0d3c1778137063a184452583e1044e3262013c4cd0ade009c0298093038a02740ed84f30be6086c2598097008d009e266805d0ade01dc04c860b016615641cf84b3004e13b433c803f0ab2151c195402781fe0f1c61b8026816711744ff92bd077d02662bf805d008a15ec22580ed0ade0264000805107a602cc1c38357077e0f840608f25221a4294895913303ca0dd2060c461164605fa059c0fd0a050266022844b01da15fc2b781bf09e617cc25989d1013203fc1e380b307c2051c32c8fc4813315bc189893e80bb03bc078805d257a136c034842306b60f5419f80f880bb0264060805d01e5030604c856f01f2030435686b50c8a01f207ec4b3049503e604c80f30ade03e418992bd021a117496183d50966274449f80fd0d5e0406405860d02c903f6545858f02d103e62b786ad0a2a1dc2079c35d06be0e7c0c683d70ee10176060805c81e315fc016900081df00b42bf900101da01142bd85730afe03bc78f8f251c3611845b1878d23ca15ec2bf8f2508c210ec21f844b09760d7c1eb83d91e422dc42da8f1b01821dc2077c57f0c4902661ec868b019e14fc26986d1023a229a03fce530eea397a016c57f0afa3ffc01680450afe15cc2bd90050afa01fc71d857b0afe0e3404c875908c22fa43c691e514d902662bd857f05aa1d641c68461061101fe7ff900b201a401471d806388c216dc2a0402d8afa15fc7ff857f013216ec2d9802d00c6442c03ac07504da1292031c57f013200b41d2806300fd00b62db85b30ad600b48964099808a2dc42bf857b20150116022809880d701ac0b340458e5e03bc2bd903f0afa03c48098039008a1f1a078c00d0ae603c47f88057205a410481c850b1f9903c600684310e5e00aa077c00d0afa15cc2bf83a5004903b62be857f1ffd03ae2bf900081cf16c420e40998afe400a049c21d0dca024c050840101fe0264005864e81cb16e405640e392ea184412383828127014c050810f0802087432e87810016184404985f10865036e0028f2081ab00340ec40d3a49202b4064c00d02b503160068fea815b00e439c80cc807300e4235805f801a1db40154045801a0fd201cc0450072017c062872f019a334c05680091e6e1b8477c40ad80ae00247708ee3083a3b32051c4c101c5017e0068039008a05ac02f80cd19a6028c2e281091fda00347e984871ff1028e0068fd301463fb2046c0130119028e0068ff9083a032a02fc00d1fe100e6062804501a6035402b82670372003402f80a30516040c00980db04d60b6496c88e5063a0dec0b880f3090200e404a83e101920ecc19f838706be0f240aa800d18e6076201cc0ad007206c202fc00d02aa015c006872f03b2032c02f852481b7334c09c40d5801a0c5c36480cd19a63f4c06a81d908f6032a06ad10121e2052478740d3808a0354069800d0af632940198057001a1cbc0ec80090196130c76f82bb08d9034e0068fd30af6034c051828b02060bbc4b3827081a700347f6857b194a00340ec80d307ea130c58784631f85034e00681d901b6262406980cb00be0aec386906281a7440487e90fb21e2105c7874045875e0114062c00d04f9019e1d2800d02d606dc0124045818a00340b580d5019a019c02b8b7f004a003402b8b7f02aa3fe406180451fee3fcc7fa8a810c2a11a42924045801a002c13982550a5a09c415582ad0c3201141c384a903da117c0694067801a11c40dc832d04e6)))) (q (q (ReplayFast.packedGroup 6 0x1f64051875f0d7206dc0399005053e3f5433a8bf9062218dc035802a803f007c1229000803f02b401b8ffd002611fc8058089200e179c30a85d51c760f6c31080072506007c7f440f381de4002074c0e9011d02b60778f5e8023004405640df8022037a078c0110f1d03be0088bac81db004415440eb80221822073c011097903960088b3081c7004437040e180220ca206ec0110c75036e008869e81b3004443940d380222a02068c0110325033e00887968197004417340c180221f52059c011238102c60089194815f004435140a98022014c1c5408f862a0e4c00b808e80d7112c1ae838704b618cc03540a7802210f2051c011130d016e171805b06dd028608b825f0221027e0088b0e813b004406940658af20192049c26d012608c204cc9fd050e2cb40c08258812727f41448255017e0962048c2330b3a0612046c011241102160088b70810700445b64047802215b201ec011007a011c0698f5e808f011c036403d81064b2c00880850ba200f41d78f6d010602340488f5f001a02b47ce85ff01a204d2042c011010602340488f5f015a02143618f98812304cc036408d812202347af4091810601b44fe83af0af2067c93b816d01222474300834704d205ea048c1e313ea1a1a046c011001a02b40158499010b4b2c041c08300be3d7a041c06d008e004403682e306de112c12d83af1eda00f420985d916da020c1028fb281071f3c5958f6e80af004415b825704b2096c1398bf90d260e9a023c9fd051214bc0118259017e08c201ed25f1ebe00e600680570055004601e82050072011c008408182ce05a40fb850680730044003800d005600f43a680810072003407d408180ae00347f785bb005a3faa034c00d00d101f606c80e118260ab4041401f8856007c19a4069800e00aa023c0210b1101062c68046807b00f403e8068807b009c020924d007901a6040803d008216bc034805300cd02060088007001a010401e801100420284015403d807a00440028650807b01f401e804080fb09140204075800a3cb202ec21f16422192020c1e1010a01d402040518a0e0592020c051010a003402b802d075100e60068fee805b003401c401180ba00b40088084805b010401685b701021df403e4041811a01040088090811b004406a4081802202040468092812f009c0194093805a012c040802b00ba0c1a048c05d0f410206008800d00ba1e84020c011005a011c04082ed042e086437c863104c60c3c1278040810316bc01680470afe08640408001133621ac43286310dbe141c0f881d5049e0d32040c02d0b5e019e02380f70432076c116857f105608e2008c011010238ec048806700590246040801100ba01a680385b120190046008802d0b5e042c03480530df1004601680530022024437c80468123020471d802d00ce004604085af005a00440348091013e0712048c05d1cfe16c4742406980a6011c2bf80f70432046c116806881030034040802d00a616b4040802b00ba02442d88306812302042ae802a811b16dc0ec4081805a023404080a0811b020402e87a4810b021481885b72095020604d802c80fb032c02ec05d0f7200b2034c0531056038a033c5a7062a02a202ec06900ce0174016807d0102021e0069000810306ac040808680fb01a4033805d001a00b473c85b31cfe07cc3e6406980ce0174016806900fa00348008087801a16cc803407d83e60c3c0b48269041d01a6169802c80cf017401685af125201a403e8067042901f6016805d033615fc10c8a69030501a6016805d000201a40cd886a80d300b402e899b000216bc494806700d2075418781f110ca04da034c2190059019e16380a680bb00b401c802d00b3011c2914051808e401c2d99000808f085c036403980ae00dc015402d805a2dfc0238039005a00340de80570752016402890e680b3011c01c802d001a015c0de83a90b76435c028c57d24e5011e01c802d00ae05ac1b0800d004a16ec064402d805a032401c402d8732011c04885b90072003418a802c808f0e640488039001a011c054802a808f16e4183402d805a39d2022c41b00d900e602285d70071011601c804524be09fa022c205007100fe3bd810a80733ff401c85bb200100e601c8ffd086a16e4806803d804e1e0201ccffd0b6a16e401c803d048a44b201ec0e9062a3a1201cc5b50b72009c8909273223900d608590ca805b015c2554027804e00342be8035037a019c01680e5060d00b601380350afa019c2bd81c1004e00d42be8067008a00b400681bd0ade032402987790f1e15742d880ca806b00b401380450afa15ec01a803b00ae00e480e901b06861c848084039873200e201dc00d1fde3fac2dd8038806b01140168035004e003401d802b1fde1b941698ffb00f210c47e1403b8ae615bc02b803b208a40dc0c785111fce130c3a891fd1fa20f9c2188f70807700ec08f80a28077118421f87ad233e2fa41c3835b079204bc0ae40358af60114013800d1ff240d402b8511209e08a41be402d804e15f4014c00d02a9009e2bf80271fd215fc28f4027805a03ac02e80ed008a15f42bd85730afe15bc013803500a200ec02c81bf0ece04fc2f983d7024624840578029007a00fc23087aa807f401401f8e83070a44ca01fc03f1d020e14898403f8cea2f54612838d0d723a1201ece7f2256) (ReplayFast.packedGroup 6 0x4374006801b002e01d4746400f801e02c2009c00d1ff9003e10280070216067c3ad816513fa020c011806503f9002e0a88029000e03e47ff4003800e00f4001810b1ffe001c0058003021600bc01e80450092001c085900108c2334c04884708017001c01e80130007011401e802f00064004005800f0002011c00a910d19a628ac8524015808e1ecc23088f919a63f52005c03d1ffe000e00186dd1c7d000e0178003007e3902001c015008a1b7400180e325e23992001c04508c2024402280030dba005401192f11cc61c1406d40038006012c36e80030096011401e8001005e4004669800b01c6427a025c0070006011401e802f02164004025911319a60384237404b800e000c017803d021640040228cd308de130c07280070216012686980091e49000e003803d0006004e0858e3a801f029c071807e8007011401e802f00963a0c8008e7d1cee000c0098e5300f2003a001c0030092386c72f84c31606473c1f082b91cfd012e022802f002a012c1a38e9880970054025804d13b21d840da82870262396403c8eb4809b00541a3404b802a0d1c7524045800e00f40228e7b1d2e042c00a804b068e3aaa025c00702163ac44ec8761033a09cc1438eaf05ea034a022c007200600fe00386dd021500f600880c90076001c006809b0d8a39ba01dc02f01aa00bc01d80a1007a023c21c8007001a025a01ec0a10096469471f403b802200ec8d2804b019100ee0068188805f001c0178587009a00ec01e8011234a084401f8c691d1633e402384610f3a1ecc5f4836d087610fc24d840f0a4213dc3ca403d8536106c73b8007083639ec02691a7014e394a01dc03b0536106c741403b80220a6c01e402f883600ec14d802f1d06004401ec2111d2100be1d28025005e004401f8007007a0844745403f84223a1a01ec04708c205e4334402f800e00bc73b403b8536001c0068e771d0600be0428e7a803700048844017800e00fa007cb7f2019001e00380a50022001e017800700560034007801b20023d7c00b80ef1ffd006e003802b001e0ebc923800d048a4034804803b05c606dc1b7825b0896016c06e912b0cea448a003c00700360324008801b801e00ec00d803d1e420024868403d800e003c7fe800f003600bc01e8045201a030c18b90d2808b003c78383af082e402201ec01b001e00bc78381e5075e4024800810700cd00be007851e8037003c00d82e2801f003c140803d008a0cf4017805d049e022202ec2e3008b01cc01ec00f050215fc4558083007600f4035804500da2764110925f00ba025412480a9011a1bd406b406b80d6003c1408279069a095a035c5d70afe003c140827904d204dc04188ab04da01940af923d00d5003e2bf88ab01061d8412c82550a5a228c036800f04ca02fc04f92890126175c035c06b0153156c2a984ef0341027e3b0806d0afe141c2f28136811b02dc04a406b86de115401d808d19d9017602e83b08077081401d82e300d6004400d403b81d201ac0088ed1013e001c004803a80d7081403580a5800e1d4c00380c4813f027c00b80070022403a04fc2050151024e16592868107053429780930105023600b87a6807700ec7f4408b81563b6a035c0071ff9019e80082a12019017600b8121027900f61de8140800f018404d805d0012001c00b803d01de3b52030c0cd00010176000800d0056012c8d282dc800f022c0034043a49240d2003c0d5000100168f58e4a8003001c0008043000901661a782088083054403780a70fc100de00b806e800f001402c89290b920864318800702d20d3c0ea4007800a15fc10c86df00b224a40f881f3026e016400285c900b9001600280a52005001601b8007000a03ac020900100564224261809f0862118c82b4005806e0184002804100ce4002030c03700824004030806781c63bd2030c06101d6010480081f30cba02b2030c03701d60294020900100ce3d7c02591a5086239fc03087d3079e118c065406780ce03aa01bced1000a001c01b877f01ea03ac05280412002401c3168f5f19a601aa01bc02b19a611da003c0eb0082400400380371c76183c6698fc51ebe118c0764037800e05640758041200211c42618037201a037c0468f5f009646942188e52806f010480084c30166010480080eb07ce00dc7af40f38ede4032075cfff014a009c1498588814b0294054c0171ffd02960209001014a03ac7af40a581361622033c0f30083019c05280410b11019e03380412005019e02085951ffe02a47e282eb0b11018632084c3200500ee1b0803a807300e47b8405186720142021c5c900cd002e021800b00c103e6146810a81ef14ec29c8ac6817b021480540bb90ea0c0a058c0a11ff902be013877a8143004406440918986027a047c4c301c9023623184c5013d02260008019002a046405081450a9e4b6a041c01500d901ce1e1806c80d7003473d80a700fd015e04187c90121014619b83210695007e19a80508037015c805825b002e3ffc1d79009003e09941b7844b01b2401400d858880af0ebc80486c9200e016c18b900c803f11fc805801f201a01ac80080bb008e02c404680831ebe46f491787d90f9e1dd47688fd50756131c14783c9200e329436190050cea015c05786b713b6185c2c8406b803e11fc0479007201a402c058922f017a3ff404187cf011a)) (q (ReplayFast.packedGroup 4 0x1bc038808b0322003c04187b4801f001c085808500ae002a002c00702160a34143800500810026053806e800b001c0858005050200242014005800e042c007818502ee0a041438009002a001c002801d02160d1c0c281990b0a18ac119926900361654308805502ae005a007c007021602bc1438007008100264fe808104d2007a002c1b90003001c0008027052601840074001800e003c000800d002600ac0058019004a17240148053001202e48f580051c85002600480071db2039c765400580a617240789249000a3f3a014c0070016011c3d98001005a3904816903700523f6c06380428053001c816804f23d6029c7e54025800e0e9400c800f00020034009802b001600b401385c9008e028c90a8025006608ac1008be101a2389c01c8f670e563da2012c007008e46f401283e7095a03048204025801e017c0004019801e004c03480008027003c000809b0199003e0039013001e009400980250052002c0538fc700320264143817d04d20964017816500fa0c74283402f93fa05840184025800e00a400585870ea6042c01a802b004e48f401290e5013a438c031803a8053001c3a98029019200d2014c0bb0025006e0c2819b033200742c2858b00b202d41a6401780ee045200ac01d0b0a03dc0288144801f003c00380270ea6) (q (ReplayFast.packedGroup 3 0x1c00480050016021c0068003062e03ca003c0070012003400290028017491c0014009800200440028fe88007001c00480030016009c03d40098006002c2ca8023000a000c005800d201200241ad835f17ae0e1c22580131422003a009c007001a001488f911b01b22a3c067400f800a0034806835f08961144043400980060f240048a1100150026003800d000a021c80181fb2019000e0018007001a0014801800d000a02f2001c3610056002401080028013001c0008011000a400c04287b4800b001c0858023000e042c1468007000a042c004800b05ca020c01b81910116003c3da4009800e0024003810b0fc2) (ReplayFast.packedGroup 0 0x300220002001c0050a3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33496 : (runProg 6 (evenMask 217) (s33496,get4 s33496 0) p33496).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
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
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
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
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [15] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h50 h51 h57 h70 h73 h74 h89 h98 h114 h119 h121 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s33496 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3849,(R (R Z7219 u10 10) u74 74),(R u65 Z24 65)⟩,⟨Z1148,(R Z5267 u127 127),Z1148,Z1148⟩,⟨(R u119 Z2019 119),Z5825,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 Z2817 119),Z6668,(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z340,Z4793,Z7374,Z340⟩,⟨(R u89 Z1397 89),Z5394,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2234,Z6028,Z2234,Z2234⟩,⟨Z3087,Z6815,Z3087,Z3087⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4932,Z7551,(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1561 96),Z5506,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2360 48),(R (R Z6200 u10 10) u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3333,(R Z6943 u70 70),Z3333,Z3333⟩⟩,⟨⟨(R Z983 u81 81),Z5127,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1814 u97 97),Z5694,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2615 113),Z6402,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3618,Z7083,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z141,Z3874,(R (R Z7258 u10 10) u74 74),Z141⟩,⟨(R u119 Z1193 119),Z5317,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u112 Z2058 112),Z5857,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 Z2869 119),(R Z6724 u70 70),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z365,Z4816,Z7418,Z365⟩,⟨(R u32 Z1432 32),Z5421,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2259 48),(R Z6068 u70 70),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3125,Z6855,Z3125,Z3125⟩⟩,⟨⟨Z695,(R Z5028 u127 127),Z7617,Z695⟩,⟨(R u96 Z1604 96),Z5573,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2403 48),Z6242,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3432,(R Z6966 u70 70),Z3432,Z3432⟩⟩,⟨⟨Z1021,Z5157,Z1021,Z1021⟩,⟨(R u98 Z1860 98),Z5723,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2673,Z6448,Z2673,Z2673⟩,⟨Z3668,Z7139,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4737,(R (R Z7277 u10 10) u74 74),(R Z189 u66 66)⟩,⟨(R u96 Z1236 96),Z5346,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2110,Z5903,Z2110,Z2110⟩,⟨Z2985,(R (R Z6756 u10 10) u74 74),Z2985,Z2985⟩⟩,⟨⟨Z531,Z4850,Z7478,Z531⟩,⟨(R u89 Z1497 89),Z5443,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2312,Z6114,Z2312,Z2312⟩,⟨Z3175,(R Z6892 u70 70),Z3175,Z3175⟩⟩,⟨⟨Z773,Z5071,Z7660,Z773⟩,⟨(R u96 Z1648 96),Z5608,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2457 48),Z6304,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3489,(R Z7011 u70 70),Z3489,Z3489⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5193,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R Z1919 u97 97),(R Z5752 u127 127),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u113 Z2713 113),Z6574,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3756,(R (R Z7173 u10 10) u74 74),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z263,Z4763,Z7314,Z263⟩,⟨(R (R Z1330 u10 10) u25 25),Z5373,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2203,Z5977,Z2203,Z2203⟩,⟨(R (R Z3025 u51 51) u57 57),Z6786,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z564 u73 73),Z4891,Z7509,(R Z564 u73 73)⟩,⟨(R u32 Z1523 32),(R Z5480 u127 127),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2338,Z6160,Z2338,Z2338⟩,⟨(R Z3235 u55 55),(R (R (R Z6915 u10 10) u70 70) u74 74),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z920,Z5096,Z7781,Z920⟩,⟨Z1765,(R Z5646 u127 127),Z1765,Z1765⟩,⟨(R u112 Z2481 112),Z6354,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3528,(R (R Z7041 u10 10) u74 74),Z3528,Z3528⟩⟩,⟨⟨Z1102,Z5236,Z1102,Z1102⟩,⟨Z1977,(R Z5785 u127 127),Z1977,Z1977⟩,⟨Z2762,Z6620,Z2762,Z2762⟩,⟨Z3799,(R (R Z7197 u10 10) u74 74),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3857,(R (R Z7224 u10 10) u74 74),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1165,Z5280,Z1165,Z1165⟩,⟨(R u119 Z2023 119),Z5830,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 Z2829 119),Z6681,(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z344,Z4799,Z7398,Z344⟩,⟨(R u89 Z1401 89),(R Z5407 u127 127),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2238,(R (R (R Z6036 u10 10) u70 70) u74 74),Z2238,Z2238⟩,⟨Z3103,Z6821,Z3103,Z3103⟩⟩,⟨⟨Z658,Z4944,Z7572,Z658⟩,⟨(R u32 Z1575 32),Z5516,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2364 48),(R (R Z6208 u10 10) u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3341,(R Z6947 u70 70),Z3341,Z3341⟩⟩,⟨⟨(R Z988 u81 81),Z5138,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1824,Z5702,Z1824,Z1824⟩,⟨Z2645,Z6418,Z2645,Z2645⟩,⟨Z3644,Z7089,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z158,Z3878,(R (R Z7263 u10 10) u74 74),Z158⟩,⟨(R u32 Z1203 32),Z5322,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2067 112),(R Z5862 u127 127),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u119 Z2876 119),Z6732,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z379,Z4824,Z7428,Z379⟩,⟨(R u96 Z1446 96),Z5426,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2273 112),(R Z6076 u70 70),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3141,Z6862,Z3141,Z3141⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z5057,Z7624,(R (R Z723 u70 70) u74 74)⟩,⟨(R u32 Z1628 32),Z5579,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2407 48),Z6260,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3437,(R Z6974 u70 70),Z3437,Z3437⟩⟩,⟨⟨Z1028,(R Z5164 u127 127),Z1028,Z1028⟩,⟨(R (R Z1894 u5 5) u33 33),Z5738,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R Z2677 u114 114),Z6464,(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z3677,Z7144,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4745,(R (R Z7285 u10 10) u74 74),(R u65 Z231 65)⟩,⟨(R u96 Z1244 96),Z5357,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z5954 u70 70),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z6761 u10 10) u74 74),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z544,Z4857,Z7488,Z544⟩,⟨(R u89 Z1503 89),Z5455,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2318,Z6122,Z2318,Z2318⟩,⟨Z3181,(R Z6898 u70 70),Z3181,Z3181⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5079,Z7665,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1652 96),Z5619,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2463 48),Z6316,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3503,(R Z7017 u70 70),Z3503,Z3503⟩⟩,⟨⟨Z1071,Z5202,Z1071,Z1071⟩,⟨Z1924,(R Z5760 u127 127),Z1924,Z1924⟩,⟨(R u119 (R u113 Z2720 113) 119),Z6584,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,⟨Z3761,(R (R Z7179 u10 10) u74 74),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z267,Z4770,Z7319,Z267⟩,⟨(R u89 Z1338 89),Z5377,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2209,Z5983,Z2209,Z2209⟩,⟨(R (R Z3046 u121 121) u127 127),Z6793,(R (R Z3046 u121 121) u127 127),(R (R Z3046 u121 121) u127 127)⟩⟩,⟨⟨(R Z591 u10 10),(R Z4903 u127 127),Z7532,(R Z591 u10 10)⟩,⟨(R u32 Z1533 32),Z5484,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2342,Z6168,Z2342,Z2342⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6920 u70 70),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5104,Z7802,(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5668,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2485 112),Z6368,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3564,(R (R Z7047 u10 10) u74 74),Z3564,Z3564⟩⟩,⟨⟨Z1117,Z5252,Z1117,Z1117⟩,⟨Z1995,Z5791,Z1995,Z1995⟩,⟨Z2769,Z6630,Z2769,Z2769⟩,⟨Z3823,(R (R Z7202 u10 10) u74 74),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3862,(R (R Z7230 u10 10) u74 74),(R u65 Z118 65)⟩,⟨(R u119 Z1181 119),Z5300,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2038 48),Z5835,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R u119 Z2837 119) u127 127),Z6708,(R (R u119 Z2837 119) u127 127),(R (R u119 Z2837 119) u127 127)⟩⟩,⟨⟨Z348,Z4804,Z7404,Z348⟩,⟨(R u32 Z1414 32),(R Z5411 u127 127),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2242,(R Z6045 u70 70),Z2242,Z2242⟩,⟨Z3108,Z6827,Z3108,Z3108⟩⟩,⟨⟨(R Z665 u73 73),Z4956,Z7598,(R Z665 u73 73)⟩,⟨(R u32 Z1579 32),Z5537,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2378 112),(R (R Z6222 u10 10) u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3394,(R Z6953 u70 70),Z3394,Z3394⟩⟩,⟨⟨Z999,Z5142,Z999,Z999⟩,⟨(R u98 Z1845 98),(R Z5707 u127 127),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6426,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3651,Z7094,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z173,Z3882,(R (R Z7267 u10 10) u74 74),Z173⟩,⟨(R u32 Z1215 32),Z5330,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2074 112),Z5866,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2959,Z6741,Z2959,Z2959⟩⟩,⟨⟨(R Z401 u70 70),Z4830,Z7433,(R Z401 u70 70)⟩,⟨(R u96 Z1456 96),Z5432,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2280 112),(R Z6092 u70 70),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R Z3154 u121 121) u127 127),Z6867,(R (R Z3154 u121 121) u127 127),(R (R Z3154 u121 121) u127 127)⟩⟩,⟨⟨Z737,Z5062,Z7631,Z737⟩,⟨(R u32 Z1636 32),(R Z5583 u127 127),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2428 112),Z6270,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3447,(R Z6979 u70 70),Z3447,Z3447⟩⟩,⟨⟨Z1036,Z5178,Z1036,Z1036⟩,⟨Z1901,Z5744,Z1901,Z1901⟩,⟨(R u49 Z2686 49),Z6472,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3703,Z7152,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4753,Z7293,(R u65 Z238 65)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5363,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R (R Z2162 u10 10) u34 34),(R (R Z5962 u10 10) u74 74),(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨Z2999,Z6765,Z2999,Z2999⟩⟩,⟨⟨Z555,(R Z4867 u127 127),Z7496,Z555⟩,⟨(R u89 Z1509 89),Z5459,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2328,Z6138,Z2328,Z2328⟩,⟨Z3192,(R (R (R Z6904 u10 10) u70 70) u74 74),Z3192,Z3192⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z5087 u127 127),Z7681,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1656 96),Z5626,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2473 112),Z6328,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3512,(R Z7028 u70 70),Z3512,Z3512⟩⟩,⟨⟨Z1082,Z5211,Z1082,Z1082⟩,⟨Z1948,Z5774,Z1948,Z1948⟩,⟨Z2734,Z6600,Z2734,Z2734⟩,⟨Z3765,(R (R Z7187 u10 10) u74 74),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z310,Z4776,Z7330,Z310⟩,⟨(R Z1359 u74 74),Z5382,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2224,Z6002,Z2224,Z2224⟩,⟨(R (R Z3051 u121 121) u127 127),Z6801,(R (R Z3051 u121 121) u127 127),(R (R Z3051 u121 121) u127 127)⟩⟩,⟨⟨Z616,Z4915,Z7539,Z616⟩,⟨(R u96 Z1547 96),Z5494,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2346,(R (R Z6176 u10 10) u74 74),Z2346,Z2346⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6931 u70 70),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5110,Z7817,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1797,(R Z5679 u127 127),Z1797,Z1797⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),Z6377,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121)⟩,⟨Z3589,(R (R Z7052 u10 10) u74 74),Z3589,Z3589⟩⟩,⟨⟨Z1126,Z5259,Z1126,Z1126⟩,⟨Z2007,Z5809,Z2007,Z2007⟩,⟨Z2776,Z6641,Z2776,Z2776⟩,⟨Z3829,(R (R Z7208 u10 10) u74 74),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3868,(R (R Z7235 u10 10) u74 74),(R u65 Z128 65)⟩,⟨(R u119 Z1187 119),(R Z5306 u127 127),(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u48 Z2045 48),Z5853,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2864 u55 55),(R Z6717 u70 70),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z352,Z4808,Z7410,Z352⟩,⟨(R u32 Z1425 32),(R Z5416 u127 127),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2249 48),(R Z6052 u70 70),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3115,Z6850,Z3115,Z3115⟩⟩,⟨⟨(R Z670 u73 73),Z4996,Z7609,(R Z670 u73 73)⟩,⟨(R u96 Z1599 96),Z5547,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2388 112),(R (R Z6230 u10 10) u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3424,(R Z6958 u70 70),Z3424,Z3424⟩⟩,⟨⟨Z1016,Z5146,Z1016,Z1016⟩,⟨Z1854,Z5714,Z1854,Z1854⟩,⟨Z2660,Z6438,Z2660,Z2660⟩,⟨Z3660,Z7113,Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z185,Z3886,(R (R Z7272 u10 10) u74 74),Z185⟩,⟨(R u32 Z1221 32),Z5337,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z5870 u127 127),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z6750 u10 10) u74 74),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z512,(R Z4837 u127 127),Z7469,Z512⟩,⟨Z1476,Z5436,Z1476,Z1476⟩,⟨(R u112 Z2287 112),(R (R Z6102 u10 10) u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3163,Z6883,Z3163,Z3163⟩⟩,⟨⟨Z761,Z5067,Z7655,Z761⟩,⟨(R u96 Z1644 96),Z5599,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2434 112),Z6290,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3455,(R Z7002 u70 70),Z3455,Z3455⟩⟩,⟨⟨Z1042,(R Z5186 u127 127),Z1042,Z1042⟩,⟨Z1911,Z5748,Z1911,Z1911⟩,⟨(R u49 Z2699 49),Z6488,(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3710,Z7165,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u2 Z259 2),Z4759,Z7308,(R u2 Z259 2)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5369,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u98 Z2176 98),Z5970,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3018,Z6773,Z3018,Z3018⟩⟩,⟨⟨(R Z559 u73 73),(R Z4875 u127 127),Z7504,(R Z559 u73 73)⟩,⟨Z1516,(R Z5472 u127 127),Z1516,Z1516⟩,⟨Z2334,Z6148,Z2334,Z2334⟩,⟨Z3208,(R (R (R Z6910 u10 10) u70 70) u74 74),Z3208,Z3208⟩⟩,⟨⟨Z883,Z5092,Z7773,Z883⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z5637 u127 127),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2477 112),Z6349,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3521,(R (R Z7037 u10 10) u74 74),Z3521,Z3521⟩⟩,⟨⟨(R Z1093 u81 81),(R Z5221 u127 127),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u98 Z1956 98),(R Z5778 u127 127),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2750,Z6608,Z2750,Z2750⟩,⟨Z3773,(R (R Z7193 u10 10) u74 74),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z329,Z4785,Z7342,Z329⟩,⟨(R u89 Z1388 89),(R Z5389 u127 127),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2228,Z6018,Z2228,Z2228⟩,⟨Z3074,Z6810,Z3074,Z3074⟩⟩,⟨⟨Z622,Z4923,Z7545,Z622⟩,⟨(R u96 Z1557 96),(R Z5498 u127 127),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2350 48),(R (R Z6185 u10 10) u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3324,(R Z6937 u70 70),Z3324,Z3324⟩⟩,⟨⟨Z968,Z5118,Z7848,Z968⟩,⟨Z1801,Z5684,Z1801,Z1801⟩,⟨(R u113 Z2605 113),Z6384,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3614,Z7068,Z3614,Z3614⟩⟩,⟨⟨(R Z1142 u70 70),Z5263,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z2014,(R Z5815 u127 127),Z2014,Z2014⟩,⟨(R Z2783 u114 114),Z6650,(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3842,(R (R Z7213 u10 10) u74 74),Z3842,Z3842⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z3852,(R (R Z7220 u10 10) u74 74),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨Z1149,Z5272,Z1149,Z1149⟩,⟨(R u119 Z2020 119),Z5826,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 Z2819 119),Z6670,(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨Z341,Z4794,Z7375,Z341⟩,⟨(R u89 Z1398 89),(R Z5396 u127 127),(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2235,(R Z6030 u70 70),Z2235,Z2235⟩,⟨Z3099,Z6816,Z3099,Z3099⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4938,Z7559,(R (R Z644 u5 5) u9 9)⟩,⟨Z1572,(R Z5507 u127 127),Z1572,Z1572⟩,⟨(R u48 Z2361 48),(R (R Z6202 u10 10) u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3335,(R Z6944 u70 70),Z3335,Z3335⟩⟩,⟨⟨(R Z984 u81 81),Z5132,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1815 u97 97),Z5695,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2616 113),Z6404,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3619,Z7086,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u2 Z152 2),Z3875,(R (R Z7259 u10 10) u74 74),(R u2 Z152 2)⟩,⟨(R u119 Z1194 119),Z5318,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u112 Z2061 112),(R Z5859 u127 127),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 Z2870 119),(R Z6726 u70 70),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z366,Z4817,Z7420,Z366⟩,⟨(R u96 Z1440 96),Z5422,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2260 48),(R Z6070 u70 70),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3130 u57 57),Z6856,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R Z697 u10 10),Z5044,Z7618,(R Z697 u10 10)⟩,⟨(R u96 Z1606 96),Z5574,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2404 48),Z6244,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3433,(R Z6968 u70 70),Z3433,Z3433⟩⟩,⟨⟨Z1023,Z5158,Z1023,Z1023⟩,⟨Z1869,Z5726,Z1869,Z1869⟩,⟨Z2674,Z6458,Z2674,Z2674⟩,⟨Z3670,Z7140,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4738,(R (R Z7278 u10 10) u74 74),(R Z190 u66 66)⟩,⟨(R u96 Z1238 96),(R Z5351 u127 127),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2130 u97 97) u121 121),Z5934,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2988,(R (R Z6757 u10 10) u74 74),Z2988,Z2988⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4851,Z7480,(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 Z1498 89),Z5446,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2313,Z6116,Z2313,Z2313⟩,⟨Z3176,(R Z6893 u70 70),Z3176,Z3176⟩⟩,⟨⟨Z774,(R Z5072 u127 127),Z7661,Z774⟩,⟨(R u96 Z1649 96),Z5610,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2458 48),Z6313,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3496,(R Z7014 u70 70),Z3496,Z3496⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5196,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R Z1920 u97 97),Z5757,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u113 Z2714 113),Z6576,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3758,(R (R Z7174 u10 10) u74 74),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u2 Z264 2),(R Z4767 u127 127),Z7315,(R u2 Z264 2)⟩,⟨(R Z1333 u10 10),Z5374,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2204,Z5978,Z2204,Z2204⟩,⟨Z3034,Z6790,Z3034,Z3034⟩⟩,⟨⟨(R Z586 u10 10),(R Z4897 u127 127),Z7510,(R Z586 u10 10)⟩,⟨(R u32 Z1530 32),Z5481,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2339,Z6162,Z2339,Z2339⟩,⟨(R Z3236 u55 55),(R (R (R Z6916 u10 10) u70 70) u74 74),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5097,Z7790,(R (R Z931 u81 81) u114 114)⟩,⟨Z1770,(R Z5649 u127 127),Z1770,Z1770⟩,⟨(R u112 Z2482 112),Z6356,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3531,(R (R Z7044 u10 10) u74 74),Z3531,Z3531⟩⟩,⟨⟨Z1104,Z5239,Z1104,Z1104⟩,⟨Z1978,Z5786,Z1978,Z1978⟩,⟨Z2763,Z6624,Z2763,Z2763⟩,⟨Z3800,(R (R Z7199 u10 10) u74 74),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3859,(R (R Z7225 u10 10) u74 74),(R u65 Z115 65)⟩,⟨(R Z1173 u55 55),Z5287,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2025,(R Z5831 u127 127),Z2025,Z2025⟩,⟨(R u119 Z2832 119),Z6684,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z345,Z4800,Z7399,Z345⟩,⟨(R u89 Z1402 89),Z5408,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2239,(R Z6040 u70 70),Z2239,Z2239⟩,⟨Z3104,Z6822,Z3104,Z3104⟩⟩,⟨⟨Z659,Z4945,Z7573,Z659⟩,⟨(R u32 Z1576 32),(R Z5520 u127 127),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2375 112),(R (R Z6210 u10 10) u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3388,(R Z6950 u70 70),Z3388,Z3388⟩⟩,⟨⟨Z989,Z5139,Z989,Z989⟩,⟨Z1826,(R Z5704 u127 127),Z1826,Z1826⟩,⟨Z2646,Z6420,Z2646,Z2646⟩,⟨Z3645,Z7090,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z159,Z3879,(R (R Z7264 u10 10) u74 74),Z159⟩,⟨(R u32 Z1209 32),Z5325,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2070 112),Z5863,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2892,Z6734,Z2892,Z2892⟩⟩,⟨⟨Z385,(R Z4825 u127 127),Z7429,Z385⟩,⟨(R u96 Z1450 96),Z5427,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2274 112),(R Z6080 u70 70),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3151,Z6863,Z3151,Z3151⟩⟩,⟨⟨Z724,Z5058,Z7625,Z724⟩,⟨(R u32 Z1629 32),(R Z5580 u127 127),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2408 48),Z6262,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3439,(R Z6975 u70 70),Z3439,Z3439⟩⟩,⟨⟨Z1029,Z5167,Z1029,Z1029⟩,⟨(R (R Z1896 u5 5) u33 33),Z5741,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R Z2678 u114 114),Z6466,(R Z2678 u114 114),(R Z2678 u114 114)⟩,⟨Z3684,Z7147,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4750 u127 127),(R (R Z7286 u10 10) u74 74),(R u65 Z232 65)⟩,⟨(R u96 Z1245 96),Z5359,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2136,(R Z5956 u70 70),Z2136,Z2136⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z6762 u10 10) u74 74),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z545,Z4861,Z7489,Z545⟩,⟨(R u89 Z1504 89),Z5456,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2319,Z6124,Z2319,Z2319⟩,⟨Z3182,(R (R (R Z6901 u10 10) u70 70) u74 74),Z3182,Z3182⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5080,Z7666,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1653 96),Z5620,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2466 48),Z6320,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3505,(R Z7019 u70 70),Z3505,Z3505⟩⟩,⟨⟨Z1076,Z5203,Z1076,Z1076⟩,⟨Z1927,Z5762,Z1927,Z1927⟩,⟨(R u113 Z2724 113),Z6592,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3762,(R (R Z7180 u10 10) u74 74),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z300,Z4773,Z7323,Z300⟩,⟨(R u89 Z1340 89),Z5379,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2211,Z5994,Z2211,Z2211⟩,⟨(R (R Z3047 u121 121) u127 127),Z6794,(R (R Z3047 u121 121) u127 127),(R (R Z3047 u121 121) u127 127)⟩⟩,⟨⟨Z600,Z4904,Z7533,Z600⟩,⟨(R u32 Z1534 32),Z5486,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2343,(R (R Z6170 u10 10) u74 74),Z2343,Z2343⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6923 u70 70),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z936,Z5106,Z7810,Z936⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5669,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2487 112),Z6370,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3566,(R (R Z7048 u10 10) u74 74),Z3566,Z3566⟩⟩,⟨⟨Z1119,Z5253,Z1119,Z1119⟩,⟨(R Z1998 u55 55),Z5797,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2770,Z6632,Z2770,Z2770⟩,⟨Z3826,(R (R Z7203 u10 10) u74 74),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3863,(R (R Z7231 u10 10) u74 74),(R u65 Z125 65)⟩,⟨(R u119 Z1184 119),Z5303,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u48 Z2039 48),(R Z5836 u127 127),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R u119 Z2838 119) u127 127),Z6712,(R (R u119 Z2838 119) u127 127),(R (R u119 Z2838 119) u127 127)⟩⟩,⟨⟨Z349,Z4805,Z7405,Z349⟩,⟨(R u32 Z1419 32),Z5413,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2243 48),(R Z6046 u70 70),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3109,Z6828,Z3109,Z3109⟩⟩,⟨⟨(R Z666 u73 73),Z4960,Z7599,(R Z666 u73 73)⟩,⟨(R u32 Z1580 32),Z5538,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2385 112),(R (R Z6224 u10 10) u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3395,(R Z6954 u70 70),Z3395,Z3395⟩⟩,⟨⟨Z1002,Z5143,Z1002,Z1002⟩,⟨(R u98 Z1846 98),Z5711,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6428,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3654,Z7100,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z174,Z3883,(R (R Z7269 u10 10) u74 74),Z174⟩,⟨(R u32 Z1216 32),Z5332,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2076 112),(R Z5867 u127 127),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2962,Z6742,Z2962,Z2962⟩⟩,⟨⟨(R Z403 u70 70),Z4831,Z7453,(R Z403 u70 70)⟩,⟨(R u96 Z1457 96),Z5433,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2281 112),(R Z6096 u70 70),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3156 u121 121),Z6868,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z739,Z5063,Z7632,Z739⟩,⟨(R u32 Z1638 32),(R Z5585 u127 127),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2429 112),Z6272,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3451,(R Z6980 u70 70),Z3451,Z3451⟩⟩,⟨⟨Z1037,Z5183,Z1037,Z1037⟩,⟨Z1905,Z5745,Z1905,Z1905⟩,⟨(R u49 Z2687 49),Z6476,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3704,Z7158,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4754,Z7294,(R u65 Z239 65)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5364,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u98 Z2164 98),(R (R Z5964 u10 10) u74 74),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3005,Z6766,Z3005,Z3005⟩⟩,⟨⟨Z556,Z4868,Z7499,Z556⟩,⟨(R u89 Z1510 89),Z5462,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2329,Z6140,Z2329,Z2329⟩,⟨Z3193,(R (R (R Z6905 u10 10) u70 70) u74 74),Z3193,Z3193⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5088,Z7686,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1657 96),Z5627,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2474 112),Z6332,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3514,(R Z7029 u70 70),Z3514,Z3514⟩⟩,⟨⟨(R Z1089 u81 81),Z5213,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R Z1950 u34 34),Z5775,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2736,Z6602,Z2736,Z2736⟩,⟨Z3767,(R (R Z7188 u10 10) u74 74),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z320,Z4778,Z7331,Z320⟩,⟨Z1360,Z5384,Z1360,Z1360⟩,⟨Z2225,Z6004,Z2225,Z2225⟩,⟨Z3052,Z6803,Z3052,Z3052⟩⟩,⟨⟨(R Z617 u74 74),Z4916,Z7541,(R Z617 u74 74)⟩,⟨(R u96 Z1548 96),Z5495,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2347,(R (R Z6178 u10 10) u74 74),Z2347,Z2347⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6932 u70 70),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z5114 u127 127),Z7818,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1798,Z5681,Z1798,Z1798⟩,⟨(R u119 (R u113 Z2602 113) 119),Z6378,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,⟨Z3591,Z7054,Z3591,Z3591⟩⟩,⟨⟨Z1128,Z5260,Z1128,Z1128⟩,⟨(R u119 Z2009 119),Z5812,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2780,Z6643,Z2780,Z2780⟩,⟨Z3830,(R (R Z7209 u10 10) u74 74),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z3869,(R (R Z7236 u10 10) u74 74),(R u65 Z129 65)⟩,⟨(R u119 Z1189 119),(R Z5309 u127 127),(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u48 Z2047 48),Z5854,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2865 u55 55),(R Z6718 u70 70),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z353,(R Z4812 u127 127),Z7411,Z353⟩,⟨(R u32 Z1426 32),(R Z5417 u127 127),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2253 48),(R Z6054 u70 70),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3119,Z6851,Z3119,Z3119⟩⟩,⟨⟨Z679,(R Z5001 u127 127),Z7612,Z679⟩,⟨(R u96 Z1600 96),Z5548,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2389 112),(R (R Z6232 u10 10) u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3427,(R Z6959 u70 70),Z3427,Z3427⟩⟩,⟨⟨Z1017,(R Z5147 u127 127),Z1017,Z1017⟩,⟨(R u98 Z1856 98),Z5717,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2664,Z6440,Z2664,Z2664⟩,⟨Z3663,Z7115,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z186,Z4734,(R (R Z7273 u10 10) u74 74),Z186⟩,⟨(R u96 Z1229 96),(R Z5339 u127 127),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z5871 u127 127),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6751 u10 10) u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z518,Z4843,Z7471,Z518⟩,⟨Z1486,Z5437,Z1486,Z1486⟩,⟨Z2295,(R (R Z6104 u10 10) u74 74),Z2295,Z2295⟩,⟨Z3164,(R (R (R Z6884 u10 10) u70 70) u74 74),Z3164,Z3164⟩⟩,⟨⟨Z768,Z5068,Z7657,Z768⟩,⟨(R u96 Z1645 96),Z5600,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2436 112),Z6292,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3456,(R Z7003 u70 70),Z3456,Z3456⟩⟩,⟨⟨Z1044,(R Z5189 u127 127),Z1044,Z1044⟩,⟨Z1912,(R Z5749 u127 127),Z1912,Z1912⟩,⟨(R u49 Z2700 49),Z6492,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3715,Z7166,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u2 Z260 2),Z4760,Z7311,(R u2 Z260 2)⟩,⟨Z1307,Z5370,Z1307,Z1307⟩,⟨(R u98 Z2179 98),Z5973,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6777,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z560 u73 73),Z4877,Z7505,(R Z560 u73 73)⟩,⟨(R u32 Z1520 32),Z5473,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2335,Z6150,Z2335,Z2335⟩,⟨Z3210,(R (R (R Z6911 u10 10) u70 70) u74 74),Z3210,Z3210⟩⟩,⟨⟨Z894,Z5093,Z7775,Z894⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5638,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2478 112),Z6350,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3522,(R (R Z7038 u10 10) u74 74),Z3522,Z3522⟩⟩,⟨⟨(R Z1094 u81 81),Z5224,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u98 Z1962 98),Z5779,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2754,Z6610,Z2754,Z2754⟩,⟨Z3774,(R (R Z7194 u10 10) u74 74),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z330,Z4786,Z7364,Z330⟩,⟨(R u89 Z1389 89),Z5391,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2229,Z6020,Z2229,Z2229⟩,⟨Z3075,Z6811,Z3075,Z3075⟩⟩,⟨⟨Z628,Z4926,Z7547,Z628⟩,⟨(R u96 Z1558 96),Z5501,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2351 48),(R (R Z6186 u10 10) u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3326,(R Z6939 u70 70),Z3326,Z3326⟩⟩,⟨⟨Z970,Z5119,Z970,Z970⟩,⟨Z1809,Z5685,Z1809,Z1809⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6396,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,⟨Z3615,Z7076,Z3615,Z3615⟩⟩,⟨⟨Z1143,Z5264,Z1143,Z1143⟩,⟨(R u119 Z2015 119),(R Z5816 u127 127),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R Z2785 u114 114),Z6652,(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3843,(R (R Z7214 u10 10) u74 74),Z3843,Z3843⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3854,(R (R Z7221 u10 10) u74 74),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1151,Z5274,Z1151,Z1151⟩,⟨Z2021,(R Z5827 u127 127),Z2021,Z2021⟩,⟨(R u119 Z2820 119),Z6672,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨Z342,Z4796,Z7376,Z342⟩,⟨(R u89 Z1399 89),Z5404,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2236,(R Z6032 u70 70),Z2236,Z2236⟩,⟨Z3100,Z6817,Z3100,Z3100⟩⟩,⟨⟨Z652,Z4940,Z7560,Z652⟩,⟨(R u32 Z1573 32),(R Z5508 u127 127),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2362 48),(R (R Z6204 u10 10) u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3337,(R Z6945 u70 70),Z3337,Z3337⟩⟩,⟨⟨(R Z985 u81 81),Z5133,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1817 u97 97),Z5696,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2617 113),Z6414,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3620,Z7087,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u2 Z154 2),Z3876,(R (R Z7260 u10 10) u74 74),(R u2 Z154 2)⟩,⟨Z1195,Z5319,Z1195,Z1195⟩,⟨(R u112 Z2064 112),Z5860,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 Z2872 119),(R Z6730 u70 70),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z377,Z4818,Z7421,Z377⟩,⟨(R u96 Z1444 96),Z5423,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2261 48),(R Z6072 u70 70),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3131 u57 57),Z6857,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z720 u74 74),(R Z5053 u127 127),Z7621,(R Z720 u74 74)⟩,⟨(R Z1624 u127 127),(R Z5576 u127 127),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u48 Z2405 48),Z6246,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3434,(R Z6969 u70 70),Z3434,Z3434⟩⟩,⟨⟨Z1025,Z5159,Z1025,Z1025⟩,⟨Z1871,Z5727,Z1871,Z1871⟩,⟨(R Z2675 u114 114),Z6460,(R Z2675 u114 114),(R Z2675 u114 114)⟩,⟨Z3672,Z7142,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4741,(R (R Z7282 u10 10) u74 74),(R Z191 u66 66)⟩,⟨(R u96 Z1241 96),Z5353,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z5943,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z2991,(R (R Z6758 u10 10) u74 74),Z2991,Z2991⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4853,Z7481,(R (R Z538 u3 3) u9 9)⟩,⟨(R u89 Z1499 89),Z5448,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2314,Z6118,Z2314,Z2314⟩,⟨Z3179,(R Z6894 u70 70),Z3179,Z3179⟩⟩,⟨⟨Z775,Z5073,Z7662,Z775⟩,⟨(R u96 Z1650 96),Z5617,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2461 48),Z6314,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3500,(R Z7015 u70 70),Z3500,Z3500⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5197,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R Z1922 u97 97),Z5758,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u119 (R u113 Z2718 113) 119),Z6580,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,⟨Z3759,(R (R Z7175 u10 10) u74 74),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u2 Z265 2),Z4768,Z7317,(R u2 Z265 2)⟩,⟨(R u89 Z1335 89),Z5375,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2205,Z5980,Z2205,Z2205⟩,⟨Z3035,Z6791,Z3035,Z3035⟩⟩,⟨⟨(R Z588 u10 10),(R Z4900 u127 127),Z7511,(R Z588 u10 10)⟩,⟨(R u32 Z1531 32),Z5482,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2340,Z6164,Z2340,Z2340⟩,⟨Z3264,(R Z6918 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5100,Z7795,(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z5652 u127 127),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2483 112),Z6365,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3533,(R (R Z7045 u10 10) u74 74),Z3533,Z3533⟩⟩,⟨⟨Z1105,Z5242,Z1105,Z1105⟩,⟨Z1988,(R Z5787 u127 127),Z1988,Z1988⟩,⟨Z2764,Z6626,Z2764,Z2764⟩,⟨Z3810,(R (R Z7200 u10 10) u74 74),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3860,(R (R Z7226 u10 10) u74 74),(R u65 Z116 65)⟩,⟨Z1175,Z5293,Z1175,Z1175⟩,⟨(R u48 Z2032 48),Z5832,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R u119 Z2834 119) u127 127),Z6686,(R (R u119 Z2834 119) u127 127),(R (R u119 Z2834 119) u127 127)⟩⟩,⟨⟨Z346,Z4802,Z7402,Z346⟩,⟨Z1403,Z5409,Z1403,Z1403⟩,⟨Z2240,(R Z6042 u70 70),Z2240,Z2240⟩,⟨Z3105,Z6823,Z3105,Z3105⟩⟩,⟨⟨Z660,Z4946,Z7576,Z660⟩,⟨(R u32 Z1577 32),Z5526,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2376 112),(R (R Z6212 u10 10) u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3392,(R Z6951 u70 70),Z3392,Z3392⟩⟩,⟨⟨Z992,Z5140,Z992,Z992⟩,⟨Z1828,Z5705,Z1828,Z1828⟩,⟨Z2647,Z6422,Z2647,Z2647⟩,⟨Z3647,Z7092,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z160,Z3880,(R (R Z7265 u10 10) u74 74),Z160⟩,⟨(R u32 Z1210 32),(R Z5326 u127 127),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2071 112),Z5864,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2946,Z6735,Z2946,Z2946⟩⟩,⟨⟨Z386,Z4828,Z7431,Z386⟩,⟨(R u96 Z1451 96),Z5429,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2275 112),(R Z6081 u70 70),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3152 u121 121) u127 127),Z6864,(R (R Z3152 u121 121) u127 127),(R (R Z3152 u121 121) u127 127)⟩⟩,⟨⟨Z735,Z5059,Z7626,Z735⟩,⟨(R u32 Z1632 32),Z5581,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2409 48),Z6266,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3445,(R Z6976 u70 70),Z3445,Z3445⟩⟩,⟨⟨Z1030,(R Z5171 u127 127),Z1030,Z1030⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z5742 u127 127),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R Z2680 u114 114),Z6468,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3699,Z7149,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4751,(R (R Z7291 u10 10) u74 74),(R u65 Z233 65)⟩,⟨(R u96 Z1247 96),Z5360,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2142,Z5958,Z2142,Z2142⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z6763 u10 10) u74 74),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z547,Z4862,Z7493,Z547⟩,⟨(R u89 Z1505 89),Z5457,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2326,Z6134,Z2326,Z2326⟩,⟨Z3184,(R (R (R Z6902 u10 10) u70 70) u74 74),Z3184,Z3184⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5082,Z7668,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1654 96),(R Z5624 u127 127),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2471 48),Z6322,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3506,(R Z7021 u70 70),Z3506,Z3506⟩⟩,⟨⟨Z1077,Z5205,Z1077,Z1077⟩,⟨Z1932,Z5764,Z1932,Z1932⟩,⟨(R u113 Z2725 113),Z6596,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3763,(R (R Z7181 u10 10) u74 74),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z308,Z4774,Z7325,Z308⟩,⟨(R u89 Z1342 89),Z5380,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2217,Z5996,Z2217,Z2217⟩,⟨(R (R Z3048 u121 121) u127 127),Z6797,(R (R Z3048 u121 121) u127 127),(R (R Z3048 u121 121) u127 127)⟩⟩,⟨⟨(R Z613 u74 74),Z4910,Z7537,(R Z613 u74 74)⟩,⟨(R u32 Z1535 32),(R Z5487 u127 127),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2344,(R (R Z6172 u10 10) u74 74),Z2344,Z2344⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6924 u70 70),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z941,Z5107,Z7811,Z941⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z5671 u127 127),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6372,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3569,(R (R Z7050 u10 10) u74 74),Z3569,Z3569⟩⟩,⟨⟨Z1121,Z5255,Z1121,Z1121⟩,⟨(R Z2002 u55 55),Z5802,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2774,Z6634,Z2774,Z2774⟩,⟨Z3827,(R (R Z7206 u10 10) u74 74),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3864,(R (R Z7232 u10 10) u74 74),(R u65 Z126 65)⟩,⟨Z1185,Z5304,Z1185,Z1185⟩,⟨(R u48 Z2041 48),(R Z5849 u127 127),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R u119 Z2839 119) u127 127),(R (R (R Z6714 u10 10) u70 70) u74 74),(R (R u119 Z2839 119) u127 127),(R (R u119 Z2839 119) u127 127)⟩⟩,⟨⟨Z350,Z4806,Z7406,Z350⟩,⟨(R u32 Z1420 32),(R Z5414 u127 127),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2247 48),(R Z6048 u70 70),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3113,Z6848,Z3113,Z3113⟩⟩,⟨⟨(R Z667 u73 73),Z4971,Z7603,(R Z667 u73 73)⟩,⟨(R u32 Z1581 32),Z5540,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2386 112),(R (R Z6226 u10 10) u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3397,(R Z6956 u70 70),Z3397,Z3397⟩⟩,⟨⟨Z1005,Z5144,Z1005,Z1005⟩,⟨(R u98 Z1847 98),Z5712,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6430,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3656,Z7110,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z177,Z3884,(R (R Z7270 u10 10) u74 74),Z177⟩,⟨(R u32 Z1218 32),Z5335,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2083,(R Z5868 u127 127),Z2083,Z2083⟩,⟨Z2965,(R (R Z6748 u10 10) u74 74),Z2965,Z2965⟩⟩,⟨⟨Z404,Z4832,Z7454,Z404⟩,⟨(R u96 Z1458 96),Z5434,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2285 112),(R Z6098 u70 70),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R Z3157 u121 121) u127 127),Z6873,(R (R Z3157 u121 121) u127 127),(R (R Z3157 u121 121) u127 127)⟩⟩,⟨⟨Z740,Z5064,Z7652,Z740⟩,⟨(R u32 Z1642 32),(R Z5586 u127 127),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2431 112),Z6276,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3452,(R Z6981 u70 70),Z3452,Z3452⟩⟩,⟨⟨Z1040,Z5184,Z1040,Z1040⟩,⟨Z1906,(R Z5746 u127 127),Z1906,Z1906⟩,⟨(R u49 Z2688 49),Z6484,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3706,Z7162,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z244 u70 70),Z4755,Z7298,(R Z244 u70 70)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5365,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u98 Z2167 98),Z5966,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3006,Z6770,Z3006,Z3006⟩⟩,⟨⟨Z557,Z4870,Z7500,Z557⟩,⟨(R u89 Z1511 89),(R Z5463 u127 127),(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2332,Z6142,Z2332,Z2332⟩,⟨Z3206,(R (R (R Z6908 u10 10) u70 70) u74 74),Z3206,Z3206⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5089,Z7769,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1658 96),(R Z5631 u127 127),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2475 112),Z6344,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3515,(R Z7030 u70 70),Z3515,Z3515⟩⟩,⟨⟨(R Z1090 u81 81),Z5216,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u98 Z1951 98),Z5776,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2748,Z6603,Z2748,Z2748⟩,⟨Z3769,(R (R Z7189 u10 10) u74 74),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4779,Z7334,(R (R Z323 u3 3) u5 5)⟩,⟨Z1380,Z5385,Z1380,Z1380⟩,⟨Z2226,Z6008,Z2226,Z2226⟩,⟨Z3054,Z6805,Z3054,Z3054⟩⟩,⟨⟨Z618,(R Z4920 u127 127),Z7543,Z618⟩,⟨(R u96 Z1549 96),Z5496,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2348,(R (R Z6182 u10 10) u74 74),Z2348,Z2348⟩,⟨Z3320,(R Z6933 u70 70),Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5116,Z7824,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1799,Z5682,Z1799,Z1799⟩,⟨(R u113 Z2603 113),Z6380,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3593,Z7056,Z3593,Z3593⟩⟩,⟨⟨Z1134,Z5261,Z1134,Z1134⟩,⟨Z2010,(R Z5813 u127 127),Z2010,Z2010⟩,⟨(R Z2781 u114 114),Z6646,(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3831,(R (R Z7210 u10 10) u74 74),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3870,(R (R Z7237 u10 10) u74 74),(R u65 Z130 65)⟩,⟨(R u119 Z1190 119),Z5313,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u48 Z2048 48),Z5855,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2866,(R Z6722 u70 70),Z2866,Z2866⟩⟩,⟨⟨Z354,Z4813,Z7414,Z354⟩,⟨(R u32 Z1430 32),Z5418,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2254 48),(R Z6056 u70 70),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3120,Z6853,Z3120,Z3120⟩⟩,⟨⟨Z680,Z5007,Z7613,Z680⟩,⟨(R u96 Z1601 96),Z5551,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2390 112),Z6236,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3428,(R Z6964 u70 70),Z3428,Z3428⟩⟩,⟨⟨Z1018,Z5152,Z1018,Z1018⟩,⟨(R u98 Z1857 98),Z5720,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2671,Z6442,Z2671,Z2671⟩,⟨Z3665,Z7117,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z187,Z4735,(R (R Z7275 u10 10) u74 74),Z187⟩,⟨(R u96 Z1232 96),Z5342,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z5872 u127 127),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6752 u10 10) u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z519,Z4846,Z7473,Z519⟩,⟨(R Z1489 u25 25),Z5438,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2305,Z6108,Z2305,Z2305⟩,⟨Z3167,(R Z6887 u70 70),Z3167,Z3167⟩⟩,⟨⟨Z771,Z5069,Z7658,Z771⟩,⟨(R u96 Z1646 96),Z5603,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2453 u127 127),Z6296,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3460,(R Z7008 u70 70),Z3460,Z3460⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R Z5191 u127 127),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1917,Z5750,Z1917,Z1917⟩,⟨(R u119 (R u113 Z2708 113) 119),Z6570,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,⟨Z3721,Z7171,Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z261,Z4761,Z7312,Z261⟩,⟨(R (R Z1328 u10 10) u25 25),Z5371,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R Z2185 u74 74),Z5974,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6778,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z561 u73 73),Z4878,Z7506,(R Z561 u73 73)⟩,⟨(R u32 Z1521 32),Z5476,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2336,Z6152,Z2336,Z2336⟩,⟨(R Z3233 u55 55),(R (R (R Z6912 u10 10) u70 70) u74 74),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R u2 Z895 2),Z5094,Z7777,(R u2 Z895 2)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R Z5642 u127 127),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2479 112),Z6352,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3524,(R (R Z7039 u10 10) u74 74),Z3524,Z3524⟩⟩,⟨⟨Z1095,Z5229,Z1095,Z1095⟩,⟨(R u98 Z1967 98),Z5780,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R Z2756 u50 50),Z6612,(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3793,(R (R Z7195 u10 10) u74 74),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z332,Z4789,Z7371,Z332⟩,⟨(R u89 Z1390 89),Z5392,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2230,Z6024,Z2230,Z2230⟩,⟨Z3078,Z6812,Z3078,Z3078⟩⟩,⟨⟨Z634,Z4927,Z7549,Z634⟩,⟨(R u96 Z1559 96),(R Z5502 u127 127),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2352 48),(R (R Z6188 u10 10) u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3328,(R Z6940 u70 70),Z3328,Z3328⟩⟩,⟨⟨Z971,Z5122,Z971,Z971⟩,⟨(R Z1812 u97 97),(R Z5692 u127 127),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6398,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,⟨Z3616,Z7079,Z3616,Z3616⟩⟩,⟨⟨(R Z1145 u70 70),Z5265,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R u119 Z2017 119),Z5823,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R Z2786 u114 114),Z6656,(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3847,(R (R Z7215 u10 10) u74 74),Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3855,(R (R Z7222 u10 10) u74 74),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1160,Z5277,Z1160,Z1160⟩,⟨(R u119 Z2022 119),Z5828,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 Z2823 119),Z6680,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z343,(R Z4798 u127 127),Z7391,Z343⟩,⟨(R u89 Z1400 89),Z5405,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2237,(R (R (R Z6034 u10 10) u70 70) u74 74),Z2237,Z2237⟩,⟨Z3101,Z6820,Z3101,Z3101⟩⟩,⟨⟨Z653,Z4942,Z7566,Z653⟩,⟨(R u32 Z1574 32),Z5512,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2363 48),(R (R Z6206 u10 10) u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3339,(R Z6946 u70 70),Z3339,Z3339⟩⟩,⟨⟨(R Z986 u81 81),(R Z5137 u127 127),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1818,(R Z5701 u127 127),Z1818,Z1818⟩,⟨Z2628,Z6416,Z2628,Z2628⟩,⟨Z3642,Z7088,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u2 Z156 2),Z3877,(R (R Z7262 u10 10) u74 74),(R u2 Z156 2)⟩,⟨Z1201,Z5321,Z1201,Z1201⟩,⟨(R u112 Z2065 112),(R Z5861 u127 127),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u119 Z2873 119),(R (R Z6731 u10 10) u74 74),(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z378,Z4820,Z7422,Z378⟩,⟨(R u96 Z1445 96),Z5425,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2269 112),(R Z6074 u70 70),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3139,Z6858,Z3139,Z3139⟩⟩,⟨⟨(R Z721 u70 70),(R Z5056 u127 127),Z7622,(R Z721 u70 70)⟩,⟨(R u32 Z1627 32),Z5577,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2406 48),Z6248,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3436,(R Z6970 u70 70),Z3436,Z3436⟩⟩,⟨⟨Z1027,Z5160,Z1027,Z1027⟩,⟨Z1873,Z5733,Z1873,Z1873⟩,⟨(R Z2676 u114 114),Z6462,(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z3675,Z7143,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4744,(R (R Z7284 u10 10) u74 74),(R Z193 u66 66)⟩,⟨(R u96 Z1242 96),Z5355,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z5951,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z6759 u10 10) u74 74),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z543,Z4854,Z7482,Z543⟩,⟨Z1501,(R Z5453 u127 127),Z1501,Z1501⟩,⟨Z2315,Z6120,Z2315,Z2315⟩,⟨Z3180,(R Z6896 u70 70),Z3180,Z3180⟩⟩,⟨⟨Z777,Z5077,Z7664,Z777⟩,⟨(R u96 Z1651 96),Z5618,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2462 48),Z6315,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3501,(R Z7016 u70 70),Z3501,Z3501⟩⟩,⟨⟨Z1070,Z5198,Z1070,Z1070⟩,⟨(R Z1923 u97 97),Z5759,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6582,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,⟨Z3760,(R (R Z7176 u10 10) u74 74),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u2 Z266 2),Z4769,Z7318,(R u2 Z266 2)⟩,⟨(R u89 Z1337 89),Z5376,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2208,Z5982,Z2208,Z2208⟩,⟨Z3045,Z6792,Z3045,Z3045⟩⟩,⟨⟨Z590,(R Z4902 u127 127),Z7531,Z590⟩,⟨(R u32 Z1532 32),Z5483,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2341,Z6166,Z2341,Z2341⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6919 u70 70),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z5101 u127 127),Z7798,(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5658,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2484 112),Z6366,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3543,(R (R Z7046 u10 10) u74 74),Z3543,Z3543⟩⟩,⟨⟨Z1114,Z5247,Z1114,Z1114⟩,⟨Z1990,(R Z5788 u127 127),Z1990,Z1990⟩,⟨Z2768,Z6628,Z2768,Z2768⟩,⟨Z3813,(R (R Z7201 u10 10) u74 74),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3861,(R (R Z7229 u10 10) u74 74),(R u65 Z117 65)⟩,⟨(R u119 Z1178 119),Z5298,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u48 Z2035 48),(R Z5834 u127 127),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R u119 Z2835 119) u127 127),Z6688,(R (R u119 Z2835 119) u127 127),(R (R u119 Z2835 119) u127 127)⟩⟩,⟨⟨Z347,Z4803,Z7403,Z347⟩,⟨Z1411,Z5410,Z1411,Z1411⟩,⟨Z2241,(R Z6044 u70 70),Z2241,Z2241⟩,⟨Z3107,Z6824,Z3107,Z3107⟩⟩,⟨⟨Z664,(R Z4951 u127 127),Z7577,Z664⟩,⟨(R u32 Z1578 32),Z5529,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2377 112),(R (R Z6216 u10 10) u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3393,(R Z6952 u70 70),Z3393,Z3393⟩⟩,⟨⟨Z993,Z5141,Z993,Z993⟩,⟨(R Z1844 u34 34),(R Z5706 u127 127),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2648,Z6424,Z2648,Z2648⟩,⟨Z3649,Z7093,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z161,Z3881,(R (R Z7266 u10 10) u74 74),Z161⟩,⟨(R u32 Z1212 32),Z5327,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2073 112),(R Z5865 u127 127),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2958,Z6736,Z2958,Z2958⟩⟩,⟨⟨(R Z400 u70 70),Z4829,Z7432,(R Z400 u70 70)⟩,⟨(R u96 Z1452 96),(R Z5430 u127 127),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2279 112),(R Z6084 u70 70),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R Z3153 u121 121) u127 127),Z6866,(R (R Z3153 u121 121) u127 127),(R (R Z3153 u121 121) u127 127)⟩⟩,⟨⟨Z736,Z5060,Z7630,Z736⟩,⟨(R u32 Z1633 32),Z5582,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2411 48),Z6268,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3446,(R Z6977 u70 70),Z3446,Z3446⟩⟩,⟨⟨Z1031,Z5173,Z1031,Z1031⟩,⟨Z1899,Z5743,Z1899,Z1899⟩,⟨Z2681,Z6470,Z2681,Z2681⟩,⟨Z3701,Z7151,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4752,(R (R Z7292 u10 10) u74 74),(R u65 Z237 65)⟩,⟨(R u89 Z1281 89),(R Z5362 u127 127),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R Z2159 u10 10),Z5960,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z2998 u114 114),Z6764,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z548,Z4865,Z7494,Z548⟩,⟨Z1507,Z5458,Z1507,Z1507⟩,⟨Z2327,Z6136,Z2327,Z2327⟩,⟨Z3189,(R (R (R Z6903 u10 10) u70 70) u74 74),Z3189,Z3189⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5083,Z7672,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1655 96),Z5625,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2472 112),Z6324,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3510,(R Z7022 u70 70),Z3510,Z3510⟩⟩,⟨⟨Z1078,Z5208,Z1078,Z1078⟩,⟨Z1934,Z5765,Z1934,Z1934⟩,⟨(R u113 Z2726 113),Z6598,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3764,(R (R Z7186 u10 10) u74 74),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z309,Z4775,Z7327,Z309⟩,⟨Z1348,(R Z5381 u127 127),Z1348,Z1348⟩,⟨Z2219,Z6000,Z2219,Z2219⟩,⟨(R Z3049 u121 121),Z6799,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R Z614 u74 74),Z4911,Z7538,(R Z614 u74 74)⟩,⟨(R u96 Z1546 96),(R Z5493 u127 127),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2345,(R (R Z6174 u10 10) u74 74),Z2345,Z2345⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6930 u70 70),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5109,Z7816,(R (R Z958 u17 17) u51 51)⟩,⟨Z1796,Z5678,Z1796,Z1796⟩,⟨(R u113 Z2511 113),Z6376,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3575,(R (R Z7051 u10 10) u74 74),Z3575,Z3575⟩⟩,⟨⟨Z1122,Z5258,Z1122,Z1122⟩,⟨(R u119 Z2006 119),Z5807,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2775,Z6636,Z2775,Z2775⟩,⟨Z3828,(R (R Z7207 u10 10) u74 74),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3866,(R (R Z7233 u10 10) u74 74),(R u65 Z127 65)⟩,⟨Z1186,Z5305,Z1186,Z1186⟩,⟨(R u48 Z2044 48),(R Z5852 u127 127),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2840,(R Z6715 u70 70),Z2840,Z2840⟩⟩,⟨⟨Z351,Z4807,Z7408,Z351⟩,⟨(R u32 Z1424 32),Z5415,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2248 48),(R Z6050 u70 70),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3114,Z6849,Z3114,Z3114⟩⟩,⟨⟨(R Z669 u73 73),Z4981,Z7606,(R Z669 u73 73)⟩,⟨(R u32 Z1582 32),(R Z5541 u127 127),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2387 112),(R (R Z6228 u10 10) u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3399,(R Z6957 u70 70),Z3399,Z3399⟩⟩,⟨⟨Z1015,Z5145,Z1015,Z1015⟩,⟨(R u98 Z1848 98),Z5713,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6432,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3658,Z7111,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z184,Z3885,(R (R Z7271 u10 10) u74 74),Z184⟩,⟨(R u32 Z1219 32),Z5336,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2084,Z5869,Z2084,Z2084⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6749 u10 10) u74 74),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z405 u70 70),Z4833,Z7460,(R Z405 u70 70)⟩,⟨Z1466,Z5435,Z1466,Z1466⟩,⟨(R u112 Z2286 112),(R Z6100 u70 70),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3158,Z6876,Z3158,Z3158⟩⟩,⟨⟨Z747,Z5065,Z7654,Z747⟩,⟨(R u96 Z1643 96),(R Z5597 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2432 112),Z6288,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3454,(R Z7001 u70 70),Z3454,Z3454⟩⟩,⟨⟨Z1041,Z5185,Z1041,Z1041⟩,⟨Z1907,Z5747,Z1907,Z1907⟩,⟨(R u49 Z2698 49),Z6486,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3708,Z7164,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u2 Z258 2),Z4757,Z7307,(R u2 Z258 2)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5368,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u98 Z2170 98),Z5968,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3009,Z6772,Z3009,Z3009⟩⟩,⟨⟨Z558,Z4871,Z7503,Z558⟩,⟨Z1512,Z5464,Z1512,Z1512⟩,⟨Z2333,Z6144,Z2333,Z2333⟩,⟨Z3207,(R (R (R Z6909 u10 10) u70 70) u74 74),Z3207,Z3207⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5091,Z7771,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u98 Z1749 98),Z5633,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2476 112),Z6348,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3519,(R Z7036 u70 70),Z3519,Z3519⟩⟩,⟨⟨(R Z1091 u81 81),Z5217,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u98 Z1955 98),Z5777,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2749,Z6604,Z2749,Z2749⟩,⟨Z3771,(R (R Z7190 u10 10) u74 74),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4784,Z7335,(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1382 u25 25),Z5388,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2227,Z6012,Z2227,Z2227⟩,⟨Z3066,Z6809,Z3066,Z3066⟩⟩,⟨⟨Z621,Z4921,Z7544,Z621⟩,⟨(R u96 Z1556 96),Z5497,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2349 48),(R (R Z6184 u10 10) u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3322,(R Z6934 u70 70),Z3322,Z3322⟩⟩,⟨⟨Z967,Z5117,Z7826,Z967⟩,⟨Z1800,Z5683,Z1800,Z1800⟩,⟨(R u113 Z2604 113),Z6381,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3613,Z7062,Z3613,Z3613⟩⟩,⟨⟨Z1139,Z5262,Z1139,Z1139⟩,⟨(R u119 Z2013 119),Z5814,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R Z2782 u114 114),Z6648,(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3832,(R (R Z7212 u10 10) u74 74),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨Z139,Z3873,(R (R Z7257 u10 10) u74 74),Z139⟩,⟨(R u119 Z1192 119),Z5316,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2050 48),(R Z5856 u127 127),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 Z2867 119),(R Z6723 u70 70),(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨Z359,Z4815,Z7417,Z359⟩,⟨(R u32 Z1431 32),Z5420,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2255 48),(R Z6066 u70 70),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3121,Z6854,Z3121,Z3121⟩⟩,⟨⟨(R Z694 u10 10),Z5014,Z7616,(R Z694 u10 10)⟩,⟨(R u96 Z1603 96),Z5557,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2402 48),Z6240,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3430,(R Z6965 u70 70),Z3430,Z3430⟩⟩,⟨⟨Z1019,(R Z5156 u127 127),Z1019,Z1019⟩,⟨(R u98 Z1859 98),Z5721,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2672,Z6444,Z2672,Z2672⟩,⟨Z3666,Z7138,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4736,(R (R Z7276 u10 10) u74 74),(R Z188 u66 66)⟩,⟨(R u96 Z1235 96),Z5344,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z5879 u70 70),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2984,(R (R Z6755 u10 10) u74 74),Z2984,Z2984⟩⟩,⟨⟨Z522,(R Z4848 u127 127),Z7474,Z522⟩,⟨Z1490,(R Z5442 u127 127),Z1490,Z1490⟩,⟨Z2306,Z6112,Z2306,Z2306⟩,⟨Z3168,(R Z6889 u70 70),Z3168,Z3168⟩⟩,⟨⟨Z772,Z5070,Z7659,Z772⟩,⟨(R u96 Z1647 96),(R Z5607 u127 127),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2456 48),Z6300,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3488,(R Z7009 u70 70),Z3488,Z3488⟩⟩,⟨⟨(R Z1064 u17 17),(R Z5192 u127 127),(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨(R Z1918 u97 97),(R Z5751 u127 127),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2712 113),Z6572,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3735,Z7172,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z262,Z4762,Z7313,Z262⟩,⟨(R Z1329 u25 25),(R Z5372 u127 127),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2189,Z5976,Z2189,Z2189⟩,⟨(R (R Z3023 u51 51) u57 57),Z6780,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z562 u73 73),Z4889,Z7507,(R Z562 u73 73)⟩,⟨(R u32 Z1522 32),Z5479,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2337,Z6158,Z2337,Z2337⟩,⟨Z3234,(R (R (R Z6914 u10 10) u70 70) u74 74),Z3234,Z3234⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5095,Z7779,(R (R Z905 u17 17) u50 50)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5643,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2480 112),Z6353,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3525,(R (R Z7040 u10 10) u74 74),Z3525,Z3525⟩⟩,⟨⟨Z1101,Z5230,Z1101,Z1101⟩,⟨(R Z1974 u70 70),Z5784,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R Z2759 u50 50),Z6618,(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3794,(R (R Z7196 u10 10) u74 74),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z333,Z4790,Z7372,Z333⟩,⟨Z1394,Z5393,Z1394,Z1394⟩,⟨Z2231,Z6026,Z2231,Z2231⟩,⟨Z3080,Z6813,Z3080,Z3080⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4929,Z7550,(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1560 96),(R Z5505 u127 127),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2359 48),(R (R Z6198 u10 10) u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3331,(R Z6941 u70 70),Z3331,Z3331⟩⟩,⟨⟨Z979,(R Z5126 u127 127),Z979,Z979⟩,⟨(R Z1813 u97 97),Z5693,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6400,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,⟨Z3617,Z7080,Z3617,Z3617⟩⟩,⟨⟨(R Z1147 u70 70),Z5266,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z2018,Z5824,Z2018,Z2018⟩,⟨(R u119 Z2816 119),Z6664,(R u119 Z2816 119),(R u119 Z2816 119)⟩,⟨Z3848,(R (R Z7218 u10 10) u74 74),Z3848,Z3848⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33496 ok33496)
