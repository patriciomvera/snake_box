import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s21026 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954875282128011340) (lf 57349) (lf 57349)) (node (lf 93091568025198314593337380) (lf 9076707889463073259534) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 2089179) (lf 9076870052035007725642) (lf 2089179) (lf 2089179)) (lf 3473751)) (node (node (lf 81605370723245044522893318) (lf 8043735271623384268840) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12685107373) (lf 1062931982679588886) (lf 12685107373) (lf 12685107373)) (lf 111225898279995991998988336) (lf 1144003925214478352)) (node (node (lf 84122707067016) (lf 675614713312362504) (lf 84122707067016) (lf 84122707067016)) (node (lf 57729259986953) (lf 909835981346619428) (lf 57729259986953) (lf 57729259986953)) (lf 140204578660539) (lf 918841536971112478)) (node (node (lf 1342104577880973322) (lf 1071933684510392332) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 120410953392339) (lf 111055640870954) (lf 120410953392339) (lf 120410953392339)) (lf 3440925) (lf 963865988708352046))) (node (node (node (lf 4630814725) (lf 1080980469741125716) (lf 4630814725) (lf 4630814725)) (node (lf 65424633159703) (lf 81367216193556) (lf 65424633159703) (lf 65424633159703)) (lf 133056612024482) (lf 3342703)) (node (node (lf 97316510998665) (lf 1098956383061966862) (lf 97316510998665) (lf 97316510998665)) (node (lf 8523341879) (lf 1107967979624480790) (lf 8523341879) (lf 8523341879)) (lf 8121131061) (lf 878304192119652376)) (node (node (lf 12684861589) (lf 1071931485487136776) (lf 12684861589) (lf 12684861589)) (node (lf 1053962173263995074) (lf 134148204068900) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 2089087) (lf 878300894658461736)) (node (node (lf 26941189349415) (lf 9002677718788222386190) (lf 26941189349415) (lf 26941189349415)) (node (lf 16376307860) (lf 1107996566926999594) (lf 16376307860) (lf 16376307860)) (lf 3195179) (lf 954870335466537012))) (node (node (node (lf 110512261177481) (lf 1144050655733727352) (lf 110512261177481) (lf 110512261177481)) (node (lf 8120639513) (lf 1071938082556952596) (lf 8120639513) (lf 8120639513)) (lf 15906726091) (lf 3391869)) (node (node (lf 99516339658901) (lf 134148203511841) (lf 99516339658901) (lf 99516339658901)) (node (lf 499745) (lf 115454224154660) (lf 499745) (lf 499745)) (lf 66528440148023) (lf 774708756574732316)) (node (node (lf 270361) (lf 74771354501128) (lf 270361) (lf 270361)) (node (lf 15839371404) (lf 108856349179942) (lf 15839371404) (lf 15839371404)) (lf 1056893) (lf 1116985077504344104)) (node (node (lf 3288719377) (lf 1071934784022020110) (lf 3288719377) (lf 3288719377)) (node (lf 5973401673) (lf 1062964968028782642) (lf 5973401673) (lf 5973401673)) (lf 3506491) (lf 963870386754863158))) (node (node (node (lf 42334217707533) (lf 7822320292945868685340) (lf 42334217707533) (lf 42334217707533)) (node (lf 11585104751533025091626) (lf 82466727821334) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 1135039063399415980) (lf 734173610343907344)) (node (node (lf 84023517438318590189256710) (lf 5534662808028219293704) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4899512325) (lf 4563812388) (lf 4899512325) (lf 4899512325)) (lf 136905775554745) (lf 1134996726765027356)) (node (node (lf 1324087980348203014) (lf 639588115316588556) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 16040714383) (lf 108858631045158) (lf 16040714383) (lf 16040714383)) (lf 3211529) (lf 963864889196724268)) (node (node (lf 16174686377) (lf 1062927584633110542) (lf 16174686377) (lf 16174686377)) (node (lf 1794251) (lf 115455700910148) (lf 1794251) (lf 1794251)) (lf 3539273) (lf 1144016570873266234)))) (node (node (node (node (lf 155659) (lf 981896882039767116) (lf 155659) (lf 155659)) (node (lf 103366442524820) (lf 8781713106670514438158) (lf 103366442524820) (lf 103366442524820)) (node (lf 1761439) (lf 9076870056433054236754) (lf 1761439) (lf 1761439)) (lf 3490139)) (node (node (lf 113811198828687) (lf 7600959377255090946100) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685058205) (lf 82466727870486) (lf 12685058205) (lf 12685058205)) (lf 16175186156) (lf 878288798956634136)) (node (node (lf 12550660253) (lf 7305586267904576503816) (lf 12550660253) (lf 12550660253)) (node (lf 1646790) (lf 1098987168514752548) (lf 1646790) (lf 1646790)) (lf 9372076526007534436538) (lf 963859941058854942)) (node (node (lf 24741897609229) (lf 1107962482066243596) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 134148203626538) (lf 1744981) (lf 1744981)) (lf 3440927) (lf 1135002774548742190))) (node (node (node (lf 4764852231) (lf 981902377450422358) (lf 4764852231) (lf 4764852231)) (node (lf 135252682408119) (lf 945837291111481364) (lf 135252682408119) (lf 135252682408119)) (lf 860197) (lf 3539313)) (node (node (lf 96766755192968) (lf 945837291111456788) (lf 96766755192968) (lf 96766755192968)) (node (lf 12819325111) (lf 9076707893861119770646) (lf 12819325111) (lf 12819325111)) (lf 139104933028083) (lf 927831143637172248)) (node (node (lf 1288047087694561294) (lf 74770146443272) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 51132458688581) (lf 1108015258624950308) (lf 51132458688581) (lf 51132458688581)) (lf 14093889002893577404478) (lf 878304193193394216)) (node (node (lf 61026049810447) (lf 675618012786769934) (lf 61026049810447) (lf 61026049810447)) (node (lf 65426781003799) (lf 1108019656671526954) (lf 65426781003799) (lf 65426781003799)) (lf 3326251) (lf 981891933230809140))) (node (node (node (lf 109962438246537) (lf 6862873421732043227152) (lf 109962438246537) (lf 109962438246537)) (node (lf 16711622839) (lf 1098959680723894292) (lf 16711622839) (lf 16711622839)) (lf 7584194637) (lf 3506557)) (node (node (lf 98966516727957) (lf 130849265991713) (lf 98966516727957) (lf 98966516727957)) (node (lf 1564857) (lf 134148203528228) (lf 1564857) (lf 1564857)) (lf 140204444672183) (lf 837759151358033948)) (node (node (lf 3020234789) (lf 1098953083654127624) (lf 3020234789) (lf 3020234789)) (node (lf 43435743043599) (lf 129749620244518) (lf 43435743043599) (lf 43435743043599)) (lf 3219847) (lf 783720904101576748)) (node (node (lf 7583703085) (lf 78068681326606) (lf 7583703085) (lf 7583703085)) (node (lf 8120901717) (lf 130849266532402) (lf 8120901717) (lf 8120901717)) (lf 3440961) (lf 1080963977066709046))) (node (node (node (lf 112711552868493) (lf 7895963155152276619294) (lf 112711552868493) (lf 112711552868493)) (node (lf 1548349) (lf 945838390623109142) (lf 1548349) (lf 1548349)) (lf 69826572574799) (lf 774708755769425936)) (node (node (lf 117658348617879) (lf 639585918440816648) (lf 117658348617879) (lf 117658348617879)) (node (lf 47834058006599) (lf 6979731492) (lf 47834058006599) (lf 47834058006599)) (lf 16712122552) (lf 774708756708950046)) (node (node (lf 57727112241189) (lf 9076437672385918910476) (lf 57727112241189) (lf 57727112241189)) (node (lf 7583965263) (lf 1071967769371164710) (lf 7583965263) (lf 7583965263)) (lf 3375377) (lf 1135001675037114412)) (node (node (lf 32439284424723) (lf 909805195020877838) (lf 32439284424723) (lf 32439284424723)) (node (lf 6241869909) (lf 134148204068932) (lf 6241869909) (lf 6241869909)) (lf 3342667) (lf 954873083104755784)))) (node (node (node (node (lf 1409359877) (lf 954876381639639118) (lf 1409359877) (lf 1409359877)) (node (lf 1499191) (lf 9076897040647423164430) (lf 1499191) (lf 1499191)) (lf 1144034166482518174) (lf 3408225)) (node (node (lf 927837191354318991) (lf 74769341095944) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16980091037) (lf 1107967979624415254) (lf 16980091037) (lf 16980091037)) (lf 16577896691) (lf 878296495538143256)) (node (node (lf 12483543196) (lf 74769341120520) (lf 12483543196) (lf 12483543196)) (node (lf 1663051) (lf 1071967769371164708) (lf 1663051) (lf 1663051)) (lf 114852675792886373586534460) (lf 1134996726899245086)) (node (node (lf 90673421238059478307602444) (lf 76972793823244) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 64327135158293) (lf 115454224400426) (lf 64327135158293) (lf 64327135158293)) (lf 3309861) (lf 837768497676632116))) (node (node (node (lf 1122313) (lf 1135024766928781398) (lf 1122313) (lf 1122313)) (node (lf 3825655861) (lf 1125981278890655764) (lf 3825655861) (lf 3825655861)) (lf 958501) (lf 3408249)) (node (node (lf 3422740499) (lf 2550431777) (lf 3422740499) (lf 3422740499)) (node (lf 12819292335) (lf 1107967979624923158) (lf 12819292335) (lf 12819292335)) (lf 139104664330421) (lf 1080953530968047640)) (node (node (lf 10671546511) (lf 1071931485487153160) (lf 10671546511) (lf 10671546511)) (node (lf 44535388872717) (lf 1126030756914511908) (lf 44535388872717) (lf 44535388872717)) (lf 140204578889919) (lf 918841537642201128)) (node (node (lf 131404458745999) (lf 78068144439310) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430134471) (lf 135247849619506) (lf 14430134471) (lf 14430134471)) (lf 3227955) (lf 1144013272338382900))) (node (node (node (lf 2885804043) (lf 7527028270378879615000) (lf 2885804043) (lf 2885804043)) (node (lf 12416524441) (lf 1125981278890917908) (lf 12416524441) (lf 12416524441)) (lf 62129722466349) (lf 3408255)) (node (node (lf 1237015) (lf 135247849472033) (lf 1237015) (lf 1237015)) (node (lf 1515697) (lf 4563746852) (lf 1515697) (lf 1515697)) (lf 1144050661371822262) (lf 927831143905607708)) (node (node (lf 3557138469) (lf 1125974681821151240) (lf 3557138469) (lf 3557138469)) (node (lf 12322920481182758518798) (lf 108856349327398) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 3318163) (lf 878304193461829676)) (node (node (lf 11879702701) (lf 78072305205262) (lf 11879702701) (lf 11879702701)) (node (lf 1794139) (lf 1108016358136594482) (lf 1794139) (lf 1794139)) (lf 3547567) (lf 900822190994817082))) (node (node (node (lf 112161729937549) (lf 7379508364282998194206) (lf 112161729937549) (lf 112161729937549)) (node (lf 8389107771) (lf 1107967979624366102) (lf 8389107771) (lf 8389107771)) (lf 1648379043718479918) (lf 900809545336029200)) (node (node (lf 84626873552489231146975240) (lf 666607514057605128) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1468220762757849094) (lf 111055641018404) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 69827377979451) (lf 810737553727979550)) (node (node (lf 89464347826477860678565896) (lf 675616912335618060) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 5436448785) (lf 1071986461069115430) (lf 5436448785) (lf 5436448785)) (lf 3277079) (lf 819750800632234030)) (node (node (lf 1482805) (lf 909805195021025294) (lf 1482805) (lf 1482805)) (node (lf 6241820749) (lf 9076707920249398837318) (lf 6241820749) (lf 6241820749)) (lf 3457359) (lf 981894680869027912)))) (node (node (node (node (lf 2483134469) (lf 1135020366734786638) (lf 2483134469) (lf 2483134469)) (node (lf 30239992635415) (lf 675621314945531924) (lf 30239992635415) (lf 30239992635415)) (lf 1925315) (lf 3514795)) (node (node (lf 82208726765350394861289480) (lf 891789696731193356) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4228341791) (lf 945838390623223830) (lf 4228341791) (lf 4228341791)) (lf 16846315731) (lf 878300893584719896)) (node (node (lf 1286173) (lf 891787497707962376) (lf 1286173) (lf 1286173)) (node (lf 1486237360156401674) (lf 1098993765584617508) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 1139548161054703804) (lf 878296496611885096)) (node (node (lf 129754989985965) (lf 8781713105571002810380) (lf 129754989985965) (lf 129754989985965)) (node (lf 16376307922) (lf 137447141310506) (lf 16376307922) (lf 16376307922)) (lf 3309863) (lf 918833290969448500))) (node (node (node (lf 40134926082057) (lf 1117024659922944112) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825639465) (lf 81370840088596) (lf 3825639465) (lf 3825639465)) (lf 62129453998121) (lf 3219847)) (node (node (lf 29139004497941) (lf 4563697697) (lf 29139004497941) (lf 29139004497941)) (node (lf 17114325167) (lf 2818883620) (lf 17114325167) (lf 17114325167)) (lf 1135041812513849524) (lf 734173611149213724)) (node (node (lf 1564831) (lf 74770146476040) (lf 1564831) (lf 1564831)) (node (lf 15839371466) (lf 4563746854) (lf 15839371466) (lf 15839371466)) (lf 17114783983) (lf 963862690173468712)) (node (node (lf 130854635823246) (lf 909805195020763150) (lf 130854635823246) (lf 130854635823246)) (node (lf 14430036119) (lf 1071965570347876402) (lf 14430036119) (lf 14430036119)) (lf 3391797) (lf 900827140072210486))) (node (node (node (lf 24740152582155) (lf 9371702677753190219800) (lf 24740152582155) (lf 24740152582155)) (node (lf 1531963) (lf 9076870022348193775636) (lf 1531963) (lf 1531963)) (lf 139104396091597) (lf 3539327)) (node (node (lf 30238650327059) (lf 1098993765584617505) (lf 30238650327059) (lf 30238650327059)) (node (lf 1728707) (lf 129749620178980) (lf 1728707) (lf 1728707)) (lf 66528440393833) (lf 963859940924637212)) (node (node (lf 30239724216359) (lf 1098953083654569992) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893197967) (lf 130849266237478) (lf 13893197967) (lf 13893197967)) (lf 3449251) (lf 918841537910636588)) (node (node (lf 11879686313) (lf 78068681359374) (lf 11879686313) (lf 11879686313)) (node (lf 1558312547454246986) (lf 1107994367903711300) (lf 1558312547454246986) (lf 1558312547454246986)) (lf 3260743) (lf 963872585778118714))) (node (node (node (lf 43432789811215) (lf 7896107270340352737310) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094009373) (lf 891795194289373206) (lf 4094009373) (lf 4094009373)) (lf 1144046262788374702) (lf 927831143100301328)) (node (node (lf 84122774184073) (lf 7305577260705321746440) (lf 84122774184073) (lf 84122774184073)) (node (lf 117661570228418) (lf 130849266237476) (lf 117661570228418) (lf 117661570228418)) (lf 1702429936633724986) (lf 878304192522305566)) (node (node (lf 12349415560) (lf 909804095509135372) (lf 12349415560) (lf 12349415560)) (node (lf 50033618231379) (lf 1108019656671526950) (lf 50033618231379) (lf 50033618231379)) (lf 3490073) (lf 918829992434565166)) (node (node (lf 64324987412517) (lf 7748524301755060109326) (lf 64324987412517) (lf 64324987412517)) (node (lf 6241755165) (lf 9076870049835984470086) (lf 6241755165) (lf 6241755165)) (lf 3293523) (lf 1135017070347386952))))) (node (node (node (node (node (lf 155653) (lf 954875284275494988) (lf 155653) (lf 155653)) (node (lf 93091568025198314593337364) (lf 8781596013080202592270) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1794207) (lf 9076897073632771997770) (lf 1794207) (lf 1794207)) (lf 3490135)) (node (node (lf 96217938927759) (lf 6862999537914772619308) (lf 96217938927759) (lf 96217938927759)) (node (lf 12685107357) (lf 1071939182068547606) (lf 12685107357) (lf 12685107357)) (lf 111225898279995991730552880) (lf 734172511369134104)) (node (node (lf 101165338640532) (lf 675614713446580232) (lf 101165338640532) (lf 101165338640532)) (node (lf 57729259970569) (lf 945864778902454308) (lf 57729259970569) (lf 57729259970569)) (lf 9372081034555501134042) (lf 927831144039825438)) (node (node (lf 1417261) (lf 1125976880844144652) (lf 1417261) (lf 1417261)) (node (lf 1089988771796639938) (lf 115454224252970) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 3490077) (lf 981880387217866798))) (node (node (node (lf 2617319431) (lf 1117009266760155220) (lf 2617319431) (lf 2617319431)) (node (lf 135802102669463) (lf 81368424153108) (lf 135802102669463) (lf 135802102669463)) (lf 893033) (lf 3457393)) (node (node (lf 792713258540826760) (lf 81366276644884) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 4228243487) (lf 891795194289618966) (lf 4228243487) (lf 4228243487)) (lf 66528305913909) (lf 900809545872900120)) (node (node (lf 12684861581) (lf 1098953083654012936) (lf 12684861581) (lf 12684861581)) (node (lf 1053962173398212802) (lf 135247849914404) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 14093889002893577470062) (lf 819747502097350696)) (node (node (lf 26941189349391) (lf 675618011847245838) (lf 26941189349391) (lf 26941189349391)) (node (lf 1761367) (lf 1108000964973576234) (lf 1761367) (lf 1761367)) (lf 3244331) (lf 963869287243235380))) (node (node (node (lf 110512261243017) (lf 1144052854756982908) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416639157) (lf 81368424267796) (lf 12416639157) (lf 12416639157)) (lf 16846282987) (lf 3416479)) (node (node (lf 117108525703317) (lf 135247849357345) (lf 117108525703317) (lf 117108525703317)) (node (lf 401441) (lf 6979633188) (lf 401441) (lf 401441)) (lf 69826975031351) (lf 783715955829489692)) (node (node (lf 270353) (lf 891787497708077064) (lf 270353) (lf 270353)) (node (lf 1695823) (lf 111055640870950) (lf 1695823) (lf 1695823)) (lf 1056889) (lf 1134999476013858856)) (node (node (lf 7583703087) (lf 1098956382188896270) (lf 7583703087) (lf 7583703087)) (node (lf 8120901719) (lf 1071972167417741362) (lf 8120901719) (lf 8120901719)) (lf 3350935) (lf 963877534855512118))) (node (node (node (lf 42334217805837) (lf 6420223629252828135454) (lf 42334217805837) (lf 42334217805837)) (node (lf 16845873339) (lf 82467935780886) (lf 16845873339) (lf 16845873339)) (lf 1080994218401956012) (lf 878288798419763216)) (node (node (lf 100615985504407) (lf 639585916293333000) (lf 100615985504407) (lf 100615985504407)) (node (lf 5704818693) (lf 108856349179940) (lf 5704818693) (lf 5704818693)) (lf 16712122612) (lf 1144003926019784732)) (node (node (lf 1384489) (lf 639588115719241740) (lf 1384489) (lf 1384489)) (node (lf 1071970524325265550) (lf 1071965570347876390) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3211535) (lf 981879287706239020)) (node (node (lf 16174686353) (lf 1071934784022069262) (lf 16174686353) (lf 16174686353)) (node (lf 2056411) (lf 1108000964973576260) (lf 2056411) (lf 2056411)) (lf 3195211) (lf 918844286085726280)))) (node (node (node (node (lf 1161938600137375748) (lf 1080976071694614604) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 134153036562613) (lf 9003083042754686468110) (lf 134153036562613) (lf 134153036562613)) (node (lf 2089167) (lf 1108015258624950376) (lf 2089167) (lf 2089167)) (lf 3539291)) (node (node (lf 95668115996815) (lf 7896107282434980642868) (lf 95668115996815) (lf 95668115996815)) (node (lf 16980091061) (lf 891795194289405974) (lf 16980091061) (lf 16980091061)) (lf 132507124990128) (lf 756694357796782104)) (node (node (lf 14698143901) (lf 675614717875765256) (lf 14698143901) (lf 14698143901)) (node (lf 13490503816) (lf 1107994367903711268) (lf 13490503816) (lf 13490503816)) (lf 114852675792889672658419804) (lf 981874339568369694)) (node (node (lf 59926403964965) (lf 1071933684510441484) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933972369477) (lf 135247849472042) (lf 48933972369477) (lf 48933972369477)) (lf 3473695) (lf 1144009973803499566))) (node (node (node (lf 2617434119) (lf 1080981569252753494) (lf 2617434119) (lf 2617434119)) (node (lf 135252279746710) (lf 81370840072212) (lf 135252279746710) (lf 135252279746710)) (lf 892997) (lf 3211639)) (node (node (lf 96766755176584) (lf 1098959680723755028) (lf 96766755176584) (lf 96766755176584)) (node (lf 12819325103) (lf 945838392099880982) (lf 12819325103) (lf 12819325103)) (lf 139104933028053) (lf 954852741401444376)) (node (node (lf 1288063580436160534) (lf 74771354402824) (lf 1288063580436160534) (lf 1288063580436160534)) (node (lf 59928551710789) (lf 1126029657402867748) (lf 59928551710789) (lf 59928551710789)) (lf 14093889002893308969022) (lf 900812295390167080)) (node (node (lf 61026049777679) (lf 8781325797102559870990) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426780905495) (lf 108856349327410) (lf 65426780905495) (lf 65426780905495)) (lf 3391789) (lf 1080962877555081268))) (node (node (node (lf 109962438312073) (lf 6198817656675055681552) (lf 109962438312073) (lf 109962438312073)) (node (lf 12416622761) (lf 891794094777991188) (lf 12416622761) (lf 12416622761)) (lf 7584194605) (lf 3539325)) (node (node (lf 116558702772373) (lf 135247849373729) (lf 116558702772373) (lf 116558702772373)) (node (lf 1564849) (lf 135247849373732) (lf 1564849) (lf 1564849)) (lf 136905775308983) (lf 900809546141335580)) (node (node (lf 3557105701) (lf 1107960283043086344) (lf 3557105701) (lf 3557105701)) (node (lf 61028197556239) (lf 130849266090022) (lf 61028197556239) (lf 61028197556239)) (lf 3227907) (lf 810742501865848876)) (node (node (lf 3288670225) (lf 78069889286158) (lf 3288670225) (lf 3288670225)) (node (lf 5973385241) (lf 134148204068914) (lf 5973385241) (lf 5973385241)) (lf 3473729) (lf 1116992774085738550))) (node (node (node (lf 112711552966797) (lf 6641611579735509680158) (lf 112711552966797) (lf 112711552966797)) (node (lf 4094124085) (lf 82470351699990) (lf 4094124085) (lf 4094124085)) (lf 69826572574767) (lf 783715955024183312)) (node (node (lf 117659959230615) (lf 639585920856735752) (lf 117659959230615) (lf 117659959230615)) (node (lf 1468220762757857351) (lf 130849266090020) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 16712106168) (lf 878296495940796446)) (node (node (lf 57727112241161) (lf 666609713080860684) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465169) (lf 1098993765584617510) (lf 5436465169) (lf 5436465169)) (lf 3440913) (lf 1144008874291871788)) (node (node (lf 1378131176279400466) (lf 1071934784022134798) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 6241869901) (lf 135247849914436) (lf 6241869901) (lf 6241869901)) (lf 3391821) (lf 954873085252239432)))) (node (node (node (node (lf 2483101701) (lf 963883580894396494) (lf 2483101701) (lf 2483101701)) (node (lf 31339772796967) (lf 9224480000436622770190) (lf 31339772796967) (lf 31339772796967)) (lf 761889) (lf 3440993)) (node (node (lf 113261375897743) (lf 74773770280968) (lf 113261375897743) (lf 113261375897743)) (node (lf 1564735) (lf 82467935895574) (lf 1564735) (lf 1564735)) (lf 16846332147) (lf 783715955561054232)) (node (node (lf 14631026844) (lf 74769609555976) (lf 14631026844) (lf 14631026844)) (node (lf 50033081294923) (lf 1107996566926999588) (lf 50033081294923) (lf 50033081294923)) (lf 139105067245805) (lf 1135014319085289502)) (node (node (lf 130304007577741) (lf 1125976880844406796) (lf 130304007577741) (lf 130304007577741)) (node (lf 64327135043605) (lf 6979878954) (lf 64327135043605) (lf 64327135043605)) (lf 3211559) (lf 878304193998700596))) (node (node (node (lf 22541666230281) (lf 1144031964036055126) (lf 22541666230281) (lf 22541666230281)) (node (lf 3825655849) (lf 81367216209940) (lf 3825655849) (lf 3825655849)) (lf 565285) (lf 3424633)) (node (node (lf 5570224147) (lf 8657354788) (lf 5570224147) (lf 5570224147)) (node (lf 12819292319) (lf 9003083047152732979222) (lf 12819292319) (lf 12819292319)) (lf 1135043461982863572) (lf 1116982327987077144)) (node (node (lf 1302679) (lf 1098953083654029320) (lf 1302679) (lf 1302679)) (node (lf 100344827939109294114947084) (lf 1108019656671526948) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 17114816751) (lf 927833893154439208)) (node (node (lf 104465417232526) (lf 78068681310222) (lf 104465417232526) (lf 104465417232526)) (node (lf 16577650899) (lf 909835981346619442) (lf 16577650899) (lf 16577650899)) (lf 3277107) (lf 1144021519816441908))) (node (node (node (lf 5033287691) (lf 7600815246673852039192) (lf 5033287691) (lf 5033287691)) (node (lf 16711622825) (lf 9002902902068126203924) (lf 16711622825) (lf 16711622825)) (lf 7315497005) (lf 3441023)) (node (node (lf 30238650343447) (lf 108856349327393) (lf 30238650343447) (lf 30238650343447)) (node (lf 104466222612656) (lf 108856349114404) (lf 104466222612656) (lf 104466222612656)) (lf 1117028513516011702) (lf 927848736091652124)) (node (node (lf 3020201989) (lf 891787499989942280) (lf 3020201989) (lf 3020201989)) (node (lf 13893198023) (lf 111055641018406) (lf 13893198023) (lf 13893198023)) (lf 3326211) (lf 900814494413422636)) (node (node (lf 11879702697) (lf 1071934784022036494) (lf 11879702697) (lf 11879702697)) (node (lf 51133398278219) (lf 1108019656671526962) (lf 51133398278219) (lf 51133398278219)) (lf 3342661) (lf 900827140340645946))) (node (node (node (lf 112161730035853) (lf 7600869293167915466782) (lf 112161730035853) (lf 112161730035853)) (node (lf 4094074925) (lf 1125982378402283542) (lf 4094074925) (lf 4094074925)) (lf 140203907735727) (lf 900827137522073616)) (node (node (lf 84628054252200188107210772) (lf 666607514191822856) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 963883583378350274) (lf 115454224400420) (lf 963883583378350274) (lf 963883583378350274)) (lf 68727731871803) (lf 878300893987373086)) (node (node (lf 101166882300040) (lf 9076473701182937939980) (lf 101166882300040) (lf 101166882300040)) (node (lf 5436416017) (lf 1108015258624950310) (lf 5436416017) (lf 5436416017)) (lf 3375385) (lf 837765199141748782)) (node (node (lf 31339638579237) (lf 78072305451022) (lf 31339638579237) (lf 31339638579237)) (node (lf 8389369941) (lf 945864780378947654) (lf 8389369941) (lf 8389369941)) (lf 3195219) (lf 1080973872671359048)))) (node (node (node (node (lf 4630618117) (lf 1135020368882270286) (lf 4630618117) (lf 4630618117)) (node (lf 65424633258023) (lf 9002686729286012026900) (lf 65424633258023) (lf 65424633258023)) (lf 1925283) (lf 3539297)) (node (node (lf 82209907429036952849072140) (lf 78073982910478) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8523341883) (lf 82470351814678) (lf 8523341883) (lf 8523341883)) (lf 2007157) (lf 819744752580083736)) (node (node (lf 10478164998020239958036) (lf 909801896485879816) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1486237360290619402) (lf 1108000964973576228) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 139105000128700) (lf 783718705078321192)) (node (node (lf 129754184654988) (lf 9076897039547911536652) (lf 129754184654988) (lf 129754184654988)) (node (lf 14295908500) (lf 1071965570347876394) (lf 14295908500) (lf 14295908500)) (lf 3326247) (lf 918841538447507508))) (node (node (node (lf 79790579942186610048679940) (lf 1135039058432458864) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3825639449) (lf 1071938082556919828) (lf 3825639449) (lf 3825639449)) (lf 66527500509225) (lf 3244411)) (node (node (lf 46731190542357) (lf 8657600548) (lf 46731190542357) (lf 46731190542357)) (node (lf 9371806279240076607646) (lf 3355754532) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 2023543) (lf 878288799225069596)) (node (node (lf 12819095703) (lf 74771354435592) (lf 12819095703) (lf 12819095703)) (node (lf 13758972044) (lf 111055640805414) (lf 13758972044) (lf 13758972044)) (lf 140204310388927) (lf 963877533915988008)) (node (node (lf 1450033) (lf 945833992576598030) (lf 1450033) (lf 1450033)) (node (lf 16577650839) (lf 1107994367903711282) (lf 16577650839) (lf 16577650839)) (lf 3424565) (lf 918834390481076278))) (node (node (node (lf 24740152582149) (lf 6715425574329711493144) (lf 24740152582149) (lf 24740152582149)) (node (lf 34638576115755) (lf 9076897043945958047764) (lf 34638576115755) (lf 34638576115755)) (lf 139104396091565) (lf 734170311808974864)) (node (node (lf 47830836371475) (lf 5460866824533992112136) (lf 47830836371475) (lf 47830836371475)) (node (lf 46734412161093) (lf 130849266024484) (lf 46734412161093) (lf 46734412161093)) (lf 113643749955258445950812216) (lf 963877533110681628)) (node (node (lf 10846928735012546469894) (lf 1107960283043528712) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 16040714439) (lf 134148203773990) (lf 16040714439) (lf 16040714439)) (lf 3482023) (lf 927836092177694764)) (node (node (lf 11879686289) (lf 78069889318926) (lf 11879686289) (lf 11879686289)) (node (lf 16846119123) (lf 1126008766681628740) (lf 16846119123) (lf 16846119123)) (lf 3293511) (lf 981891933633462330))) (node (node (node (lf 43433863553039) (lf 7896107275837910876200) (lf 43433863553039) (lf 43433863553039)) (node (lf 8389107757) (lf 909809593067290646) (lf 8389107757) (lf 8389107757)) (lf 1080995317913600174) (lf 954870333050617872)) (node (node (lf 101715094462613) (lf 666607518621007880) (lf 101715094462613) (lf 101715094462613)) (node (lf 1646665) (lf 134148203773988) (lf 1646665) (lf 1646665)) (lf 140204713140443) (lf 900809546275553310)) (node (node (lf 32438747504683) (lf 945832893064970252) (lf 32438747504683) (lf 32438747504683)) (node (lf 1522263958689046546) (lf 1126035154961088550) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 3522841) (lf 927837191689322542)) (node (node (lf 64324987412501) (lf 8781541969884674048014) (lf 64324987412501) (lf 64324987412501)) (node (lf 8389369885) (lf 9224480031222948347974) (lf 8389369885) (lf 8389369885)) (lf 3342675) (lf 1144024267454660680))))) (node (node (node (node (node (lf 90119) (lf 963882481382768716) (lf 90119) (lf 90119)) (node (lf 93091568025198314593222676) (lf 9076743918260092289038) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761487) (lf 9224480033421971603530) (lf 1761487) (lf 1761487)) (lf 3391835)) (node (node (lf 113810124972175) (lf 7379508373079091216430) (lf 113810124972175) (lf 113810124972175)) (node (lf 16980091067) (lf 1098960780235423766) (lf 16980091067) (lf 16980091067)) (lf 111225898279994892218925104) (lf 878287699444989976)) (node (node (lf 101165338640520) (lf 675614713715015688) (lf 101165338640520) (lf 101165338640520)) (node (lf 99135754527527676485877768) (lf 108858631045156) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 9372081034555501134010) (lf 954852741804097566)) (node (node (lf 26941055131685) (lf 76969169698828) (lf 26941055131685) (lf 26941055131685)) (node (lf 1089990970819895490) (lf 129749620244522) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 3359007) (lf 1080959579020197934))) (node (node (node (lf 4764803079) (lf 1135023665269669972) (lf 4764803079) (lf 4764803079)) (node (lf 135802505322647) (lf 891794094777729044) (lf 135802505322647) (lf 135802505322647)) (lf 958569) (lf 3482023)) (node (node (lf 79724123619464) (lf 81372517810196) (lf 79724123619464) (lf 79724123619464)) (node (lf 8523341871) (lf 891795196571336726) (lf 8523341871) (lf 8523341871)) (lf 8389566517) (lf 900827138058944536)) (node (node (lf 103364630315148) (lf 1107960283042971656) (lf 103364630315148) (lf 103364630315148)) (node (lf 1679437) (lf 137447141605412) (lf 1679437) (lf 1679437)) (lf 115457138711704186634747966) (lf 878301994170105896)) (node (node (lf 25841409253391) (lf 675618011981463566) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426781003847) (lf 135247849914410) (lf 65426781003847) (lf 65426781003847)) (lf 3260715) (lf 963877534721294388))) (node (node (node (lf 92369178460297) (lf 6346364587667236257808) (lf 92369178460297) (lf 92369178460297)) (node (lf 12416639145) (lf 945837291111596052) (lf 12416639145) (lf 12416639145)) (lf 16846250187) (lf 3441021)) (node (node (lf 117110136316053) (lf 137447141048353) (lf 117110136316053) (lf 117110136316053)) (node (lf 96718788214909369626001440) (lf 129749620146212) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1684412239320891446) (lf 810737553593761820)) (node (node (lf 29140078370853) (lf 945830694041829384) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535523139655) (lf 115454224252966) (lf 44535523139655) (lf 44535523139655)) (lf 1056881) (lf 1144006675268616232)) (node (node (lf 3288703017) (lf 1107963581577854990) (lf 3288703017) (lf 3288703017)) (node (lf 5973401625) (lf 1098993765584617522) (lf 5973401625) (lf 5973401625)) (lf 3375425) (lf 981884785264377910))) (node (node (node (lf 95118293082253) (lf 7379454321087469649950) (lf 95118293082253) (lf 95118293082253)) (node (lf 16845889723) (lf 891795194289356822) (lf 16845889723) (lf 16845889723)) (lf 1135037413930401964) (lf 756694357259911184)) (node (node (lf 118209782161559) (lf 639585916427550728) (lf 118209782161559) (lf 118209782161559)) (node (lf 11953868503918762827780) (lf 111055640870948) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 136905708437688) (lf 756694358199435294)) (node (node (lf 26940786663461) (lf 8707502790911056789516) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465229) (lf 1107994367903711270) (lf 5436465229) (lf 5436465229)) (lf 3244303) (lf 1080958479508570156)) (node (node (lf 8855234388183685070992) (lf 1098956382188945422) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16846119123) (lf 129749620686916) (lf 16846119123) (lf 16846119123)) (lf 3244363) (lf 918844288233209928)))) (node (node (node (node (lf 1589410) (lf 1135019267223158860) (lf 1589410) (lf 1589410)) (node (lf 134152768102548) (lf 9076870019049658892302) (lf 134152768102548) (lf 134152768102548)) (node (lf 1695903) (lf 1099009158747635816) (lf 1695903) (lf 1695903)) (lf 3318163)) (node (node (lf 113260302041231) (lf 7896107283534492270646) (lf 113260302041231) (lf 113260302041231)) (node (lf 12684992669) (lf 945838390623158294) (lf 12684992669) (lf 12684992669)) (lf 16175186096) (lf 878294296514854936)) (node (node (lf 14698373277) (lf 9002686722688942260232) (lf 14698373277) (lf 14698373277)) (node (lf 13490503816) (lf 945866977925742628) (lf 13490503816) (lf 13490503816)) (lf 114852675792889672658288700) (lf 1080953531370700830)) (node (node (lf 59926403964941) (lf 1107962482066276364) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327135158341) (lf 108856349327402) (lf 64327135158341) (lf 64327135158341)) (lf 3490079) (lf 819754099167117364))) (node (node (node (lf 4764917767) (lf 1117010366271782998) (lf 4764917767) (lf 4764917767)) (node (lf 135252682399894) (lf 1062930883167944724) (lf 135252682399894) (lf 135252682399894)) (lf 892965) (lf 3252619)) (node (node (lf 3422724115) (lf 1107966880851607572) (lf 3422724115) (lf 3422724115)) (node (lf 12819325087) (lf 9076743922658138800150) (lf 12819325087) (lf 12819325087)) (lf 139104933028021) (lf 954870333587488792)) (node (node (lf 1288063580436160526) (lf 891787497707978760) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 42336231399437) (lf 1099009158747635748) (lf 42336231399437) (lf 42336231399437)) (lf 140204578889967) (lf 900827139132686376)) (node (node (lf 91277957943850287122169870) (lf 9076473702282449567758) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12618104419557713788950) (lf 111055641018418) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3457327) (lf 1116991674574110772))) (node (node (node (lf 2885787659) (lf 7379400274593406222360) (lf 2885787659) (lf 2885787659)) (node (lf 12416622745) (lf 81370840334356) (lf 12416622745) (lf 12416622745)) (lf 68727060930637) (lf 3359103)) (node (node (lf 116560313385109) (lf 4563746849) (lf 116560313385109) (lf 116560313385109)) (node (lf 1548473) (lf 137447141064740) (lf 1548473) (lf 1548473)) (lf 140204310192311) (lf 900827138327379996)) (node (node (lf 2751766533) (lf 909801896486141960) (lf 2751766533) (lf 2751766533)) (node (lf 61028197523471) (lf 134148203626534) (lf 61028197523471) (lf 61028197523471)) (lf 3260675) (lf 819749701120606252)) (node (node (lf 7583703081) (lf 891790796242862094) (lf 7583703081) (lf 7583703081)) (node (lf 5973286937) (lf 135247849914418) (lf 5973286937) (lf 5973286937)) (lf 3506497) (lf 1135007172595253302))) (node (node (node (lf 94568470151309) (lf 6715425577628246376478) (lf 94568470151309) (lf 94568470151309)) (node (lf 4094124077) (lf 1062931982679572502) (lf 4094124077) (lf 4094124077)) (lf 62129856700463) (lf 810737552788455440)) (node (node (lf 117659959279767) (lf 8781289765007005958152) (lf 117659959279767) (lf 117659959279767)) (node (lf 1468216364308684806) (lf 135247849472036) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 2056315) (lf 783715955963707422)) (node (node (lf 57727112224777) (lf 666609715228344332) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436448841) (lf 1108000964973576230) (lf 5436448841) (lf 5436448841)) (lf 3457297) (lf 1144021519279570988)) (node (node (lf 1378133375302656018) (lf 1098956382189010958) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 8389369947) (lf 137447141605444) (lf 8389369947) (lf 8389369947)) (lf 3457357) (lf 963880282359513160)))) (node (node (node (node (lf 4630585349) (lf 1080977171206242382) (lf 4630585349) (lf 4630585349)) (node (lf 31339772698647) (lf 675621310516346900) (lf 31339772698647) (lf 31339772698647)) (lf 663585) (lf 3473761)) (node (node (lf 1187857) (lf 76968230133772) (lf 1187857) (lf 1187857)) (node (lf 4228341815) (lf 891795194289471510) (lf 4228341815) (lf 4228341815)) (lf 16846348531) (lf 878297595049787416)) (node (node (lf 14631256220) (lf 74770146426888) (lf 14631256220) (lf 14631256220)) (node (lf 50032947060747) (lf 115455700910116) (lf 50032947060747) (lf 50032947060747)) (lf 139105067245757) (lf 1144003926154002462)) (node (node (lf 130304812884109) (lf 9076689873965052117004) (lf 130304812884109) (lf 130304812884109)) (node (lf 102762974726248130400518164) (lf 129749620391978) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3227943) (lf 900818892459933748))) (node (node (node (lf 40133852274697) (lf 1135026963804553306) (lf 40133852274697) (lf 40133852274697)) (node (lf 3825655833) (lf 81368424169492) (lf 3825655833) (lf 3825655833)) (lf 66528037642313) (lf 3449251)) (node (node (lf 5570453523) (lf 3355738145) (lf 5570453523) (lf 5570453523)) (node (lf 17114325175) (lf 9076897045045469675542) (lf 17114325175) (lf 17114325175)) (lf 1135043461982863540) (lf 1134996726496591896)) (node (node (lf 12819095695) (lf 1107960283042988040) (lf 12819095695) (lf 12819095695)) (node (lf 100344827939109294114897932) (lf 1126035154961088548) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 140204578824383) (lf 954855490918711336)) (node (node (lf 130854635831471) (lf 78069889269774) (lf 130854635831471) (lf 130854635831471)) (node (lf 14430134423) (lf 108858631045170) (lf 14430134423) (lf 14430134423)) (lf 3309875) (lf 837769597188259894))) (node (node (node (lf 5033517067) (lf 7822176175558769311768) (lf 5033517067) (lf 5033517067)) (node (lf 16711622809) (lf 9002956945263654748180) (lf 16711622809) (lf 16711622809)) (lf 68726792233005) (lf 3473791)) (node (node (lf 47830836387863) (lf 115454224400417) (lf 47830836387863) (lf 47830836387863)) (node (lf 1630403) (lf 115454224187428) (lf 1630403) (lf 1630403)) (lf 1144050111280234678) (lf 954852741669879836)) (node (node (lf 3557072901) (lf 9076743914961557405704) (lf 3557072901) (lf 3557072901)) (node (lf 113813078204559) (lf 115454224400422) (lf 113813078204559) (lf 113813078204559)) (lf 3350935) (lf 900827139401121836)) (node (node (lf 11879702673) (lf 1098956382188912654) (lf 11879702673) (lf 11879702673)) (node (lf 67626072694859) (lf 1126035154961088562) (lf 67626072694859) (lf 67626072694859)) (lf 3211591) (lf 927843788759089210))) (node (node (node (lf 1171471) (lf 7896017198347805163550) (lf 1171471) (lf 1171471)) (node (lf 4094074909) (lf 82466727837718) (lf 4094074909) (lf 4094074909)) (lf 132507191861423) (lf 918823943845543952)) (node (node (lf 84628054252200188107210760) (lf 666607514997129224) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 113263121064130) (lf 6979878948) (lf 113263121064130) (lf 113263121064130)) (lf 69827243499579) (lf 819744752982736926)) (node (node (lf 12349472937) (lf 76969169682444) (lf 12349472937) (lf 12349472937)) (node (lf 7583965201) (lf 1099009158747635750) (lf 7583965201) (lf 7583965201)) (lf 3408153) (lf 900815593925050414)) (node (node (lf 33538661834789) (lf 1071934784022282254) (lf 33538661834789) (lf 33538661834789)) (node (lf 6241820701) (lf 9076743949046417866822) (lf 6241820701) (lf 6241820701)) (lf 3227987) (lf 1117002669690388552)))) (node (node (node (node (lf 2483200005) (lf 1144027565989544014) (lf 2483200005) (lf 2483200005)) (node (lf 65424633258007) (lf 9076473705580984451092) (lf 65424633258007) (lf 65424633258007)) (lf 1990851) (lf 3285391)) (node (node (lf 82209907429036952849055752) (lf 78073983025166) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4228309039) (lf 1062931982679687190) (lf 4228309039) (lf 4228309039)) (lf 68727597867093) (lf 878301993096364056)) (node (node (lf 85837127663781805736230924) (lf 945830694041714696) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 120410416455883) (lf 129749620686884) (lf 120410416455883) (lf 120410416455883)) (lf 139105000063164) (lf 878297596123529256)) (node (node (lf 129754989961356) (lf 666610813532012558) (lf 129754989961356) (lf 129754989961356)) (node (lf 134154714497172) (lf 1107994367903711274) (lf 134154714497172) (lf 134154714497172)) (lf 3424553) (lf 927840490224205876))) (node (node (node (lf 92919001391241) (lf 1144046257687216240) (lf 92919001391241) (lf 92919001391241)) (node (lf 8120639541) (lf 1098959680723795988) (lf 8120639541) (lf 8120639541)) (lf 16040960235) (lf 3342715)) (node (node (lf 46732801155093) (lf 108856349065249) (lf 46732801155093) (lf 46732801155093)) (node (lf 516129) (lf 4563714084) (lf 516129) (lf 516129)) (lf 69827109511255) (lf 756694358065217564)) (node (node (lf 270367) (lf 74773770354696) (lf 270367) (lf 270367)) (node (lf 129756131049612) (lf 115454224187430) (lf 129756131049612) (lf 129756131049612)) (lf 17114783935) (lf 981877088682983464)) (node (node (lf 3288719405) (lf 78072305188878) (lf 3288719405) (lf 3288719405)) (node (lf 1108003719927611542) (lf 1071967769371164722) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3359035) (lf 927841589735833654))) (node (node (node (lf 24740957921293) (lf 7896017195049270280216) (lf 24740957921293) (lf 24740957921293)) (node (lf 67623924949035) (lf 82465922514966) (lf 67623924949035) (lf 67623924949035)) (lf 139104127393965) (lf 878285499884830736)) (node (node (lf 30238650327047) (lf 630578717038575624) (lf 30238650327047) (lf 30238650327047)) (node (lf 5167980613) (lf 134148203560996) (lf 5167980613) (lf 5167980613)) (lf 113643749955258445145505848) (lf 981874339434151964)) (node (node (lf 1324083581899038726) (lf 1125974681821446152) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 13893165199) (lf 135247849619494) (lf 13893165199) (lf 13893165199)) (lf 3514795) (lf 954857689941966892)) (node (node (lf 16174686381) (lf 891790796242894862) (lf 16174686381) (lf 16174686381)) (node (lf 1794259) (lf 945866977925742660) (lf 1794259) (lf 1794259)) (lf 3342663) (lf 1116994973108994106))) (node (node (node (lf 43433863667727) (lf 7822338313941447966760) (lf 43433863667727) (lf 43433863667727)) (node (lf 8389107741) (lf 945838390623125526) (lf 8389107741) (lf 8389107741)) (lf 1144045712696787118) (lf 963859940119330832)) (node (node (lf 101715094462601) (lf 9002677715489687502856) (lf 101715094462601) (lf 101715094462601)) (node (lf 57729259987013) (lf 135247849619492) (lf 57729259987013) (lf 57729259987013)) (lf 140204713140411) (lf 900827138461597726)) (node (node (lf 1342097980676988938) (lf 76972793561100) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 1522266157712302098) (lf 4563812394) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 3375389) (lf 927848737299611694)) (node (node (lf 64324987297813) (lf 9076689875064563744782) (lf 64324987297813) (lf 64324987297813)) (node (lf 1794263) (lf 9076743951245441122378) (lf 1794263) (lf 1794263)) (lf 3391829) (lf 1144024269602144328))))) (node (node (node (node (node (lf 155655) (lf 981896879892283468) (lf 155655) (lf 155655)) (node (lf 134702591025301) (lf 1071934784022577166) (lf 134702591025301) (lf 134702591025301)) (node (lf 2089175) (lf 1108000964973756498) (lf 2089175) (lf 2089175)) (lf 3440987)) (node (node (lf 113811198713999) (lf 7896026217641687826484) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685058221) (lf 1107967979624382486) (lf 12685058221) (lf 12685058221)) (lf 132507192107185) (lf 734173610880778264)) (node (node (lf 101165338624136) (lf 675614714251886600) (lf 101165338624136) (lf 101165338624136)) (node (lf 99135754527527676485861384) (lf 1071965570347876388) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 9298289549712696230074) (lf 954870333990141982)) (node (node (lf 33538124898341) (lf 1071933684510408716) (lf 33538124898341) (lf 33538124898341)) (node (lf 1089990970954113218) (lf 130849266090026) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 3408159) (lf 1116988376039227438))) (node (node (node (lf 2617368583) (lf 1144030864524427348) (lf 2617368583) (lf 2617368583)) (node (lf 104465954168982) (lf 909808493555646484) (lf 104465954168982) (lf 104465954168982)) (lf 860229) (lf 3506545)) (node (node (lf 96766755192972) (lf 81368424128532) (lf 96766755192972) (lf 96766755192972)) (node (lf 8523341855) (lf 9076689879462610255894) (lf 8523341855) (lf 8523341855)) (lf 68727329169461) (lf 918823944382414872)) (node (node (lf 1302559) (lf 1125974681820889096) (lf 1302559) (lf 1302559)) (node (lf 44535388921925) (lf 1071986461069115428) (lf 44535388921925) (lf 44535388921925)) (lf 14093889002893577470014) (lf 837761900606865448)) (node (node (lf 61026049810471) (lf 675618012249899022) (lf 61026049810471) (lf 61026049810471)) (node (lf 47834326425623) (lf 1071986461069115434) (lf 47834326425623) (lf 47834326425623)) (lf 3309867) (lf 981883685752750132))) (node (node (node (lf 109961364504713) (lf 6420151563962208682000) (lf 109961364504713) (lf 109961364504713)) (node (lf 12416639129) (lf 81370840186900) (lf 12416639129) (lf 12416639129)) (lf 1941613) (lf 3473789)) (node (node (lf 117110136348821) (lf 6979633185) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564861) (lf 130849265991716) (lf 1564861) (lf 1564861)) (lf 140204444672215) (lf 819744752848519196)) (node (node (lf 24741763391493) (lf 74773770420232) (lf 24741763391493) (lf 24741763391493)) (node (lf 61028197556295) (lf 6979731494) (lf 61028197556295) (lf 61028197556295)) (lf 3195139) (lf 1144021519011135528)) (node (node (lf 3288702993) (lf 78068144455694) (lf 3288702993) (lf 3288702993)) (node (lf 5973385289) (lf 1108000964973576242) (lf 5973385289) (lf 5973385289)) (lf 3408193) (lf 981891933365026870))) (node (node (node (lf 112710479126669) (lf 7600815249972386922526) (lf 112710479126669) (lf 112710479126669)) (node (lf 137451705696443) (lf 909809593067274262) (lf 137451705696443) (lf 137451705696443)) (lf 1957999) (lf 878294295977984016)) (node (node (lf 100066162573463) (lf 639585916695986184) (lf 100066162573463) (lf 100066162573463)) (node (lf 1630279) (lf 115454224252964) (lf 1630279) (lf 1630279)) (lf 136905708437688) (lf 878294296917508126)) (node (node (lf 22542605918217) (lf 8781289767206029213708) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465225) (lf 111057654333478) (lf 5436465225) (lf 5436465225)) (lf 3293455) (lf 1116987276527599660)) (node (node (lf 32439284441139) (lf 891790796242960398) (lf 32439284441139) (lf 32439284441139)) (node (lf 16846119115) (lf 130849266532420) (lf 16846119115) (lf 16846119115)) (lf 3293515) (lf 927851485340483656)))) (node (node (node (node (lf 872488965) (lf 1144026466477916236) (lf 872488965) (lf 872488965)) (node (lf 134153036538004) (lf 9224443971639603740686) (lf 134153036538004) (lf 134153036538004)) (node (lf 2089119) (lf 9224480056511715786868) (lf 2089119) (lf 2089119)) (lf 3375457)) (node (node (lf 113261375783055) (lf 74769206878216) (lf 113261375783055) (lf 113261375783055)) (node (lf 16980091053) (lf 82470351749142) (lf 16980091053) (lf 16980091053)) (lf 16175169712) (lf 774708756306296856)) (node (node (lf 14698373279) (lf 9076473698983914684424) (lf 14698373279) (lf 14698373279)) (node (lf 1646728) (lf 111057654333476) (lf 1646728) (lf 1646728)) (lf 114852675792889672121417788) (lf 1116982328389730334)) (node (node (lf 59926403915789) (lf 1107962482066341900) (lf 59926403915789) (lf 59926403915789)) (node (lf 46734814781461) (lf 111055641018410) (lf 46734814781461) (lf 46734814781461)) (lf 3522847) (lf 878301994975412276))) (node (node (node (lf 4765048839) (lf 1135024764781297750) (lf 4765048839) (lf 4765048839)) (node (lf 1515577) (lf 1098959680723779604) (lf 1515577) (lf 1515577)) (lf 958533) (lf 3277175)) (node (node (lf 5570207763) (lf 1107967979624341526) (lf 5570207763) (lf 5570207763)) (node (lf 17114325179) (lf 1071939182069088278) (lf 17114325179) (lf 17114325179)) (lf 136905641074869) (lf 963859940656201752)) (node (node (lf 10551816850933027094542) (lf 74773770321928) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 59928551710733) (lf 1108016358136594468) (lf 59928551710733) (lf 59928551710733)) (lf 17114816759) (lf 918826693899681832)) (node (node (lf 131403519221903) (lf 78067876003854) (lf 131403519221903) (lf 131403519221903)) (node (lf 12618104419557713690646) (lf 6979878962) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3195187) (lf 1135006073083625524))) (node (node (node (lf 5033271307) (lf 6641539518842936737816) (lf 5033271307) (lf 5033271307)) (node (lf 16711622837) (lf 1107966880113000468) (lf 16711622837) (lf 16711622837)) (lf 68727060930605) (lf 3383707)) (node (node (lf 116560313417877) (lf 6979665953) (lf 116560313417877) (lf 116560313417877)) (node (lf 1548465) (lf 3355787300) (lf 1548465) (lf 1548465)) (lf 1144050661371822294) (lf 918823944650850332)) (node (node (lf 29140078338053) (lf 74773770567688) (lf 29140078338053) (lf 29140078338053)) (node (lf 12322920481182758551566) (lf 135247849472038) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 3293443) (lf 837764099630121004)) (node (node (lf 7583703057) (lf 909805195020779534) (lf 7583703057) (lf 7583703057)) (node (lf 8120901657) (lf 1108015258624950322) (lf 8120901657) (lf 8120901657)) (lf 3522881) (lf 1144014371850010678))) (node (node (node (lf 112160656195725) (lf 6862999530218191224862) (lf 112160656195725) (lf 112160656195725)) (node (lf 4094124061) (lf 1071939182068531222) (lf 4094124061) (lf 4094124061)) (lf 69826438094895) (lf 819744752043212816)) (node (node (lf 1253401) (lf 5534689829625983565832) (lf 1253401) (lf 1253401)) (node (lf 1468220762355195910) (lf 108856349327396) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 69827377979483) (lf 878297595452440606)) (node (node (lf 89462576903014139050622984) (lf 9076464693983683182604) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 7583965261) (lf 130849266532390) (lf 7583965261) (lf 7583965261)) (lf 3490065) (lf 810743601377476654)) (node (node (lf 1378133375436873746) (lf 1107963581577969678) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 6241869853) (lf 1108016358136594500) (lf 6241869853) (lf 6241869853)) (lf 3408207) (lf 963880284506996808)))) (node (node (node (node (lf 1409392645) (lf 1117005968225271886) (lf 1409392645) (lf 1409392645)) (node (lf 34638307680295) (lf 675621311321653268) (lf 34638307680295) (lf 34638307680295)) (lf 12987084339227268874272) (lf 3490145)) (node (node (lf 9346855575561) (lf 76970377617420) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228341807) (lf 909809593067388950) (lf 4228341807) (lf 4228341807)) (lf 16577880275) (lf 810737553325326360)) (node (node (lf 14631256222) (lf 74771354386440) (lf 14631256222) (lf 14631256222)) (node (lf 1486230763086635018) (lf 1071972167417741348) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 139104664527037) (lf 774711505823563816)) (node (node (lf 103365905588364) (lf 9076707888363561631756) (lf 103365905588364) (lf 103365905588364)) (node (lf 134704470319253) (lf 130849266237482) (lf 134704470319253) (lf 134704470319253)) (lf 3260711) (lf 900827139937992756))) (node (node (node (lf 40134926016521) (lf 1144034163059310682) (lf 40134926016521) (lf 40134926016521)) (node (lf 8120639543) (lf 945837291111497748) (lf 8120639543) (lf 8120639543)) (lf 66528037642281) (lf 3506553)) (node (node (lf 1220629) (lf 8657453092) (lf 1220629) (lf 1220629)) (node (lf 12819226783) (lf 9224480004834669281302) (lf 12819226783) (lf 12819226783)) (lf 1117027414004367540) (lf 1144003925751349272)) (node (node (lf 1302671) (lf 1125974681820905480) (lf 1302671) (lf 1302671)) (node (lf 130305886871693) (lf 3355787302) (lf 130305886871693) (lf 130305886871693)) (lf 17114816703) (lf 954870334661230632)) (node (node (lf 130853696299150) (lf 891790796242845710) (lf 130853696299150) (lf 130853696299150)) (node (lf 16577650887) (lf 1062958370958917682) (lf 16577650887) (lf 16577650887)) (lf 3326259) (lf 900819991971561526))) (node (node (node (lf 1155085) (lf 7895963151853741735960) (lf 1155085) (lf 1155085)) (node (lf 9150418326558640242840) (lf 1098959680724336660) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 139104396091627) (lf 3506559)) (node (node (lf 47832447000599) (lf 134148203773985) (lf 47832447000599) (lf 47832447000599)) (node (lf 1663171) (lf 6979665956) (lf 1663171) (lf 1663171)) (lf 2039929) (lf 954870333855924252)) (node (node (lf 10773132750418941878276) (lf 1071931485487693832) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 16040714443) (lf 6979878950) (lf 16040714443) (lf 16040714443)) (lf 3416479) (lf 918828892922937388)) (node (node (lf 16174686383) (lf 1107963581577871374) (lf 16174686383) (lf 16174686383)) (node (lf 1558312547454246994) (lf 108858631045188) (lf 1558312547454246994) (lf 1558312547454246994)) (lf 3227975) (lf 954865386523361338))) (node (node (node (lf 25840603766799) (lf 7379517371482252951582) (lf 25840603766799) (lf 25840603766799)) (node (lf 8389107765) (lf 82467935797270) (lf 8389107765) (lf 8389107765)) (lf 1144046262788374734) (lf 918841536031588368)) (node (node (lf 84628054252200188107194376) (lf 666607516205088776) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 117661167575234) (lf 129749620391972) (lf 117661167575234) (lf 117661167575234)) (lf 1702428837122097210) (lf 837759151492251678)) (node (node (lf 11812544648) (lf 76970377641996) (lf 11812544648) (lf 11812544648)) (node (lf 1728595) (lf 1108016358136594470) (lf 1728595) (lf 1728595)) (lf 3424537) (lf 900827139535339566)) (node (node (lf 29140480991253) (lf 1107963581578117134) (lf 29140480991253) (lf 29140480991253)) (node (lf 8389369933) (lf 1071965570348154950) (lf 8389369933) (lf 8389369933)) (lf 3277139) (lf 1135017068199903304)))) (node (node (node (node (lf 4630683653) (lf 963886879429279828) (lf 4630683653) (lf 4630683653)) (node (lf 34638307581975) (lf 81366410887188) (lf 34638307581975) (lf 34638307581975)) (lf 1990819) (lf 3309935)) (node (node (lf 79724190736521) (lf 1071934784021995534) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228309023) (lf 1098960780235522070) (lf 4228309023) (lf 4228309023)) (lf 68727597867061) (lf 837759151089598488)) (node (node (lf 10537312397) (lf 74773770305544) (lf 10537312397) (lf 10537312397)) (node (lf 1053955576194228418) (lf 130849266532388) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 139104597409980) (lf 810740302842593320)) (node (node (lf 1433647) (lf 8781316789903305113614) (lf 1433647) (lf 1433647)) (node (lf 134154714497172) (lf 1071967769371164714) (lf 134154714497172) (lf 134154714497172)) (lf 3522857) (lf 954862087988478004))) (node (node (node (lf 110511187435657) (lf 1135043456478969976) (lf 110511187435657) (lf 110511187435657)) (node (lf 3825541145) (lf 1107966880112754708) (lf 3825541145) (lf 3825541145)) (lf 16846266603) (lf 3375485)) (node (node (lf 46732801187861) (lf 129749620129825) (lf 46732801187861) (lf 46732801187861)) (node (lf 1056831) (lf 111055640772644) (lf 1056831) (lf 1056831)) (lf 69827109511223) (lf 878294296783290396)) (node (node (lf 270365) (lf 1071931485487185928) (lf 270365) (lf 270365)) (node (lf 129756131049612) (lf 4563812390) (lf 129756131049612) (lf 129756131049612)) (lf 1056895) (lf 1080956280485314600)) (node (node (lf 3288719401) (lf 1062927584633061390) (lf 3288719401) (lf 3288719401)) (node (lf 5973401685) (lf 1107996566926999602) (lf 5973401685) (lf 5973401685)) (lf 3391803) (lf 954863187500105782))) (node (node (node (lf 42333143965709) (lf 7822320290746845429784) (lf 42333143965709) (lf 42333143965709)) (node (lf 11585104751533025091634) (lf 82466190950422) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 1135039063399416012) (lf 734172510832263184)) (node (node (lf 47832447049751) (lf 630578719186059272) (lf 47832447049751) (lf 47832447049751)) (node (lf 5704851525) (lf 135247849406500) (lf 5704851525) (lf 5704851525)) (lf 113643749955257345633878072) (lf 1080953531236483100)) (node (node (lf 1324087979945549830) (lf 9076897037348888281096) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 131405532684431) (lf 945864778902454310) (lf 131405532684431) (lf 131405532684431)) (lf 3547567) (lf 954870334929666092)) (node (node (lf 11879653521) (lf 909805195020812302) (lf 11879653521) (lf 11879653521)) (node (lf 16846119115) (lf 111057654333508) (lf 16846119115) (lf 16846119115)) (lf 3457353) (lf 1135009371618508858))) (node (node (node (lf 81605370723237347941498886) (lf 8043699242826365239336) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12685107381) (lf 82470351716374) (lf 12685107381) (lf 12685107381)) (lf 1974385) (lf 981874338628845584)) (node (node (lf 101715094446217) (lf 9076464691784659927048) (lf 101715094446217) (lf 101715094446217)) (node (lf 40136939708425) (lf 137447141310500) (lf 40136939708425) (lf 40136939708425)) (lf 139105067032763) (lf 918823944785068062)) (node (node (lf 1342104577746755594) (lf 1062926485121433612) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 1522266157846519826) (lf 108856349179946) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 3391773) (lf 954858789453594670)) (node (node (lf 93089501971846011145191444) (lf 8781559984283183562766) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1794255) (lf 9076861044835752968266) (lf 1794255) (lf 1794255)) (lf 3424599) (lf 927853684363739212))))))
set_option maxRecDepth 524288 in
private def p21026 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8ae11682c90455336e00f8a2099b30f441928c2899af086c4834cd583321ba2669c01d1469334624c83868c73047c31280cb019e098c13286388a930d1c2a48c1298af0c6c62b837c8acf159c2d34ccf8bee0dea225c0550895108e2118af4999b07540da461f844200ac0b0444b862e187c2f4844b0aaa05f2665c1a902f90bae1a382ea999316341624cc78b1a1702662c1a5004e058260ccc1902f9330e01782ee998317c420b4cbf845232f612380e8898b131421d815e997706940be4c2180520d246108316997315442da81ea996f00440054cb58262022a659c26304ca0b4a64ac291024931f612c817e8c6318c4320850c98e300b4177464588461912617c0b515c11916216842b15e9190e1d1834305f116be05a839103f616ba31cc24d05a518d661785468c3300a430c4625823e04522f0c47d07a2178230cc34905e1185601f80a8860b0f34182458f827a163a309c13f18e115b609f856c8c2309d4322460b848a31f22bfc3cb0afd157609f855c8c130fc430544df8a86137a26ec54309b9047609f811c8a4f14fc29345298a7e14a2291c53f0a45149629f85248133050c04c44db8a86136a04ec1430139026e0a1809a81ef050407b40f3828203ca078c14101e103d60a080f48a1b150428645118a821442285c5410a15143e2a0850e8903151424046038c3218222e1c6190c05163630c858c8017170c00545b78b8616da2f8c6250be117b631285ec8b5b18942d645ff8c6a17fa302c6430c0917ae32185ea8b7f190c2df45618c72158220bc615082d173630984168b97184420b42c58b9a0b122a9c5cb0589002e2a9800a8a8f151c0054129827a04a2095c13d025504b609e812c825f04f4097461b8286325218fc2d7063d0e0e16c838285ef0b5417b42f585aa0bd21c2c2d907090e1e16c838686470b5c191432185ae0c822e4c2c50b92167631a859c8b9f0b1420b861b0b9d17162e282c48ba30b142e885ce98b307bc0c085b398b216ca658c13101190d7e1af82f8995f027c0384cad8262045a655c38919530f441be4c3f8636315c1bf4c23884e10a42118af6837302d461f41b7836e0b2c0dc462f816a0dea306c029184515362a6800a8b2b16540b045678c1a159a2a5c54b0015136626c84c48c0317c431286008c3b18743174ca798361682652c02f0bb63042651cc31063532860b0854f8016153c2cc459b805e166a64fc3a7005a31e264ec13101d931e617885d58016175431c8546985f18e463c4c278262024a2f0c3430635166e2cd81608af7309c0bf45658102002c6178564860b03dc18285e10af5326e0ed80a68c3f11c418b85e70c3d32660f180a898a30a4428e44838a8a120a2b9c5850ae513ce1f68541027a09c4279829918a2143a072c0e5048e040a64bc43d08f9182e16d836d0669163e09583d70c16163a2f0c5d10bc115fe05d83f50afd15be31386190add32560e78375013515b61fd856d192614422aec3fb04fa1572649c6490b0718642c14c518c9604b42afc55f0b1d12166288484823704fc08d457f828215fa648c2c501ea17242bbc6350aed323e2e482c4990b3214162456b828203dc04e85770c6a15aa327c11f019518de31b85798c3215e22b6c27d0239156e2ad856c8c17157c305455d8a2219242ae85830235161632785848aff03dc2bf811c8c5718e431545af86f616bc0f545bb8b76080a646c3d51919318e06384b28c8b04fc631457f8afe190c2ba46238ab6188a2efc6250bbd167e2af859e8c83190c32045bb8b7618d43224c8d84ba30de05a8c369917099c08b4c8986fe17de00585f70c3a1532643c2c509ba32162ac85c885f30b5417c4c7198e20472637c41718de0e522dcc4170b72149a641c3fd022d183e20b852b0b73319c30745578aae16e4102464d8c9a193c31f4c81850631fe15482d298fb0ac41134c7b85a20b240d94c798baa0bba2e3c5c7058931ae63582c498ef0b540064c75843228fa639c495099d18ce12e81ee8c37157c30d45598ab218ca638c4170afe190c30845ab8c8616aa0ffc29503fd31be30885fd8c8617f230bc55d0c2e105a636cb0b074e2c6a635c5c518cf193c32641ff84d608c40f382c518ce07fa634c6430b71319e2dc86430b8d319621f846498c70474102858118c318d42dd4c5f850e082a62ec1050191316e128810498b318742d24c578bca17d22cac0810b2a18b631685648a9317542a485e3062d315629684d48b7b193c2de42f385aa0bca295c53f0a55314e321857e98a30b1431186250b9518ee316863a984f309c6144c4f985616822b8c61d0ae1176e2ed82ec989b0c6c625cc270301312602881a5030116a62ee81810aab15542d44c478b4e1546005854f8aa2153a60fcc1f05d9166e2cd82f10aaa17722b1c6390ac5164e2c981608bb7176c3068598988b0dfc621c2f11883175431c85f28bcb18b42f24c3f84360e9461b4c3d83da16bc1be45f98c1a17e261dc61d0bed30e60d3817c986f0dfc0f785af8bf218342da45938b2615242d781ee986b07e40f64c338c3a16ca618c00b0bca30be316854a985b027c0474c2b982a0572614c0550631309e2d385e78c1a179a612c34718470c6c610c2f1183f306c2f14c1d8b4e060260dc6390ba9168e31685a29833058460bc5a1182b18e42c94c13868e0bc2608c02f02c1) (ReplayFast.packedGroup 6 0x37be0d289c09bdb096408b4deb823e04426f4c24d0415379e1f083229bcb109c48f4de3834a31622c9c1a50b25378628985029827109c4e84b61884e2d8218bc40509a90bae16b800c800b0d1c1758c1305ba001418b4c658a2631926e1c2e305c2370a6efc433084e29aa6edc51308c1370e017837b18820bba6c6c4931b8511162228d8c9bb310cc6ef4bcf9bb600b41d38dd9199d0cde5df8bcf066e263a6efc427160927b61ea834713d937760f0848a9bb70b8c17085969bb30b7c6cb4dd78b0a04ba6eac433084e2ba26e9c04b008e37460ef81749b77109c6dd4dcf886637362138b229b97109c5924dc98866371e2138ac29b8b109c56b4dc38a2612e25b3c42716cd0b9618982e49643109c5904dc1884e26f26dfc427161d36f61cd84b89b7710ac58e4db9835206020cec05504ba06726dbc3d504ba31326dac055063536ce04f890e9b63086410e8b6c9b1701446c5492784ba249a4e3c05500a6271a6d7c52b1b5b04bc2afc55f0cb13286015821919412c260fd8b089b17009c6c54d638466358a6d5c18b02f936a616681029b4f22941624da5876e0d7417c4da3859606626d0c3b706b60be26c5c5511b15367e04f806e86ab0d54699cd33064536760b5815c9b370924275460d869218326ccc25d0301365e01685d518e1307e60f83169b2b005c4bb4d91803636426c9c52d0a11005e00c80171445364600f896a8b2f31c462085968c93029c02246038c06192266dc02119b5363e010801f143d36361f383229b17169c4634c4398860dea6c4c26f0afd361e17e891e9b0b0e941774d8395d205ac55d42ed804a0bfc1764d79805a35e26c0c103008935fe0ea82d29afb004c00e88f69af70e9c01682f09af30e9c621859698e30e9c6384d7783ba078c0384c45815201b24f6c3a7005a31124d0c27f0415221e202832290db0ad423e485d8a5a140a42dc88710da035442d484f909e21d4069885c909f037c06b884e87430e841c1499d933a26840fb89ec9aeb048c1694195832a064c169499d83f207f44ce4d3f8a5a13422cbc0b31a7d13660b4802b0442057c2cb84d882ff01540bf4d6983ae06ca2fbc5f706f932ee0a08cba9a9b02d46a64d6187963582648c141192112160a184848c630504318423f828608fa040c051010116e609e85b8860b05041824553852a154a6b1c1431ac530860298c208adb09f42b6456f839e15ba66fc1c31ad115ee02a857a8abb15042ae44dd879e13720bcc3fb19bd05de0bc82d102ed351e2218d469a830f3c6a04d15848e345262ac49518a9347624a8d1c9ae700bc0ae4d7184aa13aa6b7c2550205351616582d1044d15be1ba809b0ade35126b6c1d1036535ae0a0823b0b8d154e13582310aa535a623684829acf074c6b2c2b10365137612084dc9ac709b40e385d09ac302ec07b83950bfa15d2648c3cf048232426afc3fb0a2112160e7837509093576248843c9a8b073c2404d0188ae108211fc23f1a89321e1d28d008c6309041e78c8689bf18c426f4d458066072c6a280f69ab717346acc5ff075932ee0698235199204ba517ccbb145e0e3c57d4cbb871a0e4451148c780a232ea449c24d018a041a448c8c7112605a444848c782ce05b44634d578522030c09243358032008419a48c391a207e44614d55809602a26a9c02f0015354614781d1032d020604081809a9f10fc24985130a0d35362d885f503da0df40f88389019d352e0cd87569a930c3c179432187fe0c826a3c52d08ed16be1d382190b5d30de1d38219186d15f608d812b0b0a15f26a2c577191d350e153812c99bf09f4286419d99be07ba0cdc19b059e0672194c077054604ba193c327065217326a0c24109b534fe1d3837a9a7b01fc31685d705d927a64f48bb39a7a0d2c1a68bb29a7b2ef41a48bb89a77127c54f49e993d6279c1a389e89a73075404380a69a6f11dc23e8d3583ae123a699c3fd05f134c6123822698af0f5462b4bb5976a0bfc5d74d2f87aa0dfa696c3d5187d34ae1ff8405070d17262e4816e9a530cec2314d27881a103c23e4d2583b20a041694d239a3e12341b181e31a4310340454d1f88ea075c2464d1d8a5a133a68dc54f02bd346623b808708f1345e12984ea9a2b038c0814d1383921202688c28f08ba1472687c255020d083e039806f03b602a2106c20f059a0832686c02905d916e615385b89a170a9c2944d0998ce14a2683c10d0a0918ee20d841f0a06043c2824593843200ac2c944f78c76168c0bf845509ed341608f80729a07014403f4567823e033a040c567010115ae01a856a9a03086c2cd4c4b80aa312c67b4cff82d2057267ec1750091313602a8c4c987b02d461e443d887a108267dc73f0e8a11ac38d4cf98f1611a43c24cf780aa0c5a67ac585025511063118654866f110419b831e99e701340be4cf1849213a2677c1d70915126624c83e5070933b62ea82ec99d70ac4674c2470451339e0ea80aa88930d1c2244ce584e2143432085c699c7311c0bf4cd187ca33424d4c2211351338616c800c996f0a1c0e882d28c3b0e3451e45978c3a165a63ec3a5198518860578023196d11c6635852888a7060c63e444b88f6078c047444980aa112c224845308e205f42aa862099bf30cc2a6401199be00540088a2299bf245c00f88f099bb0a2c28f45b382fe16cc0f6422d8f82)) (q (ReplayFast.packedGroup 6 0x27bc4e289ad13ee02c40108ca0963b06dc20d83fd0812101c509c47703ae06cc2b1c2ab022d04ee0db841b16d6103c09d8d6908ed15562aa813316d515565e3822b163a2ab203fc349033e00bc56c805507a210042018c4d0636207452b87030532178c2f4853f0a5608ac2b18c150aaa19643de807f1ae6358c463486d95b2107c20d8ba5034a069c4f78a0d08fa349c2998407080221b45098387135a097450283d5186d2e9620f841b0ef60d241a38a0d08fa14cc203840114260e1c3c183d514092e562af852a96d7106c0748a5701da11f412382b504512c7610c87bc95b32b7c2148ba490db106c07480ed14ae091c049822910da283252bc0e919d603b24b9ca87005e2a445388093011a067c4e78a1b1b6625ca524c43115690e1620f838307fa0e12523c41f07620be41ff8386947b29c4511c4291561286e0b380130a9d273e0c48019188e33ca4acc0bf017a1a0a412c83f104a128c3d7480b883e0834126880a91eb0c2447a83389293287c51188f114560c0c0b5872a91fb1cfc3a084350e5523d620d83531a65235609b8113012604441f182ab119f0a141334393945e2bcc58c83931451046e649811a918b111c0c7832f1a9523061408196917f00f40b948bd917a07dc0fe8bca917b295c0fc8a4691630a3c22d81dd03310d3e1b28313069d229e0e881b483db02d40f6403b82ce004c01d48a398462c7244ccdc71579225e13f8dfe865725dc195897890ef21dc56c489588562b4226fc16909bd224636a82db0d9d223e0218172911b017402f875690f3059c393487788662e5243ac4ed04cd21ce50d8a3d04322922438c92f12b6086c4a3486f851a2244458816b111d21ae09880e890d3044c141826690cf03e4074486590ca245449181fb11e12196432894903fa23d2432c1f903ee23f2431c959123e07e44a3485f892a110c6c947e5804e0694040459785fe165a3f1c7e30fca1082424c0530692175601485d51a19211e0748247020d21161ee8386901b154460e4713834a1d22383c0b910bd15ce2b9812e8a9f00bc2a78d728e03144c25a46f9891a118a35dc6bb18911bbe1a38c1e82bb059c0ae46e78dce223406a88768dcf035c06988788d77305c6624695892a2032348c9cf13a60d1c4e64689891a35742474685849a0304081464d8462079c101448389e2149c326850c8883030c081441586260fac2e583518c0a0f62161c2e906a10b060eb8d64857b105416182bd08d2120c2208528851b0b04146813f027a1ae435d42c18dce04fc0a0828d0d061a12146c2c105661a241468131044d0a3614686ef119a050434882cf0506359434a469185821a2414686ef056623340a0810905a61a7c34881d503a60112344c28d0dde1a2416088cd05a209143248109008a020c0a086958d3e1a46348869500190a36377868905820acc14688cf05a2065a377c2c10dcf0acc373468985820acc34486e7848e229a344c14102861a2404f865d0cb60032344c2c105661a240508d75119a0b0434480a10212019415981410d3e1b9c00681b30d211b9e63d86958d1e05ec34946918d2205ec34a469f8d3e1a84006468985820acc46681410286235402288451ace211c0bd81091091143e1468196858304f40a082c10d121a1c00642c1912e0b04061811f16d6091c07c88cd0e02143c08b85bd8552089a287c3e10675104e1588d7e85831bbc64a82c10dde04f4092828d0dd50bce0ed81968583091c5ad8897007e00f437780e5048e233409e841305060b04438887510de05ec4358d3910e60bcc37c44138dde0492160c13d05821c44389800c85830a0c09e88d905060b1c44a841305820af40bd86e70a1e18fc2de825f0e0e051445188bf118a07ec21f88c10452124c25a84c90a091c1e09e886510c621a469c82f310ce1be61748899031222f2373c13d04ba22d40a286e50dce0032301c6030a191bbe44b82470e0e31f409188cd027a028464082d3056231fc37c817b0ddd31fe09e88cd001a23640bd86ec98fb04f43754707828604f4032870696d704f4375889716ab0a340ed8065032d225e0a1813d0e0f19845aa4701827a00fc44b86fd0e0e0b6c37f870100191c1e383870500191bf637d86fd0019225e44b8189117122560c5818d11291bae37486eb0019236637b86f90019235e0328c9a91ab011412288ce8d0b1a1400648ab80ce0cf2454c2b3114f038c113438d871a2354454839311b10e361c688a70722235a1c6c38d071e22aa35dc6bb00192d6e144820896ab198c00648cf851a0b4c0ec81db008923364668427119d28de151812c90b7090c63f462b834e05720a8c15103d913163158c15183600bc1d2821b098a31f2427c84f10b5031606281028c3b18745aa8b5b072228d230ecb6b0c3a28da5b5c393071e2daa705c24d01cd382613582390b89381e158885d83ae0b4a406c44310b9202e259828b0411113e4068d4b089e202a027c04f065a0c62702c2b30451380e20583229c0309542744b3996722ae26ffc267055a044a59cc433167137f608f81129bf7101c2844df98f2a1e7417487a29bef04442018114972f2e5c0d58b389beb06940d58b86979f02cc5e74df3823e311265dc29f19751836029860c9ac30fd46b044858a8a12122dcc53f0b7115b62a0856c802f006c00b4cdf86d2337a6f8c09f0091) (q (ReplayFast.packedGroup 6 0xba439986e70eb5204639c87610dcf00e40a289008dc30ef406a88210dcd035606a87c101a61c222e4c0e705ea1a6c35186a70d561abc354868705b60ba406f8aa28b530bd407383bd022617242d484ff04cd172617a80e7077a20443738821109e035437085c881ab035406b86f490432a8c552830312111b9e1de86e70e561fb40e18a6502ce2422408c2f5077a37e436a86830dbe2524373872b0fda070c400c16711dd1ffe0f38a168dbf1b8417487330ffe1b7c40846e18e72207c40286df80720b6c6b046d58d961b6417486d08d0702f405c86d48b931b2c44886d512b2292a2d4c69b0d2e1a9c35586af0d0e1a7c34183f112b20a7c06f857d84de15f22bfc073061d0fbe3d386f109e61e42101c7cd0f5e1ad441a87110fbe1b841f7829f01a609bc05c857c80e7094c1278255009601cc255820306110d5602b8197024a1a3c03186828407011416682d10592291c1cd80c9083e106c10183fd0812101c2818c8a84070be41ae80a711ae019c68241c394f22a1c1d28a7c80e7095412980450062138424d841f049e092411782cd05a20b2425c8385019a070c1aa809f18f616a403982030afe1e343b7871f02b216065ab8429157915fe02280310afe1a6c2e487228aff0f2c2bc80bd149e086c52145798d16056434943cb957a28d40fb8b3e80e7015c24d811907ea01cc0cc851304ce0f2c05f8275023a15fc2c0869b0d3e318432643cb8d2e36243c84203808a126c20d82030f1a1dbc34b871f0d8a05640328b390e9605ec3c882670212319427e80e70de2123c23c87b101a61eac2358a828407011401886df0e461a2c38d86bd02820f2c05e829d00ca03dc38b85750af209cc0de8c69058a080c452821b11591b7e2e4869b0d061a4c0ac80650d1e051450f838f158117260a083cb017a03dc2ba857918d2172413986df0fae056451981f5143d172610281450dbe06fc2e487d78e9a019436346df8e92019436145c982b20a746d345a980ae033402280310f7e1e7c39a86ab10021dfc0a081bf02b20a742d486d500ca1d740a28273116617222d4c27501720fe408e88a518a635aa1aac25504a6012c022824f0612033420f84b9059a0b44053812506ba23520e1c04b008a0b440e180a708360c241aa833a8387107c25c804b008a00c424d822f059a0b2402b806900ce027c63d88f508b2144c13381c30e6a1a2c38f87170d7a09cc2bf41c38fae16a436186c70d821b1436f86830d92070c0a28959108916a61fa88210afe16a2410c26f04f209d444147d78efe1efc3cf875d10421aac36a87d7038602e40a288458a8a05040ff45a98d2e1a3c4ac81450c21169620480e70779096e12d825d0abf04ac2af85268b4315140e685c481fb128c11e84da81030304104403b80760ffc2068405010203f40764081810228f207ec22b01d2091c11482a9022d03ee1548ce8810300ec202840d07fe0d0c56c80d1005608ac07e85a10b4a03ec4f78bbb022e0d6c12c81b701021e0406f87708b4b06940d389fd06b628322d0c0fd01a208ac20f803b080a0ffc1c3840d15b2168410c80fb0f8206941d38a048b4303f420f803b080a0ffc1c3840d06862b6402a89ef022e2f1c0d282590b5235ea07ec41f007610141ff8387081a0d0c56c805506c203f42d08117178e2f4412c8d7b034e16a22d0c0fd00760d84068822b083e10141ff8387081a2b6410c80fb0f82069c1d38c0881fb00ec1b0835d081a0ffc56c8bbb17f2069c07d403b80fe04dc07e803b05f201fc56c8055083e024c52b85a1154e25cc05a88451559168601d807f0126295c115819f01fa01d456c80550162086437a8c590532096412e812d0b1a195c29387cf0ac3100408b40fd80760be403f8ad900aa2bb45dd856101fa096409b808d0126295c55081170b4202cc1ee8bc68b4300bc4e78a1b131e027c4a545618836067c0d380931a4e2f4207ec03b05f22eec0178aed00fe2b6402a81810b4230546b98c1102c6059c108894b01fa327455040fd95b201540c085a118362bb420f80fd108a2f1a07ec0b318e2273c17d8df1131d00ee03f8ad900aa0ff42048093033e00ec01580fb15da045c12c81810b42305467f8bcc81f72b6402a80b1043237b462c403b80fe1024049819f011a075420383fd15b2015420f841b10da1424281825905560a140c082d30b42169c2d28561182a17e46198a3d07720ed401d821118222eec5fa80b503dd00ee04a840907460ee41da80e701fa03bc07d824d04aa255401d8aed177627144a5495596362fd44aa89c582ce35ca01dc41f0c5e07b41c484b7145e2194011803a90db10241fe8783822e04ee155886880ff106c09d83fd0812101c03f8a13036d01fe09d840700fe2b6420d847d10da27f44f78a0d0772069c3c1486d883604ec203847d00fe2b640d2877b06962fe45e883b90f0728f4115855584321dc209dc07f15b2107c20d82f913fa069409d877b06962fe423e853308022fec1c3878307aa2fd209dcad900fe0be44fe81a5004e2eec5858055083606dc63d813b04562a9c0588219139e1f044ca85550802100c23b86f503ae03540d9869b055637ac081455597762b6402a841f08360e1c3e28bf507aa31645fd82590a66142203fc41f10da067c0db8467163a04ec4e2834900fe204c1c38555074e28f24e2cad900aa) (ReplayFast.packedGroup 6 0xc3e187824f04a61c7c039824904aa219426380cd07660e62279c665008a1ccc345872301ce1b9404680d300f22382263c68b01d62114480890703f2243224cc21b090b2a541d28a98861f01cc27182550492094c039824f0e3e0c3c018868b0e460b3416882c9097612141db84c708120c343a286e50e560a8406980350cca02a403a8093025e06d42c684670cae14aa242c41f09aa0c5e2978401081e322a187c41f08160c5c345872308161034202874501ce035439c84c301572a8453881f9156901ce20f841b04a6092412a82cd05921384055830f0a4201cc391868b07fe1034202873d070e039c37280d50e72130c5488aa1155a096c1bc87270e6a099c2558502882b19941f7c0350e5501ce055807309c2094c124825505a20fba1fbc21d043224d21f7c40d080a039c1f7869b0d0e1abc06f83ca87df101420680d507960d6c01985c90cde0c341ae80a886b70d6c48543cb839621c41adc90102d2240a0e5c0f7039629741aac16d14fd072e0b381ca861f02ac03984e104a6092412a830f083e102c1ff840d080a1adc3e780e7070e03544198355061a070c3fd80390406086c4874355881a1c5416882c906b60d740da80a90f161a040ac807700662392187c40b0e89072e0b5821b164503de6c1816702da2d1a055c07309c2094c127824904aa0b3416880ab01ee1a6c34b868b0cb61aa41b581cb0d4e0f2c347819700d60324187835507b700dc35143cb84aa03dc055865b04a61a2c127869704921a6c03984e1028a0c3c17a86a3006e22cc47743558796080a14aca1f02d628aa0e5c2550cb6094c345824f0d2e092434d8073093608bc16682d105920c940e584ab019a1aac1aa82950d1e01c40a2812512b225aa14ac1991162111c28986b104ce1a7c0f3829504d6080c242816d1b05072e32d81cb028608bc16682d10d6a150413b83f707b61a3c0cc8197088e015c28886470c96156c2e8809b053a01d463d869287b70c9420d8183028a018422a807108ca25fa07bc57f01ed0f2e1e5821b07de24921e5c91103ee23ca0ffc169122903de17a80ab00e61384129824f049203dc0ff83db07961c8c3328035060a21c420a81f707de23ca20ac94105fa250a1f7c1f7043623fa1edc78d0e3e08141ed830507ca24dc49743e582d224ac17e892c879708141ed830503ee23ec1bbc16911e50c1648c8d87122d07fe0398253049e09243db872b0f2a08140ff87d103ce080e448891483ff093c3ca82530e5601cc16682d10592099c0ff84ab0a261fa40cc881083ff13b43ca849b083e12e43fb839b04ee0ddc1f287f107da180c1eb40f785ea0504055807309c2126c129824f0492095411782cd05a20b2405b80cd01920e5c25580f7040a0c143db87950fce1fdc338854106d6072c0ff87d1023e04240cb80e7077a080a0ffc8a503fd0c1606482f5060a107c20d811f032e220c1f18506860b032417a8267023e1114084810d09da065c19d80e70dc210541de80d50dcd03de0a087230e3e1ccc39587430cca0f341b3854104ee00d407b85750aee31a42e6864d07da1c9c086873c840b00cc01c867084070bd410182050f2a37e4182420585ea08143db87530fda19c40a280d700662402102c3cd007203dc2ba8c69060a20040a2827304090c1601c8919125a05a4182420385ea0f2a055c073049e095416880ab04050f2e38f872b108a1b9c41040ab8192047c055420380e6107c20d8253049e092412a82cd05920f2c43682f504061a8c34d86970d160e1425583db03ce1a7c1338cd107ba22b21edc8ef11ea2242101c0730796094c127824904aa08bc16682d1059212640cc819700ca015c03483db04ce080c25583848407111c43682f50936106c22f8c9900ea080c1fe840301d603541f784f30f2a37e441a44f38c2202e43e687ff0fbd0fbe17a86cb0daa20d2101c41f070e102410183ef09e602e42b644f38d921b7427986b887b7107c20d851308be12341ed85330a0512661e5807310da0bd4270841f0836094c1278249059a0b244418cd107ca126425588ad880e140a20ac1410f3a1e541b383cd0f4e1ebc2a084150f31220e13388ad0f1a1c7c3c887950072220c448892702d224de10d895a924f2ce412e8936915b22b4391872b0e4e079c484c8f51282250c17e894691eb2ed41808303175523be48a8ae306022ba2456c8ad0e9e1ed43e8814500722454459c92504362442456c8ad0b9200e40f38753028a360a456c883028a1d34452c1e7112324a40b489469107244c493891490db291c186484f8e3605143a443cb80e60b44054813707951b7e10c821b1439172639180390f6d0f2e03983cb05920b4405580a9049e019c04981b50b921004089461187f602e430884291431172620f841b1a6e346422c8dbc8b530ff408943cb80e6138424d841f04a6093c1248255045e0b34164857f05ea0e6c25c85a9081203ac2e4869b0d2e1a8c35386ab0d5e1aa416d82e907962a8c10c8baa8b930bd407586df106a17243ca48359042211401c89190852254a36fc2f51bf2172436f86d5024a01943738801106a211639180d70e7120d601c81451bca245a400c75b05d21d822e4c7b70e561fb43f480d7038602f440089488b530bd407383bd0b52049403285c901aa1b846fc86e70e561fa4408c753017a05144a446e79022)))) (q (q (ReplayFast.packedGroup 6 0xb1464787170b86167409783af02de01e465240998a7e21540f182cf0376034445882a510a234540838031051a022c04c82390e2e214c13981450b9617442ce865902de14ac0d381ab1361214e37483290cd11c5e11c853f0b0a1634704865710da149c43a874e813307840f182cf03761c5c42986650dca162c03b855b0132015c02e81250d792156247851705a5214e0f181e10cca0ca43724851826603a2426c0731ade089c6a286970d6e1a3c14982b1056612340ba853f04e61a4c34384670d1606f409e852b047231aa383c07309d11b7e36f8a168d13106c69b84888c3b1874182830305fe2c1230ec91715ea05ac55e40bf828a23c405f8861017a213205fc0bf0e0d0dde47d837711e117361b683f10b99172e29f82a5191d08ee03083f106da08ec30488590bd614fc2e544718a7e11c22f6c14110a62154428885705b60ba446945cf83c2141a28cc4ab09c5141e1298174866714fc15285ce8323050c1f8837100c2141c19983bf111609cc0c8433380c20dc40a184170c2e156c2f6886d01360ccc442807500f60c441b188888a0f0fc41e384170bda1822254c1a70356269a24ac4910a0e24c2248c16702d2255a21ecb2115f510862548421092a10f2210c4a90842124428d82cd09d513961c988bd02d2187222bca2914aa07e452244218842340424782cf0a311086254868908420b3c22b851c8953220427284a9087b108422b848f09120b3c221843c91030b442478457084212a4271487f8a7e0a6c6848e0890fb21f41f583f1110121f643f83e910f910f628d851d095210f2256c24f095a082a44ac2a70a4d21de43b842d11290bf617e872a920f124c21f8de091ff02cc4f648f389a623be20384d091bb03e4073431787ba0c5a46dc3a506f50b062218d47058211f2459c2a905660442452c30f056e0442448c11f019116ce12e85b2910716fc12f48718c3a059c1c9486d838a09cc162485b846a035c07948458556349241ac27f10b5208616382cf036520460288db89003332c1a68ca71a191f7e1218229058e082a111c0730446134a3ebc30900951eee16782d104151d0e20582f88dfb02cc64f46e782f62b5a370c1e1048a0b4a36ec52d088611e236ac54105323392365c03f02090b0e1b382c28d9301f42378dae8d6b09440b940f18dbe03c450a46b188be3544231465b850a0b4a02fc05f0172236a323ccf700aa30c2313c27d1abd17361e382db18dd171e25584ea86bb0d7418545ab853204b21aec35d1a9115d625e85268ad712ac27343c981a608d407a40fd879203f2288c3791ab513e612a810488ff095427343db8986149a1d9c36f090108ee05e8373047615aa0c8c1450b8e16ac0c84317892e0ecc1c3430f84fe0aac169420580aa3062101c01500362372041c4f9030214840cf8c9680e7092420f80730106102c20284d509c505c610283db0cb503c610e8c74810714441878083040605c4039824f0492095434f85cd06b60bd410c84c7125a1a5c6fc80d308121bc2041c1710a220c3c039841f04a6093c1248255059a0b4402284e309760c5c23f848f091a119c29c8c9709aa31ec04183b300ea027c0cb8575045e03c4308814101a6189a308c6b70d1e1a1c29f82a10a5609cc0e2813d18d503c603a822f0c22050407886278e2a1ba429f82a10c4d03c614f812f0b1216342bb865701e214ac05b80bd073a209a2bac6970f621bc4150852b01a636b218bc69f059a0b44164864d0aea06d405383170d2e1e743d5876f08da056454180d301ae1bc420487a2862f19340da86b1062e191c0ac8b39035227240fc89d48c8f106c3c2884f0ef611a40cc80690f16117c297851a862f0c5c561842515910c5e0ac86470f0a11a418b878a8d6318a45638aeb043229ba314c59f02d230340fc8bc88b3f167c5ba41718a220c3c0398253049e092412a82d105921a6c3c687bd028205c4263804509c618a43e4864d036a1dc42368b75158e167e0fc8b4a82e30954124869b02821ef4127878d0a220c3c0398253045e0b3416882c90b3e011427186290f9219340da877102e205a42ba846d1bde2b6a2bac2d1059219340da841f0aea024c20784d48c9b106c29c84768c5312ec11782cd05a2123c24684670a72325c3e78c7b010614fc04f86f5032e0a9c3a686278a5609cc0e28c6a8b3f0924127878d0a220c3c039886302d2109449145838c9a335c48743f9839a07143b241718f1a1f243b881cd19be189c31485830b3e05c40a2874d032e01a402b87d70f7609d405c83f902391a9e3bd881508d62072351c07d0d211a7e073840901d519361fb82211295191e3de81590ef515e62bc869a8a230c3c039825500621444323865b006e173435146478a2200c41878073040a1736271830d0b930edc17c451185a200c40548511026e11fc039841b05a20b2404981b508ee14e4271451185a200c40548075061e01cc129824904aa138c28884bb0c2200e42e487f3091e12342e68c9708ce1fec04182a10a56180c37e461180ea0b4434d86b1091a173423386b7026e0a8429586870c07195c2c68d428b9b0b44164840f012615fe23981b48aeb106c16882c9080e102423b81b5012514462718da50619141e5b7816d158d131e494893303f22442187c07309c60b34164831704aa094c187804b0492107c26a83b70611) (q (ReplayFast.packedGroup 6 0xfc40ff420185b210542ce84e5071a0f1c398887d0e8e1c941b681ff85420ca207bc42101320b5c19582d90a2e0c9c2e788b105aa0c240c880f70092078c247851303fe2ebc57a8b9317da09743a88793028a1ca20ffc4210b9e026416a830901ee01240f1823f09d2123429c88550832080415883b681ef08fc274809905ae0cac16c8517064e106407b841d05aa07fc1ab821109920e2c21484c706090e2e4a78af517c22e4c5ef8bd70026009405a80550aa216d43198bed07c614221abc09901ee07fc16b832b05b2145c19385cf11620b54100894f16ae2bd45f08b9317be2f5c0b380b500aa286c394817b0e3108fe210809905ae0cac16c8517064e173c07b819105aa095412484e106ae1f5c066838b047e080425681f71499108604c82d706560b6428b83270b9e0b5418481911ae213ac3eb80cd0492108410087a10e4221c44a7451789560e62193c5cf01ee026416a8309032222c422d851906ae13ac19381e3009218721abc25504920d5a193c48f0a26145c2468099032203dc2e788b10a32106427488550a720c9c70383b6864f173c04c819105b2107416b823f040213545878b15164a0ff41ea83268a33116c28c81450f420b6c3cd45198ebe0b6c3ac445b8e6e0b6c39842018132064407b82d50612116c1ab8e01098e0c1402481e3091a14e410044c785aa0c041818aee86af0b543eb861d06ae1c8222dc099083a106428c845b022e103c2048d270aad116e04c819101ee14642e18df718a2116c20084c68b87107420c85a50a120ffc1fe847d0aaf13542ab45a58a5e14cc2abc4e905a2123228cc0f7013206440eb8d35091a116c23984c785aa080470085190fae03341c584ad0b3a170c0b683e487170b6416a85a48403107410043278f521f6c0f387c6847f026407b82d5061210740ff87d7009209546b88e0103c6123442a853b040313542048c8283ff0b5448440f781320b5418481910fa61e5c11f87b903ce08046b88d170fae1cb407b886303fe131a100c09905aa0c240c887970fa608fc3dc81e704d612ac3f585cf09360b5418487970f7208c416c841d08320b5c39680f70aae123c22c845b0fc61d540a28ae1116a08045738ae5116e0e2c63083268aaf1cb40eb81e30eee01240ac8928847f026416a830903221e5c3e9826b049233c427585c70992132c3f587fd0fde0a6c1df85cf0e5a08fc2ab81dd03ae078c3aa8777009205140bd86e7157205ac4894557813206443cb85cf0e5a08e426487fd093612ec124848f091a215422d8467044a1d542958d6f028a194405b8556847f0b54184872d0ffa14fc20c86a5017a08fc33981e3091a355442a81b10b970d8423e45c381d61cec394868d0e4a02f406b87fe86af0b5430e830506ae1a322cec2d50ebe02ec39b44ad8d321c8401c87a505aa03ac3c780d707ca242a210c04b05aa219420a88f506ae1a740f386a0882b0b643f584e50e590d5e16a88f500721ca40f3872480bf012c36b87eb0d5a200c3d087370cf600e402f43298a7e183a04cc09903230a2c2564099884201cc20f809909d2171c06680cf082a064420488a909a9064603984e90b8e033c20a84eb093602dc20d81911b420c24194879f0f621e54378853f027a17343cc845906720d5c69b432980e613a46d084150522171c27583090b3a347c20283ff06ae0ca4195c45906710ca620f84d508ce0a4425d807302de22c42e1848f0a3a078c6a28d7709da012406885cb065217ac30886090ec6201c33f832b0fe118463f480bb0eb90ca632885870a461c543c583290d0118261f485eb0c0a0f5c1bc8761100a1fb433e832b828a018419586088b971d1439a873910fa1cf4372871b054a0de42c745c380e6121c64081168b3b107c3448c97090e381c42a84d50556320a0c8c0cf082a0a4425d816f1162107c2468489059606ec0eb81e3088e11642898267022e0ffc1fe82f909aa0c2411380d10af206443a287330dca13cc38d45798f621e7437884f30edd064602482f9083e106c11c85630c3a1d4c3fd87e90ce21f8c3ba853f054a06422b1c84f028a1ba43b5875b09e70a8c3644415852214bc200840f0a7a322a04cc421013201cc274852f0a721004207853d091a0b3c64540bb828a187204cc4210132107c38380bb09aa03bc03984eb082a21446a24415883e135420d848d10aa0ac415483b7856611f4146c3ff022d02ee03984eb080a10241fe8689120e145c146848d10aa158c64b40b9817202ec3cf42c581de1054279428d8596322a04cc4210e0e0a346b88d6f07760262146c4210e0e01cc0b788b10d2e1a3c3458145058a075c0f1828d008a1a2c20f84d50af224440b883b706190b16210869700e605bc34582390e0e12ec458841f091a119c162859d09aa1a6c20486108b3b12ec42642c588421a7c3838073051b132c04c84ea82df07840ba4099883e1c1c26a84bb116201cc255884d01a2089442a81e303ae026433687a30f3e1ec434b876f077e345415286f106521b242c4879d0bfe0ffc1d683790f4d026642a81d703c2078c0dd80d1116202643b587450f161a0435b8273028a08e40a18d1501161c54151832900ee161444d85c4813314fc42a81e103c60b3c0dd80d1042222c404c884f0e921e0438d877f0cd61a4c13983bf0472050c68a81070dda00c402482a705f6) (ReplayFast.packedGroup 6 0x50c26e8c7300e6107c26a84bb09da0a54158822701a20c7415e84e30996209a18ec2b1044e034420f841b09da0ffc28482850826381c265883d06ea1a0215ec41f09aa31cc03982950562089c068813d09ba12ec20d84ed057a14241428e07099620cc41b883d077e0fa42a28510857b0ffc0a1429598e6137403982950a2a13aa14ac14309ba31cc039841f09aa12ec276831d052a139427f82a9044e0b4c08980d101d206ec15e84cb106e1e2c3a282a30dc2077c095883d01161a042c3858b06c601dc1ba86050ab60c4404d83d900ae0fa46ab882689cb050c20f841b09e50a560a18c730836107c26a8073052a034411382a909e50a5663984dd02860c740c88073083e135425d841b09da0af414a8075011600cc27284f387fe1422272c13d05520b4c0ed84cb02521ec43c5883d0ed6163411c82a30a8a21b218ec0330db90af60a184dd18e601cc20f84d50976106c27682e7148e0ffc28482a9044e044c07484cb10661e2c151812b0b1217fc1d783bf104e12ac061839c852b31cc26e814300660d8c14a813d028631cc26e8191097613b418e811309961ec43c5883d04720a8c2a2812b0b1a21b43b5845d00d6066a0a1c41118e613740c8841f09aa12ec20d84ed09fe050c14982cb056211f404982bd11b21c5438186f10dda11bc16086e5037e21fc466889f034a2322160c07302e90af60398175027a106c23e8191057a1f8440e87b10e8a1e2c0df807d058238242c285aa8583052c44d42bd827a14fc44a865718ce163415e84e100fa11bc16089c113a627ac3c8872703ea05940f985c489c31dbc38d8517039a07143c288b10e910b0603e85aa857b1f543ce87330ef606fc704414389ba13fc639819100e6107c26a84bb09da089c06884e1028604f415e84e50a7e0a9c44a865718ce16340978075058206dc20c857905220b4c0dd851709e61f5470487328a2f1dcc704871a89cb12ec3f0881d0f621b8c3a2829904d60a4411c84e51162381c3b5878b0126158c03e817b1361139640e813d1a8e20f42d08585025e01d403e81b70f150af60a184dd18e601cc20f84d509da13943f0881d0dc60a4416986e103b2074c6a384c70ed61e2c049807d0579139620f84d500e6089c06884bb0995050e63984dd032201cc20f84d5097613b446c87150d721c0c378829b0522149c1698c6702861b9437081d903a6077c6a386e90126131c376866100f60af60bd89e2828706ec29f829b1c12050c43782bd0cc2078c38644e380e6171a270c4dd09fe046408844dd8836107c1f1850289970a9c2af445588a2115441d44c78d4e12b667c846f08da20f21f8c1c508e10c9e27d84fd022d0c8630e832102da059c5ab4321860a253a14ac41b06420d8a127cd8d064e0a5424985130966093c14383f087cb0ae41558504860b0f94182449782b211b44e9448f827a050c4254487855208a214ac5131b1a124c259824f052a13a222dc8e511d605a4471437782e20d6a14ac513087e36341938287092612cc127829508b60b4c29882650a090a561ef852f120d01c61bb80710529118603b8a0688b7144c21f845f064e064c19d4421824e0e8c06a80df0d35106637186c309e61b4220acdad0a490fc621f85130926077465982d30a0a14d424643b789aa13a21c6c3a904421f021c5ca93084e2a6a1b9c43315450dc65b6807f17f90db6603842717c50d5e581842917e50cce534842915550cae5538aa9069226b2194c27f04110c9e21f851308c2124c25983e30b4a241a124c4dd079e18dc079423f85fe330a11dc961031a26fa100c497070d031612680c483ff009417f834719d907ee53f842714ed057e6c78cd3157903de0d288c7004e313a05fc11f00d902ee10d815e8133144c19e407182ce05b451c405f963207ec5734039869236da01ac2630a0900ce07b828501320b5c195819111620b6416a83090b9e145c05d851b093607fc0248071017e08040668c9500be00cc01a823b19e100d601c87210cce1c9434686bf046200d46b0423b81ee0a1405d851b09c202640c882d90a2e07fc16a8309116214742e780490402033416b832b00e2325402f8033078e02fc22384c909960aa442a81bb090e348c01c87210e621c642f6823b0ccd00e616a861d00720f944a74039806e00e432e420184aa08fc70040bf80920a1428d82d90a2e080427080bf047f13e408383bb019e0424076822504cd02fe038804905aa02fa100c07100920b6428b82d51c0202fe0668c950066116c28c861c8067033402487970eaa1cb433980bf00661a920ffc0f7050a02ec0ff84e90592099a0ffc1e3091a03dc14280bb0a36147404c841d09c214e442a82a9055613542028c968177026416c85170b9e0b5418480f705ae0cac0c888b1083213b42d284ff03fe144c69a848f091234dc69381bb05a2078c233840509d2012425d8201017616743f540bb8092107420c824901761d543f1872d0eee19cc3fe87ef04e608e40a18371077e0cca05dc3c7017608fc1b683730ced09261f883e9101102ee16a874701761db211fc53f0a4616e432b86630286185a100c7970f421e6c3d986f3078e0db41f885b883ff03dc27f85a501320b6428b85cf05aa0c2416b832b032222c42718d7109d612ec3eb80cd05a20924246846704021e5c3d0879b0f661e3c1c683c706da))) (q (ReplayFast.packedGroup 6 0x106c00080fb10260bc41b083ff0bae140c28483871052179402d808b0f02021c07e882b091622c4289876102ca051c55d81a7159d051e0a781470f461ce40f5c24b134105960a98aea81fb13b42358aeb170e2ef45e18d0b19ee19141e9865106de17ac19a408785a2076c0f181df090e1d8441587390f8211ac0a38159158d016e03a8087055619f445381b50ec2075c6a1805b1056162c2ad861a81f7050c06d88330686024c52b80dd84561f0425f87071059036e0a180db169e03cc07d80dd01da2a8406f80d50d5e13b44198895057a2eec32b858d0ca2181406c8aed1716350c6688075034a01445e3878118f604140b280fd05f6010c6cb814d0e71059606e80db028603b455080d501e603ec06f86af09da20cc44a86570b1a350c03a8b4f171606943c08c7b042a040c0db8467043e04f406280c30f46044436c8275196606ec23840fd8fda207c12d8bb1177e0b6c61040fb81b6050c06e80ed15421f046688bc7074e0af45dd40dd8286036c07984ed045603a41238229058e0a4c24380d1099604ac08887e10b0e02042df87b104d6097a06dc0f30286036c0f580dd027e096420f838309da08ac07d87cf0f7e1f0405888950cae16346a180fd074e0de43e282a5173a05945b240fd974605945b640dd81e613b40a180db03d6096410880ed147a037c41988950cae163410c8acb1672037420f838301fa0a7c09e8d43052a00845ae429580a202d42a6880d186606a40d1811d03d9096e276831107ce20a41f483d8847b00ec55441eb8836107c282814303d608f4589825b17fe144c2188c0284b710b4589423d828600ec0a180db159610c45bc824f085a2dca100c43317c507ae20d841f01eb0f9c28440db81e6050c20f841b09da03d406d850503d603b43e787c1112a195c32c8c670b1a2b643da8201084203143c6826b054e14fc09e8d4300ea08f4117825118f617440d184e0847b040c06181108403096c54841eb8836107c06d850907a2141407a838901e6050c276822b01a2295c0748247045215ac149813d099604ac419878b0fc221042c385890b0a150c1e185bf0ab217fc1d680b506fa17ec2db81eb04d608f42e2826109b606840fc8aca81b7050c06d813f840203b206dc25901ea03cc09e814309da08ac3e787c10a7e0a9c44a86570cb2163407d80db084203143c68d43027e2b640b2c0511bc504fe03a8b39159607cc0fa82650ba206ec0d181b30ee104760f981f508e103ee11584cb0f9d03d6079814304220a7c07680f51066037c5438213023a20cc09585870b1219042ac813f0936059425580fb1081059620f841b09da140c421810d02f21b8a09fca4914e1047620f841b0a0a1f840f382950f6103d627680f5099503ee1e184da81eb0864565843316b903ce0a184ed0e121c5407d822b0dea0a8426183db0ca615dc14d82c101e61a1c06a83c5046a216c07a8a8714e202dc0b381f70dca1bc4125832881e7050c38a80f30e0a03ec14d82c10e1213b411586f505420f6c32c84c30a7e107c20d80c50de208c40b28219027e2ce456588cb16ca07e40fa82a5023a17442818907037606141428cd482cb08ac37a8231115e2a1c53881f50ba22a440d0818502ca1bb437486e504a2211209fc70904561bd42618219074e2b2c09f81f703f203c41cb811c85831c2411586f509862a8415e8bbb074e334409f42bd969e0be401d8353177d0a6e38484ed0e2a050c07d822b0dea0a841ed8659098603cc382853f083e106c28288d90536035434380c50de209ac11881e711a22d3c5c58aed0ba206ec0c281650dd21b9445886b5007a1c340e78660854b0ffc17c429b91b208ac37a8aa103ce1bc414ac4b1041a031c08840fb81e61c1438a853f0e12050c20f841b09da034452b80ed01d21bb41088247054a121c282850911b215ac1e8870f097a0f0c2ba86530cb215642ff83ad01f62d3c5c581a702f62f443748241916211e207dc0b506fa17ec2db81eb047a09ac26d88c303f2174456581a115bd03ce38a87090286107c20d8389070603ec07985090e160de409f822b040332f4243413f8e1203b437a84c3178e03f65b68219155903ee38a87090286107c20d84ed0a0a1c4407d8073090e03b437a82a109860f6c32886530c8215dc07e849b094e268437840fd890e1bd438883bf0712107c08e84b904fe05e410486b9016e030442d868681f71c441c48709083e12cc387849d097a03f408e80fb01d904765e98b7904562ad410c86f481fb03a4343822b01aa2ad2079c41f07120e0c38483bf0e2a14fc0a184ed09fe236414d82010e1e12f42ba86510ca6195c62985fd0ab215dc07e86f1023a03a4343822b01aa35041208aad072203ca08ec28b0712202c12680b70182082c35c849b0a2604fc13783f50c2e04741ca805706620d0437f42018e2a1c240a1820109861bd41158e0101d108060c886f109fe23640a1820101da1bd40f38aa101aa380434342018e2a13fc46c81910de201cc0a1822b0452034452b80e9058e0b2c376847f0a260ffc0cc8b6b0e061ba4160846f02f61b942b18ada8287107c25d84d518e601cc0a182950e12080438283ff077e107c20d84ed0a121c2c15483e906f2089c1eb80d11ab2181a100c14309ba31cc039841f09aa106c25583ff0a120804154839d044e044c06180e8852b) (q (ReplayFast.packedGroup 6 0x1e8c25a8781093e09dc15180fd1509016e14f82110a0220a427e882f07da0abc09e84ed00b607ec10980db01e61e8c05582770a5a129407ec5410a1a2acc32581a70ba21e040dd81b481e7107c4d0820d00e6093412580b709a620b4357873914e205a412440db905e0fb412c849b01b6163c09581ed0b0e16c432086050b4614341ec827b02fd036e24d882f0a8204f420f81f104ee12d428680730c7e192c2c285d1025e06ec0d0807501b30b4c410878080b70a7c20f8501070e13f441782590436297453e80b500b62a140fc8c350f4616d44d085f900e618bc24e882c80b7107c280838714fa297441484fd105e0fb412c841b09da126c02d81f104ee12e428683890c7e18bc3a18e030b0a17cc53c8a7b025e306c30c405b83da16d42fc862f085a0e241278a8080b3050c06d805900b6036411587c1043a086c0fd40d981b203cc02d8833054e050c20f841b09da034452b80ed01d21e0412384870a0a1f640bd812b0ec216344588657105611ac29440d981e6016c41982a701b601640a1841f083613b459c821b0f8208ac06880e9048e121c28287d901b2051c3d140d9848e08a416384870fb208ac06887df0102082425886d9016e207c1fa857c80b7036c02c80f30286107c20d84ed00b6036411580d114ae03a41238487045214142848293058e0b2c1528cd101fa11fc0c885130332053c0b2811d0ee6051c3b7411d81a204743c8874b04da04fa08ec0d1167204740fa813f0e9d04760f9853f027a09cc0de811d0b8a06ac6eb416595a60e9456a414f81a21f843b587b104e604fa07ec0e901a203f40888081043e051e135813f8256331c13040fd8fc212f43ee40d980b2036c02d8b39043603cc0a1841f083603b407d80f500e603f42b58503054a04fc66880d8827f0e941d48a8a81fb107c1c187bf01b20e941d4837915160a943e240d9951a3804210405b81b6050c02d822b01f61c1c07a405f80e6139a02dc0db0286107c20d8a5701da03a412384870452141416382cb00b6144c0cc8e01027e017c25e87e102f61e2a02fc7dd02f61e1a02dc14301da03a4123822905960a4c2438a5701a2036c079813d08fe1f7c10f805b02e6036429f84bd0fba1e1c02f874081b304f43f0878b10821d142a1805f837e33d4704405b81b6050c074847f01da1f7c10f82470836107c2438509054a0164433805f00b60e9406c81f703f2294a06ccb091449017e433814e80b7115c02f81f708ad016606d80f3027a050c276805900b60e9406c8a5701da03a4123848704520b2c07e81470fbe05946688ae7178a08544338a4503fa087e3d884bd0f5908565a28ae702e6251410a81670e89085625e87dd0f0e1d043d681a7034221fa0b2c14301b6016402d80d901da03a41238229090e051c16580fd074a2ce45c18acf029e219c0b9893902ce1d1425e8740829f107c1d041478286036c02c805b01b203a40768247090e08a416382cb01fa106c20f8505074a144c0cc813f028e2b3c2168b84828f051c6688bc0828f062c6688ae6827f1dac25e876681fb106c20f8505074a11fc2b5851307062f042168ae681b30e941d58cd11531016e02c80db01e6050c20f841b00b608ac06c80fb01ea01cc15284e71c02140c28984210c8a2a7207dc4bd09821f3a07ac84109861f2a06cc22b152a036421087cf097a38043e5405b80b2036c0a1841f0836295c07680e9048e121c11485050a120b1c16582a516fe2b8c02d878b097a1e1c23f8513176e06640c5874880b72d045bf841b034e06945dc85cb13cd016606d8143083e106c02c805b14ae03b40748781048e121c28285090fb20a945bf8b4102f6069c3b082411771036654a82211681016606d8143083e106c02c805b01da03a4123848701e9021e05b849b095612bc061882f0f461b6411882770b7605e202cc0db028601640438a5704561f0406e80d900a601445c040dd9352272206cc4ed01e620cc02c8087036e119c68586570b1a0a9c0958143010e295c11587c100b231ec06d80f301b208840698abb16861abc07d860d020600641e88dfd1309021e02c883301b603cc0a184ed0f02021c15389d91392069c68586570b1a04bc06882210459021e0a180f301b61e0420f841b00fa204c1ff8509027e016e06e883280b3036c0798143083e106c03a805900b6021c52b80ed01d2024c123848709e5021e0038833054e13b411587c1097e03644168a97025e01cc322858d09ce2a7432b89070a520f44612405980ea03cc41982a701b6050c20f841b09da350c2c3858b0b1a16fc2ad86570a52119c0438a5704561f0425f882d00b206d415583e50fb2064412f826b0f4501660ea81d103ae19f43b0882b00b2186a043c0f310660a9c27680751a86163432b852908ce161c302841f0836024c045878108d620ac1ff81e30916140c4148459100a0fac18a83d880b7016c06d8143083e106c04380fb01260d0c63c802f005a0ffc53a813f0a1103ee0798833054e14fc06d813d0286107c20d84ed033e295c11587c1097e20b403984e7093603ec2238513049e241c282882f07ca12bc08687a30db208c413a86270c7e192c63385d10a5206ec23381b481f703ec3228b4881f700bc110854b15122a742d18daa810f2aec017854718f230541a18093033e295c30f8a6080b720cc0798143083e) (ReplayFast.packedGroup 6 0x1254597417185ee334420f807301ae091c269825105a20b2402c841b0e461d0439c84c1081a04dc09984450e6606cc06d81650656349c10c8bb281f705c433283ef0d15035e07d805901ae144c207863a81af33441cc80d7041a016411b80ca81af035c03980590446095a120c1a50e3503ae20f870081af334407d807300b2091412582410c7607d407a851301920e7c05ec0eb083e134c12480bd0d661a5c355869b094608b443940bd81ae1f2c3c687bf094602f452d40d781ae2a1c36f80ab01721b12124c0eb105a1f0440f87a3094625644394241881e016211bc40f03e908d620f841b0806103c284422d92b21a0c35540fb81f601cc02c8223883e103c10ac1330427133c11540fb80e60b441648059083e106c269840d081e03d409b81b31a4e122c26380fa83e3016c06d41c3883611ec17b841f09a603d426381f082d712540e18ac702d62c7a0fec2cf036907ee1638da280c726044c5818b1331018603080630ead07d620f841b0216042428441f3902e10dc40a40fb965e10cc5f740f581f603d441641f197a22cbc5fc8a5903ee37e20eac2cb02e903ee07d8833097e1f020e6c1cd107210e43fa41cd886e10ec3f941c392421244498406380c2018c360406180c201740e140618cbe018436741cb8e7e1c8c393871f0a8a154a0e1c0630ce9068622a81a080c7223403186688383077c45f41bf813a073c0e087848347107c1114047808e05da0d0c765089a1da20c2c34f07d633020bccbbb074e2f1a08dc17907f6046a0bfc77101be1bb203dc9a7134a069c4d5407980f21bb403d866080f301f403c866a82e70b14345416f80e605ba0b4c169138105b639180df0dc9053e5488a87034a26b20a3c2ff0e55036e0e180db16ca0e9c5b640db87520eac5af405b84360884242405981b603b402d8059083633443a1840b0a5e100429b85331c0604bc049814f0dea1ef43b8807d0d22051c0b2838d075627e20b2c03b1401053e0a780df0e0627a410c821d1b620e9c5b2414f8386126451e414788161ef437a85370a6604bc3b8809300fa12a44d5412f836a06dc0ea808c81e70d6c09780f2827f108406a868681b7016406d824701d214bc115412f82ce0d52079c35b14ba05ac53540db80b20ad406d405b80b2016c07680e9056a091c06dc52f0451031e063816b02da26ba063c9bd02ce2742043c0c701b6021c4e440db834a06a45a540c7818e2ce206cc075035206dc3c0405b80b214bc02d40c79bea2762043c1a713d5016e06d805b0fb21c2409e805909da08ac3e080d9105a045c27d882f010e03cc0f387a3025e044414480810412082c357811f018e126c11a881f049e28f41f9819b04361b543b0818514b904be59c821b152103ce276805b01b220b402c811709f6021c3ec882f04e20a943848a9507a20a64276825f07ce170454b858d0c1a04ba043c7d9105e09c411587c10e12107c06986af08fe35bc24d80b701e6021c40f84b907e61a14286811b0db103ce384822b0f82034c35787d903ce1e8c342811081b3036c02d805901e6036427d811681b3135c11587c10fb2107c417813f0f4612d40f3849f01b104fe26b813e81e7135c06d805b00b2045c27d8147027e20bc26b841f01e61e8a0a3c22b0f821f640f387a3027f044407ec41f05120824631820a81b71c2402d87d90532016420f82c905a20b34039882d01b61abc07e87a30486092c3e080d509a61ce40a3813f04de09b436c8761032e019402283ca828f06fc0e687810afe20aa09fc5430396324207ec0db0d5e01cc416854305a20b24384805b0fb20a6402c826b01fa08ac12284bb0a5a1ce40da8781037e18c421b848d105503f60f880db0d5e01cc416805b0fb2016420f87c101aa079c08b84fb105e03ce25a8d3a81b701cc416805b0fb2016420f8247049a1f0426987a303ce045c27d882f096a127c54f80d9969a08845e9405b80b213f4417805b01b203cc06a86af01fa01cc12680da81fb016c02c84fd105e036407980d50d5e126c4d087a3093e35c441640d981fa016c3848059055e140441484fd105e0fb4276813f105a01cc11387c101aa0a7c35781470f4609dc11880d8828f09fc0408112827f03f402d870900b20abc280882909fa20bc1f684ed027e1f0406a829f046e1abc0a380d904d209dc13e87a301021b6206cc541027a143431f864b0b0a174409681bb00ea068c06c41478a8204f412682510f461ce413b850d0c7e192c2c285d1025a06fc0e280750f0235b43b0413f89fa20bc2a082af027a08ac6a28227048a12ec2968835036a08bc12387390f461e043578277054606fc6428d4081fb016c02c82af0a0220a427e882f07da107c2768b3901fa04fc41681430f8235141138245106a08bc12387390f4612d4357827715ba0f3c26f41439672107c10882190442134c5c5413f9672107c03982270f82035410c86af171235bc089811d8d0a030c25c40fd9672016c02c84fd105e107c24d80f30f82035410c82210d5e2e2c6b884d281e708ac6a284c9106a036e416849f0f45016e02d8a5f08522a3a02dc70900b2140441484fd105e036c02d87c109360a7c1f684ed0256161c32086450a15016e02c870901b61f0402d8a6108622a7a06dc501105213f441783ed055e04f420f84ed0456351411384c90a5a20d40da822f105a))))) (q (q (q (ReplayFast.packedGroup 6 0x2b1a037c18f03122e9a02ec22d00ba04bc155825680bb01ac11680930146050403787490dda1dec3b8866b027a0a7c1b581c7025a162c2c2855b0136017436181cd035a1dbc13982310b8a228444e81f9113507363b886ed01ce1a4c0f580d30312269a037c0a3045a024c03741ad851237a20a0c14104ad01be0378078830f07344fa4141845a024c0518263028208bc03981cf035a37a407381eb030e01be218806e830f08b404980e703d601ac3a486ed0ee208cc3c386930a86034c65d8187134d07ae4d789b300f215544d141cf828201cc11680930146073c4e1807909421e1a0e7c14100e6028c116809300d606f43a486ed0ee208cc3c3884f04e6150c1288cbb0d2506f604381f900dd06b6116809300d61dbc3ce86f10f1a1d2c3d68079027a0a7c0de8543146e162c2c285ad0b8a09ec0c387af035a13f423787b08283028c116809300d6268465981df03c602e40a0806f00f207e43d5879d0f1a125c38f407980f22702037c06f141505063a486ed0ee21dbc38d8785027a0a7c11882730b42161409640b99366021c427876e81471114116809300d6016412f81dd0146021c0fd86ed0ef60a7c203822304ae1724142851f046607ac22380b9134232cc11b81e3046212b40e740b9845a024c043805904be101c3c586ed053e1dec168822f00e6029c0e7878700ae0d2c25f8336814708b40ee825f012602e412c81e7022208dc10687bb051237a4105811f0496192405140b9845a077403581410dda1dcc14f8263017208cc0f581cf045e08c44d0823683d71d2413981f303d608da119c06b0e9206ec0e4848d0f0902e63b98223045a097c27e80b9098d07ce3a4825f012609e413986c3046e08343dd8de90152047c32441cf845a1bb409e805909da11c4203878a828308b40ee806b00b213b405e829d04b607cc37481bd02821b940ac823316722324563818708e209da0a0c06b045a1ba412f805909da077c659822f00e60944125870f0d0e08dc2a1814104e6171463381cf04ef101c38a41f3817a08b40ee825f00d601f43ad80b9102a09dc659807303e605dc0398817008200f43f380e70d5210d40698aae83e71ccc0ac81f316dd09de05e825f03be1eec399823702b20514563425b8dee01f43ea425780b2107c20d83fd1bf508de3b7879d00fa1bc20eec6f50f7a01f43b8406b83ba01ac0328235845a16a402c41fb93d2021c3bd41cb817a05ac0dfc73300fa1b920b4c2f502d206fc0e582ff139607360d389da839727340d389dc837f1fcc23687e682d3239c0d388e481cb073447e40799362069c4d7406f93ca069c4ea406b84460a3c458822d00b2107c03581d902ea09140cc82c900e60944289840501ce02346b6825f11de106c23d83a300de101c263406f940e27044e98a0b13561364506406b844622c402c81cb04b601ac16481fb0a2613ac62f8405045a016404681b7046a131c0b4406b83ba08b402c806f00d616a2037c25b114e088c45881cb04de077411680c7008a08d4263808b00ae016420f841b00de0c7c08f80e500f217241d883b91c020e6c34284b702d3095c11b4079818e00c413b81bf0ad2161403c877b0e0601dc51b4079811601e43488169140d09de045866b04ee19e20dfc1bf06d60dd440a42778cde056403c869084df101402c425b844622c4116841b04b609ac6b6823508f109ae1b0808c84b7088c4588059083614d42028476839f342c292870f097e1bd20e5c223051e22c40ee8057045a123c332873f039e09ac0e88199088e144c22e825b0e5e119c1d9856f0c4601d46b68c7b1aca0aac62f81ca84d71cfc1ba81cf045a1b9438d8077013615a42c28a3684b7088c458822d0dca077402b8059088e096c38d81b7080a023212dc73f0cca01dc2b7846d080a1cca063c08d036e05ac12d80c708b508de202823683bb066c0ee845d0445098620f841b1a0e140a111c059083e106c1fe88ac83bb088c0ee88c10a1e08b40884223833608b402c841b08be1ac4111808b080a101c23d84c70492097e03c87030cf201dc3bd425b80f202f43bd425780f209264fa8433138108de3ce81f30c522c7a01bc08b009213ac11b8cfb039a092405e876f0eea19ac01b88628493031c4754237809208dc0e68495163d08de04586e50cca1c6c47e8460846b0c9c116c40900b1088e14782f283eb304c4e540638336259c4c580630e26261a03fc22d00fe1b12080c0c3020106ae15b81b482f32bb42198bb082e31ef43b8846f0f9d023e0ed81d1011d03ae10c817881af106c0d7844a817b06ac0d48b388173078c246407f845a02e434b406d896e02f2030c48d098d016606b8059083e106c2068403081e08d41918503055a0a1408482d3026e04cc11384d500c213a407a40618836018423b81b7098e070a030c1e3116201b403f806108b20cf203fc98900fe265a06bc059083e106c16482d100e6035c123824d09a633440b8840d081e04dc09982f9088a18ec0fa80f5036628f41b88d270386131c24588b108b203ac1118c45015201844ca8969131a0e9c06c422381fe00fc0368061131e26544cd896f0b5e26220e1cb7700fe30020b8c0d7049a091c03982d10592016420d8171044603fc206840f026e06cc0e18d270919088e039824705a20b2420f84d308361034207813701ea06cc693848d098e) (ReplayFast.packedGroup 6 0xbdc136827303e109b65588301154d022607d8241011204dc04540898482012c202841f0816022468f84d501aa0a6414d890a8483012c202841f055a03ec12081b7081609b423a84d505320a6c14f42418586012c15680fb080a0bdc14f824105820a6439183050f6d090607d804b06ee2414481824111c10b0e14a82a48583107c26a840f01a90afe039841f08160a9427482bd852a1352156c03501520b2c1678267054b0ffc20681168547238c21988e8853f00d4475892f128e257449e818d12150a7625c8d708343106c23181a1089d0a6e3db872308721f2214cc5831252160c1fb8902852b0a3c2de40d3853e034c2b983c8851f00d416482cd04cd0a2e128888e84fb1cfc3a284690e6502e605c87b084f70ba41618601075d09e665f822a84ef024c158812e827f2e840d38c0081ab035409f86ae84e7107c69542718ec21d3406f86ea84df106c0db882118f6381c23b426d9a8a3592130c03513f6283c50189ab13c6274c12e8c3684b701c447d88f905fa23da12bc7790efe0b6c3ba405b81b608ac01d805b0f89092e20d847d0281010601783010bb601020c0c055030108ee6138ccd196108d62678d9b09a908ce42380ec840b009c02981a5040a331435d859504da166414c85e70aa236d467b83eb0256163c2c380b5110508c605a8c3e845f103c02e418d84ba02c42c9400f831a00640078916831b25dc00988de831706340c58976845b0d0c111c19f184d08361d18c9c84070fac2c741fb8556196a0fcc71d0e3600320f9c251007a04120f0c24d196d077e1e683c510f5075e02881a51856151a0e7c40f0ac107362158a6c83932bf42158b28838f01546cc4187838e061c4e541c7972e06940d48b58837f0b2c45241bd809a273a0ddc2710905063e0588ca0830b06f403c414186c607ea08dc2a7082903660598d9681af0e240e7409b84fa046a04cc46701b101f60288800808b02dc022406f8042080a035c2a107b5018e02a817c80bf0154651405d8812135202cc1f7138101060118d9c806b0104137803500b20ff420389070d110106137805d00ea017c020803500d608b402c841b09da0ff420381c7110e241c0db871b0e921bb43bd878504be131c3c583f906d2342c32a8623090211443bc88ab0225017602c840500be00d4035822d00b2017403183fd080e095c483806f01260aac097406f836e1d2426389c11412062c4f1406380ba017c01a806b045a016420d83fd080e088c443890719de122c3a486ed01261dec3c581bb03c60a9c335836b025a162c2ad809b00ae026403e806e80bb00d41168059083601740e683fd080e095c11a8063110e241c15588ab03ae09ac0d9405d80b2106c0e3822d0282024c0d880d708ce0164276847307fa017416980730309050602c841b04ae071c031809d855635a203ec23b031e062c4b2405f80b2106c0cf806304de017c02c83fd080e00d4483822d033e024c0a08489098d01be4d889df13c223144b1405f833e016420d805f00c71014203847c80bf02f401a805900be06941fe8407120e19145b8405f80822ce405180bd033e00d4035822d00b210141fe840704ae241c0df815902ce077449f805f0dd201f43ad405f84be01d40378063028a08dc0508834808300d4035822d00b20e8c20d805f013a067c20283fd080e024c44389071bba131c0a0825f03be02a402082f503922e7c5d38b9b069220543ad84511841072605181a516e22da45b1818b06921d6a051c0bd0145063e0c4818f13c1050603c842d1411027602c841b013a0f7c443409d845a0504376806b0e92017c01a805909da10141fe84070ef6241c3c582a71bba1e1426381c906d214a432a855b0c46027468984510ef102760bb8031044600d404c8057013a19ac03382348283017c0e9820d0369017e02c8405045e00d402c841b07fa241c69b4045803a007c6ca4035808a08bc0f9803500b2106c20281c7077611f40b7860b0281011611a822f008a07cc01a8467045a016420d84ed00be095c20283fd0446071c23e851f03c20aac0d9845903f205d2117c40700b1073e0e78825093a1eb2106c2c902e907ce0f987bb006a119c1168059083613b420283fd080e088c12b81c708fa33740c8830f055606cc22c81f980ea06160c286ff101e180c68541f3806a119c035822d00b2106c276840507fa101c111825700ba071c23e851f0556075c22c82d3036600cc1178075030a07cc3cc418583f20614096858b0b1a17c432b8529103a0d3c41b41f98e061c2c1f5834f06260d442f74185827a0afc153829f103a210441b87cf06ca061412383cf0d6d07ce37f8757101e1cbc09e8273054e0fc20e7c4a71049073602c841b038f10142038476835b1d340a2878c8283107c69f405d84460a1412b40458522098201ac223006a0b4416482cd00d6106c28f804500ba1be205cc79d08de1dba02ec1b5045a01642028093014e019c2d44045806a0b3428f82d1059206d402e8247048a0164203814100d608b402281ad08b21014045825f098e031c05c89c1141607e438f41ad806a0b44035841b0df100d602c805d080e00d41658d45077608a201ac05d006a0b4c1548256806b08b401a82850522044201ac41f083600d20a0c059083e106c3dd82430fbe20d410584cd0516141202ec059080a0172051cadb034a)) (q (ReplayFast.packedGroup 6 0x3561fe840101a9029602180a519ce024a06ec0dd022e103c06e8117083e05fc0b28409099d05fe06e8133022d059606e80f18456045c20d80430646102407a816501e50376047811f0242010c01a841f08360424086826702760b2c15782a9012611f40cb84d101ce029c12f81eb02ee01ec4f789d7043226b2047c035019237dc0698897055e04e41fe80d4807b023c01e840f0802037201ec17f0266061c01e817f081203d420f84d1147a061c01e817f081203d420f84d1011e03c40b2c035083e01c42018137070e06840b2803b177e2e840c68c048343010c17c80351672036c5a78b7b04ba1f620c8caa716ca08645dd418782fe00f420f8409042905fe01a808f01e20444148851b01ba00f420f83fd07ba133c06a827901da1a1425b80c3073503c601a88ce81bb00d408981170522099a047c03d008600d420f82c705920b2c28e808f027201c40b580f1032e03541fe811703f60aa40498c970d3e23cc053825f03d605dc03d816513ad01ee09280dd043a01ea0bbc04302e21d344b3818913c5035620f80e9099e08ac06a416b88020abc08b40f185960b24163841f01e20aa408b83fd01d2084a078c0350a3a010c20f869f11e603541fe81171bfa07ec1048093192e035c0928087027e03c410d821d14ba2a0c0fb80b8827f010c049878d02e2077402c41258f161e1c25f877081af01c402181c301e602e40728b4f159607dc51f40d5883e23cc34f807101aa03d4079408f827200d4163851b007a023c09280d7027e045c0b4c3dd073504fe164812501ae040c15480ed02570ed41cd40d7824a01c401a82c70a36147416582c90086107c07c80c3072e2354088811304b207ec15480d6824b01c401a82c70a36147416582c90086107c25b8385101603040df80f911aa04440898259106a035e15783d107fa134c07a8c9705f20dc40e180f3028235340b8814301ca168c40889d6811f0b2c164841f020a041c02484b70186044408983fd055203b2024c0c10222044c41a8048807b01cc01e84e880930ff4076403d807a010c024406580861c1c024c5c9061100f601a812b0a3a04fc255819100e6010c20d806500e20494019864d009205dc01e8175028e0b2c0ec81d304ce118c19d85671ade04cc12f8117080201fe26382488093010c326807105ea106c0b5833b00fe1ac4231808f05e6012427c80d70266072c08ac169022905ae03985671ade343c09983bb00920284076822505a504967008064819b036c1de807101e600ec1388c6d174206244cb4039808608dc01c81f7109e29040d28a3a807300d458880a3160e2cc458b803915b5016602c899e80ff106c0cb8d2880e3010c20d8de680cb1c1c0c8813f095603340958071024a010c17a80350a3a01cc6e98177006619340328147036e01fc688819501ae04e429e81cb018e09f408a41478086051609b808c80ff010c326817705ea06dc0f282d3027214f4063825f04fa045438d40658836019c032846280e3064409f84ab019a010c17a807300fe374c0bb803300e2235412d87330d161af439a871f0e561cfc07d8367079a0fd413a8545014a015c309413f806a146c095c291050a37da021c405054a04ac141804302660ffc089412b808600d409982a501da0aa41334115830e05ac08a88ed06061caa06bc77503f2095c190408581ae02143cf411990d2045a08ac16b12ae2f9c0a38bf681bf0b2c167826681a700d4044c27f04cd021606b8825093e208a03bc03517a6303c12e8ba8808f1e8c3c8879f0ede087c3d887af01ae0a5c1f981ba80870b0c202841f0086102c26a4043881610140428707080a103404482a5006a10341ff81130506099c165828f0276011c021841f02061a146fe80c3096e230403b817f01561dba03bc1150086101451e815901be09c456581450de1011e0218047006a034c1ff840d04e60a9409587c5022604ec37a828f007e04643b8808b0cde04fc03b83791409034e069812a80db00d420f810f0212225c065806c825710142068088822b103408a40eb81d6036a08ac043008e101401a83ff08160a94089828304ce0b2c08a80851479045606a828b02d9010e2028043081620ca021c405083e148426a8043010b1c1c07a4043808e1014021873907fe107c29084d50f8200d4042812b054a1034147813b0e121b2c3c0867d0116056403b89d6810b20a401a8115112e37fc3d18281050a1d84417814509de2cd2021c3ff083e011c202852109aa021438380f50256010c62d412b9052107c29084d50f8200d409587d909ea2f545bd8219156d04ae20f852109aa1f0415080350212035409d870915222a1c0958781034e2e52042c035022a37fc14782cf02e9011e04282a5008e094401a83ff081a044c14181d504cd04fe3df84410d8d021616181a1027e02120d0c047006a1a141ff8897054904fe205841f080a1354700804681cb00ec5df813f0aa90216205841f080a135402380f5010a034e0698104810b011c01a841f083601241ff840d054a044c14782830206099c061811f059612dc05388c10a360d641b0833b091a068423180e51815011e04280d31ba2011a079c23d150d011e023808481a70a3c152408981aa28f2042c2c3048201d40258405083e022404280d501e61a2c39186e503be034c0f882bf09a507c620287390e56) (q (ReplayFast.packedGroup 6 0xd412c8065106a099c1408073071205d424684c70072016461e8a0280e700dc20f8067007a01da033c04b048e0ad411380e30802045c08980651901012601b804b083e019c02484f9099e134c15a8d308093019c01b804b007a107c0d180730092041c0478df7022e03042008077897208d2024c06500e600dc03381a30096023c08380ed009232040674073806e019c0d1804305f200fc025803508360e244498107018601c404783171bee044c076825900ca0f4420082a91aca02a423e824b04ce097c1408079061a012c35a8043006e0be401f8073109e123408a4073808600dc17c803f1bf230f44fc4067806e012c0338073026603b41198247090e030c6fb4073820204141478df680cf012c0338105083e00f4025806709f212cc1158037051e093412881cf010a03d44af8b3300ee21e45bc4067806e107c01f804b007a010c20d813314ae03b41198247090e09e46f58df7039e0b1c16580a5032e019c040847d0d6a097c2598085008e270c0c2884e80cf012c01e841f1a1e11fc06084b8806f012c01e8043006a107c20d840907fa101c08b8113051e019409d828308fa0204039806700fe12e404386b5091a00da043c07300ce10241fe8117051e019467e407f80960ff4204811702260a3c061812b0881019e0258071007e0ff42048035022e04ec021841b080e11f403982f502820a3c08982830102019401e80a716aa07046fe8067020611941dd83b509160e6c2638039010e2702039c04b07fa102401a81170276019401f804300e6185412f4073809601c401f83fd081200d408b813b0086106c203847d00fe0ee40a08073051e044c141808100ca320401e841f00f2028c0838dfd018623040bb84b908fe02144ea821b1421028e01f804b00fe0ee4021841b080e0ff42048035022e04ec23e807100f20ed4039828f02260a0c040803d083e03e4043839d1c0212d2043c04b08120ff408b828f02260a0c04080430836101c01a813b08fa00fc01e841f097211fc4ce80850172282a03fc04b08120ff408b8065051e010c20d8407006a04ec23e803f0d96097c246807e80e7012c20483fd022e0a3c089828301020194640803d083e0eec4798441053900fe0218035007e10241fe8783012500fe025804305f201cc0a3803f061501ce025803d0086107c05e808700e637dc09b8147022e024c0e08401014611fc52b811d1add028e021809316aa01d420f84bb09aa09dc158841308ce089c134828901a2028c2a080c901a601b437d87fb0fa213c408d4087817a012c20f808709a6133c12382b5044e100465640878086031404381350125021e06282b10572021a062c0bd0096073c04382471c0a09e2043c0f5007a327406380bd0096107c06687d9105a021c06284b3103e127403b4087905a107c25a8086819b327405e804305f2012c0388df7026e051c0798b550d0a045c0f983dd02da03ac0d68c6c818f010c17c8819105e1fdc3e680e7107d02f602182f9007a107c05e80dd01aa031c0668295103220bc3fb87cd107e134c073c2e90982064206ec043026e024a06ac06500860aac0d5812e819b04dc01a80430836107c05e80c7052a134c06a847d0556099c140828300ca0a3c18780f508ee0be4025808d0276070408281031a6a0f746f880b7088e033441686d90f46127c2ae40d5808600d420784010276024a063c0bd008600d420f8131184e295c06e813a817b01941478075007a010c01a80d5026e05bc04982ab025e11cc187826708ce09a414080bd052a121c06884bb0146150406480d300da1e5437d87fb0e56031c3a940d380862074381879d0e66031c3ad40c98e1220cc3d187610e72031e09e8129054e08e40e28cc88147010c40c87f7105e01b61e0827a809701b403980a3009605d4032c03501bd012e036807309d2028c0368073008600d420f808f0096024c06a82ab027604bc23983fd01d20af2025c06d00e6023c032804b0146010c063809d193203ec12f82a2818f01b4039808f062e028c01e8043006a107c32684eb018e099c0698283097203241cd40c780ca012c051804305960aa405480c702e503560218035083604dc0468093055604ec09784011a310196032806c8147028c08b806d00e6023c27440a38806028c03683fd01d201cc113841f08020eda051c06d07fa010c039841f0146024c15882b9076d028e20083fd00860be405182b100da02f6039841f076d028e16582c7022201b4039803d0086106c23e80a304be235c053811f00ce082418f84650496122c26383dd0a0e00e2051c043083611f416580a300c227aa051c2bb0086106c23e82cb05260f4401a80a313c6274c50789fb04ba23643f0812d0b1a195c29584bb037208ac50180e907020e12051c043083611f403040798086270403c89b9136e0d1c3bd408f883e04cc09c8227045d01ee1fe840109a901b603d806d011e08ac20f8409081e133a047c13300f501b603d813300f6100c03640878f46127c03b406d80f601b420f8139081e23cc06980f080db01ec047803d083e12d4207840911e60e1c07a80f1073a01b203dc08f007a010c01a841f08360354089811702760a3c141809301fa099c25a82af0552134423e80e701ae010c20d847d01260494043813f00f6086c11b80a3017a167a06ec401099d023e04780dd0216) (ReplayFast.packedGroup 6 0xec5788b0d1236009400a82ff015e26e404b8a6701660e9c2cb8c7101b20e241c785d9009a289c2b88979023e032c07780e1024e021a057c34d00a202c42ea409780762bc448d82ff161a025c05780b1816a2b92057c13112360bfc00a8025010d025e1d183a5193a2c4c55f8211044a069c65283430475021e17786350bb2013461d897906f60dfc1c783d11bfa289a03ec0bd15ce02c4534400983520bfc176807d0bae060c3168087017d001e0048007015e02d448a8975012e26ca057c91d12f626ec04bc2ff012e0d340d48d3c815b02b457380af144104266178af2820f08441064101805200bc4d740ff8052009447140ad815a02d451440fd834e3042016c025005a240207dcc4111b5019e0338b04806f0f5401b8ca2818f08b40b0403f803600fa04dc38f01350106020801d16290256063809480ff373c03f8afc81ef2bfc00d898281eb372c57f40f396ce2d4a078cdbf15e1021657c8015124100460428010802f005c022806f12d903b649d801315a101ce3228073114503a66ea80e9175d03ae0638071887a109403840c7886210cc06340e988522b82041c3430105039e6e4858080930b7c02440d38556099a067c2c9037d01be0108d90801f01bc00740c1887e376a040c01503fd01c62178af480cf109c5774027833e009a020c0c1003b00d400e402784b2033a00ec05b0082009c214801d0042019c5268065823e01da020c42901a6020405a8433172601540238bd7005e354c02080650bf610c40388beb17ce2fa41278513071232a434a40e5817e3602032c5470aa2305403240bb8306096405d40e382ae05ec0f640db8746084406d40dd823e367a06dc347034e166a05cc0f910d501de1f18137022501ae1e8890680bf154465c8591037a05640ab4027804e01ac01380cd00f1009e0478081007613b403c80db0866009c214804717ad009e0d28051069201dc0c78205042e009c0f48c4b189a080c3f24027804e017c05c82030c8d036e21980db016a00d45ee40db834a014401385510b3233fc5ef40d785ce119c1a681b706c61df206ac6251bd603541e882b706fa07841c4864e81ab159c655862481a700ec064c429019101de0d28051016a01da067c4430a5a178442f40bb9a9e336463240418a8e305410d8041017501ae010806a819b054c0a680f68067315468e82111822067c36e847d00660ffc34a40c988662f7a063c42917d10316512801f15dd030e58a80c1884e2bca05ec0b50166298205cc051004e06942b240ab9b76108c57b40a795f2109c58f40a59b9a2bf2051cdc1136902766e28ad0813728b404cc389049e0e4a04acaf5084a2bea047c43300d5021e04a8d02810310a40404085804235f2040c433175d01fe2148bea80f310cc2148b9280ef153c0a48d8a80e710cc038c429085a2f92035c42913e5019e0108019132101962d3862b029230e2030c0271b1605240eb405b885210cc5f04059886610a45eb404f88662f62025c3d5194501261718848806b00d46704047806a31da021c3d11b6901060a58cb8807f30c4027403d859a3172006c035001900ee01a82ea80730d1c0d38040806f190c6444035806e00e401a813301d900d602580350076103c6d48058807700ec01b841f0072012c01a8d6f09a600fc021841b08fa03d4081824d01ad00ee0258035007e31ec0814035809200fc0258043083603fc01a81b7104200ec20782b710ba11da01dc03f006a20840db804b00e200e401b803d0086107c20d805909aa104423b83dd013a37dc06080c3097211fc07a8085034200ec601403580e200e4021803705f200fc20f841b008e00d4089840107ba135423e805b01b6204c3c086a30e11016e01c841f006e012c02380350226100426a8043083611f41ee806108fe126c03882f9007e092c1e88df700ca02dc039805b0aba111c24584c70386098410d81dc80b7010c36386b90436086420c40358092012c0238df700e203fc05b8039008600dc17c803f006a107c20d810f081e023c69383871bfe092c134806108fe126c03380db00ee01cc02d84ef07da026c28686c70c7e319c035405b808600dc17c841f070e036c03880390f8a016c10d8219155101ce01c803f007a1f34039878880ef00e401f87cf0f1601ce10d8219029d019e01b803d105e1b64419882909de026a030c0710072010c01b82f9007e03d40e180f302e2039407581430132275a023c049009603fc01e841f0182048406184b9008e0424207808f080611fc07840478086106c02c847d008d016601a816b0802322a023c03d083e12e401b838300e200e4025804309aa104423f810d008e03d40d080e5015500e601b804b007a107c1238067007208ac14a8227099e0acc6b781110182030c03b40398086106c033803f04de11f403982cb00c2012c071807305520444123804901f20b1c1048043007e019c137803705f201c4125841107ba106c23e805904be2d540e0803880e7019c01b80490096038c07c8247007a107c1148073022201fc5ad807680b300fc021803705f2106c033826f08fa0124025807100f2092c07c821100b2267c4e989fb13c627fc056801d005e015465c407f8092012c07c8043006e019c0718169082101ce01b80670096091c1148043007e09bc17c804900e2092c071841107ba0f4407c841b08fa)))) (q (q (ReplayFast.packedGroup 6 0x9fc01c401387c6047c08980130057000c05f8891001204dc09980a905a20412009c0650c4a0994131811f0226000c68280bf00260b4c10581e301820ce420684448027000c16880091be5000e01582c70006189413280388007047c01a818300760f442018deb04b20124192802b05560ffc034809100660f8c02380070012000c0098433175a2e3c5ee89f1016a0182001c0070af6000c21989db16fa2e445cc8053171900ce07989c70065012601584031bd60aac1ff811f01260122027c0c901e100ae08f8df70502099c04a811f005600d40c18df704b20a0413380af009e0c9407981f500a200cc1e88113081e0ce40c98907073218e2027c02b023e0126004820e80670c642bd85e5166e353459e402b80560a1c019813101560b4c65b80ac8067047c09b80091bd601dc01e402b8012047c44880eb0092317427c82d1059a066401982670055012608f8081050201dc133402b826e37aa004c00900190086369856d10350026073802b00420024024809f196a32c41ff80b11959012601580a7004100ae00382d900b603a403c808f016a0212010c0210056012420e88f30042091c122807a80930b5412982550fad00ae16c82d5077a08ac015805d00560b64115833305b20b541de807c805728f416c822b05aa0ef4015808b17762c2c10c804f0f8500ae16c836c80430b6416a8049077a08ac0048067147a0db401582d505ae02cc0458bbb16162fec5ec8bf1043200840ce8b9c81170e9c3e1821902f1019e16c804904560b541de805d00ce01f603e837314c901f61d287c304360e2a033c2d90665017616c82d504421f0c1d583a906ad013e16c8a2304020b541d3804e80a702d404c4009815e007416a80670011012620e804900a6001c04f8c2d011604d4113840b00b9014e0298d45044e22cc08f810302ea01ee16a87d680a7007420e822f00a6046420e807a80a7107416a822f003a012416382cb00a60abc26884d507fa00e46b781750fad012616c804900fa007404d809f0119012602480af0137208406981b7013606cc6b680a103a6039204dc41d056214ec15b8c8309a9012604f8049011b019c05180b1013604d4146808c8137027c0da8195017e026a058c2ab03fa099a024c41d003a0124002852d035e06c41698cb3044e048c02e81108093027c0cf82d505ae2b8c5698b0114ca015410c802b18b2096405885990b4e056c0be8163030602fc02440b185aa0b6458185f90aa2031406a80be815f007400340ad83b632d2028c051138e2cea055c2431c15029e04f813104d500b66ec8aef003a2f6a000c0e900aa02d401682e105c60002052cb6116a1028e04f803b0146029c65a80ab0149029e04f80a71a4230b2053c09b014d02ae0e880a7836a0b1c0cc80a5867232ba051c33901b9026e16881d30091021606680608107003c07c801680e301542d940639836018c083823e80cf027c1b08144809715442d3800b0c7a09741ea80830095018e0178c1b182a031c17640538a7a0aea01cc11f1bfe1892019c49300c500a604280f6800f028c003804700cd001e01a80c3113201c401c8007006603a41a48029016a014c127838918860e9405240538692072464381a510ed00ce01c8007000a01c4296803307a2241c05540338a5a110c0298349063618342f183a3182a00ca003c0e9016a0d2407a800715a206946db400780a60d240034003804203b2000c003000203ec6c240998052014c1a4804a812f154467185b502a102561f38445081a044a042c0210032264a040c1310221018e103870080b3016403340138042004c4a6404d87aa13dc614403d84ce09fc01e4049813e3602021c1f701c5007e0238009800a019a003c04918ad001601a80a701860274002803900aa001c1a38a6311fe35e457f8389012a093c0394007979e377a002c0c3013a001c01c804d068e0c4417380051576069c004808106c606dc0214009805e02b466d8008800b001c01c804d068e0c441738005003e0d8c0db842700c62b0a00fc0f900aa10ac05a8347010221ac56283a3080e34b42178231159a01ac5644005800e00e4026834706220b9c0028363020206dc00f8063834e010e3be800c803f02d40af8086800b00141d180b500863722002c055085602d41a38d2d003e026c002862e803f2b34518802f003e0022026c311157a069c031804d010303e4098886b01b62372031c34715c22af40d38db715fe112457b802f02120c4404c8c430746010c026c9b501ae0032021c1a700aa0d1c64e821101fa31642cc82590bce010c65640058be617d460d85e5000900e600a803b1b7d00b600585dd074a3614012c2df199d005601d8af0800f001c56d8af9162e021449082ff002a015401280d914dd0096490802505fe2bac02a80b50a9633b42d185e508560d0c1a4842f164e27045968223038e060403180bb16610056003803b1621001e04e8015000e00b402a807d010224745e78900805b00b402a834715e6298c1d386fd1af630942a48011001e175c1e883250b463414229862480130d1c0434007802a00e40268de501fe01541a38081015a001c00489bb016a26ca026c131009a3792043c05519da0b74323404d80aa0d1c012808105fe0bb405686ef0bae0cb42f28db507a2044c08f897b016a25d201cc015122e2af401c8af4802b) (q (ReplayFast.packedGroup 4 0x4453182190009004600e80070012005c006804512ee0c4409888dd0422001664680110002001457b833f065e062c3ac402d800e0e8c1d38a63010621aa011c01d004600c400f805501d202d4003800f0a8e00cc016804b008e2bfc02c8bcf00c629ca016c01d0066015401180e9016a00c4007800b0bd2152c01c842b005a2cac01b80588073007402a8aff15ee09740264033800201ca016c0e9016a008c2a38007179e018c0e6402b8076013a014c02f0043011c02c401d80f20272008c02900062942007c0110006003a009c02302b900160cd8001808e00d42768001005a0292000c0e7003a0014074804100022bd4075824f0a260e24009807f07c61a52009c0b511b613142f94001884e0074002802f00762ba45878ad7016a01540008b230a5a004c4be8003001228ac008891f071e188404382ff0bee174c1724013807e01ac0754003823e000c05f8013006600ac0048deb02260ffc06f80a900420aac04940218066159c0018d05001202fc08f802b02260ff40098deb01be02a41ae807507c200d41ff8057016e099c01e82cd050a034464e800d184e0ce41cc8229036a111c24d84bb08ce008401c806d0db6157441840398d9a15743fc40338026000c05f811f00660ffc2018deb01120b2c0678009012602a2019c0130c4a) (ReplayFast.packedGroup 3 0x62405a805e8003226401a80c3000a000400a4005807636fc000c01d000201540028007004203a405a802f004a18d2003c0e9016a011c6e18058800b000400f800707460d7c02c83a7000a006c007800900de02e44b84005803a007c00083a301d2001c1af8059005e02d402a8033084e01cc0258b2480030074011801f00aa03a405a8007008e01640178005001615342a385e91866305400083a3074e0e945318afd193a08440ce81ef02c2009c57f4001803a015400585fb117622e46448c79199e18d469783d3068a0f1c57f84170002177c6118306800b00741888023122e011c02c800912ee03a4022800d005a))) (q (ReplayFast.packedGroup 2 0x74000800b00aa02d4002825d00e2054c04b4005800200cc21980051325002e00080e9003a00cc0028055000e10cc005825d1325002e074801d000202d40aa8096800f00a40734005803a039c02a800500520074074800101ce006405a809703ce052c68d4005803a039c02a8029003a03a407380010032) (q (ReplayFast.packedGroup 1 0x2f840158007003a0004219800500aa002401980e701d2000400e80b50006003c04b855104ba16442cc85b512a229440b3804300250016073802901d2) (ReplayFast.packedGroup 0 0x401a84290866))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21026 : (runProg 6 (evenMask 217) (s21026,get4 s21026 0) p21026).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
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
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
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
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h50 h66 h67 h69 h73 h77 h82 h83 h85 h89 h98 h110 h111 h115 h116
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have good : Claims4 f s21026 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4594,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1329,Z7150,Z1329,Z1329⟩,⟨(R u112 (R u111 Z2430 111) 112),Z7813,(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,Z3721⟩,⟨⟨Z326,Z5398,Z326,Z326⟩,⟨(R u96 Z1547 96),(R Z7327 u83 83),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2864,Z4046⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z6765 u82 82),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1828,(R Z7531 u82 82),Z1828,Z1828⟩,Z3147,Z4220⟩,⟨⟨(R (R Z1068 u17 17) u53 53),(R Z6955 u82 82),(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z2110,(R (R Z7635 u85 85) u89 89),Z2110,Z2110⟩,Z3454,Z4398⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4658,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1380,(R (R Z7204 u82 82) u89 89),Z1380,Z1380⟩,(R (R (R u113 Z2521 113) u114 114) u115 115),Z3825⟩,⟨⟨Z391,Z6159,Z391,Z391⟩,⟨(R u32 Z1579 32),(R Z7351 u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u50 Z2961 50),Z4080⟩,⟨⟨(R u77 Z703 77),(R Z6802 u82 82),(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R Z1922 u69 69),(R (R Z7554 u82 82) u116 116),(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z3211,Z4264⟩,⟨⟨Z1149,Z7050,Z1149,Z1149⟩,⟨(R (R (R Z2188 u98 98) u108 108) u110 110),(R Z7665 u85 85),(R (R (R Z2188 u98 98) u108 108) u110 110),(R (R (R Z2188 u98 98) u108 108) u110 110)⟩,Z3519,Z4444⟩⟩,⟨⟨⟨Z186,Z4726,Z186,Z186⟩,⟨(R u32 Z1432 32),(R Z7234 u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u113 Z2713 113),Z3874⟩,⟨⟨Z497,(R Z6389 u82 82),Z497,Z497⟩,⟨(R u32 Z1634 32),(R (R Z7494 u82 82) u83 83),(R u32 Z1634 32),(R u32 Z1634 32)⟩,Z3009,Z4130⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6829 u89 89) u98 98),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1976 u98 98) u104 104) u110 110),(R (R Z7579 u83 83) u89 89),(R (R (R Z1976 u98 98) u104 104) u110 110),(R (R (R Z1976 u98 98) u104 104) u110 110)⟩,(R u48 (R u32 Z3280 32) 48),Z4302⟩,⟨⟨(R u32 Z1209 32),(R Z7091 u82 82),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2247 48),(R Z7713 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3595,Z4490⟩⟩,⟨⟨⟨Z263,Z5150,Z263,Z263⟩,⟨(R Z1490 u13 13),(R (R Z7309 u82 82) u89 89),(R Z1490 u13 13),(R Z1490 u13 13)⟩,(R Z2782 u114 114),Z3982⟩,⟨⟨Z534,Z6732,Z534,Z534⟩,⟨(R u50 Z1728 50),(R (R (R Z7512 u82 82) u89 89) u98 98),(R u50 Z1728 50),(R u50 Z1728 50)⟩,Z3082,Z4182⟩,⟨⟨(R (R Z962 u17 17) u51 51),(R Z6887 u82 82),(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u111 Z2023 111),(R (R Z7599 u83 83) u116 116),(R u111 Z2023 111),(R u111 Z2023 111)⟩,Z3352,Z4346⟩,⟨⟨(R u96 Z1245 96),(R Z7113 u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u111 (R u77 Z2336 77) 111),(R (R Z7748 u98 98) u116 116),(R u111 (R u77 Z2336 77) 111),(R u111 (R u77 Z2336 77) 111)⟩,Z3660,Z4550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4604,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1354 u82 82) u89 89),Z7163,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u112 (R u111 Z2434 111) 112),Z7828,(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,Z3739⟩,⟨⟨Z346,Z5609,Z346,Z346⟩,⟨(R u96 Z1557 96),(R (R Z7332 u85 85) u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R (R (R Z2887 u104 104) u116 116) u128 128),Z4056⟩,⟨⟨(R u77 Z647 77),Z6770,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),(R Z7536 u82 82),(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116)⟩,Z3157,Z4230⟩,⟨⟨Z1101,(R Z6969 u83 83),Z1101,Z1101⟩,⟨Z2136,(R (R Z7640 u85 85) u89 89),Z2136,Z2136⟩,Z3463,Z4414⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4674,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z7208 u82 82),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u50 (R u49 Z2526 49) 50),Z3832⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z6205,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u96 Z1599 96),Z7375,(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2973,Z4090⟩,⟨⟨(R (R Z746 u13 13) u47 47),(R (R Z6807 u83 83) u89 89),(R (R Z746 u13 13) u47 47),(R (R Z746 u13 13) u47 47)⟩,⟨Z1929,(R Z7559 u82 82),Z1929,Z1929⟩,(R Z3235 u47 47),Z4272⟩,⟨⟨Z1164,(R Z7057 u89 89),Z1164,Z1164⟩,⟨Z2205,(R Z7685 u85 85),Z2205,Z2205⟩,Z3525,Z4452⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4740,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1446 96),(R Z7245 u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u50 Z2746 50),Z3878⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R Z6433 u83 83),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1644 96),(R (R Z7498 u82 82) u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z3032,Z4146⟩,⟨⟨(R u50 Z896 50),(R Z6836 u89 89),(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z1990,(R (R Z7583 u83 83) u89 89),Z1990,Z1990⟩,Z3320,Z4314⟩,⟨⟨(R u32 Z1216 32),(R (R Z7096 u83 83) u89 89),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2254 48),(R (R Z7719 u89 89) u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3616,Z4498⟩⟩,⟨⟨⟨Z289,Z5202,Z289,Z289⟩,⟨Z1519,(R Z7313 u82 82),Z1519,Z1519⟩,Z2795,Z3990⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R Z6738 u98 98),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1770,(R (R (R Z7516 u82 82) u89 89) u116 116),Z1770,Z1770⟩,(R (R (R Z3103 u108 108) u116 116) u128 128),Z4194⟩,⟨⟨Z993,Z6899,Z993,Z993⟩,⟨(R u48 Z2038 48),(R Z7608 u83 83),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3392,Z4362⟩,⟨⟨Z1266,(R Z7120 u89 89),Z1266,Z1266⟩,⟨(R u48 Z2349 48),(R (R Z7756 u98 98) u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3670,Z4562⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4622,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1360,Z7170,Z1360,Z1360⟩,(R u111 Z2453 111),Z3759⟩,⟨⟨(R Z351 u67 67),(R Z5977 u83 83),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1561 96),(R Z7341 u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u113 Z2921 113),Z4064⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),(R (R Z6793 u82 82) u83 83),(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨Z1871,(R Z7542 u82 82),Z1871,Z1871⟩,Z3184,Z4246⟩,⟨⟨Z1121,(R (R Z6995 u98 98) u116 116),Z1121,Z1121⟩,⟨Z2146,(R (R Z7645 u85 85) u98 98),Z2146,Z2146⟩,Z3495,Z4426⟩⟩,⟨⟨⟨Z141,Z4688,Z141,Z141⟩,⟨(R u32 Z1414 32),(R Z7214 u82 82),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u50 (R u49 Z2531 49) 50),Z3859⟩,⟨⟨(R u1 Z420 1),(R (R Z6349 u82 82) u83 83),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u96 Z1603 96),(R Z7386 u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2991,Z4106⟩,⟨⟨(R u77 Z761 77),(R Z6814 u83 83),(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1937,(R Z7563 u82 82),Z1937,Z1937⟩,Z3250,Z4280⟩,⟨⟨Z1194,(R (R Z7083 u82 82) u85 85),Z1194,Z1194⟩,⟨(R u111 Z2226 111),(R (R Z7695 u89 89) u98 98),(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3557,Z4466⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4943,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u96 Z1456 96),(R Z7256 u98 98),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2750,Z3882⟩,⟨⟨Z512,(R Z6525 u89 89),Z512,Z512⟩,⟨(R u96 Z1652 96),(R (R (R Z7502 u82 82) u85 85) u98 98),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R Z3047 u115 115),Z4158⟩,⟨⟨(R u50 Z901 50),(R Z6847 u98 98),(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R Z2002 u47 47),(R (R Z7588 u83 83) u98 98),(R Z2002 u47 47),(R Z2002 u47 47)⟩,Z3326,Z4328⟩,⟨⟨(R u96 Z1229 96),(R (R Z7101 u83 83) u116 116),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2295,(R Z7728 u89 89),Z2295,Z2295⟩,Z3620,Z4514⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5237,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1523 32),(R Z7318 u82 82),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R (R Z2810 u51 51) u53 53),Z4010⟩,⟨⟨Z586,(R Z6750 u82 82),Z586,Z586⟩,⟨(R (R Z1791 u33 33) u51 51),(R (R Z7523 u82 82) u98 98),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,Z3109,Z4202⟩,⟨⟨Z1015,(R Z6918 u82 82),Z1015,Z1015⟩,⟨(R u48 Z2045 48),(R Z7623 u83 83),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3427,Z4374⟩,⟨⟨Z1307,(R Z7129 u98 98),Z1307,Z1307⟩,⟨(R u48 Z2359 48),Z7774,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3684,Z4570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4642,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1374,(R Z7182 u116 116),Z1374,Z1374⟩,(R u113 Z2516 113),Z3763⟩,⟨⟨Z374,Z6065,Z374,Z374⟩,⟨(R u32 Z1575 32),(R Z7346 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u113 Z2936 113),Z4072⟩,⟨⟨Z671,(R Z6797 u82 82),Z671,Z671⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z7549 u82 82),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,(R Z3206 u128 128),Z4256⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z7027,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R (R (R Z2183 u98 98) u108 108) u110 110),(R (R Z7651 u85 85) u98 98),(R (R (R Z2183 u98 98) u108 108) u110 110),(R (R (R Z2183 u98 98) u108 108) u110 110)⟩,Z3505,Z4434⟩⟩,⟨⟨⟨Z161,Z4710,Z161,Z161⟩,⟨(R u32 Z1424 32),(R (R Z7221 u83 83) u116 116),(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2647,Z3868⟩,⟨⟨Z471,(R (R Z6361 u82 82) u98 98),Z471,Z471⟩,⟨(R u96 Z1607 96),(R (R (R Z7489 u82 82) u83 83) u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R Z2997 u114 114),Z4122⟩,⟨⟨(R u111 (R u77 Z766 77) 111),(R (R Z6818 u85 85) u89 89),(R u111 (R u77 Z766 77) 111),(R u111 (R u77 Z766 77) 111)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u110 110),(R (R (R Z7568 u83 83) u85 85) u98 98),(R (R (R Z1971 u98 98) u104 104) u110 110),(R (R (R Z1971 u98 98) u104 104) u110 110)⟩,(R u111 Z3254 111),Z4290⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R Z7087 u82 82),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u111 Z2233 111),(R Z7701 u89 89),(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3564,Z4476⟩⟩,⟨⟨⟨Z250,Z4951,Z250,Z250⟩,⟨Z1466,Z7288,Z1466,Z1466⟩,Z2774,Z3886⟩,⟨⟨Z524,Z6641,Z524,Z524⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7507 u82 82) u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3054,Z4166⟩,⟨⟨Z941,(R Z6871 u116 116),Z941,Z941⟩,⟨(R u111 Z2018 111),(R (R Z7593 u83 83) u98 98),(R u111 Z2018 111),(R u111 Z2018 111)⟩,Z3333,Z4336⟩,⟨⟨(R u96 Z1238 96),(R (R Z7107 u85 85) u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2319 u13 13) u47 47),(R Z7739 u98 98),(R (R Z2319 u13 13) u47 47),(R (R Z2319 u13 13) u47 47)⟩,Z3647,Z4530⟩⟩,⟨⟨⟨Z309,Z5271,Z309,Z309⟩,⟨(R u32 Z1533 32),(R Z7323 u83 83),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R Z2835 u115 115),Z4018⟩,⟨⟨Z593,Z6755,Z593,Z593⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z7527 u82 82) u98 98),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R (R Z3131 u53 53) u57 57),Z4212⟩,⟨⟨(R (R (R Z1039 u82 82) u83 83) u116 116),(R Z6951 u82 82),(R (R (R Z1039 u82 82) u83 83) u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,⟨Z2084,(R Z7630 u83 83),Z2084,Z2084⟩,Z3437,Z4386⟩,⟨⟨Z1316,Z7138,Z1316,Z1316⟩,⟨(R u48 Z2363 48),Z7792,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3704,Z4584⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4596,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1330,Z7154,Z1330,Z1330⟩,⟨(R u112 (R u111 Z2431 111) 112),Z7815,(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,Z3722⟩,⟨⟨Z334,Z5432,Z334,Z334⟩,⟨(R u96 Z1548 96),(R Z7328 u83 83),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2865,Z4050⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z6766 u83 83),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1834,(R Z7532 u82 82),Z1834,Z1834⟩,Z3152,Z4222⟩,⟨⟨Z1095,(R Z6958 u82 82),Z1095,Z1095⟩,⟨(R Z2133 u73 73),(R (R Z7636 u85 85) u89 89),(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z3456,Z4402⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4662,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1396,(R (R Z7205 u82 82) u98 98),Z1396,Z1396⟩,(R u50 (R u49 Z2523 49) 50),Z3829⟩,⟨⟨(R Z400 u80 80),(R Z6177 u82 82),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u32 Z1580 32),(R Z7353 u98 98),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2962,Z4082⟩,⟨⟨(R u77 Z705 77),(R Z6803 u82 82),(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R Z1923 u69 69),(R (R Z7555 u82 82) u116 116),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R Z3232 u47 47),Z4266⟩,⟨⟨Z1151,(R Z7054 u82 82),Z1151,Z1151⟩,⟨Z2189,(R Z7671 u85 85),Z2189,Z2189⟩,Z3521,Z4446⟩⟩,⟨⟨⟨Z187,Z4730,Z187,Z187⟩,⟨(R u96 Z1440 96),(R (R Z7238 u89 89) u98 98),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u113 Z2718 113),Z3875⟩,⟨⟨Z498,(R Z6393 u82 82),Z498,Z498⟩,⟨(R u32 Z1639 32),(R (R (R Z7495 u82 82) u83 83) u116 116),(R u32 Z1639 32),(R u32 Z1639 32)⟩,Z3018,Z4134⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6830 u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1977,(R (R Z7580 u83 83) u89 89),Z1977,Z1977⟩,(R u48 (R u32 Z3283 32) 48),Z4306⟩,⟨⟨(R u32 Z1210 32),(R Z7092 u82 82),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2248 48),(R Z7714 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3613,Z4492⟩⟩,⟨⟨⟨Z267,Z5194,Z267,Z267⟩,⟨(R u77 Z1502 77),(R (R Z7310 u82 82) u98 98),(R u77 Z1502 77),(R u77 Z1502 77)⟩,(R Z2783 u114 114),Z3984⟩,⟨⟨Z544,(R Z6734 u82 82),Z544,Z544⟩,⟨(R u50 Z1732 50),(R (R Z7513 u82 82) u89 89),(R u50 Z1732 50),(R u50 Z1732 50)⟩,(R (R (R Z3099 u108 108) u116 116) u128 128),Z4186⟩,⟨⟨Z989,(R Z6889 u85 85),Z989,Z989⟩,⟨(R Z2026 u104 104),(R Z7601 u83 83),(R Z2026 u104 104),(R Z2026 u104 104)⟩,Z3384,Z4350⟩,⟨⟨(R u96 Z1247 96),(R Z7114 u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u111 (R u77 Z2337 77) 111),(R Z7752 u98 98),(R u111 (R u77 Z2337 77) 111),(R u111 (R u77 Z2337 77) 111)⟩,Z3663,Z4554⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4606,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z1355 u82 82) u89 89),Z7167,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u112 (R u111 Z2435 111) 112),(R Z7835 u116 116),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,Z3741⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z5611,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1558 96),(R Z7334 u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R (R Z2890 u104 104) u128 128),Z4058⟩,⟨⟨(R u77 Z648 77),(R Z6773 u116 116),(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z7537 u82 82),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,Z3179,Z4234⟩,⟨⟨Z1102,(R Z6978 u85 85),Z1102,Z1102⟩,⟨Z2138,(R (R Z7641 u85 85) u89 89),Z2138,Z2138⟩,Z3464,Z4418⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4678,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1410 u83 83) u89 89),(R (R Z7209 u82 82) u116 116),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,(R u50 (R u49 Z2528 49) 50),Z3852⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z6221,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u96 Z1600 96),(R Z7377 u116 116),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2984,Z4094⟩,⟨⟨(R (R Z747 u13 13) u47 47),(R (R Z6808 u83 83) u98 98),(R (R Z747 u13 13) u47 47),(R (R Z747 u13 13) u47 47)⟩,⟨Z1930,(R Z7560 u82 82),Z1930,Z1930⟩,(R Z3236 u47 47),Z4274⟩,⟨⟨Z1167,Z7064,Z1167,Z1167⟩,⟨Z2209,(R (R Z7688 u89 89) u98 98),Z2209,Z2209⟩,Z3528,Z4454⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4768,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1450 96),(R Z7248 u98 98),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u50 Z2747 50),Z3879⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R Z6441 u83 83),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1645 96),(R (R Z7499 u82 82) u83 83),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z3035,Z4150⟩,⟨⟨(R u50 Z898 50),(R Z6837 u89 89),(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1993,(R (R Z7584 u83 83) u89 89),Z1993,Z1993⟩,Z3321,Z4318⟩,⟨⟨(R u32 Z1218 32),(R (R Z7097 u83 83) u98 98),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2255 48),(R (R Z7720 u89 89) u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3617,Z4502⟩⟩,⟨⟨⟨Z293,Z5222,Z293,Z293⟩,⟨(R u32 Z1520 32),(R (R Z7314 u82 82) u116 116),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2796,Z3994⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z6742 u116 116),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z7518 u82 82) u89 89),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R (R (R Z3104 u108 108) u116 116) u128 128),Z4196⟩,⟨⟨Z999,(R Z6903 u82 82),Z999,Z999⟩,⟨(R u48 Z2039 48),(R Z7615 u83 83),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3394,Z4366⟩,⟨⟨(R (R Z1278 u17 17) u57 57),(R Z7124 u89 89),(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u48 Z2350 48),(R (R Z7757 u98 98) u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3672,Z4564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4626,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1362,Z7172,Z1362,Z1362⟩,(R u48 Z2464 48),Z3760⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R Z6005 u116 116),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1572,(R (R Z7343 u89 89) u98 98),Z1572,Z1572⟩,(R u113 Z2924 113),Z4066⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),(R (R Z6794 u82 82) u85 85),(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨Z1873,(R Z7544 u82 82),Z1873,Z1873⟩,Z3189,Z4248⟩,⟨⟨Z1137,(R Z7000 u98 98),Z1137,Z1137⟩,⟨Z2156,(R (R (R Z7646 u85 85) u98 98) u116 116),Z2156,Z2156⟩,Z3500,Z4428⟩⟩,⟨⟨⟨Z158,Z4690,Z158,Z158⟩,⟨(R u32 Z1418 32),(R (R Z7216 u83 83) u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u50 (R u49 Z2532 49) 50),Z3860⟩,⟨⟨(R u1 Z421 1),(R (R Z6351 u82 82) u83 83),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u96 Z1604 96),Z7392,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R Z2993 u114 114),Z4110⟩,⟨⟨(R u111 (R u77 Z763 77) 111),(R Z6815 u83 83),(R u111 (R u77 Z763 77) 111),(R u111 (R u77 Z763 77) 111)⟩,⟨Z1948,(R Z7564 u82 82),Z1948,Z1948⟩,(R u111 Z3251 111),Z4282⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R (R Z7084 u82 82) u89 89),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u111 Z2227 111),(R Z7697 u89 89),(R u111 Z2227 111),(R u111 Z2227 111)⟩,Z3559,Z4468⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4944,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1457 96),Z7262,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u50 Z2753 50),Z3883⟩,⟨⟨Z518,(R Z6533 u98 98),Z518,Z518⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z7503 u82 82) u85 85),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R Z3049 u115 115),Z4160⟩,⟨⟨(R u50 Z902 50),(R Z6850 u116 116),(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u111 Z2014 111),(R (R Z7589 u83 83) u98 98),(R u111 Z2014 111),(R u111 Z2014 111)⟩,Z3327,Z4330⟩,⟨⟨(R u96 Z1232 96),(R Z7103 u83 83),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2300,(R Z7730 u89 89),Z2300,Z2300⟩,Z3641,Z4516⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5239,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1530 32),(R Z7319 u82 82),(R u32 Z1530 32),(R u32 Z1530 32)⟩,Z2822,Z4012⟩,⟨⟨Z588,(R Z6751 u83 83),Z588,Z588⟩,⟨(R Z1812 u115 115),(R (R Z7524 u82 82) u98 98),(R Z1812 u115 115),(R Z1812 u115 115)⟩,Z3115,Z4204⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z6930,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R u48 Z2048 48),(R Z7625 u83 83),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3432,Z4378⟩,⟨⟨Z1309,(R (R Z7131 u98 98) u116 116),Z1309,Z1309⟩,⟨(R u48 Z2360 48),(R Z7776 u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3699,Z4574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4644,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1375,Z7185,Z1375,Z1375⟩,(R u113 Z2517 113),Z3764⟩,⟨⟨Z377,(R Z6115 u82 82),Z377,Z377⟩,⟨(R u32 Z1576 32),(R (R Z7347 u89 89) u116 116),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2946,Z4074⟩,⟨⟨(R Z694 u13 13),(R Z6798 u82 82),(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z7550 u82 82),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,(R (R Z3207 u110 110) u128 128),Z4258⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z7034,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R (R (R Z2184 u98 98) u108 108) u110 110),(R Z7656 u85 85),(R (R (R Z2184 u98 98) u108 108) u110 110),(R (R (R Z2184 u98 98) u108 108) u110 110)⟩,Z3506,Z4436⟩⟩,⟨⟨⟨Z162,Z4714,Z162,Z162⟩,⟨(R u32 Z1425 32),(R Z7223 u83 83),(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2648,Z3869⟩,⟨⟨Z472,(R (R Z6363 u82 82) u98 98),Z472,Z472⟩,⟨Z1624,(R (R (R Z7490 u82 82) u83 83) u89 89),Z1624,Z1624⟩,Z2999,Z4124⟩,⟨⟨(R u111 Z769 111),(R (R Z6819 u85 85) u98 98),(R u111 Z769 111),(R u111 Z769 111)⟩,⟨(R (R (R Z1972 u98 98) u104 104) u110 110),(R (R Z7570 u83 83) u85 85),(R (R (R Z1972 u98 98) u104 104) u110 110),(R (R (R Z1972 u98 98) u104 104) u110 110)⟩,Z3255,Z4292⟩,⟨⟨Z1201,(R Z7088 u82 82),Z1201,Z1201⟩,⟨(R u111 Z2234 111),(R Z7703 u89 89),(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3566,Z4478⟩⟩,⟨⟨⟨Z259,Z4979,Z259,Z259⟩,⟨Z1477,Z7290,Z1477,Z1477⟩,Z2775,Z3974⟩,⟨⟨Z525,Z6714,Z525,Z525⟩,⟨Z1723,(R (R Z7508 u82 82) u85 85),Z1723,Z1723⟩,Z3075,Z4168⟩,⟨⟨(R Z957 u17 17),(R Z6872 u116 116),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u111 Z2020 111),(R (R Z7594 u83 83) u98 98),(R u111 Z2020 111),(R u111 Z2020 111)⟩,Z3335,Z4338⟩,⟨⟨(R u96 Z1241 96),(R (R Z7108 u85 85) u98 98),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u111 Z2333 111),(R Z7740 u98 98),(R u111 Z2333 111),(R u111 Z2333 111)⟩,Z3649,Z4536⟩⟩,⟨⟨⟨Z310,Z5376,Z310,Z310⟩,⟨(R u32 Z1534 32),(R Z7324 u83 83),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R Z2836 u115 115),Z4024⟩,⟨⟨Z594,(R Z6758 u116 116),Z594,Z594⟩,⟨Z1818,(R (R Z7528 u82 82) u98 98),Z1818,Z1818⟩,Z3134,Z4214⟩,⟨⟨Z1044,(R Z6952 u82 82),Z1044,Z1044⟩,⟨(R (R Z2107 u33 33) u57 57),(R Z7632 u83 83),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,Z3439,Z4390⟩,⟨⟨Z1317,Z7141,Z1317,Z1317⟩,⟨(R u48 Z2364 48),Z7796,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3706,Z4586⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4598,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1333,Z7156,Z1333,Z1333⟩,⟨(R u112 (R u111 Z2432 111) 112),Z7817,(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,Z3735⟩,⟨⟨Z335,Z5511,Z335,Z335⟩,⟨(R u96 Z1549 96),(R Z7329 u83 83),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2866,Z4052⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z6767 u85 85),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1843,(R (R Z7533 u82 82) u116 116),Z1843,Z1843⟩,Z3153,Z4226⟩,⟨⟨Z1096,(R (R Z6960 u83 83) u89 89),Z1096,Z1096⟩,⟨(R Z2134 u73 73),(R (R Z7638 u85 85) u89 89),(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z3460,Z4406⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4666,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1405,(R Z7206 u82 82),Z1405,Z1405⟩,(R u50 (R u49 Z2524 49) 50),Z3830⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z6183 u83 83),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u32 Z1581 32),(R Z7364 u116 116),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u50 Z2964 50),Z4084⟩,⟨⟨(R (R Z723 u80 80) u110 110),(R Z6804 u82 82),(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨Z1924,(R (R Z7556 u82 82) u116 116),Z1924,Z1924⟩,Z3233,Z4268⟩,⟨⟨Z1160,(R Z7055 u83 83),Z1160,Z1160⟩,⟨Z2203,(R (R Z7676 u85 85) u116 116),Z2203,Z2203⟩,Z3522,Z4448⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4736,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1444 96),(R Z7241 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u113 Z2724 113),Z3876⟩,⟨⟨Z501,(R Z6397 u82 82),Z501,Z501⟩,⟨(R u32 Z1642 32),(R (R Z7496 u82 82) u83 83),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R Z3023 u51 51) u57 57),Z4138⟩,⟨⟨Z894,(R Z6832 u89 89),Z894,Z894⟩,⟨Z1978,(R (R Z7581 u83 83) u89 89),Z1978,Z1978⟩,(R u48 (R u32 Z3284 32) 48),Z4310⟩,⟨⟨(R u32 Z1212 32),(R Z7093 u82 82),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2249 48),(R Z7715 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3614,Z4494⟩⟩,⟨⟨⟨Z287,Z5198,Z287,Z287⟩,⟨(R u77 Z1508 77),(R Z7311 u82 82),(R u77 Z1508 77),(R u77 Z1508 77)⟩,(R Z2785 u114 114),Z3986⟩,⟨⟨Z548,(R Z6735 u83 83),Z548,Z548⟩,⟨(R Z1734 u33 33),(R (R Z7514 u82 82) u89 89),(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R (R Z3100 u116 116) u128 128),Z4190⟩,⟨⟨Z990,Z6896,Z990,Z990⟩,⟨(R u48 Z2032 48),(R Z7603 u83 83),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3385,Z4354⟩,⟨⟨Z1250,(R Z7115 u85 85),Z1250,Z1250⟩,⟨(R u77 Z2340 77),(R (R Z7754 u98 98) u116 116),(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3665,Z4556⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z4614,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,⟨(R (R Z1357 u82 82) u89 89),Z7168,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R u112 (R u111 Z2436 111) 112),(R Z7837 u116 116),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,Z3756⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z5666,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1559 96),(R Z7336 u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R (R (R Z2891 u104 104) u116 116) u128 128),Z4060⟩,⟨⟨(R u77 Z654 77),Z6776,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z7539 u82 82),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,Z3181,Z4238⟩,⟨⟨Z1105,(R Z6980 u85 85),Z1105,Z1105⟩,⟨Z2144,(R (R Z7643 u85 85) u98 98),Z2144,Z2144⟩,Z3465,Z4422⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4682,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1412 u83 83) u89 89),(R Z7210 u82 82),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,(R u50 (R u49 Z2529 49) 50),Z3854⟩,⟨⟨(R u1 Z414 1),Z6227,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 Z1601 96),Z7381,(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2985,Z4096⟩,⟨⟨(R (R Z748 u13 13) u47 47),(R Z6809 u83 83),(R (R Z748 u13 13) u47 47),(R (R Z748 u13 13) u47 47)⟩,⟨Z1931,(R Z7561 u82 82),Z1931,Z1931⟩,Z3248,Z4276⟩,⟨⟨Z1172,Z7066,Z1172,Z1172⟩,⟨(R Z2212 u47 47),(R (R Z7689 u89 89) u98 98),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3540,Z4458⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4911,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u96 Z1451 96),(R (R Z7251 u98 98) u116 116),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2748,Z3880⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R Z6453 u85 85) u98 98),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1648 96),(R (R Z7500 u82 82) u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z3044,Z4152⟩,⟨⟨(R u50 Z899 50),(R Z6840 u98 98),(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z1996,(R (R Z7585 u83 83) u89 89),Z1996,Z1996⟩,Z3323,Z4322⟩,⟨⟨(R u32 Z1219 32),(R Z7098 u83 83),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2260 48),(R (R Z7721 u89 89) u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3618,Z4506⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5235,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1521 32),(R Z7315 u82 82),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2797,Z3998⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z6744,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R (R Z1788 u33 33) u51 51),(R (R Z7520 u82 82) u89 89),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,Z3105,Z4198⟩,⟨⟨Z1005,(R Z6907 u98 98),Z1005,Z1005⟩,⟨(R u48 Z2041 48),(R Z7616 u83 83),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3395,Z4368⟩,⟨⟨(R (R Z1279 u17 17) u57 57),(R Z7125 u89 89),(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R u48 Z2351 48),(R (R Z7758 u98 98) u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3675,Z4566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4634,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1368,(R Z7175 u83 83),Z1368,Z1368⟩,(R u48 Z2469 48),Z3761⟩,⟨⟨Z353,(R Z6045 u82 82),Z353,Z353⟩,⟨(R u32 Z1573 32),(R Z7344 u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u113 Z2930 113),Z4068⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),(R (R Z6795 u82 82) u89 89),(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨Z1880,(R (R Z7546 u82 82) u116 116),Z1880,Z1880⟩,Z3191,Z4250⟩,⟨⟨Z1141,Z7007,Z1141,Z1141⟩,⟨Z2162,(R (R Z7647 u85 85) u98 98),Z2162,Z2162⟩,Z3501,Z4430⟩⟩,⟨⟨⟨Z159,Z4702,Z159,Z159⟩,⟨(R u32 Z1419 32),(R (R Z7217 u83 83) u98 98),(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2645,Z3861⟩,⟨⟨(R u1 Z426 1),(R (R Z6357 u82 82) u89 89),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 Z1605 96),Z7395,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R Z2994 u114 114),Z4114⟩,⟨⟨(R u77 Z764 77),(R Z6816 u83 83),(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1950,(R Z7566 u82 82),Z1950,Z1950⟩,Z3252,Z4286⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R (R Z7085 u82 82) u98 98),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u111 Z2228 111),(R (R Z7699 u89 89) u116 116),(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3560,Z4470⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4945,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u96 Z1458 96),Z7275,(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2754,Z3884⟩,⟨⟨Z519,(R Z6541 u98 98),Z519,Z519⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7505 u82 82) u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z3051 u115 115),Z4162⟩,⟨⟨(R u50 Z903 50),Z6867,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨Z2016,(R (R Z7590 u83 83) u98 98),Z2016,Z2016⟩,Z3328,Z4332⟩,⟨⟨(R u96 Z1235 96),(R Z7104 u83 83),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2312,(R Z7732 u89 89),Z2312,Z2312⟩,Z3644,Z4522⟩⟩,⟨⟨⟨Z300,Z5241,Z300,Z300⟩,⟨(R u32 Z1531 32),(R (R Z7321 u83 83) u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2823,Z4014⟩,⟨⟨Z590,(R Z6753 u89 89),Z590,Z590⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R (R Z7525 u82 82) u98 98) u116 116),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,Z3121,Z4206⟩,⟨⟨(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R Z6948 u82 82) u89 89),(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨(R u48 Z2050 48),(R Z7627 u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3433,Z4382⟩,⟨⟨Z1312,(R Z7133 u98 98),Z1312,Z1312⟩,⟨(R u48 Z2361 48),Z7780,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3701,Z4578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4646,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1376,Z7186,Z1376,Z1376⟩,(R u113 Z2518 113),Z3823⟩,⟨⟨Z379,(R Z6127 u89 89),Z379,Z379⟩,⟨(R u32 Z1577 32),(R Z7348 u89 89),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2958,Z4076⟩,⟨⟨Z697,(R Z6799 u82 82),Z697,Z697⟩,⟨Z1899,(R (R Z7552 u82 82) u116 116),Z1899,Z1899⟩,(R (R Z3208 u110 110) u128 128),Z4260⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R Z7042 u89 89),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z7658 u85 85),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,Z3510,Z4438⟩⟩,⟨⟨⟨Z184,Z4718,Z184,Z184⟩,⟨(R u32 Z1426 32),(R Z7224 u83 83),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u113 Z2708 113),Z3872⟩,⟨⟨Z475,(R Z6365 u82 82),Z475,Z475⟩,⟨(R u32 Z1630 32),(R (R (R Z7491 u82 82) u83 83) u98 98),(R u32 Z1630 32),(R u32 Z1630 32)⟩,Z3005,Z4126⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6823 u85 85) u116 116),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z7571 u83 83) u85 85),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R u111 Z3256 111),Z4294⟩,⟨⟨(R u32 Z1203 32),(R (R Z7089 u82 82) u116 116),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2239 u108 108),(R Z7708 u89 89),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3589,Z4482⟩⟩,⟨⟨⟨Z261,Z4985,Z261,Z261⟩,⟨Z1484,(R (R Z7307 u82 82) u83 83),Z1484,Z1484⟩,Z2780,Z3976⟩,⟨⟨Z529,(R Z6717 u82 82),Z529,Z529⟩,⟨(R u50 Z1724 50),(R (R Z7509 u82 82) u85 85),(R u50 Z1724 50),(R u50 Z1724 50)⟩,Z3077,Z4170⟩,⟨⟨(R (R Z959 u17 17) u51 51),(R Z6873 u116 116),(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u111 Z2021 111),(R (R Z7595 u83 83) u98 98),(R u111 Z2021 111),(R u111 Z2021 111)⟩,Z3337,Z4342⟩,⟨⟨(R u96 Z1242 96),(R Z7109 u85 85),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u111 (R u77 Z2334 77) 111),(R Z7741 u98 98),(R u111 (R u77 Z2334 77) 111),(R u111 (R u77 Z2334 77) 111)⟩,Z3651,Z4542⟩⟩,⟨⟨⟨Z320,Z5383,Z320,Z320⟩,⟨(R u32 Z1535 32),(R Z7325 u83 83),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R Z2839 u115 115),Z4026⟩,⟨⟨Z599,Z6761,Z599,Z599⟩,⟨Z1821,(R (R Z7529 u82 82) u98 98),Z1821,Z1821⟩,Z3135,Z4216⟩,⟨⟨(R (R Z1065 u17 17) u53 53),(R (R Z6953 u82 82) u116 116),(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R (R Z2108 u33 33) u57 57),(R (R (R Z7633 u85 85) u89 89) u98 98),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,Z3451,Z4392⟩,⟨⟨Z1327,Z7143,Z1327,Z1327⟩,⟨(R u112 (R u111 Z2428 111) 112),Z7801,(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,Z3708,Z4588⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4602,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1349,(R Z7159 u116 116),Z1349,Z1349⟩,⟨(R u112 (R u111 Z2433 111) 112),(R Z7821 u116 116),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,Z3737⟩,⟨⟨Z336,Z5592,Z336,Z336⟩,⟨(R u96 Z1556 96),(R Z7330 u83 83),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2870,Z4054⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z6768 u89 89),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1844,(R Z7535 u82 82),Z1844,Z1844⟩,Z3156,Z4228⟩,⟨⟨Z1100,(R Z6967 u83 83),Z1100,Z1100⟩,⟨(R Z2135 u73 73),(R (R Z7639 u85 85) u89 89),(R Z2135 u73 73),(R Z2135 u73 73)⟩,Z3462,Z4410⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4670,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z7207 u82 82),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,(R u50 (R u49 Z2525 49) 50),Z3831⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z6193 u98 98),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u32 Z1582 32),Z7368,(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2965,Z4086⟩,⟨⟨Z724,(R Z6805 u82 82),Z724,Z724⟩,⟨Z1925,(R Z7557 u82 82),Z1925,Z1925⟩,(R Z3234 u47 47),Z4270⟩,⟨⟨Z1161,(R Z7056 u85 85),Z1161,Z1161⟩,⟨Z2204,(R Z7678 u85 85),Z2204,Z2204⟩,Z3524,Z4450⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4737,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1445 96),(R (R Z7242 u89 89) u116 116),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2734,Z3877⟩,⟨⟨Z504,(R (R Z6425 u83 83) u116 116),Z504,Z504⟩,⟨(R u96 Z1643 96),(R (R Z7497 u82 82) u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z3031,Z4142⟩,⟨⟨Z895,(R (R Z6833 u89 89) u116 116),Z895,Z895⟩,⟨Z1989,(R (R (R Z7582 u83 83) u89 89) u116 116),Z1989,Z1989⟩,Z3319,Z4312⟩,⟨⟨(R u32 Z1215 32),(R (R Z7095 u83 83) u85 85),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2253 48),(R Z7716 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3615,Z4496⟩⟩,⟨⟨⟨Z288,Z5200,Z288,Z288⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z7312 u82 82),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,Z2787,Z3988⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z6736 u85 85),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1765,(R (R Z7515 u82 82) u89 89),Z1765,Z1765⟩,(R (R Z3101 u108 108) u128 128),Z4192⟩,⟨⟨Z992,Z6897,Z992,Z992⟩,⟨(R u48 Z2035 48),(R (R Z7606 u83 83) u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3388,Z4358⟩,⟨⟨Z1255,(R Z7119 u89 89),Z1255,Z1255⟩,⟨(R u77 Z2341 77),(R (R Z7755 u98 98) u116 116),(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3668,Z4558⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4618,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1358 u82 82) u89 89),Z7169,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R u112 (R u111 Z2437 111) 112),Z7852,(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,Z3758⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R Z5973 u82 82),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1560 96),(R (R Z7337 u85 85) u116 116),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R (R (R Z2892 u104 104) u116 116) u128 128),Z4062⟩,⟨⟨(R u77 Z660 77),Z6777,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116),(R (R Z7540 u82 82) u116 116),(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116),(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116)⟩,Z3182,Z4242⟩,⟨⟨Z1114,(R Z6990 u89 89),Z1114,Z1114⟩,⟨Z2145,(R (R Z7644 u85 85) u98 98),Z2145,Z2145⟩,Z3467,Z4424⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4686,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1413,(R Z7212 u82 82),Z1413,Z1413⟩,(R u50 (R u49 Z2530 49) 50),Z3855⟩,⟨⟨(R u1 Z415 1),Z6285,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u96 Z1602 96),(R Z7384 u116 116),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2988,Z4098⟩,⟨⟨(R Z749 u47 47),(R (R Z6812 u83 83) u116 116),(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1934,(R Z7562 u82 82),Z1934,Z1934⟩,(R u111 Z3249 111),Z4278⟩,⟨⟨Z1184,(R (R Z7082 u82 82) u83 83),Z1184,Z1184⟩,⟨(R Z2214 u47 47),(R (R (R Z7691 u89 89) u98 98) u116 116),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3555,Z4462⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4924,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1452 96),(R Z7255 u98 98),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2749,Z3881⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R Z6469 u85 85) u116 116),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1649 96),(R (R (R Z7501 u82 82) u85 85) u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R Z3046 u115 115),Z4154⟩,⟨⟨Z900,(R (R Z6842 u98 98) u116 116),Z900,Z900⟩,⟨(R Z2001 u47 47),(R (R Z7586 u83 83) u89 89),(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z3325,Z4326⟩,⟨⟨(R u32 Z1221 32),(R Z7099 u83 83),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2261 48),(R Z7725 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3619,Z4510⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5236,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1522 32),(R Z7316 u82 82),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2807,Z4002⟩,⟨⟨Z565,Z6748,Z565,Z565⟩,⟨(R (R Z1789 u33 33) u51 51),(R (R Z7522 u82 82) u98 98),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,Z3108,Z4200⟩,⟨⟨Z1010,Z6915,Z1010,Z1010⟩,⟨(R u48 Z2044 48),(R (R Z7619 u83 83) u116 116),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3397,Z4370⟩,⟨⟨(R (R Z1280 u17 17) u57 57),(R Z7126 u89 89),(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R u48 Z2352 48),(R Z7764 u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3682,Z4568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4638,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1371,(R Z7177 u89 89),Z1371,Z1371⟩,(R u48 (R Z2471 u47 47) 48),Z3762⟩,⟨⟨Z354,(R Z6061 u98 98),Z354,Z354⟩,⟨(R u32 Z1574 32),(R Z7345 u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u113 Z2933 113),Z4070⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),(R (R Z6796 u82 82) u98 98),(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z7548 u82 82),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,Z3202,Z4254⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z7014,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2172,(R (R Z7648 u85 85) u98 98),Z2172,Z2172⟩,Z3503,Z4432⟩⟩,⟨⟨⟨Z160,Z4706,Z160,Z160⟩,⟨(R u32 Z1420 32),(R Z7220 u83 83),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2646,Z3863⟩,⟨⟨Z459,(R (R Z6359 u82 82) u89 89),Z459,Z459⟩,⟨(R u96 Z1606 96),Z7397,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R Z2996 u114 114),Z4118⟩,⟨⟨(R u111 (R u77 Z765 77) 111),(R Z6817 u83 83),(R u111 (R u77 Z765 77) 111),(R u111 (R u77 Z765 77) 111)⟩,⟨Z1960,(R (R (R Z7567 u83 83) u85 85) u89 89),Z1960,Z1960⟩,(R u111 Z3253 111),Z4288⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R Z7086 u82 82),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u111 Z2232 111),(R Z7700 u89 89),(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3561,Z4474⟩⟩,⟨⟨⟨Z247,Z4946,Z247,Z247⟩,⟨Z1463,(R Z7280 u116 116),Z1463,Z1463⟩,Z2762,Z3885⟩,⟨⟨Z522,(R Z6557 u98 98),Z522,Z522⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7506 u82 82) u85 85) u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3052,Z4164⟩,⟨⟨(R Z904 u17 17),(R Z6870 u116 116),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u111 Z2017 111),(R (R (R Z7591 u83 83) u98 98) u116 116),(R u111 Z2017 111),(R u111 Z2017 111)⟩,Z3331,Z4334⟩,⟨⟨(R u96 Z1236 96),(R Z7105 u83 83),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2318 u13 13) u47 47),(R (R Z7735 u98 98) u116 116),(R (R Z2318 u13 13) u47 47),(R (R Z2318 u13 13) u47 47)⟩,Z3645,Z4526⟩⟩,⟨⟨⟨Z308,Z5248,Z308,Z308⟩,⟨(R u32 Z1532 32),(R (R Z7322 u83 83) u98 98),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R Z2834 u115 115),Z4016⟩,⟨⟨Z591,(R Z6754 u98 98),Z591,Z591⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z7526 u82 82) u98 98),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R (R Z3130 u53 53) u57 57),Z4210⟩,⟨⟨(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R Z6949 u82 82) u98 98),(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,⟨Z2083,(R Z7628 u83 83),Z2083,Z2083⟩,Z3434,Z4384⟩,⟨⟨Z1315,(R Z7135 u98 98),Z1315,Z1315⟩,⟨(R u48 Z2362 48),(R Z7783 u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3703,Z4582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4650,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1377,(R (R Z7202 u82 82) u83 83),Z1377,Z1377⟩,(R u113 Z2519 113),Z3824⟩,⟨⟨Z380,Z6153,Z380,Z380⟩,⟨(R u32 Z1578 32),(R Z7350 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2959,Z4078⟩,⟨⟨(R u77 Z702 77),(R (R Z6800 u82 82) u116 116),(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R Z1920 u69 69),(R (R Z7553 u82 82) u116 116),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R (R Z3210 u110 110) u128 128),Z4262⟩,⟨⟨Z1148,Z7049,Z1148,Z1148⟩,⟨(R (R Z2187 u98 98) u110 110),(R Z7663 u85 85),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,Z3515,Z4442⟩⟩,⟨⟨⟨Z185,Z4722,Z185,Z185⟩,⟨(R u32 Z1430 32),(R Z7225 u83 83),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u113 Z2712 113),Z3873⟩,⟨⟨Z478,(R Z6381 u82 82),Z478,Z478⟩,⟨(R u32 Z1631 32),(R (R Z7493 u82 82) u83 83),(R u32 Z1631 32),(R u32 Z1631 32)⟩,Z3006,Z4128⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6825 u85 85),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1975 u98 98) u110 110),(R (R (R Z7578 u83 83) u89 89) u98 98),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,(R u48 (R u32 Z3274 32) 48),Z4298⟩,⟨⟨(R u32 Z1206 32),(R Z7090 u82 82),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2243 48),(R Z7710 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3591,Z4486⟩⟩,⟨⟨⟨Z262,Z5014,Z262,Z262⟩,⟨(R Z1489 u13 13),(R (R Z7308 u82 82) u85 85),(R Z1489 u13 13),(R Z1489 u13 13)⟩,(R Z2781 u114 114),Z3978⟩,⟨⟨Z531,(R Z6721 u98 98),Z531,Z531⟩,⟨(R u50 Z1726 50),(R (R Z7510 u82 82) u85 85),(R u50 Z1726 50),(R u50 Z1726 50)⟩,Z3078,Z4174⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z6881,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z2022,(R Z7598 u83 83),Z2022,Z2022⟩,Z3339,Z4344⟩,⟨⟨(R u96 Z1244 96),(R Z7110 u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u111 Z2335 111),(R (R Z7742 u98 98) u116 116),(R u111 Z2335 111),(R u111 Z2335 111)⟩,Z3656,Z4546⟩⟩,⟨⟨⟨Z323,Z5385,Z323,Z323⟩,⟨(R u96 Z1546 96),(R (R Z7326 u83 83) u116 116),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2840,Z4030⟩,⟨⟨Z605,Z6762,Z605,Z605⟩,⟨Z1822,(R (R Z7530 u82 82) u98 98),Z1822,Z1822⟩,Z3141,Z4218⟩,⟨⟨(R (R Z1067 u17 17) u53 53),(R Z6954 u82 82),(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R (R Z2109 u33 33) u57 57),(R (R Z7634 u85 85) u89 89),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,Z3452,Z4394⟩,⟨⟨Z1328,Z7148,Z1328,Z1328⟩,⟨(R u112 (R u111 Z2429 111) 112),Z7810,(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,Z3719,Z4590⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21026 ok21026)
