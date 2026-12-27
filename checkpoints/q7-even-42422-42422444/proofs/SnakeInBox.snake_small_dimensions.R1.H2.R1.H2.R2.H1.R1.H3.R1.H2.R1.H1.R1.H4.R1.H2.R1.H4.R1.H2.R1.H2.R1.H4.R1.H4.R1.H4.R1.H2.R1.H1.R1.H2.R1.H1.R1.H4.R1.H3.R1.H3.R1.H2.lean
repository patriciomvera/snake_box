import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s31837 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 57349) (lf 57349)) (node (lf 270353) (lf 837756400163045406) (lf 270353) (lf 270353)) (node (lf 1630279) (lf 1157554859894734918) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 7453223280784909303834) (lf 16846250187) (lf 16846250187))) (node (node (lf 1812062219) (lf 7379472327789397770256) (lf 1812062219) (lf 1812062219)) (node (lf 15906218125) (lf 9372080991117006307372) (lf 15906218125) (lf 15906218125)) (node (lf 61028197556295) (lf 7231871349203642138632) (lf 61028197556295) (lf 61028197556295)) (node (lf 1702429936633724986) (lf 945846089083928612) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1237139) (lf 6862972505321892069400) (lf 1237139) (lf 1237139)) (node (lf 34638307680279) (lf 725162012505718792) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232641470487) (lf 7231871351402665394188) (lf 52232641470487) (lf 52232641470487)) (node (lf 3440913) (lf 909835983762571334) (lf 3440913) (lf 3440913))) (node (node (lf 32437673631771) (lf 6862963500321660567580) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107373) (lf 1157532866709061658) (lf 12685107373) (lf 12685107373)) (node (lf 16980353243) (lf 7453367389375915655182) (lf 16980353243) (lf 16980353243)) (lf 3227973))) (node (node (node (lf 1122437) (lf 878297595049787416) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 8043735266125826129950) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 115456103563297) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104396091597) (lf 801725403449671706) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 86321394720901) (lf 8043744265628499492880) (lf 86321394720901) (lf 86321394720901)) (node (lf 855780697969049742) (lf 9372080992216517935150) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 999913480378695822) (lf 7453376393276635529224) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16980484285) (lf 9224254833649393369126) (lf 16980484285) (lf 16980484285))) (node (node (lf 12147990681) (lf 7527091320773662916632) (lf 12147990681) (lf 12147990681)) (node (lf 12819292311) (lf 1157509776025010188) (lf 12819292311) (lf 12819292311)) (node (lf 5973385241) (lf 7748524300655548481548) (lf 5973385241) (lf 5973385241)) (node (lf 3244315) (lf 1126015363751723090) (lf 3244315) (lf 3244315))) (node (node (lf 102814874558611) (lf 8855274910680699322396) (lf 102814874558611) (lf 102814874558611)) (node (lf 8523341871) (lf 909817295487451172) (lf 8523341871) (lf 8523341871)) (node (lf 8523603999) (lf 1062927584767868942) (lf 8523603999) (lf 8523603999)) (lf 3359055))) (node (node (node (lf 2617434119) (lf 927848737165393964) (lf 2617434119) (lf 2617434119)) (node (lf 101716168335497) (lf 7379517376979811090472) (lf 101716168335497) (lf 101716168335497)) (node (lf 1486237360290619402) (lf 9224002615577585745928) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1974385) (lf 945840591525789722) (lf 1974385) (lf 1974385))) (node (node (lf 43431850270727) (lf 6862900447727854010392) (lf 43431850270727) (lf 43431850270727)) (node (lf 1378133375436881971) (lf 981886981401952314) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027399313) (lf 6051171644292049518604) (lf 14027399313) (lf 14027399313)) (node (lf 1056881) (lf 7305793456577180106802) (lf 1056881) (lf 1056881))) (node (node (lf 17044108140551) (lf 9371846792941266337816) (lf 17044108140551) (lf 17044108140551)) (node (lf 12416524441) (lf 1157562552583929868) (lf 12416524441) (lf 12416524441)) (node (lf 67626072694859) (lf 7453160223793056235534) (lf 67626072694859) (lf 67626072694859)) (lf 3326245)) (node (node (lf 10478164998020239958042) (lf 9371927859933582409756) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 96718788214909369626001440) (lf 1157536166049300518) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1056857) (lf 7231871356900223533078) (lf 1056857) (lf 1056857)) (lf 3318163))) (node (node (node (lf 79791760605869319544422404) (lf 7379382255796850196496) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15704998060) (lf 927833890268758056) (lf 15704998060) (lf 15704998060)) (node (lf 100344827939109294114897932) (lf 7231817306008113594376) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1753270) (lf 801730901007810596) (lf 1753270) (lf 1753270))) (node (node (lf 9346855575561) (lf 7379454317788934766616) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622771) (lf 1144026463994839116) (lf 12416622771) (lf 12416622771)) (node (lf 12544200349672429731908) (lf 7231817308207136849932) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3416479) (lf 1062947375977168946) (lf 3416479) (lf 3416479))) (node (node (lf 118208171548823) (lf 6198817663272125448220) (lf 118208171548823) (lf 118208171548823)) (node (lf 16845856947) (lf 738678859641421846) (lf 16845856947) (lf 16845856947)) (node (lf 9224371956933029609626) (lf 738668411596603406) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3375413)) (node (node (lf 34636696838159) (lf 7527046288075924013086) (lf 34636696838159) (lf 34636696838159)) (node (lf 9445588753034933305504) (lf 891820489163980868) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1712289) (lf 8707754997987748134934) (lf 1712289) (lf 1712289)) (lf 3506545)))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 1204357) (lf 1204357)) (node (lf 1319057) (lf 7600959365160463040542) (lf 1319057) (lf 1319057)) (node (lf 5839118407) (lf 141300532625478) (lf 5839118407) (lf 5839118407)) (node (lf 68727060930637) (lf 9224110711864247484442) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 15944059559947) (lf 7379517363785671557136) (lf 15944059559947) (lf 15944059559947)) (node (lf 130304812884109) (lf 7600959373956556062766) (lf 130304812884109) (lf 130304812884109)) (node (lf 61028197523471) (lf 8707610875103090622472) (lf 61028197523471) (lf 61028197523471)) (node (lf 1144052860663447770) (lf 7231925408891845099558) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 10403111059) (lf 7822203197156533583896) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957911) (lf 801729253485199368) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564384967) (lf 8707610877302113878028) (lf 14564384967) (lf 14564384967)) (node (lf 3162391) (lf 9224317901636362715206) (lf 3162391) (lf 3162391))) (node (node (lf 50031738724379) (lf 6715398554930970476572) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058205) (lf 1157540563290570778) (lf 12685058205) (lf 12685058205)) (node (lf 14832803997) (lf 7453376396575170412558) (lf 14832803997) (lf 14832803997)) (lf 3211591))) (node (node (node (lf 11074117765) (lf 963877532842246168) (lf 11074117765) (lf 11074117765)) (node (lf 100067236446375) (lf 9298140884738121613342) (lf 100067236446375) (lf 100067236446375)) (node (lf 14027399365) (lf 1157562557281550418) (lf 14027399365) (lf 14027399365)) (node (lf 1135039063399416012) (lf 7748515301152875118618) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 774704907479523460) (lf 6420169582758764707864) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879702701) (lf 9372026952319524274228) (lf 11879702701) (lf 11879702701)) (node (lf 5436448841) (lf 9224263824355973709832) (lf 5436448841) (lf 5436448841)) (node (lf 69827243663423) (lf 891803993067012134) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 14295670937) (lf 8043600154838469885976) (lf 14295670937) (lf 14295670937)) (node (lf 3825655861) (lf 747686058225090572) (lf 3825655861) (lf 3825655861)) (node (lf 14564384969) (lf 7748542315054057996300) (lf 14564384969) (lf 14564384969)) (lf 3375389)) (node (node (lf 120407194820755) (lf 7527172387765978988572) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819325087) (lf 1157554857613033508) (lf 12819325087) (lf 12819325087)) (node (lf 14967070879) (lf 6125012669280108625942) (lf 14967070879) (lf 14967070879)) (lf 3195219))) (node (node (node (lf 13745036271623) (lf 981891933230809140) (lf 13745036271623) (lf 13745036271623)) (node (lf 101716168319113) (lf 819747499211669544) (lf 101716168319113) (lf 101716168319113)) (node (lf 1053955576194228418) (lf 7748272096877392019464) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 13577380161132188794928) (lf 6567788577942053109796) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 43433863667727) (lf 7822131139562495524888) (lf 43433863667727) (lf 43433863667727)) (node (lf 102816619602099) (lf 8043744296414825070664) (lf 102816619602099) (lf 102816619602099)) (node (lf 1522266157846528083) (lf 7453124193896525578252) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 3162371) (lf 7453376416366379712562) (lf 3162371) (lf 3162371))) (node (node (lf 47830433718279) (lf 7822347312344609701912) (lf 47830433718279) (lf 47830433718279)) (node (lf 67624059232283) (lf 747686058359308302) (lf 67624059232283) (lf 67624059232283)) (node (lf 104576584825608357357961290) (lf 6125012664882062114830) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3309863)) (node (node (lf 12684861595) (lf 6641584558137745408030) (lf 12684861595) (lf 12684861595)) (node (lf 1564833) (lf 91270270533670) (lf 1564833) (lf 1564833)) (node (lf 1827033) (lf 747680008897871894) (lf 1827033) (lf 1827033)) (lf 3473761))) (node (node (node (lf 92919001391241) (lf 6715317483540607893520) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926403915789) (lf 9372026945722454507560) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793849485) (lf 8707556831907562078216) (lf 121509793849485) (lf 121509793849485)) (node (lf 206716776947768) (lf 882795694300626980) (lf 206716776947768) (lf 206716776947768))) (node (node (lf 82209907429036952849072140) (lf 7895963151853741735960) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12148170917) (lf 9371927887421373104206) (lf 12148170917) (lf 12148170917)) (node (lf 14832804051) (lf 8707556834106585333772) (lf 14832804051) (lf 14832804051)) (node (lf 3547567) (lf 8707755023276515573828) (lf 3547567) (lf 3547567))) (node (node (lf 963870386017198226) (lf 7526983236581629083676) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1548349) (lf 882794047717539862) (lf 1548349) (lf 1548349)) (node (lf 6241869909) (lf 7305658328797149446158) (lf 6241869909) (lf 6241869909)) (lf 3506487)) (node (node (lf 105014032031895) (lf 7527055295275178770462) (lf 105014032031895) (lf 105014032031895)) (node (lf 1728707) (lf 1062957275004371012) (lf 1728707) (lf 1728707)) (node (lf 909383) (lf 8707773012386257649686) (lf 909383) (lf 909383)) (lf 3449251)))) (node (node (node (node (lf 1089541) (lf 3473791) (lf 1089541) (lf 1089541)) (node (lf 1315075283132653572) (lf 900806794946347038) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 113263121064130) (lf 1062960573539254346) (lf 113263121064130) (lf 113263121064130)) (node (lf 1639378441600868428) (lf 7748380193164053757978) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 42333143965709) (lf 7527109330774125920272) (lf 42333143965709) (lf 42333143965709)) (node (lf 61026049777679) (lf 900815591039369262) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858267791) (lf 7305712368694143107080) (lf 114912858267791) (lf 114912858267791)) (node (lf 1144052309766652090) (lf 8707664934791293583398) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 14161240211) (lf 9297942723055982067736) (lf 14161240211) (lf 14161240211)) (node (lf 12416639127) (lf 945844441561317384) (lf 12416639127) (lf 12416639127)) (node (lf 14967038103) (lf 7305712370893166362636) (lf 14967038103) (lf 14967038103)) (node (lf 3326231) (lf 8707809069770579001418) (lf 3326231) (lf 3326231))) (node (node (lf 50031738707979) (lf 7379517370382741323804) (lf 50031738707979) (lf 50031738707979)) (node (lf 16980091037) (lf 1125988427864424474) (lf 16980091037) (lf 16980091037)) (node (lf 1826911) (lf 9224263827654508593166) (lf 1826911) (lf 1826911)) (lf 3244363))) (node (node (node (lf 13221798021) (lf 878294296917508126) (lf 13221798021) (lf 13221798021)) (node (lf 1384489) (lf 7379472340983537303592) (lf 1384489) (lf 1384489)) (node (lf 14564270217) (lf 5682227753418909384712) (lf 14564270217) (lf 14564270217)) (node (lf 8523751535) (lf 7748524308352129875994) (lf 8523751535) (lf 8523751535))) (node (node (lf 918828892453707908) (lf 7600761203478323494936) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879686313) (lf 7896107285733515526202) (lf 11879686313) (lf 11879686313)) (node (lf 14027448525) (lf 9224281838754483224584) (lf 14027448525) (lf 14027448525)) (node (lf 17114816735) (lf 909818391576526886) (lf 17114816735) (lf 17114816735))) (node (node (lf 14295670917) (lf 7600896311467144855576) (lf 14295670917) (lf 14295670917)) (node (lf 3825541145) (lf 891801246301208588) (lf 3825541145) (lf 3825541145)) (node (lf 14564270233) (lf 945832894944395276) (lf 14564270233) (lf 14564270233)) (lf 3490077)) (node (node (lf 981886983952629915) (lf 9298077833243826683932) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325175) (lf 1157562554194542628) (lf 17114325175) (lf 17114325175)) (node (lf 17114587343) (lf 7748326147769501958166) (lf 17114587343) (lf 17114587343)) (lf 3342675))) (node (node (node (lf 40134925950983) (lf 981897981551394894) (lf 40134925950983) (lf 40134925950983)) (node (lf 12416524425) (lf 7600959370658021179432) (lf 12416524425) (lf 12416524425)) (node (lf 44535388921925) (lf 5682272789415183171592) (lf 44535388921925) (lf 44535388921925)) (node (lf 2064596) (lf 7748380198661611896868) (lf 2064596) (lf 2064596))) (node (node (lf 113811198713999) (lf 711652312061558808) (lf 113811198713999) (lf 113811198713999)) (node (lf 100067639189650) (lf 9298086866831360507980) (lf 100067639189650) (lf 100067639189650)) (node (lf 120410953392339) (lf 6124994649384040972300) (lf 120410953392339) (lf 120410953392339)) (node (lf 3227907) (lf 9224263847445717893170) (lf 3227907) (lf 3227907))) (node (node (lf 47832446984199) (lf 9298086838244058185752) (lf 47832446984199) (lf 47832446984199)) (node (lf 12685107379) (lf 891801246435426318) (lf 12685107379) (lf 12685107379)) (node (lf 138003676356763) (lf 7748326143371455447054) (lf 138003676356763) (lf 138003676356763)) (lf 3457325)) (node (node (lf 14832345229) (lf 7527028273677414498334) (lf 14832345229) (lf 14832345229)) (node (lf 1548449) (lf 1157532868319674418) (lf 1548449) (lf 1548449)) (node (lf 1810649) (lf 8707664925995200561174) (lf 1810649) (lf 1810649)) (lf 3178861))) (node (node (node (lf 756688309946753156) (lf 8043483056850111528976) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11879686309) (lf 7600977387255553949740) (lf 11879686309) (lf 11879686309)) (node (lf 8707854109071898132676) (lf 7231862342004387381256) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056315) (lf 8707755005684329529380) (lf 2056315) (lf 2056315))) (node (node (lf 114908697059469) (lf 9371702677753190219800) (lf 114908697059469) (lf 114908697059469)) (node (lf 1515701) (lf 9372026973210245202010) (lf 1515701) (lf 1515701)) (node (lf 14564368581) (lf 7231862344203410636812) (lf 14564368581) (lf 14564368581)) (node (lf 3178765) (lf 909834884250943556) (lf 3178765) (lf 3178765))) (node (node (lf 10330573028833030774792) (lf 8855148809891132719132) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8389107771) (lf 1062938032812687382) (lf 8389107771) (lf 8389107771)) (node (lf 6241820749) (lf 747675610851360782) (lf 6241820749) (lf 6241820749)) (lf 3408193)) (node (node (lf 8191075032088930599054) (lf 7379517371482252951582) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1459208065542299652) (lf 1126007669787672644) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1966280) (lf 9224317875248083648534) (lf 1966280) (lf 1966280)) (lf 3187075)))) (node (node (node (node (lf 2483134469) (lf 927848735286345744) (lf 2483134469) (lf 2483134469)) (node (lf 810742502202318980) (lf 8043699237328807100446) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 44535120453701) (lf 1126010968322555978) (lf 44535120453701) (lf 44535120453701)) (node (lf 1639378441399271468) (lf 7305712378589747757082) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 80999653353768227677749252) (lf 8043699229632225706000) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 9371864819434403758126) (lf 12819226791) (lf 12819226791)) (node (lf 999913480378728646) (lf 7305793433487435923464) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 114852675792889672121417788) (lf 7453367402570055188518) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14295441555) (lf 7600869289869380583448) (lf 14295441555) (lf 14295441555)) (node (lf 12282388647) (lf 725157614727577612) (lf 12282388647) (lf 12282388647)) (node (lf 5973401685) (lf 7453367388276404027404) (lf 5973401685) (lf 5973401685)) (node (lf 3490073) (lf 9224434997425697816650) (lf 3490073) (lf 3490073))) (node (node (lf 10404369013426366930954) (lf 7379535384781250838556) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8523341883) (lf 801730902282879012) (lf 8523341883) (lf 8523341883)) (node (lf 6376087583) (lf 9224281842053018107918) (lf 6376087583) (lf 6376087583)) (lf 3375437))) (node (node (node (lf 4764803079) (lf 981891931754414110) (lf 4764803079) (lf 4764803079)) (node (lf 92919941079177) (lf 7600842277067709333544) (lf 92919941079177) (lf 92919941079177)) (node (lf 1486237360290627659) (lf 7305541231908302716936) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 69826572574767) (lf 7748542322750639390746) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 25839664226315) (lf 6346391613663047041048) (lf 25839664226315) (lf 25839664226315)) (node (lf 16174686377) (lf 8043708259921224646714) (lf 16174686377) (lf 16174686377)) (node (lf 14027432137) (lf 1062924286232985608) (lf 14027432137) (lf 14027432137)) (node (lf 2105473) (lf 9224317884044176670758) (lf 2105473) (lf 2105473))) (node (node (lf 954862087250788484) (lf 7822320290746845429784) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12416639145) (lf 1062938032141598732) (lf 12416639145) (lf 12416639145)) (node (lf 67626206978075) (lf 5682272792713718054926) (lf 67626206978075) (lf 67626206978075)) (lf 3195173)) (node (node (lf 51129237069837) (lf 8043744272225569259548) (lf 51129237069837) (lf 51129237069837)) (node (lf 9371806279240076607646) (lf 891803996489564198) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1056863) (lf 7305649325995941199894) (lf 1056863) (lf 1056863)) (lf 3359063))) (node (node (node (lf 22541666230281) (lf 1135026965952036954) (lf 22541666230281) (lf 22541666230281)) (node (lf 15772115117) (lf 900812292504485928) (lf 15772115117) (lf 15772115117)) (node (lf 59928551710733) (lf 7748308125674411048968) (lf 59928551710733) (lf 59928551710733)) (node (lf 16913170612) (lf 7305712384087305895972) (lf 16913170612) (lf 16913170612))) (node (node (lf 113261375783055) (lf 6420223625954293252120) (lf 113261375783055) (lf 113261375783055)) (node (lf 31339638579237) (lf 9371927886321861476428) (lf 31339638579237) (lf 31339638579237)) (node (lf 981902380672499858) (lf 9224047653772882788364) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3293443) (lf 9224281861844227407922) (lf 3293443) (lf 3293443))) (node (node (lf 10256777044239291965446) (lf 963853891194765336) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 138001528610995) (lf 1062938032275816462) (lf 138001528610995) (lf 138001528610995)) (node (lf 138003407790235) (lf 6125057700878335901710) (lf 138003407790235) (lf 138003407790235)) (lf 3227955)) (node (node (lf 34636696870935) (lf 8043537107742221467678) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105529) (lf 1062947379399721010) (lf 2105529) (lf 2105529)) (node (lf 1777873) (lf 7748515298953851863062) (lf 1777873) (lf 1777873)) (lf 3285391))) (node (node (node (lf 900812294652559497) (lf 7526983229984559317008) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11611185293) (lf 8043708252224643252268) (lf 11611185293) (lf 11611185293)) (node (lf 8707854107422429315212) (lf 8707601867903835865096) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69827243499579) (lf 8707773020082839044132) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 6493974569610265067656) (lf 7600833261072361553944) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1482917) (lf 111061479989322) (lf 1482917) (lf 1482917)) (node (lf 1810645) (lf 8707601870102859120652) (lf 1810645) (lf 1810645)) (node (lf 3162383) (lf 9224317900536851087428) (lf 3162383) (lf 3162383))) (node (node (lf 12416393353) (lf 6862945485923151052828) (lf 12416393353) (lf 12416393353)) (node (lf 4094009373) (lf 1157515274522755098) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 7748434229762512535566) (lf 6241755165) (lf 6241755165)) (lf 3522881)) (node (node (lf 1318945) (lf 7600896314765679738910) (lf 1318945) (lf 1318945)) (node (lf 954875284611965122) (lf 909835985037639750) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16107765928) (lf 6125057707475405668378) (lf 16107765928) (lf 16107765928)) (lf 3277179))))) (node (node (node (node (node (lf 90117) (lf 3441021) (lf 90117) (lf 90117)) (node (lf 1319071) (lf 9297996769550045495326) (lf 1319071) (lf 1319071)) (node (lf 5302198343) (lf 108859033698337) (lf 5302198343) (lf 5302198343)) (node (lf 2056427) (lf 7748371185964799000602) (lf 2056427) (lf 2056427))) (node (node (lf 5033287691) (lf 8043555114444149587984) (lf 5033287691) (lf 5033287691)) (node (lf 130304007577741) (lf 7379508373079091216430) (lf 130304007577741) (lf 130304007577741)) (node (lf 43435743043599) (lf 7305658325498614562824) (lf 43435743043599) (lf 43435743043599)) (node (lf 140204713140459) (lf 9224317882944665042980) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1269907) (lf 7379481339386699038744) (lf 1269907) (lf 1269907)) (node (lf 30239992635415) (lf 725164211529007112) (lf 30239992635415) (lf 30239992635415)) (node (lf 47834326425623) (lf 7305658327697637818380) (lf 47834326425623) (lf 47834326425623)) (node (lf 3457297) (lf 9224281872839343685702) (lf 3457297) (lf 3457297))) (node (node (lf 50029859676187) (lf 7379472334386467536924) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107357) (lf 891801247240732698) (lf 12685107357) (lf 12685107357)) (node (lf 14832853149) (lf 7748515294555805351950) (lf 14832853149) (lf 14832853149)) (lf 3260741))) (node (node (node (lf 11074084997) (lf 878301993096364056) (lf 11074084997) (lf 11074084997)) (node (lf 3691372583) (lf 8043744273325080887326) (lf 3691372583) (lf 3691372583)) (node (lf 14027399367) (lf 115457378861138) (lf 14027399367) (lf 14027399367)) (node (lf 139104396091565) (lf 9224173762259030786074) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 95118293082253) (lf 9372026932528314974224) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288702993) (lf 7379517383576880857140) (lf 3288702993) (lf 3288702993)) (node (lf 999912930287337614) (lf 7748524298456525225992) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9445872513899808129212) (lf 7453376409769309945894) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14295474329) (lf 7600878297068635340824) (lf 14295474329) (lf 14295474329)) (node (lf 12282290327) (lf 738678858970333196) (lf 12282290327) (lf 12282290327)) (node (lf 5973286937) (lf 8707754992490189996044) (lf 5973286937) (lf 5973286937)) (node (lf 3277083) (lf 1126029657402884204) (lf 3277083) (lf 3277083))) (node (node (lf 120407060603027) (lf 837755300651417628) (lf 120407060603027) (lf 120407060603027)) (node (lf 8523341855) (lf 945846092506480676) (lf 8523341855) (lf 8523341855)) (node (lf 14967070935) (lf 9224434964440348983310) (lf 14967070935) (lf 14967070935)) (lf 3408207))) (node (node (node (lf 4764917767) (lf 981891932693938220) (lf 4764917767) (lf 4764917767)) (node (lf 12416524455) (lf 7600878305864728363048) (lf 12416524455) (lf 12416524455)) (node (lf 120410416455883) (lf 7231763262812585050120) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856946257) (lf 1062934181837635610) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 25840603766799) (lf 7379409281792660979736) (lf 25840603766799) (lf 25840603766799)) (node (lf 168228903354419) (lf 9298140900131284402234) (lf 168228903354419) (lf 168228903354419)) (node (lf 16174948497) (lf 6124958620587021942796) (lf 16174948497) (lf 16174948497)) (node (lf 2105599) (lf 7748515314347014651954) (lf 2105599) (lf 2105599))) (node (node (lf 30238650343447) (lf 7600977376260437671960) (lf 30238650343447) (lf 30238650343447)) (node (lf 833265998702641304) (lf 725162012908371982) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 50033349713947) (lf 7748308128972945932302) (lf 50033349713947) (lf 50033349713947)) (lf 3162407)) (node (node (lf 85837127663781805736280076) (lf 9372026939125384740892) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564861) (lf 945847192018108454) (lf 1564861) (lf 1564861)) (node (lf 1056849) (lf 7305658333195195957270) (lf 1056849) (lf 1056849)) (lf 3375457))) (node (node (node (lf 84122371432581) (lf 7526956208386795044880) (lf 84122371432581) (lf 84122371432581)) (node (lf 15704998062) (lf 7896161319033439420456) (lf 15704998062) (lf 15704998062)) (node (lf 114912724082829) (lf 7305604282303086018568) (lf 114912724082829) (lf 114912724082829)) (node (lf 17047404726) (lf 7305793448880598712356) (lf 17047404726) (lf 17047404726))) (node (node (lf 26939175854089) (lf 7527028270378879615000) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685058227) (lf 9372081008709192351820) (lf 12685058227) (lf 12685058227)) (node (lf 1531274456747122770) (lf 7305604284502109274124) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 3449251) (lf 1125997771565678642) (lf 3449251) (lf 3449251))) (node (node (lf 118209782210711) (lf 6346391615862070296604) (lf 118209782210711) (lf 118209782210711)) (node (lf 138001260109979) (lf 1157515274254319638) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224362949183415074970) (lf 9224110705267177717774) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3391797)) (node (node (lf 52228882882575) (lf 8043555122140730982430) (lf 52228882882575) (lf 52228882882575)) (node (lf 1614019) (lf 909834887673495620) (lf 1614019) (lf 1614019)) (node (lf 9445732885817342951584) (lf 891795196973989910) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 7822320294045380313118) (lf 1351717) (lf 1351717)) (node (lf 12027664488512367419398) (lf 1126008769299300422) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 68727060930605) (lf 7231871359099246788634) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 15944059559941) (lf 7527091316375616405520) (lf 15944059559941) (lf 15944059559941)) (node (lf 8707709976289488437388) (lf 7822320302841473335342) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 61029271330831) (lf 747672312316477448) (lf 61029271330831) (lf 61029271330831)) (node (lf 1144052860663447738) (lf 7305712385186817523750) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 12013723795) (lf 7895990173451506008088) (lf 12013723795) (lf 12013723795)) (node (lf 12416639155) (lf 882794046778015752) (lf 12416639155) (lf 12416639155)) (node (lf 14430134471) (lf 747674511339733004) (lf 14430134471) (lf 14430134471)) (node (lf 3211543) (lf 1062958371093446726) (lf 3211543) (lf 3211543))) (node (node (lf 32437673615371) (lf 7379481341585722294300) (lf 32437673615371) (lf 32437673615371)) (node (lf 16980091061) (lf 1062938033081122842) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 7748524301755060109326) (lf 16980353229) (lf 16980353229)) (lf 3342663))) (node (node (node (lf 13221601413) (lf 878288799225069596) (lf 13221601413) (lf 13221601413)) (node (lf 11678318759) (lf 9371927861033094037534) (lf 11678318759) (lf 11678318759)) (node (lf 14564270277) (lf 141303082762348) (lf 14564270277) (lf 14564270277)) (node (lf 1135039063399415980) (lf 882790196742488090) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 918820095555379332) (lf 6862891440528599253016) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879702697) (lf 7379535399074901999670) (lf 11879702697) (lf 11879702697)) (node (lf 5436448785) (lf 7748542312855034740744) (lf 5436448785) (lf 5436448785)) (node (lf 14093889002893577273406) (lf 9224263840848648126502) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 12147990661) (lf 819738703118647320) (lf 12147990661) (lf 12147990661)) (node (lf 3825655833) (lf 801729253753634828) (lf 3825655833) (lf 3825655833)) (node (lf 14564384921) (lf 909804097925365772) (lf 14564384921) (lf 14564384921)) (lf 3391773)) (node (node (lf 120409073901723) (lf 8043681221830785957916) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325179) (lf 90170758905892) (lf 17114325179) (lf 17114325179)) (node (lf 14967038159) (lf 7231817313704694988822) (lf 14967038159) (lf 14967038159)) (lf 3227987))) (node (node (node (lf 22541129293831) (lf 981891933633462330) (lf 22541129293831) (lf 22541129293831)) (node (lf 12416524453) (lf 7379535391378320605224) (lf 12416524453) (lf 12416524453)) (node (lf 1053962173263995074) (lf 8707502788712033533960) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 16175177905) (lf 7231871364596804927524) (lf 16175177905) (lf 16175177905))) (node (node (lf 81604190059559036492267526) (lf 7895918115857467949080) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 100617462112403) (lf 963880279473832008) (lf 100617462112403) (lf 100617462112403)) (node (lf 185823237144659) (lf 7748272099076415275020) (lf 185823237144659) (lf 185823237144659)) (node (lf 3187075) (lf 7748524321546269409330) (lf 3187075) (lf 3187075))) (node (node (lf 47832447000599) (lf 7896134288639582126104) (lf 47832447000599) (lf 47832447000599)) (node (lf 67623924949019) (lf 801729253887852558) (lf 67623924949019) (lf 67623924949019)) (node (lf 104576584825608357357895706) (lf 7231817309306648477710) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3375405)) (node (node (lf 103914386186381) (lf 6715371534432717832222) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105535) (lf 141298385141798) (lf 2105535) (lf 2105535)) (node (lf 1827025) (lf 7305712376390724501526) (lf 1827025) (lf 1827025)) (lf 3490145))) (node (node (node (lf 110511187435657) (lf 6862891436130552741904) (lf 110511187435657) (lf 110511187435657)) (node (lf 11068316686594672459788) (lf 7527109346167288709164) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 130305886871693) (lf 693629116787933192) (lf 130305886871693) (lf 130305886871693)) (node (lf 1693423836756377656) (lf 9224254832549881741348) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 82209907429036952849072136) (lf 8043537104443686584344) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1482931) (lf 9372026966613175435342) (lf 1482931) (lf 1482931)) (node (lf 14295916741) (lf 693631315811188748) (lf 14295916741) (lf 14295916741)) (node (lf 3383707) (lf 891820485741428804) (lf 3383707) (lf 3383707))) (node (node (lf 963870386419851410) (lf 7600770212876601507868) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4094124085) (lf 891801246972297238) (lf 4094124085) (lf 4094124085)) (node (lf 6241869901) (lf 7453232281387094294542) (lf 6241869901) (lf 6241869901)) (lf 3359035)) (node (node (lf 105014032031887) (lf 8043564129339985739806) (lf 105014032031887) (lf 105014032031887)) (node (lf 1613893) (lf 1157554859760517188) (lf 1613893) (lf 1613893)) (node (lf 909351) (lf 909809595483504662) (lf 909351) (lf 909351)) (lf 3506553)))) (node (node (node (node (lf 872488965) (lf 3539327) (lf 872488965) (lf 872488965)) (node (lf 1315079681179164676) (lf 9298059819944828796958) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 117661167575234) (lf 1157554860163170378) (lf 117661167575234) (lf 117661167575234)) (node (lf 1639378441600868396) (lf 8707610884998695272474) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 42334217707533) (lf 8043618164838932889616) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702695) (lf 7600977388355065577518) (lf 11879702695) (lf 11879702695)) (node (lf 113813078204559) (lf 7748434226463977652232) (lf 113813078204559) (lf 113813078204559)) (node (lf 2072701) (lf 801732000519438374) (lf 2072701) (lf 2072701))) (node (node (lf 14161436819) (lf 9371729699350954491928) (lf 14161436819) (lf 14161436819)) (node (lf 105015642841255) (lf 1062938031873163272) (lf 105015642841255) (lf 105015642841255)) (node (lf 14430036119) (lf 801717706868277260) (lf 14430036119) (lf 14430036119)) (node (lf 3408153) (lf 945866979804856394) (lf 3408153) (lf 3408153))) (node (node (lf 10404224882845128286218) (lf 7527091322972686172188) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1564735) (lf 1157562553523453978) (lf 1564735) (lf 1564735)) (node (lf 6376087639) (lf 7748542316153569624078) (lf 6376087639) (lf 6376087639)) (lf 3260747))) (node (node (node (lf 1006706695) (lf 878304192522305566) (lf 1006706695) (lf 1006706695)) (node (lf 22542605918217) (lf 7600833269868454576168) (lf 22542605918217) (lf 22542605918217)) (node (lf 7969930299079227113608) (lf 6051162634893771505672) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7584211023) (lf 8707755000186771390490) (lf 7584211023) (lf 7584211023))) (node (node (lf 7527046286980976582788) (lf 7895909108658213191704) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879686289) (lf 8043699252721969889338) (lf 11879686289) (lf 11879686289)) (node (lf 14027448521) (lf 8707809033486695284744) (lf 14027448521) (lf 14027448521)) (node (lf 17114816703) (lf 9224281855247157641254) (lf 17114816703) (lf 17114816703))) (node (node (lf 810733705035399300) (lf 7896044216647034552344) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 8120639529) (lf 909815644810723340) (lf 8120639529) (lf 8120639529)) (node (lf 1794139) (lf 9224317869750525509644) (lf 1794139) (lf 1794139)) (lf 3522845)) (node (node (lf 981886983818403986) (lf 9371864809538799108124) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819226783) (lf 801732003941990438) (lf 12819226783) (lf 12819226783)) (node (lf 14966972575) (lf 8707556839604143472662) (lf 14966972575) (lf 14966972575)) (lf 3391829))) (node (node (node (lf 13745036271621) (lf 1135020368882270286) (lf 13745036271621) (lf 13745036271621)) (node (lf 6789194545579406164104) (lf 7822320299542938452008) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 51132458688581) (lf 6051207670890045292552) (lf 51132458688581) (lf 51132458688581)) (node (lf 2064564) (lf 747687705479266340) (lf 2064564) (lf 2064564))) (node (node (lf 113811198828687) (lf 9297870665461944008728) (lf 113811198828687) (lf 113811198828687)) (node (lf 102266662445202) (lf 9298122895628379537484) (lf 102266662445202) (lf 102266662445202)) (node (lf 8043744303020015894674) (lf 7305586270103599759372) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3252619) (lf 7748542335944778924082) (lf 3252619) (lf 3252619))) (node (node (lf 10256632915856673923078) (lf 9371873814539030609944) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12685107355) (lf 1157533965415399438) (lf 12685107355) (lf 12685107355)) (node (lf 138003407855819) (lf 8707556835206096961550) (lf 138003407855819) (lf 138003407855819)) (lf 3506477)) (node (node (lf 8117414157133615939724) (lf 7600815249972386922526) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105533) (lf 891810593559330866) (lf 2105533) (lf 2105533)) (node (lf 1810641) (lf 801723204426416150) (lf 1810641) (lf 1810641)) (lf 3244397))) (node (node (node (lf 900803498022609028) (lf 6346391609265000529936) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11879686285) (lf 8043699245025388494892) (lf 11879686285) (lf 11879686285)) (node (lf 8117504253868195217548) (lf 7305649318299359805448) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69827377979483) (lf 891802893555384356) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 97316511015049) (lf 6420241640352802766872) (lf 97316511015049) (lf 97316511015049)) (node (lf 12685058213) (lf 1144046255204139120) (lf 12685058213) (lf 12685058213)) (node (lf 1777877) (lf 7305649320498383061004) (lf 1777877) (lf 1777877)) (node (lf 3244301) (lf 9224281871739832057924) (lf 3244301) (lf 3244301))) (node (node (lf 10268893321) (lf 711654511084814364) (lf 10268893321) (lf 10268893321)) (node (lf 4094074925) (lf 1125988427595989014) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 9224119712466432475150) (lf 8389369941) (lf 8389369941)) (lf 3440961)) (node (node (lf 8191210140627843104918) (lf 7527091324072197799966) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1459212463588810756) (lf 1157562556342026308) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1966248) (lf 1062931982814380054) (lf 1966248) (lf 1966248)) (lf 3195259)))) (node (node (node (node (lf 4630618117) (lf 981891930814890000) (lf 4630618117) (lf 4630618117)) (node (lf 94569275629700) (lf 9298077834343338311710) (lf 94569275629700) (lf 94569275629700)) (node (lf 40136939708425) (lf 1157562556744679498) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507057873069) (lf 7453286331179692605466) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 81000833945388945089052676) (lf 9298077826646756917264) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745419407) (lf 8043708253324154880046) (lf 11745419407) (lf 11745419407)) (node (lf 8191291231262545068174) (lf 7453367386077380771848) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 14020102025498287898684) (lf 7748515307749944885286) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 12147990675) (lf 7896017195049270280216) (lf 12147990675) (lf 12147990675)) (node (lf 12282388631) (lf 725162012774154252) (lf 12282388631) (lf 12282388631)) (node (lf 5973401673) (lf 7748515293456293724172) (lf 5973401673) (lf 5973401673)) (node (lf 3522841) (lf 1126010965705211978) (lf 3522841) (lf 3522841))) (node (node (lf 10404369013426501148682) (lf 7527109337371195686940) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4228309039) (lf 882795697723179044) (lf 4228309039) (lf 4228309039)) (node (lf 6376054863) (lf 8707809036785230168078) (lf 6376054863) (lf 6376054863)) (lf 3391821))) (node (node (node (lf 1543626759) (lf 878297596123529256) (lf 1543626759) (lf 1543626759)) (node (lf 11342766245) (lf 7895990182247599030312) (lf 11342766245) (lf 11342766245)) (node (lf 12175256455500821782538) (lf 7453115184498247565320) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 8523735119) (lf 8707773014585280905242) (lf 8523735119) (lf 8523735119))) (node (node (lf 43431850270731) (lf 6420178589958019465240) (lf 43431850270731) (lf 43431850270731)) (node (lf 16174686353) (lf 9298086856935755857978) (lf 16174686353) (lf 16174686353)) (node (lf 16174948557) (lf 9224434961141814099976) (lf 16174948557) (lf 16174948557)) (node (lf 1056895) (lf 1062940778907402278) (lf 1056895) (lf 1056895))) (node (node (lf 954862087519223940) (lf 7896107267041817853976) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12416639129) (lf 1157554856002420748) (lf 12416639129) (lf 12416639129)) (node (lf 52232909905947) (lf 6124994650483552600078) (lf 52232909905947) (lf 52232909905947)) (lf 3227941)) (node (node (lf 51131384569883) (lf 8855419025868775440412) (lf 51131384569883) (lf 51131384569883)) (node (lf 499769) (lf 891803994342080550) (lf 499769) (lf 499769)) (node (lf 761945) (lf 7453223278585886048278) (lf 761945) (lf 761945)) (lf 3539287))) (node (node (node (lf 40133852274697) (lf 1144034165206794330) (lf 40133852274697) (lf 40133852274697)) (node (lf 15772115119) (lf 9298059825442386935848) (lf 15772115119) (lf 15772115119)) (node (lf 44535388872717) (lf 675614718278418440) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114521783) (lf 7453286336677250744356) (lf 17114521783) (lf 17114521783))) (node (node (lf 927837191354318991) (lf 6641584554839210524696) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 33538661834789) (lf 9298239989218691383372) (lf 33538661834789) (lf 33538661834789)) (node (lf 1744981) (lf 6051225687487578062860) (lf 1744981) (lf 1744981)) (node (lf 3318163) (lf 8707809056576439468082) (lf 3318163) (lf 3318163))) (node (node (lf 100615582834835) (lf 9371909843336049639448) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819325083) (lf 1157554856136638478) (lf 12819325083) (lf 12819325083)) (node (lf 9224371956933029675210) (lf 7305649321597894688782) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3277107)) (node (node (lf 52228882915351) (lf 756691606870229022) (lf 52228882915351) (lf 52228882915351)) (node (lf 1450145) (lf 1157554858552557618) (lf 1450145) (lf 1450145)) (node (lf 2105561) (lf 882787997719232534) (lf 2105561) (lf 2105561)) (lf 3408241))) (node (node (node (lf 1006739467) (lf 7895918111459421437968) (lf 1006739467) (lf 1006739467)) (node (lf 15906218149) (lf 8855419034664868462636) (lf 15906218149) (lf 15906218149)) (node (lf 8707854109071898083468) (lf 738665113061720072) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1702429936701104218) (lf 909817292064899108) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 7674638256168252850316) (lf 7895981166252251250712) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1499191) (lf 137449759055994) (lf 1499191) (lf 1499191)) (node (lf 1745093) (lf 738667312084975628) (lf 1745093) (lf 1745093)) (node (lf 3211535) (lf 1126007667170328644) (lf 3211535) (lf 3211535))) (node (node (lf 14564139161) (lf 7379454319987958022172) (lf 14564139161) (lf 14564139161)) (node (lf 8389107757) (lf 747686059164614682) (lf 8389107757) (lf 8389107757)) (node (lf 8389369885) (lf 8707664921597154050062) (lf 8389369885) (lf 8389369885)) (lf 3547567)) (node (node (lf 270367) (lf 7896044219945569435678) (lf 270367) (lf 270367)) (node (lf 918844288368394372) (lf 1157536168196784198) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16846266603) (lf 6567779565245240213530) (lf 16846266603) (lf 16846266603)) (lf 3309947))))) (node (node (node (node (node (lf 90119) (lf 3473789) (lf 90119) (lf 90119)) (node (lf 1319069) (lf 9371783745845017919518) (lf 1319069) (lf 1319069)) (node (lf 5839069255) (lf 108862456578118) (lf 5839069255) (lf 5839069255)) (node (lf 1925323) (lf 8707601877799440515098) (lf 1925323) (lf 1925323))) (node (node (lf 5033385995) (lf 8043564121643404345360) (lf 5033385995) (lf 5033385995)) (node (lf 103915460010125) (lf 9371783754641110941742) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232104534031) (lf 7453232278088559411208) (lf 52232104534031) (lf 52232104534031)) (node (lf 140204578791643) (lf 1062939679395774500) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 1466515) (lf 7527055291976643887128) (lf 1466515) (lf 1466515)) (node (lf 34638307581975) (lf 738678858701897736) (lf 34638307581975) (lf 34638307581975)) (node (lf 12617996333166656897094) (lf 7453232280287582666764) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 3490065) (lf 8707809067571555745862) (lf 3490065) (lf 3490065))) (node (node (lf 32437539397643) (lf 8043555121041219354652) (lf 32437539397643) (lf 32437539397643)) (node (lf 16980091067) (lf 909815645750247450) (lf 16980091067) (lf 16980091067)) (node (lf 14832804045) (lf 8707745986390446866446) (lf 14832804045) (lf 14832804045)) (lf 3293509))) (node (node (node (lf 13221568645) (lf 900827138058944536) (lf 13221568645) (lf 13221568645)) (node (lf 10846928735012546469894) (lf 8855419026968287068190) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 14564270279) (lf 141301337931858) (lf 14564270279) (lf 14564270279)) (node (lf 132507057627309) (lf 7305793443383040573466) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112711552835717) (lf 5829873772398985314328) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288670225) (lf 7896107282434980642868) (lf 3288670225) (lf 3288670225)) (node (lf 5436465225) (lf 8707754990291166740488) (lf 5436465225) (lf 5436465225)) (node (lf 2089087) (lf 7748524314949199642662) (lf 2089087) (lf 2089087))) (node (node (lf 12147957893) (lf 7822239225953552613400) (lf 12147957893) (lf 12147957893)) (node (lf 7010591510958326464662) (lf 738667313360044044) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901657) (lf 891789699415851020) (lf 8120901657) (lf 8120901657)) (lf 3293467)) (node (node (lf 120409073885339) (lf 9297996768450533867548) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325111) (lf 1062939682818326564) (lf 12819325111) (lf 12819325111)) (node (lf 14967070927) (lf 1125977980356378638) (lf 14967070927) (lf 14967070927)) (lf 3457359))) (node (node (node (lf 4765048839) (lf 900827139535339566) (lf 4765048839) (lf 4765048839)) (node (lf 11342766217) (lf 7822239234749645635624) (lf 11342766217) (lf 11342766217)) (node (lf 129207314784459) (lf 7305550239107557474312) (lf 129207314784459) (lf 129207314784459)) (node (lf 111225898279995991998988336) (lf 9224434971037418749978) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 43432789811215) (lf 7526983234382605828120) (lf 43432789811215) (lf 43432789811215)) (node (lf 168229171789875) (lf 9371927876426256826426) (lf 168229171789875) (lf 168229171789875)) (node (lf 1728595) (lf 7231763265011608305676) (lf 1728595) (lf 1728595)) (node (lf 2105597) (lf 8707746006181656166450) (lf 2105597) (lf 2105597))) (node (node (lf 47830836387863) (lf 8043699234030272217112) (lf 47830836387863) (lf 47830836387863)) (node (lf 1531963) (lf 725164211931660302) (lf 1531963) (lf 1531963)) (node (lf 67626072694811) (lf 675618016813301774) (lf 67626072694811) (lf 67626072694811)) (lf 3211559)) (node (node (lf 10478164998020239958028) (lf 6346436652957855711262) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1564857) (lf 1062940782329954342) (lf 1564857) (lf 1564857)) (node (lf 106390194915959185433296928) (lf 7453232285785140805654) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3408225))) (node (node (node (lf 92918464454789) (lf 7895891089861657165840) (lf 92918464454789) (lf 92918464454789)) (node (lf 1417261) (lf 8043744278822639026216) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 7453178234893030866952) (lf 130305886871749) (lf 130305886871749)) (node (lf 17047404726) (lf 7748515306650433257508) (lf 17047404726) (lf 17047404726))) (node (node (lf 44531361898505) (lf 7600815246673852039192) (lf 44531361898505) (lf 44531361898505)) (node (lf 12685058227) (lf 8855419053356566134862) (lf 12685058227) (lf 12685058227)) (node (lf 1531274456545771588) (lf 7453178237092054122508) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 3482023) (lf 7453376426261984362564) (lf 3482023) (lf 3482023))) (node (node (lf 819742003801809042) (lf 6862900449926877265948) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16845856923) (lf 747686058896179222) (lf 16845856923) (lf 16845856923)) (node (lf 9224371956382669815962) (lf 6567788565847425204238) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3424565)) (node (node (lf 86441664369572614550798350) (lf 6715398556030482104350) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1630403) (lf 945863684692525124) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 9224263832052555104278) (lf 1925315) (lf 1925315)) (lf 3408249)))) (node (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 7896107270340352737310) (lf 29140078370853) (lf 29140078370853)) (node (lf 118211393167559) (lf 1157562556476244038) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129722466349) (lf 7305658335394219212826) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 42332338626565) (lf 7896026197850478526480) (lf 42332338626565) (lf 42332338626565)) (node (lf 1433647) (lf 7896107279136445759534) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465414) (lf 9224119709167897591816) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144052860663316666) (lf 7453286337776762372134) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 14161207443) (lf 8043564126041450856472) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 891801246032773128) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134423) (lf 9224119711366920847372) (lf 14430134423) (lf 14430134423)) (node (lf 3227927) (lf 9224434995226674561094) (lf 3227927) (lf 3227927))) (node (node (lf 50029859659787) (lf 8043564128240474112028) (lf 50029859659787) (lf 50029859659787)) (node (lf 12684992669) (lf 1157554856941944858) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 8707754993589701623822) (lf 14832738461) (lf 14832738461)) (lf 3162443))) (node (node (node (lf 1351813) (lf 878304192388087836) (lf 1351813) (lf 1351813)) (node (lf 12215189671) (lf 9372026940224896368670) (lf 12215189671) (lf 12215189671)) (node (lf 13490495625) (lf 1157562559026380908) (lf 13490495625) (lf 13490495625)) (node (lf 1080994218401956012) (lf 9224254827052323602458) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 918828891648401540) (lf 7379400274593406222360) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702673) (lf 900819989085880374) (lf 11879702673) (lf 11879702673)) (node (lf 5436416017) (lf 8707773004689676255240) (lf 5436416017) (lf 5436416017)) (node (lf 115457138711704186097745982) (lf 7748542329347709157414) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 14295474309) (lf 9371765728147973521432) (lf 14295474309) (lf 14295474309)) (node (lf 8120639543) (lf 882794047046451212) (lf 8120639543) (lf 8120639543)) (node (lf 14564368585) (lf 9224281840953506480140) (lf 14564368585) (lf 14564368585)) (lf 3440925)) (node (node (lf 837756402579759250) (lf 7600977378459460927516) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819292335) (lf 141298250924068) (lf 12819292335) (lf 12819292335)) (node (lf 17114587351) (lf 7305604289999667413014) (lf 17114587351) (lf 17114587351)) (lf 3277139))) (node (node (node (lf 40133315338247) (lf 981896882039767116) (lf 40133315338247) (lf 40133315338247)) (node (lf 11342749833) (lf 7600896320263237877800) (lf 11342749833) (lf 11342749833)) (node (lf 1053962173398212802) (lf 639585921259388936) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1153054011597390000) (lf 7305658340891777351716) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 81605370651179753903570950) (lf 8043492068447412797464) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 102816619585683) (lf 9372026963314640552008) (lf 102816619585683) (lf 102816619585683)) (node (lf 185823505580115) (lf 639588120282644492) (lf 185823505580115) (lf 185823505580115)) (node (lf 3195139) (lf 8707755013380910923826) (lf 3195139) (lf 3195139))) (node (node (lf 30238650327047) (lf 8043708241229526974488) (lf 30238650327047) (lf 30238650327047)) (node (lf 11585104751533025091634) (lf 882794047180668942) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 138003542139035) (lf 7305604285601620901902) (lf 138003542139035) (lf 138003542139035)) (lf 3391789)) (node (node (lf 121506572230797) (lf 6862945487022662680606) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548473) (lf 1125991177113255974) (lf 1548473) (lf 1548473)) (node (lf 2105567) (lf 7453286328980669349910) (lf 2105567) (lf 2105567)) (lf 3514795))) (node (node (node (lf 110512261177481) (lf 7379400270195359711248) (lf 110512261177481) (lf 110512261177481)) (node (lf 11068532865974057410572) (lf 8043618180232095678508) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 121509793800333) (lf 6125057697579801018376) (lf 121509793800333) (lf 121509793800333)) (node (lf 1693423836756377656) (lf 7453376408669798318116) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 79724190736521) (lf 756688308335345688) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416622757) (lf 9372026969911710318676) (lf 12416622757) (lf 12416622757)) (node (lf 14295916741) (lf 6125057699778824273932) (lf 14295916741) (lf 14295916741)) (node (lf 3211529) (lf 9224263857341322543172) (lf 3211529) (lf 3211529))) (node (node (lf 10330573028833030774806) (lf 7895918118056491204636) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4094124077) (lf 909815645481811990) (lf 4094124077) (lf 4094124077)) (node (lf 8389369947) (lf 7748380186566983991310) (lf 8389369947) (lf 8389369947)) (lf 3350935)) (node (node (lf 122606218076303) (lf 7379508364282998194206) (lf 122606218076303) (lf 122606218076303)) (node (lf 1459212463857270853) (lf 107762944950340) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 581671) (lf 8707809041183276679190) (lf 581671) (lf 581671)) (lf 3539321)))) (node (node (node (node (lf 2483101701) (lf 878297594512916496) (lf 2483101701) (lf 2483101701)) (node (lf 1315079681447600132) (lf 7600977379558972555294) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 117661570228418) (lf 111061479833674) (lf 117661570228418) (lf 117661570228418)) (node (lf 1639371844329504812) (lf 747682207921127450) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 42333143932933) (lf 7527172381168909221904) (lf 42333143932933) (lf 42333143932933)) (node (lf 11879702671) (lf 8043699246124900122670) (lf 11879702671) (lf 11879702671)) (node (lf 122609439694991) (lf 8707664918298619166728) (lf 122609439694991) (lf 122609439694991)) (node (lf 68727732019293) (lf 9224173768856100552742) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10537345171) (lf 6715425574329711493144) (lf 10537345171) (lf 10537345171)) (node (lf 105015642841239) (lf 1157554855733985288) (lf 105015642841239) (lf 105015642841239)) (node (lf 8191327264458147414166) (lf 9224173754562449391628) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3424537) (lf 9224317903835385970762) (lf 3424537) (lf 3424537))) (node (node (lf 10404368998033204142090) (lf 7896026204447548293148) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4228341815) (lf 747687708901818404) (lf 4228341815) (lf 4228341815)) (node (lf 6376087631) (lf 8707773007988211138574) (lf 6376087631) (lf 6376087631)) (lf 3293515))) (node (node (node (lf 1543577607) (lf 900827138461597726) (lf 1543577607) (lf 1543577607)) (node (lf 97318121824421) (lf 6715398561528040243240) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663051) (lf 6124949611188743929864) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 891797395997245466) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 8043483061248158040088) (lf 1171471) (lf 1171471)) (node (lf 16174686381) (lf 9298077849736501100602) (lf 16174686381) (lf 16174686381)) (node (lf 16174948559) (lf 945830695921139720) (lf 16174948559) (lf 16174948559)) (node (lf 17114587327) (lf 8707809049979369701414) (lf 17114587327) (lf 17114587327))) (node (node (lf 954848893111255172) (lf 8043618169236979400728) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 8120639513) (lf 945844441829752844) (lf 8120639513) (lf 8120639513)) (node (lf 51133398278171) (lf 1062926485256241164) (lf 51133398278171) (lf 51133398278171)) (lf 3522847)) (node (node (lf 981886983952621714) (lf 8043708243428550230044) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 17114325167) (lf 882796797234806822) (lf 17114325167) (lf 17114325167)) (node (lf 17114587295) (lf 693636813369327638) (lf 17114587295) (lf 17114587295)) (lf 3424597))) (node (node (node (lf 22541129293829) (lf 1144027568137027662) (lf 22541129293829) (lf 22541129293829)) (node (lf 12550791341) (lf 7896107275837910876200) (lf 12550791341) (lf 12550791341)) (node (lf 59928551710789) (lf 6124994647185017716744) (lf 59928551710789) (lf 59928551710789)) (node (lf 1736884) (lf 9224119724561060380708) (lf 1736884) (lf 1736884))) (node (node (lf 95668115996815) (lf 9371657641756916432920) (lf 95668115996815) (lf 95668115996815)) (node (lf 102266796662930) (lf 8855419052257054507084) (lf 102266796662930) (lf 102266796662930)) (node (lf 963886882651390098) (lf 7748308127873434304524) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3260675) (lf 8707773027779420438578) (lf 3260675) (lf 3260675))) (node (node (lf 10256777031044749778950) (lf 7896161310237346398232) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 16845873339) (lf 909815644944941070) (lf 16845873339) (lf 16845873339)) (node (lf 120410684874907) (lf 693632415322816526) (lf 120410684874907) (lf 120410684874907)) (lf 3162419)) (node (node (lf 1302559) (lf 7822176178857304195102) (lf 1302559) (lf 1302559)) (node (lf 1515697) (lf 909824992068845618) (lf 1515697) (lf 1515697)) (node (lf 2105565) (lf 7305793441184017317910) (lf 2105565) (lf 2105565)) (lf 3309933))) (node (node (node (lf 900812294115631236) (lf 6862900443329807499280) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 15906250925) (lf 9298077842039919706156) (lf 15906250925) (lf 15906250925)) (node (lf 8707800064226900869260) (lf 7453223270889304653832) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69827377979451) (lf 9224263839749136498724) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 97316510998665) (lf 7379472332187444281368) (lf 97316510998665) (lf 97316510998665)) (node (lf 12685058213) (lf 9372081028500401651824) (lf 12685058213) (lf 12685058213)) (node (lf 14832804037) (lf 7453223273088327909388) (lf 14832804037) (lf 14832804037)) (node (lf 3293453) (lf 8707809066472044118084) (lf 3293453) (lf 3293453))) (node (node (lf 12416393367) (lf 9297870667660967264284) (lf 12416393367) (lf 12416393367)) (node (lf 4094074909) (lf 1157562553255018518) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 7305712371992677990414) (lf 6241820701) (lf 6241820701)) (lf 3473729)) (node (node (lf 8191210140627843104910) (lf 7379535385880762466334) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1459212463857246212) (lf 909835981346619425) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 16107765928) (lf 9224434968838395494422) (lf 16107765928) (lf 16107765928)) (lf 3219847)))) (node (node (node (node (lf 4630814725) (lf 878288798956634136) (lf 4630814725) (lf 4630814725)) (node (lf 98967322140804) (lf 9371864810638310735902) (lf 98967322140804) (lf 98967322140804)) (node (lf 119310502125765) (lf 1062964971585765458) (lf 119310502125765) (lf 119310502125765)) (node (lf 139104127639757) (lf 7748434236359582302234) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 81000834017446539126980612) (lf 9371864802941729341456) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226767) (lf 8855364992568851546158) (lf 12819226767) (lf 12819226767)) (node (lf 936862535504150670) (lf 7748515291257270468616) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16980599021) (lf 8707745999584586399782) (lf 16980599021) (lf 16980599021))) (node (node (lf 14295474323) (lf 6863008534118911098904) (lf 14295474323) (lf 14295474323)) (node (lf 105015642742935) (lf 725164211797442572) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901719) (lf 882782500161093644) (lf 8120901719) (lf 8120901719)) (node (lf 3162395) (lf 1062964968163213394) (lf 3162395) (lf 3162395))) (node (node (lf 102815008792731) (lf 7822257242551085383708) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228309023) (lf 1157532867380150308) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 945833994456023054) (lf 8523604055) (lf 8523604055)) (lf 3457357))) (node (node (node (lf 2617368583) (lf 927848736896958504) (lf 2617368583) (lf 2617368583)) (node (lf 97318121824393) (lf 7379508369780556333096) (lf 97318121824393) (lf 97318121824393)) (node (lf 1486230763086635018) (lf 7748263089678137262088) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 8523735087) (lf 909811794506760218) (lf 8523735087) (lf 8523735087))) (node (node (lf 17043571204103) (lf 6641539518842936737816) (lf 17043571204103) (lf 17043571204103)) (node (lf 1466419) (lf 9371873833230728282170) (lf 1466419) (lf 1466419)) (node (lf 14027432081) (lf 1125974681821495304) (lf 14027432081) (lf 14027432081)) (node (lf 1056893) (lf 9224434977634488516646) (lf 1056893) (lf 1056893))) (node (node (lf 954862087519273092) (lf 900803496411463704) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12416622761) (lf 88520082178060) (lf 12416622761) (lf 12416622761)) (node (lf 52232909840411) (lf 7231799294908138962958) (lf 52232909840411) (lf 52232909840411)) (lf 3260709)) (node (node (lf 10478020867438799962124) (lf 981870488727535644) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 499761) (lf 1157533967026012198) (lf 499761) (lf 499761)) (node (lf 761937) (lf 7748371183765775745046) (lf 761937) (lf 761937)) (lf 3359067))) (node (node (node (lf 40134926016521) (lf 1144046259834699888) (lf 40134926016521) (lf 40134926016521)) (node (lf 12483674284) (lf 9371864816135868874792) (lf 12483674284) (lf 12483674284)) (node (lf 59928551661581) (lf 6051225685288554807304) (lf 59928551661581) (lf 59928551661581)) (node (lf 2080982) (lf 7748434241857140441124) (lf 2080982) (lf 2080982))) (node (node (lf 113261375897743) (lf 6715371531134182948888) (lf 113261375897743) (lf 113261375897743)) (node (lf 11363464596172608782372) (lf 9372026965513663807564) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 48933972369477) (lf 6125012663782550487052) (lf 48933972369477) (lf 48933972369477)) (node (lf 3326211) (lf 945853785665323058) (lf 3326211) (lf 3326211))) (node (node (lf 118207768879251) (lf 9372026936926361485336) (lf 118207768879251) (lf 118207768879251)) (node (lf 16845889723) (lf 1125988427059118094) (lf 16845889723) (lf 16845889723)) (node (lf 8191345281055680184474) (lf 7453223274187839537166) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3309875)) (node (node (lf 52228882915343) (lf 6862963501421172195358) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105521) (lf 97867340300338) (lf 2105521) (lf 2105521)) (node (lf 1777825) (lf 7453376400973216923670) (lf 1777825) (lf 1777825)) (lf 3457393))) (node (node (node (lf 1812045835) (lf 8043492064049366286352) (lf 1812045835) (lf 1812045835)) (node (lf 12684992653) (lf 9298140892434703007788) (lf 12684992653) (lf 12684992653)) (node (lf 1695823) (lf 9224110701968642834440) (lf 1695823) (lf 1695823)) (node (lf 1702429936701104186) (lf 9224281854147646013476) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 7674638256168252850312) (lf 6641611576436974796824) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 31339772796951) (lf 725156514947497992) (lf 31339772796951) (lf 31339772796951)) (node (lf 1761367) (lf 9224110704167666089996) (lf 1761367) (lf 1761367)) (node (lf 3244303) (lf 7748542346939895201862) (lf 3244303) (lf 3244303))) (node (node (lf 7969822190145161576584) (lf 7600815248872875294748) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107741) (lf 801729254693158938) (lf 8389107741) (lf 8389107741)) (node (lf 14832853205) (lf 801718806379905038) (lf 14832853205) (lf 14832853205)) (lf 3178821)) (node (node (lf 270365) (lf 8043618172535514284062) (lf 270365) (lf 270365)) (node (lf 954873085387358340) (lf 945864784204152902) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906726091) (lf 7231862351899992031258) (lf 15906726091) (lf 15906726091)) (lf 3342715))))) (node (node (node (node (node (lf 141837671120900) (lf 3506557) (lf 141837671120900) (lf 141837671120900)) (node (lf 1319065) (lf 7527172388865490616350) (lf 1319065) (lf 1319065)) (node (lf 4899528711) (lf 108860309094470) (lf 4899528711) (lf 4899528711)) (node (lf 1941613) (lf 738675008666370074) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 7379508356586416799760) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 7527172397661583638574) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028197556239) (lf 7748380183268449107976) (lf 61028197556239) (lf 61028197556239)) (node (lf 140204578791611) (lf 1125990074984284196) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 1728659) (lf 7600842268271616311320) (lf 1728659) (lf 1728659)) (node (lf 11437260579666835849238) (lf 747686057956655112) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 12617996333166656798742) (lf 7748380185467472363532) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3522833) (lf 945864780781600838) (lf 3522833) (lf 3522833))) (node (node (lf 50029725442059) (lf 9297933718055750565916) (lf 50029725442059) (lf 50029725442059)) (node (lf 12685058221) (lf 945844442769276954) (lf 12685058221) (lf 12685058221)) (node (lf 16980353237) (lf 882783599672721422) (lf 16980353237) (lf 16980353237)) (lf 3342661))) (node (node (node (lf 1155205) (lf 927848735823216664) (lf 1155205) (lf 1155205)) (node (lf 100617059377319) (lf 981871588239163422) (lf 100617059377319) (lf 100617059377319)) (node (lf 13490512009) (lf 1126015366369067090) (lf 13490512009) (lf 13490512009)) (node (lf 139104127393965) (lf 7453367395972985421850) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112711552966797) (lf 6198808653873847435288) (lf 112711552966797) (lf 112711552966797)) (node (lf 7583703057) (lf 9371864822732938641460) (lf 7583703057) (lf 7583703057)) (node (lf 5436465169) (lf 891787500392595464) (lf 5436465169) (lf 5436465169)) (node (lf 69827243663455) (lf 8707755006783841157158) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 14295441541) (lf 7896026202248525037592) (lf 14295441541) (lf 14295441541)) (node (lf 1515577) (lf 1157515273583230988) (lf 1515577) (lf 1515577)) (node (lf 14564384981) (lf 9224263826554996965388) (lf 14564384981) (lf 14564384981)) (lf 3326235)) (node (node (lf 102815008776339) (lf 9371783744745506291740) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819325103) (lf 1062939680670842916) (lf 12819325103) (lf 12819325103)) (node (lf 17114587355) (lf 6051225692985136201750) (lf 17114587355) (lf 17114587355)) (lf 3162451))) (node (node (node (lf 1122313) (lf 927848737702264884) (lf 1122313) (lf 1122313)) (node (lf 11879653541) (lf 8043600163634562908200) (lf 11879653541) (lf 11879653541)) (node (lf 981897982156300482) (lf 7453124191697502322696) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 13577380161132323012656) (lf 1125984577426145306) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 43433863553039) (lf 7600770210677578252312) (lf 43433863553039) (lf 43433863553039)) (node (lf 168229171806259) (lf 9372026955618059157562) (lf 168229171806259) (lf 168229171806259)) (node (lf 50033618231379) (lf 7305550241306580729868) (lf 50033618231379) (lf 50033618231379)) (node (lf 2105585) (lf 882803390882021426) (lf 2105585) (lf 2105585))) (node (node (lf 30238247673863) (lf 9371864807339775852568) (lf 30238247673863) (lf 30238247673863)) (node (lf 33539064487963) (lf 738678859104550926) (lf 33539064487963) (lf 33539064487963)) (node (lf 67626072629275) (lf 6051225688587089690638) (lf 67626072629275) (lf 67626072629275)) (lf 3260711)) (node (node (lf 10537361549) (lf 6420223629252828135454) (lf 10537361549) (lf 10537361549)) (node (lf 1564849) (lf 1157554857747251238) (lf 1564849) (lf 1564849)) (node (lf 1827037) (lf 7748380190965030502422) (lf 1827037) (lf 1827037)) (lf 3440993))) (node (node (node (lf 110510650499205) (lf 5829873768000938803216) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926672416805) (lf 963862687287787560) (lf 59926672416805) (lf 59926672416805)) (node (lf 112713566560397) (lf 7748326140072920563720) (lf 112713566560397) (lf 112713566560397)) (node (lf 206716776947800) (lf 8707745998485074772004) (lf 206716776947800) (lf 206716776947800))) (node (node (lf 44533509398537) (lf 7822176175558769311768) (lf 44533509398537) (lf 44533509398537)) (node (lf 12148170917) (lf 9298140911126400680014) (lf 12148170917) (lf 12148170917)) (node (lf 1531274456747122756) (lf 7748326142271943819276) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 3514795) (lf 7748524331441874059332) (lf 3514795) (lf 3514795))) (node (node (lf 963857191877664914) (lf 7379409283991684235292) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 9224227824150620029082) (lf 801729254424723478) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810525) (lf 7231871352502177021966) (lf 1810525) (lf 1810525)) (lf 3506485)) (node (node (lf 87421577519247) (lf 7379481342685233922078) (lf 87421577519247) (lf 87421577519247)) (node (lf 1663171) (lf 1157540566109143108) (lf 1663171) (lf 1663171)) (node (lf 1917122) (lf 7748542320551616135190) (lf 1917122) (lf 1917122)) (lf 3424633)))) (node (node (node (node (lf 13020315780) (lf 3408255) (lf 13020315780) (lf 13020315780)) (node (lf 1315079681447624741) (lf 8043681222930297585694) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 963883583378350274) (lf 945866983227408458) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 68726792233005) (lf 7453232287984164061210) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 24740957921293) (lf 7379535378184181071888) (lf 24740957921293) (lf 24740957921293)) (node (lf 34637770711055) (lf 8043681231726390607918) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300559) (lf 7231925392399170682888) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135045110511911098) (lf 7748434242956652068902) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 12013756563) (lf 783709906099617816) (lf 12013756563) (lf 12013756563)) (node (lf 12416639143) (lf 909815644542287880) (lf 12416639143) (lf 12416639143)) (node (lf 14967038151) (lf 7231925394598193938444) (lf 14967038151) (lf 14967038151)) (node (lf 3277079) (lf 1126008766681956422) (lf 3277079) (lf 3277079))) (node (node (lf 50031738740763) (lf 8043591149838238384156) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091053) (lf 88521021702170) (lf 16980091053) (lf 16980091053)) (node (lf 16980353181) (lf 891790798927478798) (lf 16980353181) (lf 16980353181)) (lf 3195211))) (node (node (node (lf 1613957) (lf 981891931620196380) (lf 1613957) (lf 1613957)) (node (lf 12215238823) (lf 9372080983420424912926) (lf 12215238823) (lf 12215238823)) (node (lf 14027399305) (lf 5239505895649074839560) (lf 14027399305) (lf 14027399305)) (node (lf 1135037413930401964) (lf 7453376403172240179226) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 918828892453732493) (lf 7526974227183351070744) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16174686383) (lf 8043744286519220420662) (lf 16174686383) (lf 16174686383)) (node (lf 7583965201) (lf 909801898902110216) (lf 7583965201) (lf 7583965201)) (node (lf 14093889002892771967038) (lf 8707773021182350671910) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 14295670941) (lf 7379535382582227583000) (lf 14295670941) (lf 14295670941)) (node (lf 8120639541) (lf 1157532865769537548) (lf 8120639541) (lf 8120639541)) (node (lf 14564368537) (lf 8707809035685718540300) (lf 14564368537) (lf 14564368537)) (lf 3473693)) (node (node (lf 981871590655615122) (lf 8043699236229295472668) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819292319) (lf 1125990077601628196) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 7453178242589612261398) (lf 14967038111) (lf 14967038111)) (lf 3293523))) (node (node (node (lf 22541666164743) (lf 1144026468625399884) (lf 22541666164743) (lf 22541666164743)) (node (lf 11879653513) (lf 7527172394363048755240) (lf 11879653513) (lf 11879653513)) (node (lf 1679437) (lf 9224011622776840503304) (lf 1679437) (lf 1679437)) (node (lf 16980287669) (lf 7453232293481722200100) (lf 16980287669) (lf 16980287669))) (node (node (lf 81605370723245044522893318) (lf 8855148807692109463576) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 837769598330101906) (lf 8043708269816829296716) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 185823505596499) (lf 6051207673089068548108) (lf 185823505596499) (lf 185823505596499)) (node (lf 3219847) (lf 891810590136778802) (lf 3219847) (lf 3219847))) (node (node (lf 47832447049751) (lf 927825094175735832) (lf 47832447049751) (lf 47832447049751)) (node (lf 11585104751533025091610) (lf 1157532865903755278) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 122610245066907) (lf 7453178238191565750286) (lf 122610245066907) (lf 122610245066907)) (lf 3440941)) (node (node (lf 12684861581) (lf 7379454321087469649950) (lf 12684861581) (lf 12684861581)) (node (lf 1548465) (lf 882803394304573490) (lf 1548465) (lf 1548465)) (node (lf 1826977) (lf 7748434234160559046678) (lf 1826977) (lf 1826977)) (lf 3539297))) (node (node (node (lf 110512261243017) (lf 7526974222785304559632) (lf 110512261243017) (lf 110512261243017)) (node (lf 90673421238059478307602444) (lf 7527172396562072010796) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130305886822541) (lf 6567779555349635563528) (lf 130305886822541) (lf 130305886822541)) (node (lf 1693423836756377656) (lf 7748524313849688014884) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 97316511015053) (lf 9297915701458217795608) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416622757) (lf 9298239996915272777818) (lf 12416622757) (lf 12416622757)) (node (lf 1745107) (lf 6567779557548658819084) (lf 1745107) (lf 1745107)) (node (lf 3326217) (lf 7748542345840383574084) (lf 3326217) (lf 3326217))) (node (node (lf 84628054252200188107210760) (lf 8043492070646436053020) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094124061) (lf 945844442500841494) (lf 4094124061) (lf 4094124061)) (node (lf 6241869853) (lf 8707610878401625505806) (lf 6241869853) (lf 6241869853)) (lf 3375425)) (node (node (lf 7010483411371519295630) (lf 8043591150937750011934) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11953868503918762827780) (lf 141300398407748) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 16174882985) (lf 945838392502534166) (lf 16174882985) (lf 16174882985)) (lf 3162491)))) (node (node (node (node (lf 4630585349) (lf 918841536031588368) (lf 4630585349) (lf 4630585349)) (node (lf 99517413531813) (lf 7896125284738862252062) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646665) (lf 141300801060938) (lf 1646665) (lf 1646665)) (node (lf 13429788193594314162220) (lf 9224119719063502241818) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 42334217805837) (lf 7600977371862391160848) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524477583) (lf 9298077843139431333934) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439662223) (lf 801715507845021704) (lf 122609439662223) (lf 122609439662223)) (node (lf 14020102025499227422780) (lf 7305793449980110340134) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12147957907) (lf 7379508360984463310872) (lf 12147957907) (lf 12147957907)) (node (lf 100617327796375) (lf 88519813742600) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 7305793435686459179020) (lf 1777753) (lf 1777753)) (node (lf 3473689) (lf 1062960570116702282) (lf 3473689) (lf 3473689))) (node (node (lf 10404369013426501156891) (lf 8043600157037493141532) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4228341791) (lf 1157516374705487908) (lf 4228341791) (lf 4228341791)) (node (lf 8523604059) (lf 909805197436993550) (lf 8523604059) (lf 8523604059)) (lf 3342667))) (node (node (node (lf 2617319431) (lf 918841536971112478) (lf 2617319431) (lf 2617319431)) (node (lf 101716168335525) (lf 7379481348182792060968) (lf 101716168335525) (lf 101716168335525)) (node (lf 50033081294923) (lf 7231754255613330292744) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826572574799) (lf 9224263834251578359834) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 17043571204107) (lf 6198817661073102192664) (lf 17043571204107) (lf 17043571204107)) (node (lf 11879653521) (lf 9371864826031473524794) (lf 11879653521) (lf 11879653521)) (node (lf 14027448465) (lf 9224317867551502254088) (lf 14027448465) (lf 14027448465)) (node (lf 1153061709118423230) (lf 945847188595556390) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 954862087519273106) (lf 7600959361861928157208) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12416639157) (lf 1157540562351046668) (lf 12416639157) (lf 12416639157)) (node (lf 67626206978123) (lf 1125976880844750860) (lf 67626206978123) (lf 67626206978123)) (lf 3178789)) (node (node (lf 1286173) (lf 8043735265026314502172) (lf 1286173) (lf 1286173)) (node (lf 17114325151) (lf 891803990382395425) (lf 17114325151) (lf 17114325151)) (node (lf 778333) (lf 6125057705276382412822) (lf 778333) (lf 778333)) (lf 3539285))) (node (node (node (lf 40133315338245) (lf 1080983770423492698) (lf 40133315338245) (lf 40133315338245)) (node (lf 15772016813) (lf 8043681228427855724584) (lf 15772016813) (lf 15772016813)) (node (lf 42336231399437) (lf 7305586267904576503816) (lf 42336231399437) (lf 42336231399437)) (node (lf 16913170612) (lf 7231925407792333471780) (lf 16913170612) (lf 16913170612))) (node (node (lf 113260302041231) (lf 6346436649659320827928) (lf 113260302041231) (lf 113260302041231)) (node (lf 1482805) (lf 9298140910026889052236) (lf 1482805) (lf 1482805)) (node (lf 981901281160872082) (lf 675616917301673996) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3285391) (lf 909824988646293554) (lf 3285391) (lf 3285391))) (node (node (lf 10256777044238889312262) (lf 8043744270026546003992) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12819325107) (lf 945844441963970574) (lf 12819325107) (lf 12819325107)) (node (lf 138003407855771) (lf 9224065669270903930894) (lf 138003407855771) (lf 138003407855771)) (lf 3195187)) (node (node (lf 17044242358287) (lf 7895963155152276619294) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515681) (lf 945853789087875122) (lf 1515681) (lf 1515681)) (node (lf 1810593) (lf 7453367393773962166294) (lf 1810593) (lf 1810593)) (lf 3342701))) (node (node (node (lf 900812294652502148) (lf 7379409277394614468624) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12684992677) (lf 9371864818334892130348) (lf 12684992677) (lf 12684992677)) (node (lf 8707854109071898132620) (lf 7748371176069194350600) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727731871803) (lf 7748542328248197529636) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 114908697043081) (lf 7527046284777389129752) (lf 114908697043081) (lf 114908697043081)) (node (lf 1548469) (lf 88520082333708) (lf 1548469) (lf 1548469)) (node (lf 14832804037) (lf 7748371178268217606156) (lf 14832804037) (lf 14832804037)) (node (lf 3326221) (lf 945863681269973060) (lf 3326221) (lf 3326221))) (node (node (lf 101715094462601) (lf 9371657643955939688476) (lf 101715094462601) (lf 101715094462601)) (node (lf 8389107765) (lf 738678859909857306) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 7453286324582622838798) (lf 8389369933) (lf 8389369933)) (lf 3506497)) (node (node (lf 8191210140627843072142) (lf 7527109338470707314718) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111747322053) (lf 909835987185123398) (lf 117111747322053) (lf 117111747322053)) (node (lf 1638568) (lf 1125982378402889750) (lf 1638568) (lf 1638568)) (lf 3244411)))) (node (node (node (node (lf 9463472261) (lf 878294296514854936) (lf 9463472261) (lf 9463472261)) (node (lf 98967590576260) (lf 8043708244528061857822) (lf 98967590576260) (lf 98967590576260)) (node (lf 13490512069) (lf 1157554860700041298) (lf 13490512069) (lf 13490512069)) (node (lf 139104127639725) (lf 8707664928194223816730) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 81000834017453136196747268) (lf 8043708236831480463376) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 105015105872015) (lf 9372026949020989390894) (lf 105015105872015) (lf 105015105872015)) (node (lf 999913480378728590) (lf 882780301137838088) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16980598973) (lf 882796793812254758) (lf 16980598973) (lf 16980598973))) (node (node (lf 14295670931) (lf 7379517368183718068248) (lf 14295670931) (lf 14295670931)) (node (lf 12819292327) (lf 693631317086257164) (lf 12819292327) (lf 12819292327)) (node (lf 8120901717) (lf 7453376395475658784780) (lf 8120901717) (lf 8120901717)) (node (lf 3195163) (lf 9224435001823744327762) (lf 3195163) (lf 3195163))) (node (node (lf 120407194837147) (lf 8043618171436002656284) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341879) (lf 891802896977936420) (lf 8523341879) (lf 8523341879)) (node (lf 8523604047) (lf 9224317870850037137422) (lf 8523604047) (lf 8523604047)) (lf 3490125))) (node (node (node (lf 4764852231) (lf 981891932425502760) (lf 4764852231) (lf 4764852231)) (node (lf 11879653543) (lf 7600869298665473605672) (lf 11879653543) (lf 11879653543)) (node (lf 1486237360156401674) (lf 630578722004631560) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 7449731119) (lf 8707809043382299934746) (lf 7449731119) (lf 7449731119))) (node (node (lf 25839664226311) (lf 6715326495137909162008) (lf 25839664226311) (lf 25839664226311)) (node (lf 32439284441139) (lf 8855419042361449857082) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948553) (lf 5682236762817187397644) (lf 16174948553) (lf 16174948553)) (node (lf 1056889) (lf 1125991174495911974) (lf 1056889) (lf 1056889))) (node (node (lf 1237015) (lf 9298059816646293913624) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 1125988426924900364) (lf 12416622745) (lf 12416622745)) (node (lf 67626341195803) (lf 7305586271203111387150) (lf 67626341195803) (lf 67626341195803)) (lf 3309861)) (node (node (lf 10478164982626875817996) (lf 9298140883638609985564) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1056829) (lf 909818394999078950) (lf 1056829) (lf 1056829)) (node (lf 1056861) (lf 738672809643114518) (lf 1056861) (lf 1056861)) (lf 3391835))) (node (node (node (lf 79791760605864921497911300) (lf 1144052856904466556) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15704899756) (lf 7822347321140702724136) (lf 15704899756) (lf 15704899756)) (node (lf 100344237589254090412032012) (lf 6125012661583527231496) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2080950) (lf 8707664933691781955620) (lf 2080950) (lf 2080950))) (node (node (lf 1187857) (lf 6862945483724127797272) (lf 1187857) (lf 1187857)) (node (lf 1387141674337476644) (lf 1135019264605880396) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 51132995625029) (lf 6567734521552385032204) (lf 51132995625029) (lf 51132995625029)) (node (lf 3350935) (lf 9224317890641246437426) (lf 3350935) (lf 3350935))) (node (node (lf 100615985504407) (lf 1143997876692516888) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550824091) (lf 725164212468531222) (lf 12550824091) (lf 12550824091)) (node (lf 9224371956933029675162) (lf 7748371179367729233934) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326259)) (node (node (lf 52231030431771) (lf 7379472335485979164702) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105505) (lf 1125997774183022642) (lf 2105505) (lf 2105505)) (node (lf 2105553) (lf 7748524306153106620438) (lf 2105553) (lf 2105553)) (lf 3482023))) (node (node (node (lf 5033271307) (lf 7379454313390888255504) (lf 5033271307) (lf 5033271307)) (node (lf 15906349229) (lf 9372026947921477763116) (lf 15906349229) (lf 15906349229)) (node (lf 44535523139599) (lf 6567788562548890320904) (lf 44535523139599) (lf 44535523139599)) (node (lf 1702428837122097210) (lf 8707809048879858073636) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 7674638256168252833928) (lf 6715398552731947221016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 31339772698647) (lf 725157614459142152) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106587159) (lf 6567788564747913576460) (lf 48934106587159) (lf 48934106587159)) (node (lf 3375377) (lf 8707773038774536716358) (lf 3375377) (lf 3375377))) (node (node (lf 1269787) (lf 8043537106642709839900) (lf 1269787) (lf 1269787)) (node (lf 12685107381) (lf 882794047985975322) (lf 12685107381) (lf 12685107381)) (node (lf 14832853197) (lf 7305793436785970806798) (lf 14832853197) (lf 14832853197)) (lf 3195205)) (node (node (lf 270361) (lf 8855274911780210950174) (lf 270361) (lf 270361)) (node (lf 954875284410613892) (lf 1157540566243360838) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1941739) (lf 7305649328194964455450) (lf 1941739) (lf 1941739)) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p31837 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6dc07280df002e00440018001081e033c37c86fb0d961b3c3e8878f0bd62a840db87f70e39103e20781d7037606dc06f8017002a004423e848d0e3a121c24185430a8e0154029874705f6037c00a80110152105413c82811ce2142c73f448d881e11f4282837d077e15bc0c4805500a6075c3a3830505f606ec0db80e50402037c00a8011000216e43e886cb0e121fbc0aa84fd0bd617b424685430a8e1052246c595091a1e843d187a50dd61b8437287c30f7e20442e286af09fe19f42a445b98a0a0df41df840f002a004c10080e300aa014c0eb87470b7e16e421b8618882b02a413c85c105aa003408984151cdd17061b08e868b730054009820101c6015402987470b7e039400b85eb0fed1416207856f002a004c10080e300aa014c0eb87470b7e0c1417f81b71ee60d1c0e286eb0e561cbc3d087b90dc21b943b8879d1f121b042e085b900a6075c06f8017002a004400180010c2e033c37c86fd0d961b4c3e8870d02aa17b430985050a861c7230bc6c10b8216e402981d701ca037c00b8013002a00443ed87f30d961f4430b80a904f20a045d347f380021c240aa85eb0bda14142a1848c8fb710dc22f440f802a004c10080e300aa014c0eb87470b7e06dc07280df002e00440018001081e033c37c86fb0d961b3c3e8871f0f1e066c220836f0bd61f6a38ec0a9015609e41408e6708ce39e2207c47d002a004c10080e300aa014c0eb87470b7e06dc06f80170022000c00087f306de0df40cd871d0e3e1b2c36787d10e16055427e85ed1d8a02a413c82811ce23e1c1f2840e8fe70054009820101c6015402981d70e8e16fc18282ff0376039400b800300023dcc1a386eb0ed61e844058b990fe6066c38f87230d9e1b5c385879302aa166c2f585ed091a10fc2bc8461038a1e743ef872e8fe7004c10080e300aa014c3a383470dd6202c3d0876b05fe0c147b982bd036e039406f834d0bd61d1c1828011000600042cf867b0fe61fe436786d70e161e4c0aa859b0bda1234055844f087d167e35d859f0d5d2e663a3830505fe000c7c0819b0e3a1b2c3e885eb1732184a7c0c747060a0af41a685eb0e8e0c1417f80011732184c3e886cb0e121fbc0aa867b0b363dde35d86ae868f1ca43b783469ee71af42bd83c1038a1dc4400872a97331b0432387f187821f743ef87748b7f0de4135874d0ea21b8437287710e5e0d1e2df8f88837706dc0eb805301c6039410080df002e004c00a8011000600047c581bb0522031c3f8830302a61c2438586cb0d9e1f443ab878f058e0d1c0c484410fb71f6c054827905023a123edc7db0d7a1b0430947f1836e014c10080df0fe20df40088015002e037c7b98b99000602ac227843d1eee1e327bec4ed09ad3de6001819b0e461b5c3c98440973302a405582791cae119c72d47f18022005400b81b71ee61fc400980030002088c0a987090e161b2c36787d10f1e1f6c550cb9908791f6e3fb857b038a1cac39786e10dca1f6c3ce864708be18523fbc6190c2615e422f86470f3620043ed47998f5616ee3f187f68377075c7c581b700a6015406f80150022000c3a383030fe216ec1b7837d03762a840cd87991ee702a413c82811cbd1e6600880df00aa014c3a3830301ca000c00085eb0bda1e6406786f90d961f44762c6191733113c0554799802e004c00a8011000211f42ca8b9909fa055438486cb0fa2186421b845f091a3e043cc4b99815209e472b8e5907c6107c2074aa180aa014c3a3830301be0054008800300021c7438f86cb0d9e1f4437d870b019e055423e840909fa02a40558f7d089e18623f8cb990f2309e405445bb80aa014c0eb874706063e2c0db80e301ca080406f801700260054008800300023e243b787710eea1bac37086e50f721cac3ee81c50b6e16ec2b785750af215ec2f687f11d8a3de421f878f0f221b3c369870b0f563dcc0aa47f180022a8430c81550fa21fc43844f799ef202a27c5c1b701be004413280a89f130bfc18283c09f0f107c7334f85820a003a7c1c80d0f713e0640687a09efb3df47bfc3e508293df676682871cb13dee3f887d09d8b02ac233846b1d893de676a82871cb53dde36587d10c313dd617c821e9ee713342824aa18bd617b432385050c2213343e887f10f4d2a7e3b187650dc21b8c3b8872d078216fe2df81c48e8f000411281530e8e1c3e3ec870e95331b1c36286c315422a7c3048a989ee3177c2ea800f004a007c23d4f6f9e861102368c6d1000d3db67a087208db3001c36d86d89ed7075c0cd80cf0e3e3da63fa86fa9ecf00b40074f658fc61e4279ac6c50d86180c79a86888e83007410a46df8dbe1d0279ac5d50b9a3cd42ae8f6387ce3d8630185e69ebf0f9c015846707fd3d763be87a69e4f001c79382149eb70b147accf4f09991ebe3e087ae9eaf1f643d64f55883e17c27a9c101001d3d4626782c71e9f1ebc3e0875c9e9b00ac0074f4b805a04ea7a4c7550e6f1fc439b46f18fe21bc27a3c6c509de19423adc7d90eb53d1621f8f43800e1e447a0c7e30da13cfe00e82109e7b1b1479dc2e90ca53ce679983f08f2b1f043ca4f3788aa10fa79ac5eb0bda3cc46044f338f1a1df63f8877c9e631b0c285865c9e5f03b406c4f2d87ee11c2795c2131e53001c793c7370fe21b223c4c7f50f112bbe306860f15dd3c962f685eb1811) (ReplayFast.packedGroup 6 0x14c45058a110aea1afc27387b30dc21f9433347f7842e02a22e0c1bb036e075c0bf813f00a601540718201016a005c00980150022296c2e083c50fb61fdc45b833d173208dc67a8cf0973306dc67a8d008fef0cfc1a0833b11de27343fb8219045a33b23fbc21d19da095411445c194b606ec0db81d7027e015c029805501c6039410080170026005402380110fde1fdc2e08b99116e230c67e88b919f23d2e1bc811f119215d40e2872d0dc61ed44688d158a3e139a67ecf4b042e33f467686031a293d2e0eb813f173220d268ac35d0532098a41ac1b7027a13ec68a45c18022011c00a8013002e0804072805500a6015c0dd8a5b027e1fbc0eb85c1116e230c41a8f4a9ee717ec3174f4b836e04d47a584fb19e13d2e11d88b91a0234341fb85ef118a233c306862d1a1120d60298047027e1fbc0eb80550022005400980170402039402b8a5b0b8222dc0db8835042e33c427d8134906b011c029813f0fde075c00880150026005c10080e500aa015c52d85c1036e04ca111c2230e1517060db813f0cfa145c29785310a5604ec41a89cf141a282c50885750d7e3d2c4ef83790b813d2e10b8ec587fa33c23fbc1b703ae04fc3fb8b99116e230c76288b906f21abc67c838b11a615ec0e2872f8e5e1b943a8826a99f322e410f8cf119fa04f41fb85ef19f11abe1bc88c304d61d44372872f038a15d42bc857b1192231446983f70d8a33c459686af1a013b165cc81b7175e22f41ba8e67071e234c35e857b038a1cc437388070d2d399e5d78e6705620f84594823b1645399e5978cf589f604f23fbc1b70fee22dc67a88b906f2230c0db813504d61d44372872f038a15e446283f71a2b33c411d8d0099f32314467860d19f218b62fd862c99eb04cc5d7c2b1070e085c593cb2716460f823fbc1b7027e19f43fb85170a5e14c429589df141a282c50883790aea1afc2e0c1c50e561cb437086e30f8a1ed42e084e094b706dc0eb817f027e015c029805501c6080406f80b500260054023801114b602a45d78327078a1f6c68a88b7067a0ce445e88bf06ea20443d2825519ea22ea408c37510213456193833f06820cec47789cd1396272412a8375138e33d61cd8a9f05bd2ebe06f81b7015208043f78baf078e2e6445b88c304f2094c14c85ef0df608bc46783b1074a235413186390c063a1a5d8c4b9027a16141fb86530bce189c351860108e12e6633e8b99022e14c41ba89ec975f0034139827d04f23d845d78bb107c12e9e103867d0bb60f825ccc67d022e046429889ed141628441978575038a0b7c39687e90ec9296e0db81d702fe04fc02b805300aa02d4023801117320f143ed8a5b068220c40074b99836e037c05487ef17320f2c55081b7015209f4140867d0ba214bc29888350ca23d843514b99836e1fdc550c81d001d1fbe0bf80b5040607bc0bf87bf03121fba52dc8b7067a04ca477c36f064e0cfc1a0833b1392272c408c2bf072a2a7c16e47f7840e19f42ed852f0a6204ec4e787f3870e0ac41f047ef879202d40f883b30b9216a42d9867d121a031c4a647db840607ba3e8c5fb0bcd1efe1e480b503e20ea41d985c90b6619f449880c712011e964e6834111811e8e39883c10dce1dda3d0c8ef02fa296a3c7c33b02651dae1f2800e8e3b0bb411b821c8e1304cc36b8f4a8df7279c0be88ba8df30f8c7be46db86c20bac16946d78a5e19f2365c2e702651abe11a83e082fb081c298817c8cfb081c0be434d89063b9a182c3e3001d088e3fa878e83770c1411181bb00a6075c1a6440f8022003a1a6c34d081d19ee7b287aa881f004c2f58d12869b0d2c1a6430583ae06ec111840f00aa014c0eb80170026000c000830506060d340a98747068a1c2c1468291018e1b3c131878f0c0a1104695440f80a6005c0098189060a0d36000830302a61c2c3678757058d0c166878d1505ff0f8c7b04223820a015402981d70376103c1a680e304020bfc14880c7060a088a30bc6050bcd088e009828d00a6000c0008d2b0c0a098c1a2819b0e3e1b3c3858222860b000c00084411ef21e3c1a286cf05aa1c2c17d815285ff004c001874705f60bfc18282d5068a066c39286db0ff619fc20ac37d1ee5103e0dd81d7036e041409f8013002a011c008841519fa2cfc207441580aa014c20a440f85ce0b447a58133061614bc0be434d83760d342a28547020a004c008840f0c270f9c00745bf8fc61bf2207c5b91a510d360dd81d7069a150c009810500aa014c008840f082b0d8424682d5051a0bec3a3440f8b7234ca1a6c0130bd634dc1a6828d09190d360eb805300aa004c00a80110e8e0bec1a683e71f090d3667a8105068f0b9c168428f87ce181422641bb80a6075c0db80e30402037c0dd840f051a0a4414780c7082a16fc1a68013000600047bc844106de1e3c3c986cf0dae1c2c3fc815502a60bfc1a38f730dd619ec40586bb0b3a1aba1a6c2bd00a60804001834d0881170628084ff0b890d36009800300021e3c3c986cf0dae1c2c391834c8b7f150c2a380df002a00440548279020a123474185b987d2003a246c60309191526083800e8447088c0a9434d8336054c1b7834d068e1416406876a882b06dc00b8015002202a40558279082a39ea246c36104c510562338e68881f14141be83bf002a004c10080e300aa014c0eb87470b7e)) (q (ReplayFast.packedGroup 6 0x40018015067a22f419c88bf0d7e0afc0c9871f0d9e1c2c0aa851d064e117c13542bf872a0afa22fc05500a6075c0dd81ef016a04fc0bf83c50fb6139445b88d1067a22f445283cd064e005c008800300020dcc1b588b9032609bc38f88c50d9e1c2c0aa851d0e96117c464474b903a22c2272c3cd064e05fc00b8015067e0d044b089c913b6048c4ea851f04d60dcc4e2826f13a2117e2b886ae84d71afc16f85c10ec507be0eb8053008e005400980170402038c02a805702fe06ec41a81ef0022229413583bf82362a82137c2050b1a029c0e9426b808e0054009801704020394071805500a6015c0bf81d7037620d40f788c3027e1d2c45e879b0df6031c46383cb0786229410288b701be00441df88b906e617bc467826b0d5a074c2c4858d119209bc46243bf8e960f0c0eb8053008e0054009801704020394071805500ae05fc0dd883503de229410289df11922c940e985670b0616342c788cd118a234c1df86bd0fbe19dc34b8803100a1b8c37287b50f3a13942a1845e964b075c02981ef008e0054009801704020394071805500ae05fc0dd883513be2324461813f0e961e6c37d80c7118e12cc1e588a5040a000c00081d1014e23142b883bf0fbe0d1459288d507721aec17d81530e161b3c38f81950b2e138446585290b56178a270c519098e17142708bb18f8a2ebe40087b2964b0e4c1d888bf057e1afc46847df8726000c00088c103260e941d5871f117e235436783290d761c2c1e081550eee14642ce87cb8dce1f2c2e2479b874e1f7c46043bf8ae21d2c1c981ef008e0054009801704020394071805500a6015c0bf81d7037620d409f800300020efc1b588c103260eac1d3871f11aa1bec36780c70e16055428c859d0b8a1f0c3e286eb0dc2202c3cd86ab08be151c7bc49df83ae014c02380150026005c10080e300aa015c0bf81bb106a07bc452881d002222c608e800e8fbf0e4c1d683b5117e23543cfc6bb057d1d2e0eb8053008e005400980170402038c02a805702fe06ec41a81ef114a1d2c40e80110ea7046c007426f8ae21834137474b83ae014c02380150026005c10080e501c6015402b817f037620d40f788c3114a00443a58369071a0e440e788b911a61184462875307ee19623a9c21f19e11d4628b852d11a2232419785730d5d11862bb860f04df09bc23087530f9a1e7a3a5c20101c6014c0eb81bb008e0054009801700aa015c0bf883503de22f445888a5040a230c45b813f01be00441f082b105720aac45c88cf0df60dcc36080c7118e09ac35681d30ace16342c788c511a6183c137869b0ea21f7c40246ad840a07444ef426b8d820dcc0098015000600042c885a50b62233446a83a10c722c940a9870b0d9e1c7c0c9867904d61ab452d874a964b0ca454fc3c11eee1dbe3b78a5b901a202a4efc4b3117a178c28b852d11a204e4464832f020e1abc0568569119a110c2ae48b1802a000c00086b90d861b1446a88d311a20ddc19782df0ec61b843b883c107320e7c0c981530e3e22a63fa870a8f7f1ae436186c511aa234c46883a10e9f0ddc197881083df011c00a8013002e0804071805500a6015c0bf81d7037620d409f80b5040607bc0f883af07660edc3df83930b92172c2d785b3115223bc4ef86bb057e22c43a78903018e24da509c22f04a5281e74185431cf91d3e08d804700220c147bf8432857f0dac19482bf07821d3c16e49df9226031c4a948ef91fe031c49148b191fa031c48c48a99152031c4584835827e02d4103867d0a2e17242e885db0a5e14c40f889cf141628444b386bf024227b4197839b0d5e15c42b98a0714260e441f081d30726029c4ef837310230b7c1e0874f8ec620043b846af8d7e139c3d985c18dc21f94335439b8562277c1b982df0eca1b8c3a7826a8377075c0bf813f00a601540718201016a004c00a85c10ce206ec19383c5079a1f6c35788b7067a0ce445e88bf06ea20443d28367057a0b743b28a9f0dc60e6c3a788bb04d61fbe12a88b88d5f0f341e28327067e0d0419d88ef139a272c4e4836706ea0af416e8765153e1b8c1cd874f138e09ac333c255138906ee2e081bb03ae04fc02b805300aa038c1008017008e1fbc33388b714b6005c009801500221abc41a8b2519e213ec4648bb111a120d641a81b7042e0b9c45c8f4b026a13ec6878d01069623045ccc3a5074e08ba357c017002600545cc86af05c60dfc17988c1069633ba357cbaf0d5d2e660db8017002600540088003026604f4082810709b62e6467a8cef19ee0d2c2a28e57899a33f60cd87ab0e431f8c3904cf584ee087a5ccc1b71cce1abe35788b894b7011c029813f0fde075c02b80110026005c06f820100aa170433388c3116e296c1e583c3173217bc46788d10d822a8408f88c91763147c2ba84e70f661ed437086e30fca1cb433783bb03892e6640e81b701522ec40554a5b808e014c3f780571186015445b81b701be005c00a801114b62e640db8cf5070e02a267ac671036e33d415880a899eb20740db817f173a33f409a8f5f07fe0414083846d06ce33d25cecb9d17360f8267ec1b719f30fdc0554cf58ac623040c488cc973306dc3c84a5b80a6015c4618055116e037c00b801500221e44099813d020a02a405582b107ee2e745cd8e5707c20d2c1c088c08ccf04fc33e85170a5e) (ReplayFast.packedGroup 6 0x78451e86cf14b111b6193833d0682245c46188ad0e1224f20dec1bf064e277c0dd805300aa038c100801700260054023801109ee06f445b88a70186078446c82dd09c20dbc1bc88df04aa235a16ec6bf11d906f61ec83d7064e080406f80b50a620cfc19d81bd03c2031416e84b308da040c3b581af0e5e10ca236c46d043a336a236c3d907ae02ac236821d1bf911b6259846d0bc616c42d5866285bb28fc53086cf12f906f64b089c913b6272c1ba86bf037a1cac39686e10dc61dc43b283c106020b72384c1e10d9f0dd435f84e08a5f031c06288ba89ef06fc1a08339067a0f541e289df0376014c06f80b5002e004c00a8011154204cc09e810509ee02ac66d8cdf120e08dc15044f787ee092c6fe41bf93be06ec09f805700a6015407282010026011c36781bf11c2273c4bd867d03c6145c2978a5314b215d435f874c837f1b3c4ef81bb027e014c02a820101be02d400b8013002a011c008817d116e030c0f081e3018a23640df88e4850b0e9c1f041bf827e05f445388b7050a06fc08189d0837f2c745908cdb19c22c7c10e821b0e5e0bcc15488eb07c215bc1da83a7037e23c446f87290cf21bac40586aa850b04fc0be84f7050a040c5c044f789660f241e583ad11ba053c47485290b5610342f18433093613dc7af4285896604fc0be8709015202ac1548285070e119c5ce849e970304d429684b30ed602ac544c3f708651c2609e8f7d01560aa41fb82848d9f015c02980110e121b3c544882516f3040c0074b258b4a178a544c70900221b3c4ef8a89008e014c02b813f020604d40d683a716f21d1e3a388c68e5f0f8c25985a50e5e10742f184430a5a0ffa544ca890d9e1c244ef805700a6037c00b8015008e00440818135164a2e040d682ab0026040c00b801106fe0c145974b81827e1d1c4638103170204d2597cb2d165e0f825cec5cd0b9e0f825c0c10316f312cc296876b060a10ca592c0a901560ac410b838707ee2e72544c6cf0e122c92497c5a509662012477c5a5100b110c24f4747818e031437d472f8afa15fc1ff470b89721dac2d2844309351b3e38489df0376015c02980e30402037c00b8013002a004439786cf1186030c481870b023e3d2c7c0470b9efa1d14385813c8e8b0ed41d383ad10091c2e15584fb05091b3e3a382d70e8a1cbc38489df0376014c02a80df016a005c009801500220414083870b11de338466f86cf120e0ed409f842b083e198c2d58514920f24bc47f48ef896602a405582171bfa107c233849c8e171cbc082874705ae1d1438489df0376014c02a8017002600540238011120e336c66f86cf11de0a3438548ef91de24be181822f19b9241e1e380df015202ac10b82531bfa107c2338dff1c02120c14c88c7918e030c48347f78ee20f023a3c7090376005c0098011027a1d1c27d8ce08e171c2c11d8cdc8e8f0044384813d002a005c06f81bb19f11d16397870913be06ec02980df0026005400887450e8e2a240548cdb163a04fc0828cdf05e63b141f0474796f21fdc5904745802a004c00b81bb0022037c7be82b1050a1c2409e83f701562c745908cdb04ee0f82142cb811bfa33845bf82848e5f1c244ef81bb00ae014c071820100261cbc1c98f871186030c48183b5074e0eb4497470b86061d1c06289228d9f000417d82c30eae1b3c385874502a6030c112831f19b933e667c8f8a9f0f1c240088f870376005c00980151f1a0c146704f8d826a037c67c87f71bf93e2e3c88dfc9f0f1c24008813299df053c491472f8e1206ec02b805301c608040098015002233bc45681330e5e23d410b8b79151133be38489df0376014c00b8013002a00446778132883b12cc20e85e299df04fc06f813519de2c745908cdb05e60b9c1f08cdf1d8b0aac11a8cdd064a0c0c47fc8bf018623fa677ccef1d8a2de2677ca8919de02ca762cb81042e0fdc0594cef87ee37f45bf82f3048e0f82544c21716ee1fca142c28507c11c264ef81bb027e015c05a80170026005402380110cfa17242ec852f0a622a24384810319de040c50483a703591c267c0813f01be3d2c384800d07fa1e446704a89808e04fc33e85310a5e176c2ec85c9040e277c0dd805701be02d400b8013002a00447c3810302761fcc0548a890556282476283e507ce126a762c0170026005400882471d892a2633e852f020604ec5448ba69f0f19f4298852f0bb6081c06f8f869f13040c0d64f4b8fee3d2a7c3cf891f0d2a261bf81ac9413282406380c513cd282650480c315113e066fe83e31f013e2633e85310a5e003408b8f7d05622e9c7c0828507fa33827c3c13b0fe602a47a54f8187fa37f27bec0a9043e336a7a5cce11ccf0f8c1fe4cf58d561dbe3b783c099df1dac25049df93be0ebc4a0c3b70cbd24be4568941125e247c35d836f037a1cac370877107820cb449e4805900a250220ec41d09352c960088aa1820604ca4efc203027e02d40fb85af0b6a19724e8c81f001d1f7e16987de8e5f0de439781bc92bf1aec35f895e938b1ba43e748058d761e8a3efc22706491e8e48f8917057e24ba3cec51d04d51d8e37187e68e9b06fc272c5c50e5620043e241ef8ad207ba270c7a30379117e400874c872b159c2c18589119a23240f7c59309c106ee10080e300aa014c0eb81bb03de02d409f817f078a1f6c27288b711a2))) (q (q (ReplayFast.packedGroup 6 0x147c1358373117206fc29488cb03de1abc4668571034a0e520dfc4b3103a0e6c14288cb03de2332091c3d9064e080419f8341067606fc0f081e3018a0cb451e8a4114b21afc15f8a4b0246294c28f826b06e60954518432d86760d0419f83d9064e04fc2988123065a12cc14283bf08c216ac206874d06d111865338a6314ca1afc28f85690da50efe0a78a47148a29242b4851f0d5d0cb61938a61147e290c52f86bf0a3e0afc1358a4d06e6095451941e186760d0419f83271392272c4ed86bf057e048c3d289d50a3e09ac1b98666837f06fc4e780c3146d06fe0df82010a62048c0f080c3146a20ec0a783691475078625982851062276c4ea89d906d21afc0f789d6837f06fc06180c5147106fe4e380c713a504560de89df0376015c029805501c6039410080b5002e004c00a8047002204540df88b70186078406288d911ca0cb440f8752865b04fc46d832d0d721b143d0874f11d90cb646d88e109660b7419688e70726145c2e4852911d223b40f7832f11d61abc2b8880511c50e4e47384b3103e0a141b488eb03de23a2196c8e10a5a0cb21b4c4b3040a16ac20685e3072610ca196c8e10966081409f85890bc616ac474814f11ba0eb419683e1055208641b481c719e213b467b841f0a0633ca1b4cdfd09da380c281841f1bfd0cb64708369071a0e4410c88d70f42118447183f7039237f20dfc13f040202d433e817d0242048c28b85c90bb214ac4e78a3d14a6296452a80c50d7e0cbc0f78a510d5e295c2b88805149d04560de89df00ae014c02a80e301ca080405a8017002600540238011022a06fc41288c30186078448187530556081448b8745065a0f8435c86c5127e1d3c49e432d8e8a0aac1c18391127e1af423687a2837f004402380150026005c07280e300aa014c02b89df037a045410281bf07120efc19685db0a52164415583e1076a0eb43314591818620843a9432d818a078c0f08201016a1b3c19686b90d8a04bc2c883a1129e25444a4851f0e1116462c8876e8acf24940a78954865b0aac1c4820507c20ed41d383ad12be1bec1d089531262248c4a7832d025e252428f8567129a160c2d185e30972250c2b8859f8b8a167c3e346fb8712081415583e1076a0e9c1d6895f0df612cc142812f0e8e25644ad893312aa255c28f85668e8f053c49281ef12511b3e0f180c3027e080405a87470742242c09789090a321b3c35c86c512221c262b986d38b8a2ec427346cf89660a1448681ef0d7e243a2b3c6bb0ad219e4194c5c50d56296c3e14285840a1d420dfc011008e0054009801701ca038c02a805300ae277c0de81150376080405a81bf03c2078c06286cf0ace145c2ed85290a5a1b4c37d859105560814384892712b20ca435f82bf04d624cc1b482848e13053c49589250d7e0cbc0f786af125215c449789208df7252c2c88cee8acf0aac38486fb09660e842c885668e9b0fa428a4567840a159c49389590d7e0afc4998383074e1dbc1f04567829e24ac3a685670edf1b0c3314567840a0f841da83a7125a24742b389290ea3160c592474d865e1afc1b488108df70aac102859112460ca43a6894f0d7e0afc498838307c21b1437d89508e9b0ed41d389530f3e24c2384c91907421b4e48d814f122a16461d685908d9f030c102813f040202d43a388fd09661b3c28b85c90ba2176c294852d1216243c48486bf065e07bc357890d0ae22414221841d08e6029c385821f0347068c6fe46cf8966030c0f181e1040202d448786bf065e0e84485814f11fe1b4c36786c512221bee1bb88108d9f081436785e28da7160c2c4890d03de2422367c51d065e1afc2d285b1121a244c2b3890109ee0ac447983730d5b0f043b9859f8dc61f9c3364567865e1afc2b343a1896616ac20684a0837f004402380150026005c07280e300aa014c02b89df037a045410080b5117a06fc14682ab0f36164445f88d1037a08144ef805301c6080400a800300021afc19782bf0742230406783830dfa0f8436986c50e1a234c0aa83770f391646155846d844e0a821d0c32f0d7e081415f88c107060f8436186c50d8e235446988cf073e0ddc31b876f0b3d06fe09f820101be1d1c37d88bd0f7e0814468832f037e145c2e485d10a5a1d4409c88c911a6040c1c881d30d5e1ab42b8839584de23120dfc205117a1efc46886bf096620741cd88cb037e0e841ca85e287430cbc35f85910b4a16c446688d5074211b427b88c10acf0dac33c8cf489ef08141c183a507c111b61d0832f0d7e0ac415c88b9119e0dcc31c8a9e873712cc10285ab081a178c2198589072716341ff41bf917a08143df88d10d7e0cbc25988cb0a3a06fc46486af03de159c59288cc837f12cc10285890bc616c43314115827e080433e817d0242048c08a85170b9217442ec852b0726030c0f0839b05561b3c27b846d037e0ca41978aac89ef0eb43ef41bf88da13dc0df86bf1596053c55646cf87060e9c5d344f79556053c558446d9546053c552439b840228245458a8d108a2a0c548832f0d7e1abc0f78571151e2a1c221839b038e0ff4239439b89aa15721c9c13f0cfa14ac091812102fa06dc5068a0b106a27b450881c9065e1afc1cd81ef174e283c1c981a513ea06fe1b58810837b277c0dd805700a601540718201002606fc19381bd08da23844e7897b067e) (ReplayFast.packedGroup 6 0x18363a3812f0d8e1b0c1ee83d3033a1ecc1458a7f0c1a025c59d47b3824a1b843ff86c50d861b1c57a837d0af61ae43d947478d8e1b0c3628af506fa049437087ff0af61ae43a387b38c0e1a6a3a3c747024a1b843d986c50d861b1c57a857b025e2bcc2ef85d500da11ec1f583f71a2a2bb23efc4770c1a06723a3c7df049a1d1a3f2c32f05bd1f7e36386c3024a1b843ee8aed0ffe1cac3628af506fa15ec35c869b0c0e1b0c36385df07ba0f7c09780ff11461b1457a857b03fa17543ce8091016613ec23d47dd8d861b1c2ef83dd07be04bc07f88a30ffe1ecc39586c515ea0df42bd81fd15e61ae42ea851f0d36181c3ce84e701220fac23d80b28f7f1b0c36386c515ea1e861be857b072707f40e241258d861b1c0fe8af30e2604944ae8525066a05b2092c6c30d8e0e4c554885d02490e4e38986c30d8e2bcc3d0895d0726147c57681190d8e1b0c42e812687271b0c3638af3065e1f941c947a1865e07f4292816c872b1b0c18c865e82b707fc1ca412f8d861b1c579815b12ba0cd429281ff0d8a2bd435c806d0f5a19ac3f286e1025e270c2bd837d0f411eb636284fb0ca11e9636284eb0ca11c563f487148ee7009c5bc47018ee60f02331c7150fd21c020adc7a502b6009c36386c302bb2174007415b8d8605740ad86628f4b0f741ec83d307962e9c00f86c70d86217400786c50232045c32c47a38abe19c434b47a18d72177c2ea872b0ffe1e7434d80870f3f181c23d47198f9a1c623cec37d03891e6e08384d48e071714372c7150fd21f1a334c6e50e05049608b812488c30f8c230439582e219b40e2406d8e9619a41ca806c8f0b1b14361865d0cbe194c27e82fb05ae1dbe2658f4f058501b63a2806d0247048c2b344e5820206ee010800e82471b0c1ec83cb064a144c32e406d8e9619a4010819d0d8e1b1427283950ca604bc2f982f900da048c3b7860d03751dbe1ee83d301560a2a3a9c173020205a23a6c24d04391d2e1f1874a8cd31d341f287528c1b1b1c36286c30cd2183457a47538d8a145e32985170ca11d163628744824f049c0074125824a003a3a8c5150cb904be3628653025e1942306c60d150119a636386c30cd11d1e36385f88cd318243078a7e833b1b0c427819d001e1d1c05980870d862b843628ae30d7217341ef83cb020604040f98a1d03f61d3c4d9857b06fa071439586e10fca19a23a7c6c5023a046c32c474d8d8e177c2ed84330be11d2e27d84608e8f1b0c0ce884f15c20cd41978947154e045c007474585d6194a357c42d07f50e5636382450be502ce0ce86af02461b0c42786c515c61b1c56e83dd07a60a2c53b8745113a02cc1ca89b28e8b1abc09186c70d862b743628ae307a60f741458a770c16067442785df0b9a0f7c1e580ff01f6003c14289b3020604040828b8d03e628740c08ab704d62f1c38dc2450e170a6c115419d8d5e048c36186c515c61b1c56e83dd07a60674013828b14ee182c0108b148e0f1ba4383419d804e011c1ec83dd0d5e1b0c3858a5d04a6048c3628ae30d8e2b742ef85d507be0f4c14580ff14ee22743058b3b011e03844d98b5b03a60a6c12e819d01a91c2e02386af02461b0c3628ae30d8e2b742ef83df07ba0f4c013828b01fe29dc44e860b17522cec106808f154e04ac4d947098226003a37dc5df07be0f7403680fe8d5f1b0c35782f9154d1b3e363823b0be51abe36282d70ca519be1f88327864e0842336c72b10021c4a333c6e50fb9164655b867715b102ce0db82650c16023c0598b3a8acf1b0c32f4531803e003a297c023001d145e08f8131001d139636385f088c300bc1ff441d820e0efe013800e87430424007439b802e0fc21cac285001d0e4e35c866c86f70a9c257864886e70df42bd866f0d361f941b4c8010ffd0d8e00e83f5065b1e1c36f8214864f1cfc16ec7c10f090afe374871a850b17541ef83d30206074a135c3d307963cd41b341ef86c6043c16a41e3810610f20f0c4cf037f001c3d687d90da906f60f381ae837730042f68bc6834b044400741a38a821332091c6c70d8a17fc31441158562085c12940e581ca0dc41b6898681cb26041bd89a481c712e4544405789ca071202ac05700a6015407180e5040202d400b8015008e00440dd89df037a081408a832707b2048c0d288b711c2031447282dd096606fc47383930a2e17242e8852911d223b40a781ef11ba23ac19b86af0ae2238c221841d08e6029c10c81a30e1506fe40f88b0834b048c1e683270402037c05a833d067206940f080c503c6209448f8937122e24f40a786bf12761e8c0d082851272147c135837306ee23d449f826f0b1e06fa142c5ab07b208142c48527037e12c42f141bf879a08140df81d283c70ce419e832703c60a1415f83a10ace246c4ac851f04d60dcc47d836b04aa24ca15fc339067a0c9c48c8923129e252435f851f057e09ac498837304aa23e2142c4fd029e159c491892b0a3e1abc25986bf0ae21d1c477892083c7078c14283a1105222c2142c8271161078e19c814f104622c20f0c339067a0c9c10088bd117e234435f82bf0f4a1d2c464851f04d60dcc3f741a18342003a0dfc2550159069619c8123016a14bc47f88c7034a030c0a789030742242a0d2c1230a5e231c19c88ff067a0f641e683270402230c45e88d10d7e0afc3d2874b1192)) (q (ReplayFast.packedGroup 6 0x1f242e247bf8f8e17123bbc7c50b891dd63e185c487831ddc1e046c98eea0f02003c6c9000d1b7636e80068d9b1b3400347b587c63d320f2c1fb03c903ae10080ea82c316bc0b043918d8a0e42396c2090e591bae10486ea8a2f00ac28b43fd80620ff2373c3770dcd1e6e0168f74894f0804253437b8d820dea3c8c3e90f35038e29680e2822b0cf408a477980521e4238ec02d0e3903fe10480fe81f3082407c40fd841203f21fdc3e307f503ee10480fa83a708140e9444987ce11220fbc20303ed07ce10181f28c9b1b1c32643ff87c60ffa26ac3e909a9134e1f484d287f30f8c1fc441387ca104a208c3e50821135e1f484d689b30fa426c444d87ce1132223c3e7088d112e1f3844a83e3080c0f841f5840607d235bc6c30d6d1a8e36286a28e0b0824382413d87c604f2137c38d04dd1d961e085c5138a1de23a8c3c10ef61de2251c0ed0159127625185cb09391bf604086fc8acf3d1c2b3468987d2179a2b3c6c50d8617542e685670c061d9434483650aba1d1e1f385e68acf159c2edc3e70c2d159e2b3875116a62ffc6068c090d8e177c2ea85cd09322fec2ad85410bb61ed43ef874715ca18e454d825b0bcd1d463f38567181217ac5de45db8d8e1b0c3df885b0c6e215a2b3c7dd0bb60c8c2b345db8b9a1b0c2ed87508fcf1b0c2ed85cd0ee20c8c3a847e585f60b1a3efcc0d17fe1b0c2ea85cd17f6156c3da854115d11f7679285e917951f362ff828104c11b5636a80068ee30a6c11747658d8a1b0c34547478e8e1dc43b247bf8d8a1b0c42888530ce621523b2c6c50d861d923dec01f07411ee63ec87f88f6b1ee43da8c088f73121c2448bfa8f6b120c60b47b38baa17342b087a58222156a3d1c0850a8e11023cfc6810f32133a3cec10903ce06d23c2c1e701b91dc633c867708b51d963a38ae90cea2b9a3a3c6c50d862ae455e867315751d16362819d156a19cc559473594da19d453e47319682116461640c98e6221f406488848e63031406389ea8c172b5c56a860b14e51bf60eb803b019e001c7a086fc8e5b0acc07d472b82f204e2382c4c3057603f21c8c3910d451bee25c857f0bc5191e360864682c3081c0b081f68dd7130407d46af86fa1a6209ec0250d5d04de09e8009026d1ba6016821c838b0804048857903891b9e35e85730d351b960038f6d03251b8e1f4810709de135a370c3350a4a1714372816c8cdb1034210460d8536098a2e0c6c71ea90c9e19383f28a9700b47a9451f901a1ee4283451788ce02aa271c7cd0e09129e15384af01d11296361865c88b71b14361885f0a2d108614d80dc87bf15ec3ce82850d350cce1f2802508420fea197c78509b61942142c80704d71f34398415d84b2179a092c1251382269c0c78976824b04945028183158904be1f285e682571ba439a41298fe21922092c189030228aa073c34b1ea101b6210807280d71b0c363806b138604bc03686c5025604b432c406d850a0572035c06d0bbe04bc03585d508ee181c36186c715e60f741e583d307b2049409f80e7174e257419a85250d8a2bd435c837281cf1b0c363804701ce2bb4094895d0d8a2bd42bd837d065e2bcc292826a82530cbc03586c50d861b1c57a837d0af607f40978af30d72177c2ea83dd07a604a455481c10e5a1cc437186e70eca201c3f2869b0416181c14587de865f01ac092813f0d8e1b0c2ea85cd07be0f2c0bf81f3145a060c5788f470ab9039e0358125027e1b1436186c715ea0df42bd8af30d7217542e683df0796147c073817f03e628b40c18af10ac2157433884c50d2e200c059c6e30165039e36186c715e6147c3628af500d60df42bd81fd025e177c2ea81c10e5a1b8c3da84e707d611cc036406b80d6040c073426b83fa0cd40b8866d0381039e36186c701ce21740dd40e78d8e1b0c035817f15e60f741e583d307b2049409f8ba712ba0cd429286c501ce2bd208fc02f001d01ae21a86c70d8601ac57886c30d8e0f2c2e68125027e0f7c0f98a2d0b32060c3628af506fa15ec0fe83d303821ca437587bd0a9619c433b8ac70e8a0d9a035c6c50d861b1c57a837d0af607f409786b90bbe175403581c10e6201b437388070d3609ac3cf40e786fa15ec0fe86b90382170439540b38f6a138a035c6c30d8e217403580e7001d01ae36186c707961734092813f07be07cc5168181158e076c3628af506fa15ec57986b907a604141b3867100d62bb408f81191552257419785250d2e17043ff406b8d8a1b0c3638af506fa15ec0fe812f15e61ae42ef83df07ba147c34b87ff1006201c37086e30dce1c4c3e287b50e621714273879d08b602cc2218aeb094e12944518acd01fe1bec035804714d22574199817081cf1b0c36383cb0b9a049409f83df03e628b40ed81d90c1a2bb436186c715e6147c092813f0d8a2bd41be857b03fa04bc35c85df07be0f741ec83d30796008407f8ba70fba228c4ae86e1066a1c4c3b887c502e20f0407385c48c1b1b14098865284d70df42bd86b90baa17343d287a2824b1b1436186c715ea15ec09286e10d721ffc135860706fa1a6a135c1250dc21cac3df87b30d861b1c09783d307ba1d1c1458a7f0baa177c306847710ba0f7c047826911462d8c07d80ff0c0a3dc412f82610212042c14d826b172d1ece36186c7024a1b843ff86c515ea0df42bd86b90d35) (ReplayFast.packedGroup 6 0x17cc1ee83d904a601ac2b386291e62307c79e8123865e2f6a035c5df0baa18a42b385c108e21b1c2f8842707ba0f642f986710d8617343a2825300d62914798855b12ba150413c86ce80d7048c2ef85d50c52159c2e084710ce2173403589c10c1501ae3a281230bbe175431485670b8211c403586a90d4e1b1c2f886c30d8a1ae41ee83cb0a6e151c3398adb15be18e43218637152e2b4415080d3081a02d450d8ad303f6079428e812a80d701ac0ce46cf8d8e1b143678a7314fa182453d4745943a048c2ef85d50c52159c2e084710d86271c30584551e620e544ae832f17a1182e363819d0c161d1456a82550c722a5250ec1230bbe175431485670b8211c436386c30d8a1504798895d033a19cc3188ada938f17542b386710b9a2706798855a8d9f099436386c515de182a091c5df0baa18a42b385c108e21b1c2f884170be608c433886c30b9a28e409186cf08aa2eb450e862b098a1504132855b0c151b3e2b385c117dd048e36785671e7a048a197c6c5065d25763148c1f08aa2f9a361c95d0bbe175431485c108e21b1c2f885f3182e291c60986c31382197c32e8227081a2a6431d89c69367180c4d94a47948e2f02524cac3030226fa523c5eb182d1be608386f8941318a45048c2c8e8b1b140ce8ad70cea1d12305c6c70d8a182a522c3dd07b20f4c1e58a4508b22cbc22a8a458c522fac22b8b3a862f0c5c0b244a3803e128a4aec95d182d290e39b8212948302142204a3f803a0fc251ec75b058528ee0e380b0947318a46154a378a8a039a51ac2d71467009c0e381030275116e3e2861480d701ac304845a9463020401d8f6a940b19cc5024a2d88ce112250ecf311849202e042880a942709e4014821a94230bec3b84a0d805e0fea337c0230cdd282e1f28f609413306c22a8bf2825704ac2e249ed89fa133a3d6c01d07e919be11c821a8c531eb4314462b803a19ba314c9d50d8e1b142ef85d50bfe18ac4c3862893d73d7426549df803a3ce24edc3650f990cb619683f093af08c479f49d58bfa1d1a4e9c8b90f05274604086d8939717fc2f349c98bfe0a0412f49c78c622a723bbc3690eed271608282d29387150426749c18c7a18d403549b386ca098a412c07b10491fd603d87f4934f0d7c1314987850211ca4becf590585258623e843892bf1cdc3f4495d8bd22fea4adc239045525662fe846b089125562fe844892a7074c1c4813892a315f42b0494f81a625224a6cf5303e5252e157864c92930ecc0fa4947969a2d3c2f1493f8aae044426b493d882e17d249dc0dd01ae24e615680fe926f00dc0208c5691bb0bec46e49338a6606dc0d9493188aa0fd421f84db0a66135a497c2fb0459243611d822c856b0934213890d0436104415a88d8925b006c479492b807623ca0d2c3e9034924a636a87230329249e3e182c4924b0e1c15483e092472cdc59a83e0923b2e245c383e091cb116422a8d0087db0fb43c08f65087a11f44728f7e92370ad4326491990420b0a25ac4b50821245e7b2843e922b040c706491384960bbe177821c9223136c29984cc921f040c70a43ed87da105c20988e589fa2392486c24d084e17d2485c4cb1213105c27e8412920f08ec115490182260b5247fc01718d923f65098228919310b446448fb802e00d436848db8072236a47cc45507e923d601a88f38da2238c7b287f891e30b1c477c75b0da923b608982d291d714cc26b84db113b22741fa44e989d2135a474c3f10ff31fe421e40ef81de02a2473c2430455239626587ab0f4e3d943be843d0ff20fb2471c89d07e1237e121830d0459237616b82c291b700cc6ad48d9896a19321fcc41707f1235e22088d58cf61332469c75b058d234611f822a839b06bc10281cd0bc520162a18804919f3dfc209847d082e3ce421e48cb883e104240fc233103d23260128e66918f00e462a48bf802a200245ec4fd116d22ee454815891733d5c26748b7883e104a458c173004201da453cf330879228e00e8015190122763be8006910b03b403a485f85f62176118822c90ab08e410c485382ae1c3c36a484f82e601c2422c0330db120ee36c875d058520d636e8797087920c625e80fc90530bcc10f4827846a08aa1cdc45507352096070809c90470b5c162482185ae195240fc01504212076220881189fa203623e8f7e9017150c208841308fa13f4402c4410cf61dea401c47d1eca1102400c0350db11ffe20b83f08ff3105c23e84108feb00cc07080130da21bcc04e47f385861fc67a482148fdf1e043e286188fd3006410847e787c6179a3f1c17302691f7e34986410c211f7601883fe8fb3043c16947d389963d741fa47cf8206071c0d947c987ca0e823e3c2c70f871d7c3cb47c185ae08523bdc543099d07f633387c280af07f402b44e183fa1382370c1ff0dc10f7e0fe83de86e71af41b9441583fa1052395c0210e551abe35e86ae8edb0cf43f941c383fa070a0e0c1fd03811aae35d86aa8cd71afc33540e9840203a2324c6c10c9105c60ff817082db07fc0b6416f83fe05ba34bc6bd0d2d1a6e35e869a8d331af434c46458d821912399c77b0e651b763b686dc8ebf1db43af47278eda1c9a388c76d0e211bde3b686f68ddf1db437747258f821c9237ac7c10de91c8e3ec87228f8b1f8c3e946f38fc61bca376c7f50dd917163e785c48f87)))) (q (q (q (ReplayFast.packedGroup 6 0x17e16087570dda017c11885f68e73008457e8743005e2cb40168011040a081c16b813709b61ce437783f28e730f241ed83d707a22c9c10482310456083412a888086eb0824103823100b201e457e40bb805e2cb40048209040608141038861115a230c05d874300c22644595891f1206089c03c88e115fa012c193832316360dd427e84131662140c59a84d509b6234c008878307e5138623e80d686eb004405b8852864f00241018205068a06040d68b1c81771d0c03082070632247a030c7430012080c10382fb02ca2c6c05d822f051a217403040bb8406081c0a6814711850186016806100422bf205bc0b713c62c62030c02f165a0f241ed83d707a22c9c004820704060bec0b28b1b0e86002c00887390dda018402f832b0176084c39f88bf13c62c640418617166502ee0088009040e080c17d816516362bdc10282d706ea04dc26d832707e60a8c3c386dd13c62c6405d86fd163a13840d6835f06022caa39cc205040e1ce43bf8b248e8700bc596800900220f5c104820307a20f6c1e48207165225ec03c8afd006e00b4593823310fe273c47089910e86089417d814302ca2c6a3a1c205040e1d243a182dd165f1cdc592c3f304262c8626d82d7026d2646104820313212c7e34386b693230a3406180d51631262e2f68b3092f70f5c1ed802d0042094a436c04707ae082410283db040e21b4456805912f6262c4c88227005a094a4c8c207040a22b41018967001205944c881431635262e102820312ce082443680d51316030c58c40fb896e03ea58ac33d066e08b257ac029050e087a579c545099d2bc6213841095df01c403b84c10e59219643d814310c9294601f848314a21b42576c07700e214a426085c095d70adc15580d895cb0aac570c2af0be5191e15384af0c8d2b7e328865507160cf41f04663866a14940b7866301d52b761f183e70b161a742384adb866a19aa56cc5b503ed2b4e2a284cc85cb08bc11682d105aa0e9c155833d05ca0f82568c52d0a4e104a566c5c70ba6127a565c4cb158f3d741f94ac5853e03541d7822e957b124c2244abb8c02179a55bc31d045d2ac628184ca955b136c09a4aab8472008c483821d0cde2aa611683ad066e01aa553c33b04592a96552848709123b22552ced709063b3a2c0c5810d452a8e1d886b6953b0a641f04a7b84f229ea54cc023049a086c13d82b494f7097c13086a914f503ee15680d101f52a5e13c827b08f52a461d683a504c52a3e3028449051e10447bf85df8b46177a546c45707e12a2e13d862e950316bc4a44a7b805209e45098a7b1502087a46bc54111ad2a0e130825f0436087c53f837f15052a2601182b495030dfc5404a8786ca06ca541c3a715030aac1f04a7f843e0cf410d4a7d8dee1f5a53dc2790052284c19e821e83eb16bc0fa4479804608e423c46ef8dde017a53bc5850b8111e610d8387043911d623c85d308e92156011885494d316c435b46ef8dde1e1a533c50b0cc9299620d83f094b3150452c4a47948e1832531c2630702097a530c2450455297e1bf81368bbf14a42ef4a5d890e110252cc44114af19ec2674a5584fe0d561aa826094a71e04528cf6503c5293e1408027015929363028a4b84c6291e115825f074a291619c8a1a9473098c50d825e943b18141304a1b85620e041f049ed8412081c4f6431796520c5c58d49ed804627b218bc203040e0c5a504c203040a0d7c0d649ed847201c24f1c20904062702365c02d040a081c08286ca93bb271c1fa49c1853603524aac95513822d2a4e3cf5d099927060408b7d0206020c5ea807b1656260e1f383be92bb17b45e9495591660a6c5d985eb17b924963be8a3e9167082410180d48f6700bc09a476d8a4e1d3e2d585c08e8b154c2254731875216a40d581f2864f0074193445f821a143426a426d88be09b2397c60504c6097c1c082b305151bee23289548d9f1b3c048809711011b3e4c1809310d90aee15d80fe8d8f186c32646c5839e1b0e01381328d73144c7bf46a984be0e9c13046a78afe161426b4643816202ac15980fc8c5304ec09a833f0cf9182e01d8f691152033c40881588bc7090c187822c80d701ac49241cd80d607322efc06b0df51756035872e8b9b01ac3b644f780d613da2e0c06b0bc50f8603583e084eb09d412f456780d6097c115822f04ea0ce41f0451d8a660a3a252ca49145104c60c189a480d7176c035412b8ebe0b12091c231043901ae095806b0262048c5ba856707ca3d4a1ecc02b08e10f4e2d083a30ec9048e0988122833b25b40a188b28247159c798856707ca3d842b383e5024601ac614877300d61b0c5c980850a8606744f684a4833b159c361806b0f563d9421f85c11411048e2b383e51ec2173431485df0baa11dc0ce83d900d61b0c39887b30a3a2e4c091860b079726bc50c81811565048e0358b930f66048c2b383e50d860f4c1e58367022630a42f3854304b21b3a31cc1110aae06ba31bc96313c606244ee460b8a86041c61445cd8e9e067229bc0ed00e51476081819c87bb180c1b2826082631b1409843d98d8a0f640ce81318ca604c432843d9827e17341e5810303e50e560108b78865f201c13581c083cb0f943b9419d8ed6159a095ca0b0acd048e314856700d6282c616406b8c52159c035812b1e620e540918c1e8257159c36385f1084e) (ReplayFast.packedGroup 6 0x1c0438a83c1172609ac3a887b7101206145cb864f144215d45ce42a583f226f40c08b8d06de1c0438a8a9f054a05c25cec171038a139c024805311c52e5e4de836f030216841018b630d2e28a25c9c05b02e12e3610186bf144d0a9610189bd030217841ed82a50d8226fe3268a24854b26f41018181153e082443e8049030a014c36e878700b6283c16b883906de16840fc82050bc2175c1e0826b038a0f2c1528a2107de0fdc5f88abb08e10a96102820709b604da05ec059054a02f40b849bd840a26f44df82050bae0f44351882f16fa2e26301869096fb1a0c2f349bd840608144b78397153e0dc44de83350a4a2df25c0c5e107b619325bec6bd040a082443881f90bc219ac3f6875105460a9c4c2891b1375268e301868e8b43173c1e486710d6e1682460c203040a28040c189a28263080c10281309157080c10282071156060c4604b75937a06045134b63830215ec5144a9f8406081410388cd030222d239ac6bf0b3f0cd4292859e8b43175c1e886710d46082410182050bc204945b18b5b11262dd42d082a3054e1cd448d8abe8b4308144cf85d707a219c43518ac306fa080c4fe85a107461aec0fc8a9f16f3081c49a833515812dd61018205024a175c1e886710d462d8c5ad85e107b619343188abe96c7080c10286790cea12925adc203040a19cc098c13114052d4e104820507a20f6c145802b01552d3e5c28b1d08b22e2a2d7c2a9051507fe2088f7f082e13f456541fb83fe07ec281815482c7058c2d781f28893181422444f581021b72278c4f109ea17025a0c7b1099d2cee02286dc900b02144024b37882612cc7bf4b2f95e6151467e4b27889612c42264b258bf61a7434743d9815e02a42bf83d894cb005c5324a678066121c7b74a458f2e1102504c35f05ce0b4a3acc7590f560b1426689f185ae279e26d813a837b00240de49cf853a0a541f04991821e0b4c19b82d493170b141328967868a09823b6c3a5043e291410e46a789621a9c26c876d09ad0ff61f183fc8f3313343cc867e92ab1bec2d2844a928f05e4038491f801202aa030c5db0bae173c03084c50aba156c102820306ca3e223f4c2690fd1240e2f48b3c91c3082410185ed0bd227045e448d38406081c461c51302cd223e447807b01022c72447cb1900fa2d12430c203040e042442ec32302c91d0e2f58c04816f140c1818f5080c302dc03087090e85018605b806100fa01ec05d406180c202dc58c808110b9214e104820301ad1d0e030820904061d0c040807d10a62c623a1c061016e0824101885d0e8601ec05d89c1111e1554430488f816e018442e807b0176082410189c10bda2f0a3a1c74317f9214e4e083268e130824101849301ad02ee5ab85551689018605b83e70176007c4478709016e223c2a98205041202ec00f80a904ca01843bc820712aa214c0408b4716ba0d2c3bf82d7020e04ca429c0b7111e155410282090176007c05482650ef2081c0018b7710a60844118807090a7214c10482050176007c055844f040e000c39f82dd07e2105c03948ad821e282205dc0bb111f02dc0308b5701022e1c444c3e70ee502ee05b885301761ce422188878a163dfa429c061016e082410285170bba173c2f085d7128e2f94040855516fd02ee03088870bba02dc10482050a2e178421980bb0ef2021c4298ba3183a2224588485380c2221c2ee80b70412081428b85e1086602ec3bc808710a602045a38b5915fe222620d888890a715542ee8209040a145c2f08433010e2ddc5c588531113013c05580a9089e099451f862b0f0208c43e286150c8217d2443c0b716a22ff404087438aaa2e0a030c0b70412181410188b305361d0c03048818bda17a45e440618412081428b80870bba17840558abd003e10cc027806117c221fe2f48bec80c3018420d8877980a17ac5dc406180c22c1a436c2330c5521862f68b7a90bb0f5c1e883db0792248c2aa8b1c90a71fc42aa8bfd08362c423f8cb8308362c0a3a1c44301ad02de05b8209040608143a18c0f16aa01ec0408b33170a1de40888ba1035a28241a28bd5004e08241028207015209943bf82d715411dfe001877e8e73082410287388eff1fc41624743816e0824102807f010a020c5a28b1916ae04441f487430e7201fc0418b190bc2175c7a684708e87020c03f8b1904120814140802701511ce601380aa8ddb106c02743758632299a05bc2090406035c2e785e113c612641f2832d010a02dc3b98b7b0bd62e3a05bc07f016d0cb65df85eb18290c9e4c58b28862f2f0c2f68bfc817f0074196404f804e013a05ec7150e0102ee104846b149d02e61be869680c317ac58b405f84ca0852027c2090406013c43b820512ce1d0c03089f101760dd44e7822713ce035458c80bf017200bc596801107ae0f441ed83c9005a2c9c10282070dba001c3c38b2e809f02ec00482090406081c02f81411636059405e874300422bf4019804f163221fc11380d4817b002410382030176017c0a08b1b02ca082405e804916322bf406a8079044e02de59485eb1679017e05d802f165a0024008802115fa21b43a18061064e088402f83750dda0c5c59580b711e11bb61e483db07ae0f440168b2700422bf40088205040e02dc45f86dd0e7e1e1c592405f80422bf4436806100220824444888f0e72221c02f82c91655)) (q (ReplayFast.packedGroup 6 0x61430385cf040a0f240dc80e90b6e023c04886370796189c25286990ce21652136c209040606c40ef818110fa0dbc0c28607040a12ac25783cb0fe2189431b808f04d9077e0d881850412080c0fc8205040e27f449a8893102e2de43db86bf0a4a2c9439a81250746077c1b98abe83731b243b28669037203a2419c57b0d350dce35f860706e619ac56187ed0c461d441518a6c905b0cd43db481786f20df45618a6d030a187c42585e68eef1a6c255877682530a9c257812886f718845ad41fd895e07f41bd47f1840608144dd818114491ede0d887b7158112960d88203040a12923dbc203040a2dd22c8c203040e00240b341b1830a2c940d844a7841208144418091130906c610182050362129c5c283e70f6d129e1018205036206142ff8b8f0b9e0f2435b84a70b22178421a87f1093d16461018205036206143e68b1d172208241478b85102e121c2c84817830a0824102889f15d22ae44da8675011e02445738a790c4e2b3a3f8c60d0fc317ac5bd44a7840608140d88b91094e1ede4e581848e5317fc13147198412080c50f889f01862a6a370c03b1edd129e1eb83d107b60f241f383e9094d167e17589c489c703545a2434f8412081c1268070841f0824103842d00e5013e5bf85dd0bc21fc4219804e8383093410d41858382083c1018205036206142ed869704120f442eb8265015e2c741a7808f135e266c27186710cee1a8c4d844e3840608140d8818504ca2e443018260869f080c10281b1030a083c10485db0d2e224444c834f04120f442eb86710cee1a8c44d434f840608140d881850bb61a5c1078209102e1b820e0c20f040608140d881851716176c5c2869709c608242cf8b770ef22c7403f834f1722268c34986190faa1e5421f843d0e3221bc448856f072e070238cc47d0412080c062859181ae2d121a7c203040a06c40c2820f0bb61a5c2e783d10bae0f2433886a3069e1adc282c59115ae19e4571434f8ce2173c1e48ab50d6e16420e0c36f03820d3c28287288b3f082c1078203040a06c40c285db0d2e167c4d18b910e322dfc5a98a7314ea19dc5354719830a080c10281b10b3e268c5c8820f1716176c5c286970e321edc30c85918b2219cc33a8ab28f6f167c15247358b9e0f2435b4719803a1f543eb82dd0dbe23e410a84db0e2b0b5c32b459f840608140d881851716176c5c2869707a2175c10386930d4618643ea87d705ba1b7c17f8b7f003a167c47c420f840608140d881850bb617842eb847107c6083c370cf611721083e2eb85db0bc211c41028477005608240548265040606c40c28b8b0ef22ddc1f18b850d2e173c1e883c90ce21a8c370820f0e7e1cec3ca87c50c2a179c12b8b8f0d6e18cc31a863108722a1433b8618841f0824103820f042a08c400a807116051b8616b84fb0cad191e52b843e8b430994130459f96420852271c4e30b3e168432383e716f9191e2d0859f09c6080c10281b1030a178434b864716f91a5e5c28b8b041208142278b4f08aa02bc3bc8b5316fd191e56e88368b43268c271459f9712138e0c28203040a06c42e783c91722138c2cac6b70a7b14f433b8675145514f650289fc89c7080c10281b1030a2e442eb83d10d46173c1e48a29140619e435b8a2e894f24742a08b84865307e419441d994b61aaa0c2c4a7040a06140ec818f0412080c0c48867170225c425786c1040e22942d081f909c625d42b683710d2e201c3e5852512e5138e2eb83d10d4606140ec818f03122e2410282030bae0f44351882b16f9129e0c281d9031e081410181891056173c1e485930b2e14f429d859512da0494271896a83b3082410185e107b6076443a84a7095e19344ff44a78bc20f6c32681851156230429281f9040608140ec89650ade129c2cf81250b2e1f2c3f0820910ea27fc31886468b3f061445588c1040608140ec89650ade07e42cf8734857f0afc0b8459f830a080c0ec85930a7a14ec2ca89fb13f2080c41985cf0792138e35b8abb0b9e178424c850b181d129e10181d91066168410286bb0d7a2bec0928b7d140507660c288c1040a06140c18b810b32080c0ec81250d76175c1e884a70d461a4430088ab066a1494104820510d6268425781f90bc2175c2f8866b0fd61f2c2b5856913363cb44ce44a7841208140c2818310d62e044d084af0406076409286bb0b3222ac0fc81310ada167c46041d9840a06140c185e107b6076432689a083b306140c185cf040a0f2435b88c1094e15b44d2868303b1129e0c288ab041208140c1886b095e16640fc873483b3081441685e6830b06142f083db03b2193455f41d9840e061449a8ac10e2a212c102899f0412224c10189fd03f20f442eb81d914923d8435141df83be12bc1538765078206e42718719094e075c0b641df854e077a0ecc2a70a4a0cd41be81d903bf077c0ed83c10e3205b20ecc37d0af612bc1538525066a1d940ec86e08e2b0614425820313fa168410286bb0d7a2bec0928b7d1491193e38c8523172506161018a9f137a06040c28525144d02f619880bc830b080c4de8181153e061419a8a26830b26f40c08203107208140c28399024a193c152c5cf07920a92327c3d10bae2df435142a593461ada0c2c9bd03020824101887d0bc20f6c0c282a7137d06164de818104060a944f78a9f041221f40fc8b8d06de) (ReplayFast.packedGroup 6 0x1b5c09d4373836e09940584371837e13321b7c5ff0acd0db635d83d281cb1484072436b810629421aac3e712990d3e011834e86930d142824335949608ba198c37d07bd07ee02181fa865311944aa42bf821e282215dc01310490a9e526822e854b0a4c41342a3803e14da05cc57b017109b601784fb1ccd08d60138a3a842f0aa436341fd8c0629520fcc6010e890766302844a81d7042c0754163875e058a0e2c3b715b106e64f68aaa8363130c15d41898c0a098a0c2c58f07210606116822f046e08d454e4171871e056e2c386a28263180c1aa412986a2273a092c5650b8e158a08ac323045d03ae18d82d081d300a4143821a817b169c35b4053840a080c024882b0b9e0f2435b86870bcd012610182050362014c09280bd009206240c7882b03720612029c0e9036202f402481890406081c102818f114a0cd4292820910ce1afc0c2860703f219e42cb839900a625d42b683710d32201c40487cb0ea212ac25782a312d225c4312863680a701241cc80bd01d206c40c48203040e08140c788a5066a082443386bf030a181c0fc80530ad625a4310862712e218dc1b6812880a706140d880bd009206240c780530732165c33c80e90406081c10288a50a4a1afc1944053840a08241018867095612bc4b4862112e1012607486bf017a06c40c28209040607e410288ab0a4a0cd45928049030615bc43a8735024a165c0ef80bd040608140d88185164a01240c18735024a165c10488750ade03a445585250d7e07e402984ab0f961fac56d4053817a06c40248183040608140c28b250e6a04942cb820910ea15bc07488ab066a149435f860713ee014c0ad8203041221d40fc89ff095e0712072c17109ce2ebc3894053840627d410488750a4a1afc02c8181139901260c28b25036202f44558209040608144358965031a03ac02d805300922664072856b0ad214e44cd88e304da2672072c0bd0362080c1028965041221ac4558185164a1cd409283a30b3203a419a85250d7e07e408a81d90fd61fb43e58751095612bc4cd89a10c4a18840724115840a082443581b1017a22ac075805b133201644bc82a70bde2682075c203040a06c40c28b250e6a049405e89650b32082443580e911560cd429286bf0c0e07e408a8217134203ac1de82a313021894311899b0eee04c2075c20503f222ac104886b040625942cc821713420e8c07584ab03fa0dec4cd4217854e12bc07541158362061459280bd0a7214d43718c2681d704542e2870701d507f6104820510d6181c0fc85bd0956266c312862101ca04c43a888090d31056e312863706f2023c0ad41818406082443a81f90bde06020efc05b095a071615f85c4830307f44ff40e9817a06c410180e90306062450040e9817a03a40d8416f8a26104a0b6c01b113903a610182051182063c4b940bd830a02f407481b1040a267c1048871054e1fc415189850c3620bc2f3411583ae0774381816e81d3080c10280bd12de081c45a81b1022a075c0ef83bb0f6e14940b68185040a02f4074899f03be06c41b689850c461fc40c086070e2e199c32441b98b9e0f240dc4115840a02f44cf81b1040625bc1cb8207116a07e408a867106921cd409286bb0f6e149419a86ac822b03a410280bd133e06c4101896f0316081c45a820910e206140e2804700b2014c024897f0db21cfc0ef836d06d62614108898f0c3e045410b860d168d077e1038205017a22d43db83350d7e267c101896f072e07e43808763040e081405e88b50f6e076619a85250cd507161028209017a21c40c080eb0dfe296c4cf820312de0e5c10388b503621edc3318143028a076c4cb89b90d56196c09240e98302081405e899f0362080c4b7818b072e082443884a5038a16dc2bb8573079626dc07482a5024a1a340ef833101d6076437f4331840e081445a820910e2016c02980491356238c136c3f717e1077e10280bd040625bc10488710186263405a81b1054a04940e280e90b6e267c25283710d7a0e5c10388b503f20f6c1e486ab10261d44198832b12fe11b44cb41c5894a0714074c6710b9e0f2410182050362129405e80e9133d071610280bd133e0dc435e820312de0e5c10388b5030a181c0fc81c48303081405e899f040625bc1cb8207116a082443881b1030a181c0fc85c30b7a12ac25783cb0fe2189431084a501ca06040e2c699101220b43a841818362173c1018205079219c4074c6750d6e049205ec1b103be060407481c5017a080c1028399024a080c41c85cf07923d8435b41c58412080c0d881df030221f40c282050d821af43f88a290c42188c50c80af01222bda074c209040606c40ef818110fa06142e7820507920a8c15386370fe2186c31180e90d1e1ada074c209040606c40ef818110fa0a9c3f88185040a0a8c31b86251432188c5b184a506de181c29e86af100e09ac0e240bd8362077c54f80bd0a4a1eda05ec1b103be2a7c4168209040606c40ef818110fa0dbc54f81850c0e07e410286c90fee0f04333864f04da02f407483730eca2d8c2bc83cb0c4204a43f843738362077c0c0820313b2283c0c2860706e619142f787f086e702d410181b103be060441c81850b9e08142f083c90916287c250840d1446167409281b98fa21ada074c1f903be0dbc3fb826d0ea2202436486690412080c0d8818110fa))) (q (q (ReplayFast.packedGroup 6 0x1a4c38a4ba79ec23c825cec6930ca52e5e0808b93820e377a5c6c5eb1e0d2e2e2a1808508aa1dda5c4c5eb1bc519160818da6861b0c343224b81820e31625bec1011a892de60808dc496eb1adc3324b63807a13d241dc30310752d6e00d8cf696a717ac7404b4f820a3b2a593c30311e12c860828c9295f7041476e4adb8dfe34a2562c1031c050a0e00480ed158a251c56d8283052e02a40e783e0948708c45214af788ae1cf2574c1031aa12b8e0838add8206390256dc0ed1e5e035424b81f2914f229c51f4ad988aa1cf256bc265011e097c14680ca8c1708b411582fb0c152b1e04287029587125c24885c09583143c24b8f7e957f121c7834ab5882e202a559c1031bf12aae0a882c285e70bcc16347778eee0fd254fc543153d2a8e2a180850dba2a7e3d887970d4b1dec27e86a4953b3b842f58e90953715642254649852619224a3c0090482251a547c07d19912a162f58e3c8c930a643244a7d94fa027a53cc45d00f6227253ac0411139116e22d83f485130a241ef4a739d1a17ac76b4a6d8bd63b3a535c5eb1d15295e0cd814f058d2956391819a8c170a343054a5182063172526c427101524962ca880b0f1a105c4924a4b820637fa524c1d71cad046e13c86a90236097a51dc4930e122a3a39ac7b10f0e1cd2515ca3b0bd628aa523c5eb1c0d29160818e2e947b00ec27a4a2b972a28ac6ac4a3b9ac22eac5154a2f9ae22f24515c493151d28a60818e00944f1984512c3b114d1288622e8a1e884b10942848412943f09a43fa49ff820a27fa507c0850a863cda2cac0850b2928262448e7a940b040c6fd4a03810a120c44d8a44940304046e64985820e26124ffc1071da527ee08281031c3527e608081071b8d27de241844093eb04040818da893df040c70549eb8206384a42fc1031aa90b0642f82c08eaf1d5c16349d98a061dea4e6c107020638424e2c103020e38a24dfc5e91de126f624186fc9377120c4024981820e26024dbc1070202379a11bc103046d26c608381011b7926be0838f109357041c73f49a5820e040c71f49a1820638124cfc1011b75267601f84f509061e5c0f1499b8bd239ea4ccc6f50e7d265e0838e768cd7238c36e866a931f17a47034237820e38e20cac1d70daa1b943918345032a098c2998236931b04147474985820204146e74981820604046d8497f8b6607ca4bcc2691e4d25ce08281031c3925c622e8269013d25ae2f48ec692cb117403e889c92ab01f436e494d871a0982375c0710dd601da49ac5e91a39245e03e86d8921701ec36c489380f6238a42acf6901990bce0cd87250eb908de226828d08fa1bf210cc5e91c55046e08d82370541046e13c8009055a0aac3bc811b043108de00482790d920a9417986ff0236073c10c823707c10bce449885505e60f82460c5e91c8122ee2f48edc916b17b472948ab8d261ab23abc8bb0ead229606f80cc913f0d2c597489b807e13d244cc0ed0151224e12482ed043122461228824910727ac3d64875820604046d948718536291c3b8486f85360452435c10118a520de2f688318bd23a7a417c1011b7d18ae0398071082e08c431546ab8d561852416c7a91ea222a4415c18b02b1209e1e786fe904b0c8c11648178bd2361a409c245125d203673985eb1c9920263af87fc900f010c28184ac8adf15bc1f9480386c209823fcc543010a0dc23fbc0850a8612ac52247f18a0620123f6c5c70ba6126222dc45b0f011fae2f48ef68fb317a479047cb86321dc23dbc39907c106fe02181bf15611dde48b87808ecb010469f47638b8e174428a475184e609823a7c5a512a11d164018f7e8e7b0b743ca87f9147d0a265788245051208aa39dc2dd0f5e1cd648583f28e2f0dfc1304713838e04d2383c4fd07bd1c0e22a88f28e03174c2c286428dff02a441880b08daf002421380768d93081410480a88d8f06dc0cc46c180861b6235fc23f07c11abe558801708362b1a356c2150c321aae3e2873a8d4f0eb403541d183a202c2352c80d14811a662f48d548d1b178c33e4687804e073c13e80a88cf3106c471466b8f2e100c21e442f803e091407b842f00e919a623886428ccf0ed432f4663853208ba231c3a507c10e5e23183968cb70914116464f889a2c9c3a7464987c20c3c322c241045907c62d481f08c6f353c6aa84811a9918961d981f68c3f081c102813285131034144861e8c470ab407e461f881a23642fc422985f608a230dc213147a1cf22e2cd750b8717a46be45bd876a1ada144c2af0bf10a0e144828307c116de352865e8acf044c2b3459d8dbe1d7c2b54599868a1f322cbc5e91b3916562a1843e8af304041df45738e7e1d742b5c56b042515be3c18f57156115b63ae83c08ad708c449782c28acf0c641684565848a01da2b1c7b10f0e132c20283f28a7b35c42f48d688a6f197455186608a0b14146ac452586c21f32290c5eb1b1d14162f58d6089cf15f42c2844a8993009c3b544af88aa10e2256c4ab0f621dea255c0850db912962a18a4088db11b4264448b804e04e2236c7a70efa1eb2234c47d15e10fde2a981f90d4e11321e0c3c105850f7e213841287a7150c0428f4487970d7c3ec43c185f619821dec44f0f590eee163868105f61a9433243a388fa14721ccc27d02610e5e23485c08723157c024437b869615147ad43798266) (ReplayFast.packedGroup 6 0x15042f58a268b9b039c00e8607001a26c44e685cd0c0a3d845d48ab30696181c26d840d0caa3dfc16b84fd058a3d3c57945cd81ce0074303800d0b9a29423aac2d70b39173626d80090c0e0ad40068f610c0a2734073801d0caa103416b84110ca216743aa8417084606143c38c19147e113c22e85cd1a591d561a5854501ce00742ce82c50f621e1c3fe875515e619fc39b84fd042a104c30787fe959b167427e8b4094ab15141a58a29810200ec0eb8a550da927362a184389363273451485db136128a6073801d0c0e00347b08a29156710340ff4a298c0a00347b080e7003a181c00484db056a103432a841105ae194420b84230b3a0e2c35181850f0e175c2c58a3f0206117467285cd8c8602c43858771063e17324e6c00d087215045148f61139928a6073801d0c0e00345148a5194a207fa514c607001a28a4528cf61081928a626d845501ce00742088417147e1e1c410c8210b39289e0068f6113a7040c723443988aa039c00e89d308fa10e43c687930efa3d5c1f88909099d274e2088f7f082e13f44e98a3e881b267c20689f5944e19724e6c1031c2d26c60818e0e91570b5c455499f8be217dc15c88d892cb041476b4961820204146e949178036245a477c1011b9121ae08281031c4120a638781588b6f2d2453d8cc281cf176c073449785f616da1f6c27710510b2e0808c5a82372c1c53d8c3481cf039c08d860700122aa4483823b0bc206a64a585f28237046c47780e7035227d408d88ef01ce0fb40d482cb00122aa40808b6c85972de40d4c1a90596040c26280091552241c11d85d70b9e086c2ae825500910b2e22a83ed0dae040c62f879b002e00d413c88f300fe33720d4c1a90596002424b8009098a05fc502812515520f241e8864586ce012224bcaa902062e1211cc9ed047106a60d4834989b627420d4c1051d1a040c707800d00123d84759837b05ae1b5c10f8bbd04f2259468240e781ce267c322811b141e202c3c684170efa0e6c43540e781ce23bc08d860700120fac5148ab308aa06a415a8349010600ec479801714a10d260818d468353273451484c5001221c414d870b0ee2278c30182fb06722f2c2a08961068a097415a823f15820c7c35b83e104fa0e3c23a8349024a06a42ad89c10ba603fa073c105023613140bf8a05024a039c30383eb092e11542a18a0f175e1e4c3ad8f570ef613f47bf8b3715ba2b3424f84710b6628640eb814f1ac619b61a582c6892f26c473e8d5d0696151404081d703362cbc39084fd11f6303420940e7820a046c600860311de125c00b866d0e161dc417d8c050a8a039c6068455141e1e4c7ab877b09fa2b741a58960981b109c63a4c05848a31f2336ce4f149a31b224bc17f180a0a6c3b884971efe058c06e44978236300430188ef0cda1dc417d80e7092e1034604c771063e1adc32e40e78a8a104c40584fd01ce26c2602c8ef0236393c5d7880b119e31b42068af08cdb05fc72a8e7d0ee2202c46781630cd92fce0808bf2980300342f34bff8a660762477c5db11dd2fee03e80811999274617c865491df040447789d10bd62fce0818db493a323bc4e8811b07da17ac5e4c1011bd528060828a0091df27444778beb0bd6040c22a86d718d62f2403f8ceb17df09e43cd4225820a040c711412385ae048c1124beb8bd62f760818e3c958b3d8476c48ef93a2046c50288ef07db11540428a0f07da1e3432ccf7b09b60be43cd82650c321a4c32c48ef8bd6010478d81050f363b5c13c8303069634ac163801b00fa23ba502c00d1ec1259600d896493f309e410f49d193a217ac41749d193a217ac57d49d18bd62b142f580410606046c5028bdd1d0e15141a582c71ea21d7427e8f7f13f2124c00b89d11ac12f76502800d1575281608d8a05133e1154322808510162f24435c42710d528162f58a0515f525861638f510eba13f43ca89611efd2f2e0818e0895f7040c7034add87be31ba562c1051cc128162f5811b1cf6150c5d78a0f0f263d5c26784fd13f30f7c63d4645820219124e6c105140926c60828e5a8beb180c13144c38bd639ea08dc11b001a185a08dc11b020e00244e684c3158a040c5ee44c38236041c00484c30bea27e4554810116dd17d60048baf0dae2f2a261c11b020e181c00489b11ca22ebc63b82b5884e091411585f500ea130c4a5411b820e2b7415a810702362d4a0cac5eb15f5046e08d85eb020237ba08dc6d70bd6010465a80170c0a28ec08d8d9d1a6202040eb819508ba1fd447d85bf15ad0ad615a810715bb17ac56e4b818a8e10fa36bc24d0dd2045c36b42b5820e181c0048bef17d626dc15a8455010a2f240808b8097d705fc3038009056a17ac5f5801719692fbe0838b52939b273473b4beb9e26256c72042cb801208ec11682cb04392f9e10f865502e2194a5eecb87155238425edc4230c992f461f089cf06b609725e5cb111552321a4e6cc0f15523ab24adc041158d19be1a9827d04b911e62f589cc847311e44ad82390cde08b410e82a9075a2c541f04bc9802e00dc47948e988aa02144744aa9920e08ec10e8aa904352f1e0cd814d058d2f0658a806a977b00d40208c84944b198432e8a251efd2ec60818c66975f005c01a8ac6975b29ec13c86c890e3278c4384bab890e078a27ac03309e92ea63018eb2919f115404288ce8e2b)) (q (ReplayFast.packedGroup 6 0x2460086051d922e2c22a85eb09b60f4c0ff8e8b0caa00d420b81170aca324256dc10111aa30043028ae315b52ba626d8b8a95c70d2c00e8545131a136c3fec6550ca20b5c349859d0ffa19fa38ac7150cfd2b6e15a8adb15bb378c2f58dc295b70d2c00e82b5159a136c56d8ea71d461954493ca0f05ae249a56dc60b010a2aca566c34b0a8a2b4c3d587b115661c843af84ab010a2f1a563c29b14c618343b883a506cd2b162fe864c90d717a443540e9849a03a2561c543157717a478d4ab39e0217ac7514a9d8a8a3c0a541c55f03b10ad626282b48d4b006c03e86dd113a1ec42278bff09990ad646a82b4874717fc13f835304c10ad6082818101ce2a740c080e7056a2a0c04280811daa28ec6bd42b58302039c5ec81011ba22acc4c58e5f056a3b543028a3b074635ea15acab301ce002435282b4850f0a1c3cd40fb845603ec03a4a4394861e9a559c0e715050ad615a8c948d4b150c00b803511f612ac7b287b10d492a0e0818e1e94cf0ba457a4a5782022d9a4d8c03b1357020c36c49819ec23c7a38ec3ed0e3a0f82483c4571a1122fe01d86dc842f002455489070476178410d82170be521d62f58cb8850702140408d92830300341418181100317f42f346d7802e20020c0c00d05062aec0c0887501ce269478f834b1e3a181451d8d9b01021b5c73f801d0746182c75a46d7983a262c4d8428390ea06044c088bf0036007400b89ab139a0a0c36b899796a6394236bc8750302260445f801b1356007400b89cd05061b5c64384f98bd632d2141c17f024a04fc15e84f919ee265c7418ba318ee0d2c2a389c905063a041468d5f090e28c227cc5ff09f129460eb819a935722fc00b801d0302039c4d586d7196522fe46a88be93f717fc4fd49eb8bfe21c24d7c45711e522fe43a89810302039c0068009183a26bc0428f611e3e0d2c2a3860b1d6a3c744c58e7f117e0ad465948bf810a182c75a88bf14ce1d744db8d9a9317002455449818302039c4d288d5801a272a3a2cf270eba262a322c54311aa16520c0c00d0302179a27cc9fb079200244fd83ed0c89060627c81810bfe005c00e89810bb600740738a4d1e2e1d1473c498181ce00245898c79197217ac5548c888303176c27c8a050bfe0602305c041164d07fe4ef8594830321d4073818103fe182c6564745801208e42f58eae83ff150c042880b103a010401d8427010a039c65c8cbb1912312c1a58ac1181213f4528418190ea039c3a28f1918220d2c2a281811e2e17ac7578981010207fc6ca4981806a23ec36a81e10e421d6c52b418181ce1d1460880091cf20fb478b85eb1d5e0a940c0871d13011d162a180850e8926862a1881c89f3003427c85e6903b1b7440e44f989f2007400b85ff01ce268408186d718d113e62ff810309f2039c0048c6914be0ad4559481d83c21e5c40e44f98bfe27aa0ffc1ff144a0b5c56641ff884a195426d84f9158607fa4f5c875027e039c5028a830bb6297c2f589eb020638ec2a087450106256c6a94745806a1d12559c5eb13d51d160f088fb09fa1d12541c1031c89297e0818e42936317ac75a4875820221d4073800d139637b243ac00d0bce040450288750bb6039c2ff8df51bd237cc1a580851362294243ac5ff10e929462a084cf0f3e1eac7b2863b088128062f58f1c93ff17ac72349fb801209ec54149cd801a1f421e0c4fd05ae0f024c6c34b0a8a0dec3cc898585ae2e721c8c3c90bae0f441b3839092e715044b2c08314cd23a62a18eb290eb039c43a46ab820237ca318c6ab0421182e2068af0873f16b435b42258f0e1e5c47441958bd63c4a073c107073e039c1128195131908966008105073e089407389cd0c0a25942f58e8c8b9b041474643a3803a020401d81d70da21b34003860b0e421cdc1188f3f04ca097c130828d068a0e8a073c12f044a0e7c30380090c0a039c4c289ff175e1732073c105073e18144e68a01027e180c073801d0c0e003456286311aee28f43d889b115e518c60bf877115820c7c0f984210c06181c20645cd856a2c8221cc1051aed0896600839f12e6181430189fb0872089223cc5eb1d590e7e00685e7020e11e431885cd073e18143018f151e2617ac756834b02fe04fc073801d0c0e002415a8cab006a29446c9808103ae1b34003860b0dca1cdc118823f036e3cfc132826915b52946301895b95821dc418f81f3081a10821cfc4790c0618c42e680e7003a181c006800908aa256c0428ac7175e2b6401d875d0faa1fec528839f1d720ad465b4a51974e3adc6ce834b136f1f943b84479820e173457184790b9a181411b863102062e1c22a813f01ce00743038009056a178c2128bb10cfa00d4479808300fe2ba4673829b0e161dc4560823f063e24740f981cf04fa1084058825d1586161452f4981863e0f82249c4931efd18c660085cd1302039c00e86050c0626dc22a8085119e2b643ae87d50ff62944559839f810a151c1a5843f058a0b1c33f86810f260b641cf86310e4618540cc826904ce1052559c50b0a2637c2528c085003a289c2a3834b0eee0b1433f84db0e2920a6040803b03ae20a436a4a27820237da3ffc605179117362e68c0087471bf41d1819a8873150421c45cd8c0e17343ff89cd0bd6176c3018f1b179215141a583031ea226c627e840d1efd1ffe2ed8beb0872) (q (ReplayFast.packedGroup 6 0x48a1bbc5fb06ed111e00e80571ec62fdc09f8603088e178c27f8d89010200ec51e80070daa1ec43c387370eb614042dbc4db0caa0b5c2b5450197ee180c2f184ff1b120074262837707e6132c77f841709fa29e42f885f70cc2347c15c831f0f6d13fe385829b053e28e224bc5eb1e01111e02b8f6315650dde34e86510ca60b5c1bb82fb0cbe198435885270a290dde00e82c30fe61d7413282dd077a18ba08dc01b00fa182a02bc0570236176c78d411b80ae15141a584470bb60ddc1a58ad302361ec46cb875f136d111e1a580b7088e3c0475883e500820c0c163875d122e0efc695444786961514223837789b60dda223c34b15a61ec43af82c706063aa4517811b869615140408a4880af015c26d84470236176c60c86550ca2178c133838b063e0f8411f8ae10455046e2ed811a888f015c26d854506f70d2c1bb40fb95e2109c122802101f50dde32a865105ae1a4c16288090cfd085e33f89850589046e2f58eb280af02dc08d84fd0bb6015c78183e507be32c400b80350e6a249c24b41979cea06e465440578a0213fc2a2834b15a60dec3cc87ab0f4e1ec435e83770e421df43af82c702a2053c4938e57032e000c2bd83f507e612a402b411b89961eac2dd811b07ce0f942238f028237046c30b85b70476085c60c802d155116de2f384cb0f5616ec05b85ff088e39f478c888308ba125e1df8d2c888f15141a58a37092e1a0210bc92f146d046e22385eb09961ec408d8eb315660dec54c802d05ae2ef410f892704f2341208dc5eb0c0a18ec10585b70036005c10b8a89023516de26587b10ebe1eac39087d3147a113c0ec85330b6e01f422e86a51d7a0d2c5e345b7841616dc55e82168c7705fc2fe84cb0f621d7c15e827b04c2097c1a283a7058a0d9c16b8385043e18bc008844f0fa5111e2f58447131a3aca223c4cb0f5616ec0bf84c50c76183c4418417089e20042f8899f0bce17dc15c8ac50ba6172c2af84468c7717ac72a880d0a8a0d2c340863b0c7a28c4515474d8d3a3dca387c6030d3a0a0431746e785ae3c9a35dc03d1a7d1aae5d68d1e8d37180c5d6469593c60a6c306870b04be0d741218a1a8c1f007456545c5820236e2267c1011bb910663008a9a868717a4758430184a20d0a0c7c70f031e056215ac5ed0b9908e60218503105a133a10bce4d177229ec68140b7940a085c11c85e9016e274a11cc2b5042e02dc0818e36842f085c00b801d016e0ad42e280091496106411c83011229171600485ed0bd2243c57d8aa904722c5a14fc31f053e08ba2bbc5ff0c0a3bfa244c541082911b62f58f0a84cf08bc32f86610b5a16f210bc267016e122413380b710d6300413380b70bda11b42f486050bfe140c52f8bdd0a82105426784db0f62195410b82d70b3a2bea244c5e917e511b62f4890e8833040c631436d8bee0ae43264267856a02dc1338a4b056a02dc1b6891502062e0c4c5426791aa0ad405b826718021814522854108aa105426d80090caa194416b838b0d26061435186ad0b16040c13282690162338a20ac9c711f10db615a80b7060317ac0818e3484cf040c719411785f21d3465440b784ce045c05b85e9144d099e1338117016e0024180801d002e17a4743823919790da66b184891d0d0c0608b80b71802181416f808515750b7e021850315860782133c117016e076c2f6811683b717a475f4117816e0ad4605800903b639d408b8aa91d5507ee0bf8a3d158e36420edc0b7056a076c0808de483b702dc15a81171d5607ec3cb81db180107ee05b82b5020a05fc00e8ed1147a16746c882d7158e17fc30286551e1a2ba478141db8bfe18147868a0f1e05045e05b82b50bd63c3a05bc26705be076c05b8117020a0ad400481fb002e17a47308239192d0b7e00e81db016e045c08282b503f6099e05b81170bd225820fdc17f0a06010c57987b10956226c2f48ed70b8a181456341db816e045c08285ed0bd23a4a05bc1db03f602dc08b800d0bd220bc10b85e683b707ec08b834b0a8a140c26787b10ebe0b1402189270f5616ec3908a3706020bf43cf867f06ee0b7c3b0876714b609ac3d0819703b617a47bb41fb84ce045c05b81fb0a8a0d2c00e800d0bd2179c3fe8ae90ffd099e08b80b703f617a400689cb0d5507ee2a2834b003a140c02184cf146e1e7c0f087a90f561e9c3d882fb05fa0c0403e88a90e4216ec39b877d0ebe07ec33f82c50bd20ddc11682311e7e0da434a860f04ce1eb451f841509ba10641b6819686d30ddc35d8331032e076c7bb880f06d21b9c34d857708d902de55c8117016e17a44774ab98bda045a05bc34b0a8a140c02180b7099e28dc3d587b105fa1c842dd875f124e0b1455c85450cfe0ddc16f876704d61e840cc808514d52ae6021801d095629ae2f489558bb63ac2493c01b12a9095e17c874c822f041415a811704ae396476782b517a6262c53547158eb61ee438a82c484af045c46a817f098a30043028125020218141a582b500122b3412b84db0c0a0ad410b86551ce2249c73642578c0a0d2c2a28ad306f61eac3d882d70b761d7c34082c705f61dc4117849d04b6095c55c821f0c7639ca566c2b515ba2b3426d89d110192b361a58545056a2b4c3cc8acd0f562acc35e800300361c847b28199141e0cc208bc2b511aa041456d8ecd1d9e0ad40808dcb003a) (ReplayFast.packedGroup 6 0x123246ac69d0bf62c9434585a70afa1572442c30b05c20b42441c02102e62bba2c4c133027216240e942e586320b9243ac57d0b4e1702435c08114a120ee6a88d930a8e367a415c82b105b20b42a185451de520b677c85471ddd20ae7168e290a82389a407c8091c12380c2a08e009013281c2a385451ced200e7438e070a8e39ea400c27b04f22a5c23a84b1051d1ffe018821c8ffb3abc74c845d1a091fc63f88eb91c22151c75647f18fe215142a08e0e8fe323a470b47d38226135a327c4e70c9d1ede2ff8a8a8f4325340d6479f81aa25fc06c47298e520a2a2c7c58f03a51db63b682d28c9f149c327471586961c522efc5df1ccd1d9e03f8457087d1d863bd867b0b29177e1ff85df09ad1d5e73383fb0a4e29da25ac423096a17c23a4c1ad0b5206ca3a2c46707f51cd62a28a288d5b0aa4356471185ae3d6a386c1c70dfd1af61df8cfa81cb15d407243f78c020fda198c6bd06610fb601683ec8d830fa47b046bf8c06200a194c5fd065101b6012806c8403007c44241df8402077a356c1b507660a82355c1d503591a960e381ac8d2b07540da46818a6606d232cc4db027118f600785bb8bca21c225fc01d100d09ae135839286d309ec3cd42398042320a0dfc4270bed064625f891a8263120c3f840578262005c00e801b0322015c0df82390a060b7c11d8a130e1630ec4dd8c2e85bf17a463d4239837e04c400e801b0006064402b81b9048a196c17d8503146e08ac14680430e1608e416f81d702b21c3445485bf0f52033c4ec8a0885bf2d1c66083990c9108e673e8369100906fe05b81310022184a098c5db00ae064409881bf083615bc26d865505f2064402b85db026206fc20d856f09b6194432a838b0a02201c11c82df1336064430180570bb604c40df841b0ade136c32886550716140416b88070b7617a431dc0811b2d16ee02186c10e8908e60c880570bb604c40df841b0ade136c3288655071614044038a550472357216fc8071b32020416f423980ae06442ed8131037e106c2b784db0caa0b5c021850308020fac2a28af303c208e43d845018e16278c14f82430d7d06fe4038503161e140465881ff188e020441481bf05f6136c32f822d0d6608fc56f450194aa28dc5088c468263176c02b88070322140c122822b0cb61c2c17d8829146e2d546cc86490be617dc25f81fd123604c20c8c057032217b400b801d00360044280837b049a2fbc61a45018bd2394a11cc7110dbe1d7c109841504620bec2f985f70cc212fc29484328323015c0c7880714d5063e02185030606063c11c8191031a1d5a0c7c3030086140c36a81e1031e182a20ac82b058d0f0605b83e7037507fe3018694832f3ca440f411787ca06ea02bc13f00ae045c0cb83c1003a005c5058543082a07fc22a8a0f06ee19143c6865918e50f060cb811700ae150c09f83c10a02282c20a4501810a00d436b84ad0ff21d7427e84db0cc2237432a441583fe0ddc65243c18a861154507841507a61e4c26d875b1eae19543bd82d715550dde122822b0be617dc25f894a83ff13143e8869d001619440ff84db05f60ddc1168245161a2aa46394257806a2a8a0cbc11700ae065c008801d002e095c28085bb08aa283c322879309b61d6c7ab865507821dea2ddc56d024632222b6c3e50fa11406181856d0a860c0c0ff869d024621d212bc5010606393412b8c828a03150c0ff869d0a0215b622a8a0f0c8a1e4c26d85378eb62462280ce7104ae32920ffc6510ca6136c16b897c832f045c505813f00ae045c0ff80350082065c7268c8309ff0934011837b85f208720ffc2bd095a1fe427e84db0cba198432a86b3066e0c920cbc11700ae04fc020803b1ad2065c26d86550ca20b5c17b82f10d261a7475384551772180c4e7825f04ca1ab20cbc4c517160ddc753411b851a17d208bc057016e045c1f2811b081e07fc0cb880b153e109c2558a3d006a31f4627823b0e1507fe1f2801d032e179c4058a9f082e109c25581ff006a11542ff8cba832f150c042834b153e1c9c3af8bc70955046e08b8057032e046c008801709fe14041bd8e5504ae3232280c4ff0a861dec26684fd09b60f7c32a82f918f90dee18187ab0f623d943af82c7068a150c507837a89ff150c27f437b802e006c042844108fa2bc462087cd1975046e0cb8543010a046c26d865506f60b5c28082f91ca907ee33e85d103a5065e2a18085003a046c26d865506f60b5c2808197191a00d436b856d0959065e1ef842709fa17dc521877a823726343fc8041006a2934646411780ae150c0fd81170236005c27f81968237045c2a1811b09b619541bd82f91ce9046e4c687f9006a065a08bc5430236004400b811709ff263426d837a822f045c73a41fb80ae02142a1801d0a6e05fc09f82bd09fe179456381fb09b6195432882d7071616ec25686d90adb13f42b645bb807600d45a88c450c9229820fdc2bd131a13340fd87b08a6f007408dc543010a046c26d865505ae14041bd8eaa8a03010441d411b931a046a27fc4c50bce17fc27f84db0caa19441c586a30b8e1d8c29b44ff97162634786411b8ff20104755405780ae282c08d444787ca02dc1df412395e2109c4cf411b80ae3d8c5fb84471cda046c7518f6100162aa208dc3030082180c7b0800b0d56046c48b83450e921d742fa82c3051a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8ba0a6c15d029a2d2c45f8796828f059c1eb83c9064a051c0ae8bb3029a01047a1486982ba080c10389f3124205043688f6510d205365ef843f040608142998541035e04445eb414782ba080c103860b179a21a4445843f0f2e1b740a3814d1189222e10182050a6615040d78111178521a60ae8203040e0b1c4f989210eba050436c4095933e05740b383d7041208141e48bcf0bb62f8c50a8325176a0c0c51787a5068a182c00880ab165a0234445808b132502361048205012a023443447a58b9e080c10285d700921e940d64a2f84060814030807f035e1c645964a1597e2176c5f185cf0412080c2f089c1093e2fb450a85e917c12856104820313822d3424380831efe13f452c850b17c9282623e8f6e8193173c2eb84c50a82156c064429185222fb2503c5e1094126b6104820313821c244e9499f87920f441b385cf0bae01242ed85608e871c243a1820904062704384899e93530704585486190c22f3a3a3c03b1e8905764d481670e8e2db40ae844f041208145178b688e8f1d1c4d4c4fb02ba2386227846087f3136c1fc474782ba059c3a38b1b16d211744ea8b708e8f0574227873882bb059c0ae8b6d0c0a1d1a44bc10f035d206e0888a068e8f059c0ae874716d91ede01f86d88edf009c23bc209040a28521ecc01f14121bb20aec43502ce173c1048203040a17842eb87b710362d0c4708b6b0936120c4d48b730ede29142b0855b022206b40ae8b1b08ee225c4d680c7011e2a4c12a8a7082bb10d42e785d70ac2080c102855b022206b451382090bc205741ec4a458bc2175c02480c9159e095423b847100561b224d4c167040608144d48a451f122d7a522c9a9009210d42e785d702fe1b042ae49a982ce206c5a188e116d6120c21a85cf0bc2126c3db85d706ca2d7c4ce801113521b042ae80c9159e095436484769353059c29989a891c3059c47085330ede01245b9836516be26a62a186e316dd23861f2881b1ec2059c5a184350b9e178424f83e50b9e175c2f38f7f0a16156c024825b0191206e3db8209040621dc40d840d01ad206e0b38209040627044d447b782ce1edc5a189cb07ca23823dbc1670f6e2dcc3b784350b9e082410185e10bae02d4522856113960f9441c881b093603144284a45886a289c4e5476f82ce14cc2a3854116be2dbc088876e8f6f059c43b8b430f6e078c2418a0b16d51ede0b387b716c2290c5b4801d10ee2d0c34e8209040e1e343cb87370efa1eb41f884db082e195c16b82150426099411883dd00f22d7c27a8b00948717fc3f347b78d3a17fc21a87e7041208142f085d70ef211cc3db44ed820e13b21c8c1ad035e0d142998390947f00647934a318a661dba503c203040a281a517c45708aa2c6c5b88281015d28560558a09936e1b22503c555035d26a65048b6493170824102877892fb262c51486d916f62c0c5bb873f103d25760b38b7f169a28a45b4491f84f6086a43bca0b10ed23861f3897c90ef238443b48d387ce00341f489c711a521de1048203138221da0b3c1670216080c1038a0691a7173c2eb83e707d2157244ac3610091220626d837090c302dc5eb46ed8412081400f80aa82cf059c09f8a570dd9217624384a48ddb081c10181670dda21745d946ed82ce1bb2107c025041d1bb6469895c818f030c0638a148d9f007410945918bba178420084330dd90c5e10482050d9e26a444a808f14dd059e18b8591062e21840868203040a081c0b3813490c30c5c08687b38a1a13620b3c4d102cd1dbe1018205035d13b6102820709da1eca2c8c50d0b210e46102820705ae2ab47ad4317862e1dbc4308880862f0af41c88a050406081c0b28323057a0e4450285db0b9e175c2ae8049068a081c101816709fa059417d876f062e17b448f8f50945701840f0497b96fe150c5f148c39ec20e423b7c8c3020226341018205040e2e7c3b78135026e004401082d702ca2c3417d83230c3608cc5dc476f820228ac2ee82030bc2081c27d876f0c3e00840b28433064625ec2fb476f89b6040416b8203040e05940b382fb09fa1dba515c8c317f90e462e78390862f080c103816502ce0c8c2898316944f173c10182050bae00341f4855b035d230e10182070202230a21bc43703c128262f68b6a940f0c6c0b249d393a62ed248fcbbf1786150c5bd47198412081448f40c98412080c064871893c7002c2f349d9890e2fb24ebc24500e1274e2f68be0938f173c10182050bae06bc0d683650ab523f61eb83db11f9266e1eb83d107b60f244cd462b816e00243158107174526ee00e8209040e238c00384170e6e275c03c4197806e065a4dbc5db07d6261e2f085d7130e11c24cfc8e117711d0e2f6874293372d5c3fa8922931b00b44bf498b806600f4583497f85f2187a4bec5cf0412080c2f0849901ad25862998345009119e601c8678929b2e542f68b9e8c570824103862a8eef115c3bb494b8a661b8a497c319123708b4155822e89d3160427486a292330adc07f49158a4e161c2e0490b921638bc54e8efc92171cb478485471c611cb62a185411c6d074e155807081470e34051872d0ba6074a396c0a30e5923be51c822a91d30e3412e476d8bca1d42174c2e90ed91afe01e890a8d4f0e341f082b1056601c21cbc1730265074636485c1072e0742231c33708c5123619b86bf0d4e) (ReplayFast.packedGroup 6 0x1dbc5998b191452150c3448b348227025402f83450092018436e87970a661dbc5998a4110ee0c9c58c409580be21dc04a40db8046070205dc20713ad02560ae803b16aa057401d8041169200d457f89ed168e010c5a8805f07a20f6c10386ed1632115c2b6828b16b209a447b81410f49017e04a814d01b6017c05d81130ede05120a5c03500762bfa0a2c15d0412080c59f8b330a8e05245148b1913822ca402084ab0f2e13843d1411380be036c04a8113028a052600e86d6828b044c02f80bb02ba0764299814d14522c6438489031661044e04a80db00be02ec0bf815d03b214cc0a58113029a082410280af0ef211dc1ec8011145216440a28043006a2c343848afe828b004413280611e4e001c16b873705a6084412a823111662bfc40f822b169102ee04a88ad00be051406d814d012a05742e78209040a0f240a58b1d098a02bc3bc847707b207641328011009e14cc030870901761adc1ba897c828b017c06d809502ba08241028145115a2c745c280af050211dc1ec869700222c0c47a804e828b080c1028061112e018402482090406081458e8b85015e020c12a84e280bf017c3a1814500fe01f45c241458b9e175c02f87430ac2036c00d814d012a0574104820303be27040a28b8517222dec22b80411e8a15045c387d309b629d20a2c05f0e8602540a680db03be082410189c10b9e175c2b0801b02ba081c18b832d02da05241f78c270a8605121f7c5471e8905262e785d70ac20574103804117861fc43b08149128905b610482031382044c26c87d309b605b428584d0865b02540a680db00be1d0c0ef820904062704196414583c228640a28944862f115c19641df8b9e175c2b0801b02ba077c22b8b8516aa00ec0eb832b0dca044c26c809709fa20a436582fb17420b4416b8a3e83bf173c2eb8561003605741eb83d107b60f240ef8317170a2e445a2891d0a821d1a18bc20706562d545ae83170a8e2512195c15d0656303c3f08c268657057451487350a86306218bc15d16aa2d5c3b0814907a5077e2e785d70ac2006c0ae82090406081c08984d90fa613f426d831715f230645c28b5503ae28a451e8829118a21e429f85390f0e0cac1f7852303bd0c5e2e785d70ac21f4c26d801b02ba080c1038317094e2d142a38a19128a05047a244a78036129a3f0c54714510c5e00d815d062e2d723a1c8ad0129129e0ae83178076227202fc095115a017a0a5c5cf0bae2a0a02fc743012a173c2eb83c900be07642af814b0d6e2e3c1ba87e08297173c503844880bf0574043888f07ce036c00d814d012a173c2eb81d90a66157c514811302962d4402186d90e7e1b2c5a385ed169206ec2b3831705ae017a0a5c15d003628a408986050b9e0f2435b83751692052c020825f0db2099439f86cb022e2d1c40f8afe81b7053404a88ad10c62cb431580db03b214cc456862b10c1036e5bf807d02ba2fc42e782090406175c5f185610a8e01244ae89c1176a010436e86d10f2e1c84220843f033211f404b80db04aa129a431c095115a2dfc5f8814d0b9e082410182050bae02bc055801110c62f8c2b085470092257412a80d490c7082410280ab002207642998861935a25723d2c209040608144f08963012221ca315c0190c550c5e5a885dd0bc210cc57f841b062d16465a38b050e1216445cf4719804204d236bc6cb164518ae3658b9a864f121c59e414d868a025436585cf0bae012410182050186044c0d685610e7223b416b8061143a0624132814d029613441938b2d147e2e6a193c32709a21b6439f8215129913460ae804100862ee20a6c0c3063224020a5c3db07921c2415041478076075c49440c38092173c10182050bae157c08781ac812b173c10182050bc2267c04a80c3068a06b43d281110295030e04a899f0186051c0a6862b10362f540ae88d300c2173c10283c9040e06ec58786d70eba0b1c16282fb05ae04dc2688b748c5705344cf80950186051c4698617138d0c9e00d801d164505364cf80950186051c2e785e10bae04442ad814b90c2060422487430941051e101820503b206bc08880b7181d030e04a899f07ae080c10283d107b60f24061806100fe06bc38c8111018b02dc49140c3933e025406180c50022005c00e847715fa2c8c081811713da0c9a062c99f018610d404a815d0412080c0628455028e1ce4595860b058e2ca43ae89c10db200ec58c4147933e1e94513809502ba082410282fb028e02bc140862b17b20c0c5e2414793962ce2062c4350f4a082410181471382053417d862b163210d40ae8203018a052c0a18a1706d62cc4081850b138d18ae1048205015e262c1ec825511f905361048203028e27040ae888b0412080c0a389c1040a2c6405782650c550316103820910c6080c46289c10b9e1784062849f1285030e4cf84350f4a02541048203040a081c00d8457028e21a417d814d115e2314431808f11ee095431580c31209053610482030036115c0a389c102ba23c40a0814c91e30824101801b08ae051c4e0815d040a21e44b4808f0c56222e01d814d91e20532315c209040627040ae820516960b1c3ae87950dae10fc57f853313da18ac0d748698412080c4cf80950036115c0a384350f4a057410288691242050c43c8969011e222c4f049218412081410388af10c6023c47b888b84aa)) (q (ReplayFast.packedGroup 6 0x2d34029897708d621dc3518bf10ce625d2030c0550a662f8c030808516fd02260ae82090406010401d8bb513822d32030c04f0bba173c1048203040a17842eb8473130e073400480a880b3016423e806117c6214c4ec8b4c80c3016423e851d00a9016e02a8533018d01662eb85e1009e01642ed847280b3016c5f180550a66080c10289ad00b201845bf40598d9a22a436885bf000e1cdc027815d041208141038b4d0dfa075c14680cd018a0994052877917360844118805900e22c2a02cc23102ba207c02c8bb50452054a02dc04f089e20d202ac05b165a013c048809700b62cb410482050ef22e6c02d8b2d011a024c364826500aa2f9440d8b7f0102057401d80b501122574793834505ae01244768553179e0d2c5f8409380b6009c596408d82ba00ec044804f089e2f8c0418f44811301545f2805f8022041c2dc405b80aa2f9402785e10bae021c239805b0022041c309405b80aa2f9443f8be10bae1784027808708e6057440d8b7f0e122d340eb803b00fa11ec2fe844f0d9a024c7b48ad70fea041c08b8b0a80ab013c0ae85e10bae0154043847300b61c245f080430a0602245bf807d03c20154089805e81130224008808c811305742eb85e1009e0154043847300b61c245f085030086059c2e784c50bba145423d85fd011228ac226408d8406081408180950359016e101820501ca05040d68345011a004402d408d81ca02345a641418206039602785d70bc20154043847301ca0f9c26285cf1ec2157a089c04f0bc2175c00c8a971735039602f8055009e175c072801910022e6a072c049068a031c4ae4095868a016a02fc05f0bae17840278055010e11cc26281670bba173c104820301ca1c245f085150226035c044c15d0a0608241028443012a26e404488a081cb017c02a80e50227006400989a91735039602a8b4d0bae1784027808708e611ec2fe80e5011b01542eb85e1009e021c239808d018f080c1028061820606ba02fc5d70bc2013c02a808708e6057410182050022002408981af00c2110c063805f1699044e00885d70bc2013c02a808708e611ec2fe8b7f00fa031c072c96712b9031e00885d70bc2013c02a808708e6057438480af17c1031601386c880ab0154596804f0123009c047c9870d91016e10282070c3e04d416b84db1eb60bac5e74055965a0f9c02a8b0b003e003c596805500b62d340478049068a0f9c0ae8203040a081c04888cd12de1dcc5bf8081018a04145e740c585e6395c17e80e48123016c5a6815d03ae040c5bf405580b6023c2ee85cf0406178402a8103039901565a68049068a0574104820316fe25740eb805510f9016e0478049068a0f9c262815d02ce17742e7820904061784103870917c2145428188a112ae288c0a18aaf1ea22f3c1668531161610cc02d8ac8811f013c1f384450bcd0236221806102ba017e01d81e109fa140c7bf8be0809f013c02f87391659017e0488bff02ba013c02f809108322dfc0628b4d03ae059c1eb82030792023c5e780c70032004c5cd8b0b13da2ed41928303011a27ca063c04f018a2d3402f809108322dfc0ae844908fa01e2047c15d009e03145a6803b00be024420c8b7f0102023c132862b12ba0d1408286cb05a61b9c5cd40c5809e26b40484097935a2d32048c05f012e013c02f808f10ee2d341328739165a05742e78209040617845bf81d7012221e43fa8b0b018a012450c825512f627a45f280c7020e045c24d40c5809e2dfc0ae805f011e21dc5a6820903ae080c04888790e722cb41028969011628f43cb82650fea2c2c5f1807f0b9e175c299855d0876041c241811717c102460ae804f00be023c43b8b4d16fe075c01d8be30e722cb403f845917d209ec5cd80190d9a3da404980910189024e0ae803b0daa1c8c049408f809e1ce45968113011d046e1f487d08227013c02f815d10ee0f745a681d716fd03164ec80cc809f017c0ae816707ae080c1e4804f0022007400d8017018a044c0a48b3316462bf459589ed16520c9418181c104f621dc59c8b1908aa27cc0eb80971639044e10482050155031602f81f9009e006c00e87391646013c00d801107ae0f441ed83c90e7203144bf40af8a06025602181e0809f017c02785cf0bc2112443b8a0b094101e651486fd068a046a027c05f02ba08241028079012a044c58e8b85015e21dc1408b4508ee1bb434b803b010623cc027411380be025e0818203040a025a04ac05f0406081404a8103012f18e44e3409580f22e1402f8877168a115c1b58a0b1705023e04787a48127075c0c98961028d01e602f809500f2044a047c209040608140498969011e21e2049c2090406081404b809310cd01e643b815d00f22d540eb81410e9a1e6c3d28c1104d22e820a0c87700fa021c132814504f6050422e8c10828b09940ae817f040a0f441ed820705162e8479382d7026e13bc60788d500ae0d845ea407990ee01f4043845700f209940a086c110ee05740bf85cf0bae1574024834506c2051402b854314522d2a0a2cba3133626ec5884141931a13fc08380b713362c4203cc457122e1cfc49387870f2e01f410282070e9a1e6c44e88e309b604dc16b8079174a283c5d18107126101e620b807d02ba082410182071e4e084c134823116b201e40eb8b13118a016c43c411380be21dc301811302ba) (ReplayFast.packedGroup 6 0x17c42fb82b904a515762ae8900873f198432f83ab073d15761bf8b99123615722b2c1c70d85157e22a89df087d157658a8096882712cc26080d6839b104c0e6841089a7106c00b80390816110427e853307e6136c269455982e60592291c5850149034625b80d081d70bac07542e587ce0f9465042df803a148c00b801107d60b9416f8c7285cb0f94007810705c9155e2f48c968aa70e941d781ac8a7f0414024453987ca3d9a291c01102a514760418a5c8a2f16a44a444ff80f600cc07088550d9913c60ea84fd02d513b620584c70881135628584d909aa3dfc59b85a50afa2b4405244eb9efe19942d883ab163d09d62ff8274830f0dfc0c3406380c619f401385d901fd0cce2fb8bdb0be5039615583d5078e180c0724207804a0f7c464833315e2149c2c285ab040e0292216c6550b0e194a049c3e3085a00944648093001d138e22b88a689c311bc09e44d1916e232c20f85ab0935068632b83e3005e0414169813b070a06842c740d181a2188a253c48708ae078a167c10b062a0d5c16742b1805a0fb410e821f0562025a1bdc02d06f512862ff827b84f6247c130825f043e29fc155834e893f0724099449b805e0fec73384b1028112361918115129205aa23dc0d5064e037218ecab7063a0ecc0b24375835e0dd40d9412d927e155c1b2812d036511ce130825f06b60d4c23940bf88ba09a405f44778ab22a1a239c293012d118e277893e826b254c09a434d869a360a226c07d00261b521dbc4ef09a907be08782d3132201aa0c9c1ef03260f2a1b7c3b706dd11260af81f6888b0e640a444438682094a1acc3590d220ec416a41c38af60df40e1443b86ce0e9c12f43fd890e020c37043f78a5202921f0c385012d0d1e1f483e70b4e156a024c049068d0f6e2d789b287b30e041ebc35d012d0f461b383a713910f26277879087230df44194375875207da1b7c5b503e506f60de83a086c3161425c80a4869f0dfc1d38096866b00c4115822d0ffe086c1d681d0865b0b5c32c432b8c0a15641b2868e864f12dc48c4317802e006c61942fd879e0f0c150825c85d3034c1318a6306cd0b9663b80b718e10a9e0f381648523007447c428b884e05ba12cc5ed121502ce2c984c70a3202cc3df41d9820e00bc0ec412787d20c8c286845f024e05a2120c3230a261982114c6030d6d088e1af82d484270d4c3d0420f84e60a4c12e4209847a090404b4207896210a41fd41cd8b560fec25881cc840b13543a784d883b313ac0ec4075884e01d2101c3cd067a16220fcc083090629620ecc1d909a9077e16a82d117320dfc04b404980920ba20ecc0490bbd07460248bc0839b01243ab41c1809224520cec0490c9d064e024848c831b012443a41878092118a0c1c04905c905b602488ee82cf0124353415d80921c720a9c0491551053e02489fa829b01245e8414b809229ea0a4c0490c91051602483f6828301242784129809204a208cc04915d9044e02489ce81cb012451c40c98092286a063c049054d03160248334818701241b7406b809201aa05dc0490ba9029602485c0812f01241f040958a82191a049c1190ac9023618d82d4809f266415d40498092013c045c6050fcd022636e879713ed016e36e878b0815012602d804880ab120c0f140498116013c024805500db18043f34055809202242e785d70aba2252024c0890092013c1f1815d0b9e08242f082070116030c1a285e70bb6096c459808d093e024c1958b5716aa201c5a8806d00aa2682049cb91170e2e140648b44812312043d1408f8a8210fa046c049011a0cac0428b54811b2e140418b44811713b40274089809e0f8c27688c280a7088c0ac404980a6004436485cf0bae013c10282090a2e016c276855d009209643f3405b809e13b408189c680b3142c45b4053809e014c02c80190026083c582405980a6013c5918015041e2bf2029c04f00220f8c1eb8203040a0f441ed83c9040e13b436580531656248c461810307222a82029c34f0d96013c276801107c605740b385dd0b9e004c58880591186107c0458b0d0a2a014c281805b0111016602783fd09b61b2c276834f07c6080c10282071186040c55082d7035e06b4299834500b1022e0088207040a040c09a84db15420b5c365804f09da059c1eb83c905f60c944f68b1116120b0c3ae87af14621332044c209040a2654045888c80b705741048203040a081c0a7819d0116219202ccb111eb62c22029c15d02ce17742e784010a0614541048203040a21ec045896c809f01640278053136e17742e785e10bae022402d847a8113275402c405b804e074202ac15d0412080c020803500aa270458340598bae178402784730ede014a02ac14b02b9014e02785e10bae0224029805900220154047847280ab0224029805900220f9c7c2805b13a6016c5da80550e120a445a6405b8112014c02c8209040a016c3bc8b9b002a2c2c00880ba80ab022402980590412081402d8779173600545858011040e275c5e7808900a60164104820500b61de45cd801516160154299804900221b2412a815d02ce0f5c10183c9176a0c94181898913ca17b40c18be116fe0186081811680b7022402980590022013c2f085d7165a00640098b9b16162a5c0e0405380a6016c5bf405380c20154299804f040608141e885d700fa02040c68187165a))) (q (q (ReplayFast.packedGroup 6 0x2d6a3a1c7430032004c638474399e2005461b4739803a005c63b4729862e0fc21e1c3ad074a0f1c1e1872904b91cc632a88ab0ca11c7622a86188e331a7c329470d9d42150474d44af88aa3ce42574709852a0a74035834f04c11bf60428083197d03ce04b811301e5057e0af80d481e703cc3cf46fb804204ea377c1730e311bb62f68d168c5f0a4422a87ee8c4f00f40228cc68bb302f426c41a185d606820acc1d70a0605622d7c0270e19130636886dd1eca0f863c3893081fb0e9c1f0406980d20d0407e85d90cf90bf613e82fc871f0e3c31385ae892b0cfc035406780ce130407f448f9b463c342418f1888271814209848f092914a62948514877b195c31784db07791a3e22e8269009e1fa2296c3c70dd90a3e104822a8313062414783450a6621aa273cdbd1c0628a46af438b85aa1a3c169838b066e025a24acf5f06aa28b4273852d092a0292376c2b70f3d1b9e29582a28dc317ac74746d786822a9a365c6c91dbe151c76946c98a86151476c463b810a18ea095ca9f069604aa353cf690d4d1b0e0808dda8d5317ac74d46a7851a0a4c14c80cb01be1a1c4a380968d3717ac77b46978bd6376a348c299012d1a2e1d480d48cf3178c04b4673889e1912137c139026e040c1374659887609821d8c45511f20fc426d84170ab902f632e8661076202f2310c45d112517760ab824b048e025a2e7c5f50732044a2d8c32302d516b6016853e828f02040a3459191aa159a2b2c41b0bb9138e03f84e289ff005c33c437d802613fa05cc37d01710c6e085831a893702145c041a189f60682093c103024d0576016815c889b040c2b24449897616c221cc0270b9d10561d78448881704140c14317803a0c5a111c10f04450d8600e83f286ab00ac3a242b580521a6a121c52d06c10236085808c83e300145e3415d854a05720c7c651071619520c5c6610b5a197a0abc2f502ab1a843294143852609d208fc2430be504761f1811e81bb00240e640d78f521e243d88039016e140c08e810301ae11f420584170bd203740a1826d1c55050e2f685e90a0604143d886dd080212ac24e8ed71d6228440c540dd882e041401c86dd016e002406e86590e8a126c24a8bfa81bb105c0818009028601ec06e4143882e040c715849b092a217a06ece2b0e8a33aa06bc1f102ae03743d8811d1136055c3d488a90072140c0f8814302aa075402380b701ae20dc210881681af075420980d70bd233320abc7a9115200e428181f1028605540ea815705f604743d88047082a12ac44d818f06aa0ad20c7c7a9115200e428181f1028605543d8811d082a226c25581d502ae0bec023818f06aa0d0a20ac7a9115200e428181f102860554081811d0bda07543d884390db907c6082810300721ec408e86dd0f52140c4548f57008e02dc043844d00f601fc0f88e1b1c4e353c06b81d502b20bec18187711c1d07c62f680390f62047436e807b1eae11340438103027e011c05b841503e2035c2c88d4881af002406b4591884217a442f44158206382c6a581f108410fee2f48e2081bb040c06e84130bd233aa06ec0b70431035e06e80d707f6188449c41438bb6050a0c5c7b10ebe1ea44548414828719cc08180390f62047436e87a90a0622a40a181590bda10e444d818a88731644210825b8d32020c34141438ce6041408180390f62047436e814304b6020c2f484391c420c0c70a44398842355212dc1030d05050e01c811d0f62050c17d8673008e12ac44d83550bda040c05b84c5001a35ac74c80dd1ec21fc40928eb30fce17341a5825b13f90d560048421045e246c1168cc90532090c04b827d039e1bfa0c5c75f0956062c16385cd084210e20f8c1030012181414785a903e21cc41aa829d04c519ce01c86728d0717a471e46738a061ea445481d502b20bec09f810306df0dbc32f4643810a16462f48e148827181451643fb882624ea08ec5e9002a19cc08e8afb0b2217b4487411d8a0600543398013023a17b4341411d802a004c33983fb0f563d94023811c87f7164467d411d823a113c23385950b2239ea08ec00907f60ffc08e80ab01621304321827d0a011a0e0048d0b1ca61a0c1ff811d04f202c2341c44f08ce1d847584673816e002473481530bda3a7a32ccec70956226c0c78ef11b0e3a7c327c60510e11926134881e8c8f116403f85411e8918e615686a9054118ae1d983ad02c90db61b685f08af70c842c745098a12029208cc119067a04e2197c69d0ca502e605c857b065d188625e83fa8c3f38542f48e0c8a3f147c3ba4601876a0e9c34545638ac635b22b4c3a700d502ce2b480b289730f8c1f284b90865159e34e86508ac735246b28d3b00ae359a2aec6510fbe17c2275c567063215720f7c35f134e07bc130431b87ca0c6c04684eb0bcd13b636e878b0f2e13b42b144658a862592187c31f061e025a194c4650df60ca4300461d8d061f9a300c461141a12cc0a045fd87ca17866e185df8bd237222eec03914ca005c37745d781da1e7a2eac3e50302003a1e6c3cd04fa11ca2e7c1c70151073620f81cc8b830054422412d87d204b400745b98de21df404f83f5036e279a15dc26908b20aea2d8c58b0b6116d600687488b63188423845ab8d42025a2d2c3af012d164e2c5861d0d45164601881528b1f172c2ec85148b0f16942d480dc84a7) (ReplayFast.packedGroup 6 0x2220b5c70b0ee2124448c81631381030e17f805880cf0a641044063822a0c8c08086b902d616cc4a7405980b2055c03184c500ce060c41582191bfa10a40618429048206c4041895b1a9506c61208dab103a1d2401a870b048a31820c1c06714160862061c01505123182033c06300b2019c0d880c302ae02dc157829f10e21c2c3b8829b0bca08c4191879f001e0e4406f806508aa15942b740c380c6131418c8125036200740338401016e01640ab86070186060c22f808300fe355c37e85410f9a0f441c28383093a18dc57381c31369117e2f48d551c8e120c201c03f063f15047b743198362019c02c860310e20c7c157c157003a1a642f48e431aaa115418c422788aa100a0d8c98f00cf018c05b805902ae089c00e845f09aa0abc719872d08aa019c6a68083087e1e343be8f7b0761019e14f88710e161dc414d85e506461e7c00781bb077e14b403381b10be10abe22f84d500b2018c11385e3081a2894157841109fa08fc20b84610c1e136c0c744d580b2018c262845f024a055c06184290e5a272c6a681571c6a1274243885089831e5c3b3445f844e018c02c8157063e282c30188711a9a020c719801d08be36b401d86dd0f0e1f5c1d8445f8c0621c405b83498646045448d829902fa1b5c04b869f05ee194a18fc26d00b1089e02c8dff07ca10a411385e6818717fc14d87711392298c1e180c2863300fc335425b852e23420efc41b09d9039e2a083fc80c7018c71480591c06055c12d801d07ca09046d880e7063e10a471f84550512319c01a88f300fe0efc67340e78bc60f9418c892f1396077c0738e3e84db07f40a185e308c1096e4608e3080c7169c360810700b20d2426a81570c5e0b041f4826d0cc60fec22f807f09821154031825a8d33020c34c4063803a0a7c280863d05361c2c3b885e3079e29843cf823105f6037c031861b0aca0b5c3628c3089830efc674445f8cc6007422f804309820e4222fcdb308aa130427f845f0e363142331c01d07d238cc6d68663098201fc33dc3bf19c5198e01d80351a9a1c6c631434986320d22136c4d504d9169e4e285a68433086471245a79c5613542f48e2488bf010c01f8d388583143422f426d931e37fa102c73f0eba0b0436741bf848a06fa02cc15704da198c10280591c2e187c06e85a70ead01661368e1104da081402c861e840b09b46fc8e0b02ae081433d861e8d0b2b9413a467b87ca02dc4e58e1306c609a41df8cdc840b09b470586631c2218bc70982050c3d169e03f85a719b9198e1368603025e187a0d0c3e3020a0efc0d0464b84d2065a215c8c90cf604f2136c26d09a210aa2ecc3e30bce1d2c27d818f0b2619422d3c02b0ed515be2f48c6a872317a472142cf840e107c1674349873e0b52136c3490ade09b40ab8a47072210ac00e83e51396048c29189ff0bd6390c7108c6b1b6a12242d383f28a471ae428989f48723291c0ab839113fe00742f58e430912143e26d850b85d619521c8c5ff0a4509b61368e2907220ede28583c884db09b4287431b8a260c6a136c26d0ade0eda086c50d021a17621dbc42b0a1608144d283b6840b142c073820484db10a4136862f87d2272a102c205110d187632084170be115be505842a8a4704bc215451184a201c2287c5eb1c8110ae2f685eb1c690d8e22a801d0e62136c317898506c50e462f68e24869317ac7154335807e1dba199c48309a50c7e0c08e1c84db17b4718423b882e08c44584237807a26aa0bec165150205a20abc391066608ec1c88333066a055a018c2f90f3609b40be803082af389c1998157046e38ba0abc39102ae0cca11bc3910372319420d82df046e08ec1a488250ade36ba0abc23b121a178c157831f02ad0cce19984d10a45050645b842b096a178c287823f08c205040c7442b883e17da199ce010a46389c199842b072238ec00e8237016e090421285e3055e091411f867d08c2063c26d873b0e7e1b3c3f482d70d8a3392230c30f0cc6025a199c42b0a460e4411882af845617cc15783328857148c214c3e5139501be17c879b04da01bc01842cf84a617dc1e28339067a062c32f86530c3a1ada158c3e304da13ec2f3842b08521184328818f0b16164c052861d0a221972137c2e7059e0ac2018c03109f609bc3ee45dd8e7e1fa20abc1570bba025c32585f28b4f0b5c26cc4db0ca9056e0ad865288bf0fa4086845f0646136433285e70b4e1a144a8468388360d8211bc2370a471a0c71744b1805a054a11bce39046e13521f9c01504660c0c30d4391950a383a113c12318ba381425a874d06da37f420b801701ce13540c18e031bf606a411f8227045e0bec187818f09b61cec1f9875d0f060b0c7ab82d709961c6427e8a24844f089c32f818b076a08a20d4c1a904550a162588522847b03d411e80708387070c142839087ef168c1fb47a18bd2322a386c70d1d311e4646e81388f1317b4764419d89ae067426c4779816e039c0c08eda8edf020c241805a8cf7113c26d843f0cf6068a3abc8b7119613f423e8a5882d7144c0b5415b870a056a3a7c34b0589188e25e86228bdf009418242b9857217bc46c84108a13143c284474d883e0db2363c6c70275100e3cb8787087a100c1f843e18f2e0f820e2c1c50cbd065e00a81968877073c21d47499b5600ec6a5474785aa0dfc1684745803a)) (q (ReplayFast.packedGroup 6 0x3cc0bc851080eb3d8c02c82a1010a1b6c08e8075069a3b0459d8797072e3b1a1a6c11d010a045c6478037134101d62f6811d0c06150c042812f069a3b341c88074869b159c26d89dd089e115c3878d1085431b6c505878884a305cc076807101ca09440d8c39907ae173a0cbc10300b1058603d8d1e825b3d8c0128059020617b417f812d002a006400e85eb036104b617f8161025a065c301812f0bda35fa0cbcf63004a01642f681970542009c3e482e586ca12a44d942a187ba276c13283631b19065e5058cc700fe115c4d983dd04ca065c622802105ca1d941044161825a3d8c301812f0bda3622096cf63004a0164150816107660d944d9812d082a020c01e80270f9e1a9429985510c4a1f241a68f6e882b0f744d98365010600f436e87b109290ece1b289b3004e1f3c35285510c4a1f24263416189aa3d8c012805907ba099409682a113b626cc1b28083007a1b7479381970f0e0b5c28f8a33089a1f3c35284db0aa20ecc20a88f90c4a05843a98cb28a3f00f40418f2705ae1b743d884ca89ab0a847b1802500b213541b289b3025a009c3e786a50aa218943e485ed1df9146e01381a489ab3d8c01280590542180c1b289b307ba0e643a884d505ae1f3c352844d0aa20ecc31284e582ea025a26ac2651ec6009402c87410e7e1ebc24ac0270f9e1a9426585330766133424a84db0e25132e51989110f9d107e0ea868085433d8c01280590542180c20f84cb025e1bb2265c3dd04ca17b40418603007a3c9c16b812f06c6194c34e8d22883f282c2f68d1e85cb00840b988830c5609440b3806b15410a8603d803d1ec6009402c867105ca02e44d983dd04ca0aa401e86030442132c09785ed1dd2107c15044cb80f6115c260c9e3041102e600386f10dba1f5c22c82690c3202e404f42e58d7e1cfc03d803d0c060f7426082e51936045c263c5ed1dc90b96132874105ae17b426382e50bcd131e010811704121174329869d1dfd13061ee8265032d12a63e786a50aa21892252c5eb0bda3baa24bcf3307e912061b289b30d5a0f7220fc5fb0d3a18021cbc481094907765048af0804b281436085ed004904f609e8397119100960128603002a006400e85eb0fce06c668e8c9f03ba3baa012c5ed004904d61398096809f150c5014025809e00945058d8a809f3d8c01281350362282c3018f0516c61e1c3eb83b1009d06c6301812f1df904d601285fb025e2e32027c7e71dcd0096012804f1ec604d420f84910362125c01b880b0bd6109c626449787a617ac22a8da0883f363430183930fce35fa1c9c543010a283c1c8c455071f2e2c2af878d09b6105c7bd855c826b282c6c440259ec6009402785fb050204bc6c48543026a35fc015846f09c202b4382862c826b1c3c2b3844f09b62772027c04f1ec6282c09a4237805607320eec3e50a6104d617f8134832b1fe426d83ff089e0f4a09ac081007a1b743cb849710ba3c2c5078eea80eb3b045078ecc809f3d8c012856d010200f436e87970daa1c8c36c875d010e149424b854310ba1f341a28a290332066c0ee8ecf03c20b143fc851905b615d428387bb0e660e4a012cf63072201d409a8025009e362c6cd8195040e31220cac64b1995013e012813500ea3d8c5c6820714020e3c0ca8459009e13e2012c13500ea3d8c25480251ec6081c20f8237006e202c623423787221b547ab84c1046e3322260c6d51eae131c26085eb1b2d131e11b8d94804b0e446c48cc71b1a116413484c1032e01042ca8c451a7e1e3401286f10e6e02743f480df0462213a254c13500ea3d8c1c884a9007a1b547ab86d90e7e17ac26382371a55131e10382371e2e192465744a9826a3d8c01e85eb1a4a3c042608f0a8923107c405439789b619ca09ac13500e908de45e877a826b17ec3f340759ec60e4409a8491072e3b9c68d8eef1b063bd422c804f193a09a401e8237000e1cfc37887e9013a08c406f8074872f0e441cb8d191a2e331401e89a0872f12a46c08d8508b209a42608595032e01043c68c431a7a1bc439b809f042a06dc16b8021072d12a601e86dd0f2e282c25444c188b20f4a254cee51dd2150c22c843e892304d42fd8491025e3b9a248c135092215b46bf4491826a3d8c1c88429007a1b743cb8ee50833217477542098412001a09aca0b026908ee36e84c0826b3d8c0bf823b007a00dc02086271b12362c6228d3f08ae150c010817313ba136c3f181350b06163442684e484773d8c1c886dd0f2e106411d8d210ece3bf211dc3910dba1e5c11d8d1f08ef283c691856709b61fe211dc3910dba1e5c3b383910daa3d5c36c873f1b1208ec36d8ec88477015c6ee84cd0476136c2b38efe88333d8c1c886dd0f2e10646908d8b1dfa117e2538f0688330e4436a8f57000e1df436c873f0a8614ec29a8d8917f22fd468f86db1d92015c6ee823b1dfe159c26d87ad06c2132c254851b0a3d08ee32487e90c4208ec6504391810a0204547438f8bd634c21aac5ed1719013e134804f0c91029e20c8477014e0f7205dc02b01760d52195c41913660f741c7832a84eb07f404b811304e90dce73180571b710c662278372855f136c26386c6843330040a242099e4e0b5c2dc41c38c72097a03ac02100e906c62f58d8683071a741de40f381e6044c1ae85f4818701ac13140598186176402c40898106) (q (ReplayFast.packedGroup 6 0x1c2c4f582311dea1dcc68d807f08b209a43f486310e7e1e54319843c816b10a41db8033010602d400a83e50dba1e5c1df856e80c70edc01282b90e7201642648063190e341c1db8457010a23cc01a8dc707ca3d840b787f10441018e1db80250e72018c63b8cf70182357c43889eb0c0639fc40488cf0ab2105c0b540c1876e13d43cb84a71d01018e1db8739010a03041838163063a27ac665845713d60edc479803500c6350a0b1c085076e233c112845511e61bdc36f816304d20cc63f4804b0139058e665870b05361dc40b1847a863b02141db8d9b1a5e21c43b884570c060bec39e8f1f0eba19b2183c3b7189230f438589eb08ae08c4659873d0bb903061db8739018213d43cb822508520edc1f28d2f08ae126c4c040c1876e1ce461e83b7018210a465940c188ae02141128ad904d223cc37b86df0faa027430a821101821904118893d09c50ae602c8025076e327474d8e650992346c1838d8303fe1c2c14d89eb105a049477b82b91dea11d422c8ad50c6a2a52183c3b7002a0f9427a87971ec220b428e8ef685b705cc24f42d98d220312145c7950ae508ee00d823a804b018401241dd822617d2012c02503b909ae03f854108ae15644848094840b052406241dd953201620dfc3b71d010666041807f199500961038025033206fc53941238852048a0ccc1dd040a066401283e51ec23bcc13583030e0e28da102c1990516015c01281bf04090a7601082ae851700940df8e98851306dc377426b8516375a102c28b1b89066601283b71e2606fc23c40fb812e0a6455b4025840e29340cc8025076e3b743708427048a080407d41f180362a320ccca4d03ba066401283b71dee27ac3544199851206640eec3b70302045a0ccc3b70331014e1db805283331a6c74d40539cfe2bdc697402595320edc012805303321b2c0f88a4d076e39747478d79003a00f404281dc83e300940cc8053149a0edc365817f1cba35e400e80631b9e0ff476e419980a600940f88a4d076e06647288d5f1d060c741458dbc8333021400e82050a8e0d2c13586b902de144c23e8417119e290429287930e461ee40cc83310cfd09ae1a5801d010a0edc1358d6d0c16350a135c547003a02141db87e11b8e00f40ee4205803a0edc1f28d9f1d722d8c11289cb1e3d07c602983b7030200940bf83e503e2150c02b820500c614c4667880b0443006c20b8524840b015c2a18221076e0604042817f003a018c102834b10162a7c20b87270ebe157c292819903361d3c16382db05b20e7419883070f321da426f826a840b150c1f2853119b22ad429241f1876e05fc1028d5f1b3e20ec00e834b00c6350c23481f0840b0edc0c0817f040a203c741834b00c60a74273420582fe158c031801d076e060404283e507be0d2c3f0853119aa115c3b3852d0e7a1e4c26d82050e460b5c0cc81b70df50f7e1db8181010a0f946f8803b07bd158e0bf83b70a8e018c6f8801d010a00ec2a383b703020f941efc8f308ae14c46994053804a014c52683b71df2360c7618e9b063a0a2c6ec431d810a0c0c20a4053804a0edc4168a4d02fe0edc77c8d831d860d2c0318dd903ae28a47bc84871ded00965268085076e0f941ef8af10fa213f4289847d051215d40128e5d1abe39fc6de8e5108aa075c01d830300a610f2012c3b70aea05fc012801d1d6a371c2b18a3d044908f618e823d012d15d674d80751cc915be77b8d831dea346c22c8baa85e70214179456d803a006c676456591ca241a0b5c16b08210a5e14b82cf0455156600d85248aa301fc479454d80fa055a2a4c02913f114ee00885488a6b115424d452d80361dda292c4571e721d9a28fc6971b8114462f584d59cd2005c63d44c79c960064680446d88da32040098d008847228c21144a99ab200746b3446d802e006c16f8c34884723fc725441583ae0bce1a5854705e50fc617686e887b711541c543bb8a8e1e8c1a587930eb61ee41dd438b94a60fc21acc01b12e10b9608182e486830d641c542cf855614b2101c341040505060a082ce8767040c389406f80de0dea11ec01f04790c5e18b8742856f040c3524069856e01a21cbc1010ab101d610580748727006c2dc41f1810a29047b787930e461d6c0f8438d86961f1c3d1434d86961f820f7c22303de0eb44d342a18b9619a214ec3e50e8a14c439c4275820e06ea03aca0500e904b6358865c81a70f943e883dd0992034c1ed4075825a01d408e8275054217b4301812f07ba09942f584a506c63c2a069c3dd13660d943018213071a034c0d984111efe15341a6427593660a7434e827505e2194a1c8c5ed14d906462fb81910be50d3621183f6860b08842f68ab284a315440f681ae82f301fc22b820880eb17b403a413d87623c7203aca0b0d8201d45c640f38dba1e5c22b88eb0ecd01d67b1805900ea05e407985ed0022073400a8019027a1ed461c40f38bda01d400a8019003a00440968251001e0f940798d1684a300443b58c9882f301d400c801d00223d8c2f6817881e709440794075823a17b415080751ec601642a18603025e0c142528603025e0e4c2364305898a159c2c8832f09b60d1438842a18bda3d8c2f58603025e3c020bcc76b1dca1ed468f4075825a01d4008801d0032005436d8179060a343c0798c8e82f304746878251191d03ce1cc802701da) (ReplayFast.packedGroup 6 0x193c09b841304560d2c43885ff0ee20bec163875d0f2a05bc2f48ee71dfa14d4782416f9e263bdc29a8f1c826f035c09b8ecb01ae22ea09bc19702fe04dc06b81a701b200241a5886f053e1dc438580930a020bec19381cf04fa0b1c058875d089e1e5424d816e832f069c0cb41ab80a60604777416f88d23bf209bc22b01af1f2c06b829b11ce1c2c51d80d9001200941ae886f15820a7c0b7829703e60c9c04b842104fa073c12e80b106fe086409b40d781b2041406c80b70bb20db42ec864f01b202dc0d580d71dca040c02c877105f628dc17984fd03aa07e41dd40d781b202dc21285e90d86140c08189c31c56035c51b8813193d109621280d8835717640d580d8884b02dc4df43a1801200541d04197832e0362209c0d90c9e065a0d5c0b70355069e06c8329034d0f0e2f48ee086bb040c06c41a78826069a115c7d91e11036606c829b0b760efc117822b03760f0c437832785361e7c193891906ba10821b6cec70bd23b020d5ceed02c717a477d409588ae01fc04a40d982c6193c06c419f91763b2a0b7c67d0a5628920b1cac1022e132414d816f1476058c1b68501084a156c0d5819f0d1a15f412e8387026d11ee0f6855a84b70a7c12d85e3031e025a06cc70b0536140412d824506da19bc2c380d90ab511e62f48ed688d317a478940ff81da007c03840d98ba61fb407f80d8884f06dc355440f8c06300436d43a1806a06521aec5cb03e50a161db84631bfe13d43cb8f631cda2eac22a811b1ce108665688284834b00cc01b8d58833b00dc40e416d8b06156a044c80d00cb17a445a806509d60222050c56d1c95022e02184aa80cb022436080558112041c02a808907d2103a02ac089020e17a40458e7b00aa381c4018085140635842f68e5301420a6c01c8a6118f501562f488b50bd2067473480651ac217a4045803f1cf6020c04486d11eca015431784551d0901962f4808b1cf6022420080651b7e010c0b6807f014105b614d85e919f619bc28040a18bd20674734808b1cf6022436e89eb07c23a12032c1a50142079c4e0816d00ca1c2a0cec1d90111022e0448605043202241f4853b0112041c2f488b50bd2398474386050112193c6b0808b1c0e0d2c1ae8dbf145214cc0ce435d84820222045c605011602220fcc47d084106f62de826282db0a6c0b740a183ce0fa41d08421138212dc05084990a9e06f2045c1110aaa0672044c5e9116a17a404583eb0112180c0fc84d5003633ec1cc81490bea239c1ae816c83f317a42ed8e7b0112180c4388d61010600fc04586dd044e09b474240898bd23a042ed8e7b011602dc1f58e870112135400d8cfb077e17944388d6103f2140c4488dbe811317a474085db1cf63a1c2a0842710e2358401f8088884f17a474085db1cf63a1c2a0808b080217fc74284550912136c328818f0a0216042c98d61093a120c567428f873205242fa835d051d107e08a829301f50f7e187839e8753050c07d439d8c0a0a0423589c90c72293a174c27304bd022e17481050bd239a41f18e81011639ec1ce8dbf0a060ea46b081f91ec23a1a1d4c5e9116a17a47408e61073a36fc281808b05d239a41f18f6115f639ec3bd87ab1eca150c0428e870882227c23e81d50841022e2f4808b1cd10e7617485e9027e20ba174c5e9023a39a207dc8df01f5085e3ae87fb042d069e302829b0c1a1cbc06a80d9034e0ea4174436d853614041a988e903650cae03f80131edd0c762e885c90ab5029e053832a860f1b743c587970f0e134a16cc34b10d5099e7a184a68483143408a87b30a2e16c2114c695019d0706219836c837f0bec27840d38646099a060c0df0155018e22c8a1e80a713441db80531d0217ac1db80531cca060421a82bd004a1ce463b8e5100c606fc0608d5f053627ac73f8455048214046de866f006a154467b40c1810600cc24386dd0f2e129c21e8cf708aa39fc2ff82810bc611ca05ac0331355014e2688053076e02d40608ef70302034c03f84c91a61034e01b8015076e23cc22a84291e3903062f58052816b014c1db8435057a009427c405389a210d415e83b700a63a6c0c08063016a35b406080d3038201fc2648d0683830edc1f28225076e005422a88f3006a148c6e340d3876e06040694053876e02d40608015086a0af401285e3038206040318053028617fc1d182d883830edc6c188710e161dc45608501053e08c417d82290c360b5c32e818f0ca612d40e040b5818200cc00a83b7016a3a6c75b8083076e0f9436e879717560ae622a822593963ad205ac0c10066020c00a83b7016a060436e8a051dee3be44e28797090e1e8a05ac435057a009403182250169030626880c0844b10a4029419982060472060c3b7086a0af40128c87193a1ce40c080c100c505be23d822a818b01fc019837d083e3dba029c0c5076e1ce406084c900a605bc0cc870b05361dc447383c3047e025c1a9825d044309941b1416f88aa0edc4798035048233540b5c26906c5058e385829b03ce11ea029c3b71b3634bc385829b00fe08c4029873f04220994280835304b903161db87390182020c01984290e06020c1db83e50ee626bc69740c1876e0f940608773187a01fc18340c1876e020c0608cb308aa09044958c58818317fc1d18143018a0a6433c40b5876e0f9464e8e9b1cca005477b80b51b06))))) (q (q (q (ReplayFast.packedGroup 6 0x1641328345041e16ba08fc07902de176c77e8161004e328416e87af0b82020402c81c703ee0b5c51984cb09b60d4c1ad84fb1dca1eb422780ab046a1c14159811f012d07de081816f1dfa07442f283be83a3074412f82930b5d074608182650efe0d1424a826282c3328468f80e1002a05843ae873f093a3c040e88ca1002a050c07c89cb103215ac2f1863f05ae205432982990b55074668f8eff1442176477241c99e1232a400a8f030392349c7878027010600cc3668f690dba1e5c243846512ca2eac02c8533089e040c0e381af0156075445241c99e0600540198f0f01061b743cb8bab094e113c3a58eec837f329c145851c8353024c77240639dfa348465180631e09058601986d9016a05820cdc0931dd9065e78480b71dd9062601d8dde813b09a422e809c83073d5c0b3417f8f621d743918167869615145798167058d05be03c85e307ca28944e584b50352142411f842d05ee11820b3c1bf0335051608089828173007400a8d7f0bde311204cc01d0032345a03cca050132282c08e80791d960fa46ba8e591d82097405c8c910a6234440a28ec91d9e007425380730f2e28f46e540b98102051476480b91a220fa420e40b9803a046c76683e10dee0aea03cce591d8235d47b18ec90172324403c8e19136611144d98ecf05320f7472c801d1a22096c26d81d10ca901e600e8ec90106150c0b38d1107322a9403c809b1b95059e2a1801d08ae277426d85671d9a00841348a0f0f1a1cdc3e083928173396400e81671c3226cc1b2828d01723b3a0b3c4651d9d02ee51684670176112a07dcd8b016e35fa062c01d002a326204cca050132282c08e8e631ec639b40628e6f07d2118c12e80fb0a6239cc679801b1ab6129c3cb8a3d048236e207dcd5b18e60b7c1428e72818b282c08e8e631ab63d8c0628e6d0c0639cc065805913660f741b28299053d032e243802106e6150c42e880502e61e4c27e81690eb63d5c17d84cd065a0b0a062cd5b18e60b7c7398e6d08ca01644d98365051a02e601980830da216fc4b284870a6608a204fcabf1b15026608e86c10132027a053c2f70d89027e505809f018a029c6bf8c991a2e005407d82e51c4a032c05c40fb804e326407d86131c4a3b94065c4651dd5029e065805702ce0f9c053867a82cf04fc00e805905ca0f7468f8cc704ca26c439f8f3f01bf08c4136819081973d8c06580df0732107a07dc399004e26cc1ee81c705320a4c0e884e50265037e00e8d1f198e30e404180b500661b4439f8f6508ee01641ee826502de3cfa065c01d1bba334c69f8c5705ca020c0198dad0da21fe47b284db141e159c6f040c59dce362c69081971946009c06f82e51c6213d43cb80c50c263bf2062c0c50195037e1cc80271946184c77e8f07018a2eac3cb84f501f6016414989b2818b113c22a870f1e09027e04f828f1a2d027e01086130c06037c062889101be007401086130c0637746698d3f01060b9402c809f1bc211545078b8b0ec21e343c9879709b63dec391859d05ae195c1578693068a168438e409f8732027a062c13f0189037e6908d8b0732026c6ef803b0042184c77e8083003a1b447b2809f1e0a1154065cbab1e0d027e0a489c8813705cc186823c81331b0404f8a0b0032026c04c8d7f1dca01ec01d83e7014e1b440dd8e250b7e1c8464c81d701c20df4065847d051a062204cc0df043202646c58d8900ae029c6a64099803201ec36886f30b7e3d8c03d8efd1942015c070805913660f741b2828d04ca032c213809881bf04fc30180210c263bf4062c05700b226cc1b2812c8137026c05ccf631dc9026e04d8f631b11026e301806b1ec601ec00c8ddd1942209401985c10462001c39f868f1e563cfc3be8eff05ae09940c1406b8042184c6ee8115064605cc186829902fa11cc035809a813f282c360809e813700840b9830d02ce2a82039c1730042115c03f8019090e129c271878d082e1bc43be807307ea037c26d82890135027e03f8435003219c404f80c51afe3b9c01d86d11eca106402c80b913663ba40a181fd0532067c04b40c5827e01fc21a86030032115c062805913660f741b28265025a0864260412d853205240dd8213039216d40fb40c580ae362c51e879708bd027e03f8435003203146c58d7f1a7e115c4128231025a01641ee836504ca3cfc39f86f50f2a027c4998766825b05fc3b084fd025a1232062c43500320a5c7738dd5022a0c8c7758299090e0a6c02c83dd06ca07440628c9900420b6c0a4429b82fe11940be817319310a5e21a860308ae0a5c02c89b307ba0d9414c82650fea0a6c14fc1bb004205240e88213039216d455081730c490a6e62b8ca7104a129c118895f0f190a5e301817f13c60d2422b807f0032377c2a189dd09b6159c6f08a0f04d21e343cb875507250976231814500b1096e22b8497094d08ae00c83b7043203cc3688d7f19323ba437982ba843300ec01a8c4483ff17a46e941f9818e13bc12d41f3883607c202ac0551ce506ae0f381ac818f07fc0634197803a065a0d3c019002a30e20cfc2f1065d065e00a8c9c82df08c44124137802a00e406cc4ad08121fda06bc5e9195d031e06c80c7021e042c14d87710e16239c1668313059e097404b827d048a0c9a063c29b01ae036409b89eb018e1de406e81ab1d8504de06b819f01ae) (ReplayFast.packedGroup 6 0x32c62640b38072313203cc671007e1edc44d86d50eba1ec43cb87230e9e02d416b85e900f23c4c1e486e30b4610b42b0407994aa2f240b38dea805f00040178079005e176c00086c10165032e6c381f3199902ce2f4805b9b2e313409b8d9c805f176c000889b0f161e5c3c3805b0bd200bc08381d9197a3c6c1998162805f00fc0178f1b0906026665e8f2103be3bea017c02f09f60ffc227899d1e35016e00080c50c061a2417f889b0f0e00fc04c8f13196a30846118ef70906106c27f868300b611440598f6e8133226c01f80e100ae032c3c38caf1bd61a0c26d809881c300fc77880cb89061fda062c5e9000102d624187a280f317a46d2406b8bd218ea02ac5e91899012e01f8158800301ac025800102de356c03c8e7500aa040c01080730c2606ec7378e6d093a020c2a0848710a2296427e80bc80d700040b78dff0096356c72c807900d601540398e6f016a04041588145019639b205ac09306e501ae000816f009601ac679801b0126398a035c00102de396403c8e751bfe0d2c0258d5b00d639b43f08db90b8a02d2035c02107ce184c13a85c514aa39ba025c00102de31cc46d8d5b00f2176c736804b010631cc73a80550332398c16f89731cde0fa420e826719e5012e0b780010bb639b403c8e751bfe151c63988db1ab6012c73783e9083a33cc195848700a9012e0b780010bb639b403c8e751bfe151c72c834b1ab6020c63988db098a0494025801319e6015424e84871ef221440eb85c5077d012e52a84f50db21b546dc85c502fd000602583e902de00046ba85db1d9201ac1f4827519220054767808300661b743cb8965094e14cc37c8ec080d71074688404b82de00047658d7500f23b442ed8ec90a82012c0498ec1003a3b3c1fe88911b95012e7648ecb1aea3b44648801512e63b3a000c06b07d209d40b7800100d601e42ed8d8900960fa420e8cc700fe066408381270c5e08ac69f404b80b236246c88c4507d21074663804b0c5e3632025c085002a116424d878d0f2e076437887370dba35fc04e804b0fd102e603f897880d705bc03c800100d6362c6c885db1b1215040628103033202e40dd8d7f0bca038466383cd040903862928417048a17da062cd8b00b2024c6bf80fb00ae34fc05ac173022a0c8c0be409b8e461d6c0c1406b82de00042ed8d8b00d605bc03c80011b2236242a08c45002a026c66381711b1a06646bf848908aa136c51982d703ee1e543d7843f03a2027e2f287728137150400a807f033235fc3b3852d0f1a3d9426d877d1ef623ec1d88d3f031e0ea46c6406b80f205bc00085db1b12364402c809f198e05c46c68d8b188a00540358d7f00ae026c5c5409f9b16311404f802f016a0ac469f40b5802a08640ca409f9b1615040428d7f0a5a015c04dc4db1a7e02660c7841e80d70ac408e83a11a7d0006000806b00e70fa413a406b80020fa42ed816f00d601cc20e81a70132020c01981070136066404f8eeb01e6349204fc94b12c9026e04180330daa1c8c02c854712ca0b641208de28133069c61c80830132066464c8ca7094e1e5c36e803b024e315a04cc05906961f841608c5680e701ac00083e902de01e46548073083a349a039c015010600cc00386f1057618bc786406b80020fa42ed816f00f210740b040638d420ef2000c07300f205bc2ed806300d60264000809f0cb6298417d838d00b21dcc0a485e50799000603580830a82026c000801d016a3bac0cc811d056201646f1841503ae0b6417d871f0d4e08ba05ac5410a3a1e4c7b28723016a024c4488dd4816b007c09f82d900b2040c0e387730eb217941a2812d14c1026e2a08083016a007c0628eeb016e14c42f280e11bc605cc04d827d0e2e1b12070c083007626c452a86dd0e7e1d7402c87b10ad6071c4f881a2818b06641588059069a378a04cc07902de176c031806b01320084690801901063c1c049824514c23b9c14984a70dd61e5c0b981890db902660b78063018a024c04c40c580f205bc2ed806300d601cc2a080c51a4a024c1228eeb0ab2105c2fb40c58a82020c05ac4870a3a235c3cb84db104101ce03c816f0bb6018c03580731a4e127405a801d033502d678784870126091432d8a61085e065c77682930a6220f405a8f0d05021f344208187041a211a05ac60708aa193449e838a80e73c3c00c80830126065c77684a700e61e5c45f8de480d73c0c77e80b500d600740d4406b81c23bfc2bb89c9018a133c03540e18c0e0dda05acefd1a3e006405a8eff0aee272c0068a6100d603160a48a550746016205acd1f00f6006401082690352117405b824514c20824149803b0dd605cc6ee406380f205bc03185d90189018e03c816f0bb6072408f806301c2328c78380b512ca05c40fb853312160b5c3e7815b14650386041816f00f215040df803312e61b740f08f6f1806301c3d8879708fe12140b884cd087e3c2c28c857108aa1b4a031c49d041e34846518063013e03842ff814301f220642f3420f834e020c2a081bf006625cc36e8d250f621e5c0d18767087e136c4708eea837f15040418ca7037e121c16b84d911ad047e03c816f0bb6058408f8171804e17fc0a182810f9a16bc21d86fe823f176c0b78079039205840138ca1002a047c0fb82d70caa10b4329818502e2209c35141f78eba1cfc3a78215058a)) (q (ReplayFast.packedGroup 6 0x39410d411f8c06047c13b8140823f047c10f417184920bba0b7c023094105b604283ee82cf0d7c11189910b49043e1af810f0365058e05b84a4808b011449b40db849a064406d4161820614e2063c0c70ed5051601682e70a920afc1f6815904de05142c44159805a0bb4101821c80f701ec01684a102b1056e1dc81b5035a1ad40b641098226098c084825e82b30be40168be682ab15040794149806e01fc22b892c828b07ec1bc407b8d82282c03d414387ca152a0a0c3d903b901ee016860304f6035c1bd8247049a0be403d865509e61c6404b86b30cba197c2bd81c0827b07a415b413789f62742096c49b0f861d3a093c04500821aea08fc70904bd04761a282ae822b284c13c824702990426138835b012d03ee0098646813b006404e40f987d61592079c07f0a59037e08481aa8003000425440d38ada131a067c3b70ba9031e1db8778816b009c1d940b382021bba057c0731ca1001e1058006814307e40004093886a009203dc24b07e101e61db818080e7031c0004055803605e201ec03d00021412025c5c7054100f601e80550002265a01ec03d0002012c0328a0b1c99012e0328001007a39341f2804b0c2e393a025c001007a39540328e4d086a020c2a0804b1c9602dc03c8073004a31b401981e110220c7a03cc3e5084614c4050407380ca10d401e859f06be01641a282eb000239542a0804b1c9602dc0418e4d0e6a36dc0318ced08ae02543b383d30c8a1e4c0d28723053a31b2025c083086a39343a58207089e31b421f80330f261e5c39186dd002633b40f2806300b206846db82d91c9100f60258a0b0079019e7a18baa807b00f42f585db1cf500f602a8067086a00940a085110bd6020c01e8e871cd215043688f65087e11542148e8480cf019c261806d8c0a04ba033c435007a04142cf834506be016440781a10bd6019c3fb8a2908fa1ae46df40679cd20f9400d86bc80c70f942bc405f8a8210aa02dc35305f901561db804b80020222017c35f0b3d0006205800100ca001e003804b000200bc00e8816800f012c00e8007005e02ca003c04b00be176c02580070002018c017801d0fd6016c241800300aa019c2a088d70882136c3c9875b0cb60bec1c682c3146a0162033c01d02c5018e0038001009600bc147805480b700744df4055803a006449a404b80da016c02a804b000e00042cb80b714c222440a48353072a1794096405b8096001c000806300b217a4448805a80c7012c000800700aa0f042cb4055800200bc40b804b80aa18bc0258055000e0e8c033404b80c60004003807300b22984146865b05f600fc04086cd1152224402589bd03fd019e0a1806680c701e40398055000e00040318081028601641d1806680c717fc01f87b70dba15cc3c382d70286019c13f806280f301540008007005e01cc03c87b70ae60b5c0a1815500cf0c3c0334079810626fa033c22d00ce08ba039c9d500a901b6039800680ab0ddc003402f8126001e00080af000e007400a8078800f000400385c3000201b4241808300aa00fc003802f0aae01ec088830712d501ee000800700aa01b42ab8483010600fc05a406d80da001c03d8000816725ac000406d80aa0004003806d0aae0f0c21a85e9016501b600380010bd2176c76b40558002001c03681d900a9032e2418083080501563f38603117601542f480d31ba501ee4ea847880db1764003800100da11e202ac083007e1b541b58f57089e01ea003c0cf000e00bc00080d700aa118c065405581be01542f48da51b3a361c2a0841b0ab233340798da107461a141ef87cc81e7106c1cd84af0f06102445c40e18072106c27684ff081210da06fc5e91b0e09b41ee82211b41035e17f85d8819f001c00085e90bb6365a003c007005e118c01780cb82220fa44e580c589de0266328818f09d101ee2818ab107f20cd2003c07b000200fc04189ab005e032c04c80070efa1f542f485d91dee03140b8813c813300fc04184830bd23dbc2a085d90131032e241803f01061b347b489b3051a033c0ea83650c063dbc2998c01036901ee000802f0196176c23480d701be01ec07085e91a56034c05b8deb0d5e136c328818f038e05c42c086a30b8e0dd2070c5e90bb23bc206fc03f0f6e001c39f875d0efa17a42ec8ef10b6e1a0a065c001005e3d8c065807b13660a6414985e91a56178c1cc809681970f7413287b70e7e037c10840c59a6207cc65a40af833200be01780af002a155c00040b39d8e02cc76b40bb88120782059c48308360f6a025ced300963732057c02f015e0fec00040af815e00bc2e18000815f00bc00085db015e02cc1f4889b0f0e11e42ab85e91d8e106c1cd89cb1dc102ce040803f08f2120c05980b58bd23b1c0ef8edc8167013c64940af815e226c2f48797016502be44d8797015e02d417f804f1dbd02be76983e301023d8436480d3015e3732059ced7016a1b0477140798bd2327a035cd4100ae360202dcd451b3a201c6cb402f800200bc00e80150bd2313464f83e3000200bc2f4805b00b2005400c806b083a30fa035c015023a32bc65a81310595016e00a8019003a18142f48c9f017630fa017c02f0bb60162017c001005e01ac017808107ce18140628bfb1306107405d8b7d1b3a015c6c3402f800200bc2ed80790bd2016c0ec80b307d21074003877d1b2e) (ReplayFast.packedGroup 6 0x30c130408b8bca007c1ab8351012e03d4139825f02e6074a01dc3e7019601641f48049003e00ec056803d01d60004040834507d20f8c1f283e70bfa02fc0eb80c91d363a94756801d0906022c37286cd0f2e06dc7b481e3019a113c06040c987ce0f941f183450bfa05442a181311452007474b40ad8076032c05683c7079e0f5407f82c9028e0f541e380ed001a007c16782ab01922bac0b980d5094616cc1518243027103fe01d80ad001a0b4412783d501da0f9c1f280ff0402057c2b48f2f01aa16cc259849882bf007c0908898828f03fc08980ed02be175a056c00d015a0b440a3817786760ce407f4147874a007c27b809707022262056c0ed06fe02341a7868b012d023619f833d01fd00ee1f380cb00b20fa4024800d003e0b541698337007602bc046800101da06143b68097070e0e2444c408d87d201241f18e9b003a0f9c75683e51d4a120c01f8085001a0b4c16b83e9009217941f3801f1136280c79387970a661fc413281e30682113c07a80ac8077003416982d705aa0f9c065805907d201241f183e5003e061c0428543011a17f40c4818f1d2e00740bb80010076051c1e983191e4d05de19b8176831f06241f48049011a17f41f380cb00b2061c1f185e9097e3a7a0c4c3e900920f94032c0651c99061e1f380cb00b2003416982d507d20124727808d07d201241f183e71d3200741f28ea3066e0bec2fe8503105200040bbc0ed02ee06161d683af01a905de2f287090bad05461a18ea2819717940f74049837201ca01dc03b008200060248d6502a200046b3404980922fbc065803c809301241f2853c8093330c0a88d670bb635ac0248f611ae50546268853c809305446b68541021a09ac6b440018a7a143c0a88d6d016e0fac00081770bb635aa000c011009200020bbc1511ada282c6b98489085235ba0b4c00902a5059603f823a82a30edc29e414d80f601d401e412d816e01e476e4033807200ca085c3c502160c240bb816903ea059208fc2bd00c503f675382691a05039e0038e4e806700cc6b440cb857a001a04cc10709de1b0404c40c59d6e17a475240bf807e00ec6e14007817e001c10581f8817f018c05f8e8d019633fc03f80c51d1202cc1db8e8f14161d5c74a40cb80c6031474482370165031603180b3017e3a340658cff02d60312065c06301660edc2238e8e818b10a474840bf80da02ce0318e930bd23a2a033c5ff0f9a0a040e1868708720f42031c06308520152031c06309a20152031c05500ce009410580b3114602fc74e8c8100c6282c75040639d320f9410580c500c61dcc6e0825700b1031668088e504d201fc323808f0f1a1bc439b8330817f0f947b08079041602cc26480c5041602cc05f80f9081a28941b1841109fa09a420b8d0d0e523d744e140bf9a0a10345128411096a142420b842d05ae02fa062cebd1d5e09ac68440b3876e014c756406780da015602a806712a902562f48ea280cf01542f485db1d45015604a80671d5202cc06586030c5e3adc05b80c51b92010c02b8e1513c60f744ed826500aa342a062c62f1d6e02dc07389db023e342c299810c8167019c75480950c0602cc3f38e9e81673aec3608eb70166031470a40b388aa02142a18761080a157a033c095016617a40338a431d2d019e04a80b30bd203f46e1801d01ce276c1b283a31a06115c0338d69033e077207ec095016617a433889cd01ce276c08f8d030a66060c07940e7886a07f431785910d0a067c1eb40b38bd2180c3f38ea71d2e1b047528435041602cc02c80c584420f72059c455003a02145078543071d025605980951d52372406280cb1d7e18bc75b85410a0604344e18d0b0f621f343af83450fca0e7a062cdc9018a176474f40c59d763afc00e80c51d6e140c4e187ab0f4e1f143be83b0818b3aec22a8ebf01fa385408880c4812b02cc0968a43086a082c2f48eab1d2e370c00e862f1d4a015c07380591ad202dc75585410bfe278c342814d1a0601fc3b380f3012a08ec3c984db02a214da0a6c3a30f9a0a040e3839f02821e3c0a6412d8bb202cc21a820b017a00742f48ea71d56370c096848900ae136c02c8ea70ca2063c1b186a304ca09a42c582351a0504b675280bd1d4e1154755843504160d8c1348d0301fa146c02c40fd8a8e0d2c24d8795042d019e041803b00cd02f641b8e96816702cc75480fd017a032e5218e9e817b3afc00e862f1d6e032c6b885410bfe1a140868d0b0f9a0a0405e81410cb20e14329410d80fe1564203823a81fb02cc07e82b11d3d03f60598ebb1d7e3aa421a801d08aa043475b84890196136c6b886550ca2063c16b82f10d4604b408987ed0f0a385205ec3a30d0a1f34140839f06220532059c5e9056206147558541016617fc21a8e97003a02dc0c38d6901fa340c22b855901e6025420b84db09fa17c432885e7017a112442640fd8f9a272414a8141073e194c18880fc830f1504041848712e6147452c88d719061e4c27e84db004205cc3a9875b0f21061605985e90c5e3a92059c189030e17a41588eab1d2e007424484db031e194435181850ba2174c05981c0831317a475341878bd20434752418389b6159c75540d1939211ac4ac8a4f073a03b40684181870622620bfc41704a505f61db8ef682f30eb43334141830e0e7a08fc3650f3a1202072c11f04e2))) (q (q (ReplayFast.packedGroup 6 0x60c1fa405b80d638342ca811b1d49015e21a800d0f1a006c22b877d07ea136c0f884171ef61574753400d804a115c00d800d00ae02dc7b08ea51d56044424d8e0c80af009422b801b001a01fc21f8533087a016c75380571d4a135c1f0893109b61d7c3c087c51ec23aac754863308b6184413486930cee393479d865310463a2a02dc02508ae006c00689ca80af023c7b08eaa801b01fc21f8533001a0fa47528595011e3834755806b07ba0d947538265134606cc34981b714fa1862015c0571d2e00ac1438e4c805702cc05b8a671c9a012c706802b01d6370c01a805a80af11bc3a5402b81a2009402b8e97005600542708c8280af150c042801d07a61fdc2288453003a1b5439180b7176e2eec1b881e109ba166c3ba80271f06141c02b8e8b0b3e0bac08e402b80560ca40ca80248103393408f8e8a80fb3a3c05b8e8880ef12c4039406b80d60da4726406b832602ca02dc01f19050116022805a80cf126c38a879280b7010c463405583b63aaa025c1030f6a0204045844d00960b944d9839905e2044a025c889011602d402580a506b60d4c22681c7004e0154077807680ab222404580b5009602941ad8353089a09cc03b404b80aa022c05a80811112146c0e3802702061c0402d8281009601aa02dc51b0116113401381c700aa02d4380888905f201cc02d823500fa019c238408b8206007c04088890a36071c0138103013e0a0404582e500960dd42ad831d0e0218a2045c09f04fa09cc444851b0146022c0bd80968117028c08184c9012a0204045809f04e6110c444851b038e009c314808d035e15f42ad85cb014d02360138081038e040c31481ed0119029628d87cf056e15f423d40a382060254040808b013e09cc22181c704a206c419f817b011a28ca04bc31d012e0d6c3e7408d8992009c05180ab011a038c05284bb0bf1028e26480f10145029e28d831d014710cc2fb409f810202540458889038e009c0818439046a01f4046847113921f341d183a7055a025c221817b077e12e42fb4095810222240e38027020609e4143823500fa0154238808d8ba21614314408b8a36071c013810300e618f4152827900aa1bfa040c51b01160204046815d00e50206045844d010209cc13e80768103113405a80811112040c21c823500fa161423889c90bfe188c3848337054d023604581c7004e05d40468353012e09cc21c80ef013e070a046c1750116071c08180df05fa025c3b683be81170d6c09e407d887212f411a405b8a36040c4c1805a80d7156c1ba405b838e064c1af810f056e16a42ad857d0afe28cc11a82e304e6059a02ac103003d01262f48d0a804b01540a8807d02a201ac0248e4f004a016c045406b81ce01260358ead06863a8c54c804881170c6c6e2405b977a02dc00e888500b61b743c382eb09b2082c0bf836080b70af42cf805b06be1534682408180761ef202ac06b1d5900960128151020a045a024c049005a0da402a82bd018e01f62688e9880ab3a342e6814480933a8c0248ea3190a015474681a105d63a640758dc509b21aba02ac2bd00aa393a024cc8517de0da409b8e990ffa012427f4071834204dc034406b9d620edc04a405b8b9a3ac42f484c91d4501260a88d0500fa05840ab401f803e003c01dc5e50296016c01d83e900920f94034c0b300c9016e02d8069064225041cb406980d2016c035807100ef0bc404b407182e60034053406b82e60034362809706220c02034c24f003e03d4427805b8bda007c02d8069029a01ac19d833900ee10c400f806900d60cec19c807101ee01dc19b803d0116197400f807101ee0fa400683e507ce1cac2268133031a0202045c3e5007a0fa400683e70ec60fdc22681330103242c051808c80d70fa400683e50cc2062c3b185150a56149c08c406987d20f940bb86610316145429486e680b700ec1f4804900b601a4035803d01da3cbc06a81eb064a197c4d98a6880d701a402d803b07d2012403a806b01da3cbc06a81eb064a29a432f406b80d200ec1f48049001a01ac19281c70aa501ae03a806900b6179400f81c500d60204174809681030fa400683e7039606b40d78381016215fc2ad83470b461992035c3e9038a01d4034805b001a0f9c1ad815a80d3016c035814d00d101ae07685d701aa06141b740698076016c2f280c104c6298c1b383ab0cbd016e01d83e90092179400f806b029a01a402d8081038610e2040c2a902f2025a035c5e5003e044c13e818104c101a61f383e9024a0f8c1f2806905520a0412a827d012e0eb41da849d0cca163c3b1864d0d4611c4045884b10b2214442b885b109a19d4304848e80d30f9c02c806b0bca098432c838306fe02c4054844f00d101ae1f483e307ce0204042828300d635da034c3e5024e00f41f383e9024a01a402c408b87d20f941f3825880d30fa400683e307ce04cc09d806909b60234416801d113900ee065803b011602b405f80c301da06143cf800d0bca1c2409482d281870f9c02c85e50bda2a441f283e9029a0f9c48581250fb620e406183e51711030e1f281d70a4103062f2826314c6097c1d28134817f02b400682d50e8e0b442f2801f06ae025c07a82730152097c09081d2815b0b84006830b05a10236424883f041a210a045c0cb001a022c0858309011a0b42045c00d0bca022c16a82d3062a) (ReplayFast.packedGroup 6 0x404c80d70bb617b417580eb081e0f2c485809900f601642f685eb1dd60d5418280891bc6021432a801d00822202002c6530caa1a4c01940038316197c1cf81bc8003000c01681530001000e0508001804e003400080a70005000609b8007106e0024000816f000a001c2ed802500361b742f482271d75000604580230006001c01f8043001e00042f285fd0212079c04b4009826e001c4188005000e02642ed8017004900162ed802500fe001c0028029009100162ed802500fe020c0008003000e244c02480ab0a91000e00384010c3e006400385db004a00140278001004e000c02a82b50022002c00480e48023000c7b08054800b004400283e3001d0016013800300aa0ad41b480db08d9000e0158099000e10040348003005e001400c802b0132176c0128007002619c4092801f18be31fc645804501361e4c048401f8bb6009400c85410072024c00f816f0061000e2ed8025003215040038003004e00d401c85e9106e043468580e901b500e600c85db00be009201ac0130f42001a018c47500de2132013c02b004d004e0038047007200bc00a80130062108c03c8cec80632fbc09b846c805f001c2ed80250c8600642ed8025000e150405d8f6e805716b401780310056006400385db004a016406c85e9011900c6017802b0342006400385db004a016c02c88070a86007c08680eb19a100ae0d080110a7e108c069803b0151009e04c8007080201a200cc0991d6e00362f48007801a0f9403e802b0032176c013800700b2003401a8031004a0f9449289cb01f100d600c85db004e001c02c802509220032019c4db0f3100ae00c800d01ae0192003c019001a001c0cc8064800f00bc0034019801a0f9404c85db004a00ac00c80791a0e116411240198bb60094013800d00a6103c02a8027013202bc01580791a0e176c012800d00a6028c64380190132176c012831b1486371c75a8035011e05b416b83cb1c2100ae2ed8025004e0034029809907ca00c40178e11010a00ac207805509360c6c7b28dc711f6048c643402b8132176c15c8024804f018c006c0991d4a176c01280711d2e003422b84551a0600ac753400d8bb600940068e0d010a0264752854300e23a5c2ca878d1eca1cdc3be804d1a0600ac0138bef1d4e3934148855f003a136c1e9807d003e179464188fb006601446e186cf1e7e0b5c132809500e6097c0ba81cf0225013675285950f2e249c3c6877d010a150c07981f109b6015c0268e4d005a0be43cd8265013d013604387370de23a9c07e8359013a1d040db804d05ae08e4039400d80e23a5c04c85db004a012c681807f010200b40108e4d1906003437887370efa07c402b805d1d4d020604080711d2e012c68185db004a115c03f8099015a3934006809f00ae03f2006c5db001902b604080711d2e176c012804b1a06115c03f879b04ca027c006c78d0019020617582f901010266317809881570bd408a40a98022003a053c04b1a1500260048158814b00243b5409b8012026a051c0090bdd027e0048392812f002410940958012122a049c0090a5d01f600483be80e7002409d400f8012003a02dc05b0179005e2f48eb7002e322a02ac1db1d560edc75c80551d42019400380091d560edc75c82eb05a601cc1af8e1680e701cc72a806b1a1a0f944e58ebd08ba2494036802480e70fac03e406980e601a2047c019017101162008044806700dc019408b804605c200fc009003d005e00b80e080fb082c032405d813a01743f4405589a2015203cc0090f6901ae00484c880cb018c004805b0ed6009c6768065004a04bc301826b1ca9019651d803d00c7002429c405b8bb600c60188dc106363a2408f81431c9500c6004803109920024680805b022e320202dc009004a01fc1db8e9b006a004c36d870d103900c60048e8907ca047c7b38e4a8013002402d8063027e0194489803080cb01f4004805b039a01e4045806480b7022c03580b7106e01e4045806b016e041474b8a051d4201f4725814f1d3a016c4f7407d811e01e604980d700f601ac05b85eb020601f43af809500f239a204ac0d702c601aa03cc0750f5e1c9403c806b016e018c04a8e2b1df62bcc2a282d909fa124c6c3409580f601ac05b8059153e3bc2049c0d70eba17ac081807d80d602dc715806b00f2018c18182c700f602dc1a5807d00ea3bea03ec06b016e2814735407980d602dc08280790bd63b1c03c8105001207341c8407980f6022c03584c5020a002403e8e49039a02ca037c0f911ca3a72035c10700d601bc1aa406b80de01ac062406f80de01e4049807b01ae3992049c06f00f2041400380d70d3501be082806b1d1e035c76185ed169e17ac096403180de00c2046c0391915018e080806303b20234049809500c6002406e81530bc102560398db681270234047c105000d02362f685eb1bc60374031c105011a018c05b808f00f22e5a031c51f011a00240498dd5076e018a049c08d016e0024082808f019e2e4a047cdcf076e372a046c5ed0bbe022e0048153014101ae0b4807280c7054c039405b80b6176c012405b80b6392c744809307ca018c2a482d70255018e6408d0101f600d42a58dc080b7018c7444053876e014c74740579d4a01ac02d815500ad01ae26d850b06d2020202dc9d51d45015e22b801b1d56015c02d878d0efa)) (q (ReplayFast.packedGroup 3 0x1ec1f28457124a0164030800100ea17ac4e5816b1e4632e42a0803702c9001e0018005003a00042f583e5000e34ac4e581231e2e32bc22e8269046621b430e8630800f01b40014005800217ac03d80d7007a02940358a3b1cd233ec0108e7b029231ea001c07b0112000c132800100ea00242f685eb000e035c7758ecf1e1e00742ed8f010a82001478582690912115469284db0096019c71a40058bfe1a141308141068a0012001c00101ae129400085ed0bd6001c767801d000201d400485ed0bd63c3c2ed8f010a820d8c78585ff00060bec3f982d70caa194c26d869302aa1e642cc8d24801302641aa8000800f) (q (ReplayFast.packedGroup 2 0xc5c64f807f0339002603a80d70bd63bec2a08085149a327c01b80151039001e00183e500fa001c0018005013200042f58d3107ca002430b8f12801302641f289cb02d63c72003c0070006001400e800100ea17ac1f280091a6e148c09189cb19ae30fc69a848909b6195416b82eb07e6344a004c435000a) (ReplayFast.packedGroup 1 0x26403b800301ae00042f5800702fa0f9430b8001000a01d42f5807b01ae3bec77885410012016402580611a3a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31837 : (runProg 6 (evenMask 217) (s31837,get4 s31837 0) p31837).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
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
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [63] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h57 h58 h67 h69 h74 h85 h116 h119 h122 h123
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u114 := (R u122 (R u116 (R u113 Z2550 113) 116) 122)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u121 := (R u123 (R u122 (R u113 Z2921 113) 122) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u122 (R u116 Z3080 116) 122) 123)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s31837 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u48 (R u32 Z797 32) 48),(R Z5265 u124 124),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1765,Z6584,Z1765,Z1765⟩,⟨(R u113 Z2724 113),Z7403,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u1 Z205 1),Z4803,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u85 Z1131 85),Z5508,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1989,Z6808,Z1989,Z1989⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7548 u119 119),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4968,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1372,Z5966,Z1372,Z1372⟩,⟨Z2202,Z6961,Z2202,Z2202⟩,⟨Z3394,(R Z7772 u119 119),Z3394,Z3394⟩⟩,⟨⟨Z621,Z5091,Z621,Z621⟩,⟨(R u96 Z1547 96),Z6312,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2377 112),Z7129,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3635⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4068,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z936,Z5293,Z936,Z936⟩,⟨Z1848,(R Z6637 u119 119),Z1848,Z1848⟩,⟨Z2774,(R Z7440 u119 119),Z2774,Z2774⟩⟩,⟨⟨Z284,Z4889,Z284,Z284⟩,⟨(R Z1199 u119 119),Z5586,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z2028 u119 119),Z6848,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u122 Z3202 122),Z7596,(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩,⟨⟨(R u74 Z497 74),Z4993,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u123 Z1405 123),Z6044,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨(R u48 Z2255 48),Z7002,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3445,(R Z7829 u119 119),Z3445,Z3445⟩⟩,⟨⟨Z650,Z5144,Z650,Z650⟩,⟨(R u32 Z1581 32),Z6370,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2411 48),(R Z7163 u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4340,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1023,Z5353,Z1023,Z1023⟩,⟨(R (R Z1897 u33 33) u53 53),Z6730,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2840,(R Z7470 u119 119),Z2840,Z2840⟩⟩,⟨⟨Z307,Z4926,Z307,Z307⟩,⟨(R (R Z1275 u9 9) u17 17),(R Z5744 u124 124),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2074 112),Z6887,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7688,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z517,Z5020,Z517,Z517⟩,⟨(R u96 Z1456 96),Z6100,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2312,Z7060,Z2312,Z2312⟩,Z3496⟩,⟨⟨(R Z694 u10 10),Z5186,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1642 32),Z6420,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2466 48),Z7322,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3756⟩⟩,⟨⟨⟨Z165,Z4741,Z165,Z165⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R Z5394 u124 124),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨Z1950,Z6783,Z1950,Z1950⟩,⟨(R (R u123 (R (R Z3049 u115 115) u121 121) 123) u124 124),(R Z7518 u119 119),(R (R u123 (R (R Z3049 u115 115) u121 121) 123) u124 124),(R (R u123 (R (R Z3049 u115 115) u121 121) 123) u124 124)⟩⟩,⟨⟨Z354,Z4942,Z354,Z354⟩,⟨(R u74 Z1336 74),(R Z5815 u124 124),(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R Z2158 u10 10),Z6936,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3331,(R Z7723 u119 119),Z3331,Z3331⟩⟩,⟨⟨Z545,Z5057,Z545,Z545⟩,⟨(R u85 Z1510 85),Z6238,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2345,(R Z7091 u119 119),Z2345,Z2345⟩,Z3563⟩,⟨⟨Z741,Z5213,Z741,Z741⟩,⟨(R u96 Z1658 96),Z6534,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2485 112),Z7365,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z5269,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u51 Z1782 51),(R Z6588 u119 119),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨Z2748,Z7410,Z2748,Z2748⟩⟩,⟨⟨Z249,Z4839,Z249,Z249⟩,⟨Z1141,Z5543,Z1141,Z1141⟩,⟨Z1996,Z6813,Z1996,Z1996⟩,⟨(R Z3152 u121 121),Z7578,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4972,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1389,Z5986,Z1389,Z1389⟩,⟨(R u123 Z2223 123),Z6966,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨Z3422,Z7781,Z3422,Z3422⟩⟩,⟨⟨Z628,Z5103,Z628,Z628⟩,⟨(R u96 Z1557 96),Z6324,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2387 112),Z7137,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4100,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z984 u81 81) u115 115),Z5305,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u116 Z1856 116),Z6652,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2781 u114 114),Z7446,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R Z294 u69 69),Z4907,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1229 96),Z5649,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2041 48),Z6855,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3226,(R Z7601 u119 119),Z3226,Z3226⟩⟩,⟨⟨(R u74 Z501 74),Z4997,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1414 32),Z6050,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2273 112),Z7009,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3451⟩,⟨⟨Z657,Z5148,Z657,Z657⟩,⟨(R u96 Z1601 96),Z6384,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2431 112),Z7294,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3699⟩⟩,⟨⟨⟨Z146,Z4452,Z146,Z146⟩,⟨Z1029,(R Z5360 u124 124),Z1029,Z1029⟩,⟨(R Z1920 u69 69),Z6741,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R Z2866 u52 52),Z7490,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z320,Z4930,Z320,Z320⟩,⟨Z1281,Z5774,Z1281,Z1281⟩,⟨(R (R Z2105 u9 9) u33 33),Z6893,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3317,Z7697,Z3317,Z3317⟩⟩,⟨⟨Z521,Z5029,Z521,Z521⟩,⟨Z1476,Z6118,Z1476,Z1476⟩,⟨Z2316,Z7069,Z2316,Z2316⟩,Z3505⟩,⟨⟨(R u74 Z703 74),Z5195,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1646 96),(R Z6434 u119 119),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2473 112),(R Z7328 u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3761⟩⟩,⟨⟨⟨Z184,Z4756,Z184,Z184⟩,⟨Z1114,Z5414,Z1114,Z1114⟩,⟨Z1959,Z6788,Z1959,Z1959⟩,⟨(R (R (R Z3074 u52 52) u58 58) u59 59),(R Z7527 u119 119),(R (R (R Z3074 u52 52) u58 58) u59 59),(R (R (R Z3074 u52 52) u58 58) u59 59)⟩⟩,⟨⟨Z377,Z4946,Z377,Z377⟩,⟨(R u122 Z1342 122),Z5831,(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨(R u74 Z2169 74),Z6941,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3339,Z7736,Z3339,Z3339⟩⟩,⟨⟨(R Z562 u67 67),Z5064,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1519,Z6254,Z1519,Z1519⟩,⟨(R u48 Z2349 48),Z7098,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3578⟩,⟨⟨Z762,Z5226,Z762,Z762⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6550,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u51 (R u49 Z2587 49) 51),Z7372,(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨Z35,Z3884,Z35,Z35⟩,⟨(R (R Z906 u17 17) u50 50),(R Z5274 u124 124),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1814 u67 67) u115 115),Z6610,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R (R Z2755 u50 50) u53 53),Z7416,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z262,Z4850,Z262,Z262⟩,⟨Z1167,(R Z5548 u124 124),Z1167,Z1167⟩,⟨Z2010,Z6830,Z2010,Z2010⟩,⟨(R Z3157 u121 121),Z7583,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4977,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u123 Z1396 123),Z6002,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R u123 Z2234 123),Z6983,(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨Z3430,Z7798,Z3430,Z3430⟩⟩,⟨⟨Z638,Z5128,Z638,Z638⟩,⟨(R u96 Z1561 96),Z6346,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2401,Z7144,Z2401,Z2401⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4192,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z989,Z5317,Z989,Z989⟩,⟨(R u116 Z1864 116),Z6716,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u51 Z2792 51),Z7454,(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨(R Z298 u69 69),Z4913,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1238 96),Z5711,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2058 112),Z6862,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u123 Z3249 123),(R Z7608 u119 119),(R u123 Z3249 123),(R u123 Z3249 123)⟩⟩,⟨⟨(R u74 Z505 74),Z5004,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u32 Z1430 32),Z6066,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2286 112),(R Z7018 u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3456⟩,⟨⟨(R Z668 u69 69),Z5163,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1605 96),Z6400,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2435 112),Z7300,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3706⟩⟩,⟨⟨⟨Z151,Z4632,Z151,Z151⟩,⟨(R u116 Z1035 116),Z5374,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1925,Z6764,Z1925,Z1925⟩,⟨(R (R u122 (R (R Z2993 u114 114) u121 121) 122) u124 124),Z7494,(R (R u122 (R (R Z2993 u114 114) u121 121) 122) u124 124),(R (R u122 (R (R Z2993 u114 114) u121 121) 122) u124 124)⟩⟩,⟨⟨Z336,(R Z4934 u124 124),Z336,Z336⟩,⟨(R (R Z1304 u81 81) u121 121),Z5794,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨Z2110,Z6919,Z2110,Z2110⟩,⟨Z3321,Z7704,Z3321,Z3321⟩⟩,⟨⟨Z532,Z5034,Z532,Z532⟩,⟨(R u85 Z1497 85),Z6134,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2337,Z7075,Z2337,Z2337⟩,Z3531⟩,⟨⟨(R u74 Z715 74),Z5199,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1650 96),Z6496,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2477 112),Z7348,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3810⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4763,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u85 Z1122 85),Z5473,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1971,Z6796,Z1971,Z1971⟩,⟨Z3105,Z7534,Z3105,Z3105⟩⟩,⟨⟨Z383,Z4951,Z383,Z383⟩,⟨(R u122 (R u74 Z1349 74) 122),Z5865,(R u122 (R u74 Z1349 74) 122),(R u122 (R u74 Z1349 74) 122)⟩,⟨(R u122 Z2176 122),Z6949,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨Z3372,(R Z7744 u119 119),Z3372,Z3372⟩⟩,⟨⟨(R Z591 u10 10),Z5069,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1523 32),Z6274,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2359 48),(R Z7103 u119 119),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3615⟩,⟨⟨Z772,Z5248,Z772,Z772⟩,⟨(R (R Z1735 u33 33) u50 50),Z6566,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R (R u116 (R (R Z2675 u114 114) u115 115) 116) u124 124),Z7382,(R (R u116 (R (R Z2675 u114 114) u115 115) 116) u124 124),(R (R u116 (R (R Z2675 u114 114) u115 115) 116) u124 124)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4020,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z930 u81 81),Z5280,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1819,Z6626,Z1819,Z1819⟩,⟨(R (R Z2759 u50 50) u53 53),Z7435,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z268,Z4871,Z268,Z268⟩,⟨(R u85 Z1185 85),Z5558,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R Z2024 u119 119),Z6839,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3182,Z7589,Z3182,Z3182⟩⟩,⟨⟨(R u74 Z489 74),Z4983,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u123 Z1401 123),Z6030,(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨(R u48 Z2243 48),Z6993,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3437,Z7811,Z3437,Z3437⟩⟩,⟨⟨(R Z643 u9 9),Z5138,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1576 32),Z6359,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2405 48),Z7151,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4236,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1018,Z5332,Z1018,Z1018⟩,⟨(R (R Z1892 u33 33) u53 53),Z6722,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2796,Z7461,Z2796,Z2796⟩⟩,⟨⟨Z303,Z4922,Z303,Z303⟩,⟨(R u96 Z1245 96),Z5727,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2067 112),(R Z6874 u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3264,Z7617,Z3264,Z3264⟩⟩,⟨⟨(R u74 Z509 74),Z5014,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u96 Z1444 96),Z6082,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2305,Z7053,Z2305,Z2305⟩,Z3489⟩,⟨⟨Z680,Z5178,Z680,Z680⟩,⟨Z1624,Z6414,Z1624,Z1624⟩,⟨(R u48 Z2459 48),Z7311,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3716⟩⟩,⟨⟨⟨Z158,Z4704,Z158,Z158⟩,⟨(R u85 Z1077 85),(R Z5379 u124 124),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1934,Z6772,Z1934,Z1934⟩,⟨(R (R u122 (R Z2998 u114 114) 122) u124 124),Z7513,(R (R u122 (R Z2998 u114 114) 122) u124 124),(R (R u122 (R Z2998 u114 114) 122) u124 124)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4938,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1309,Z5810,Z1309,Z1309⟩,⟨(R Z2135 u121 121),Z6931,(R Z2135 u121 121),(R Z2135 u121 121)⟩,⟨Z3325,Z7711,Z3325,Z3325⟩⟩,⟨⟨(R Z538 u9 9),(R Z5044 u124 124),(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1505,Z6150,Z1505,Z1505⟩,⟨Z2341,Z7082,Z2341,Z2341⟩,Z3557⟩,⟨⟨Z736,Z5203,Z736,Z736⟩,⟨(R u96 Z1654 96),Z6514,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2481 112),Z7355,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3823⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4775,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u85 Z1127 85),Z5483,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1975,Z6801,Z1975,Z1975⟩,⟨Z3121,Z7541,Z3121,Z3121⟩⟩,⟨⟨Z400,Z4958,Z400,Z400⟩,⟨(R u122 (R u74 Z1353 74) 122),Z5923,(R u122 (R u74 Z1353 74) 122),(R u122 (R u74 Z1353 74) 122)⟩,⟨(R u122 (R u74 Z2181 74) 122),Z6954,(R u122 (R u74 Z2181 74) 122),(R u122 (R u74 Z2181 74) 122)⟩,⟨Z3382,Z7753,Z3382,Z3382⟩⟩,⟨⟨(R u74 Z605 74),Z5077,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1533 32),Z6296,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2363 48),Z7121,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3619⟩,⟨⟨Z777,Z5260,Z777,Z777⟩,⟨(R Z1759 u114 114),Z6571,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R (R u116 (R Z2679 u115 115) 116) u124 124),Z7398,(R (R u116 (R Z2679 u115 115) 116) u124 124),(R (R u116 (R Z2679 u115 115) 116) u124 124)⟩,Z3870⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3876,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u112 (R u96 Z813 96) 112),Z5266,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u51 Z1771 51),(R Z6585 u119 119),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u113 (R u85 Z2725 85) 113),Z7404,(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4808,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1137,Z5511,Z1137,Z1137⟩,⟨Z1990,Z6809,Z1990,Z1990⟩,⟨Z3133,Z7551,Z3133,Z3133⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4969,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1374,Z5970,Z1374,Z1374⟩,⟨Z2204,Z6962,Z2204,Z2204⟩,⟨Z3395,Z7775,Z3395,Z3395⟩⟩,⟨⟨Z622,Z5092,Z622,Z622⟩,⟨(R u96 Z1548 96),Z6314,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2378 112),Z7130,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4076,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u51 Z954 51),Z5298,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u116 Z1850 116),(R Z6639 u119 119),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2775,Z7443,Z2775,Z2775⟩⟩,⟨⟨Z287,Z4900,Z287,Z287⟩,⟨(R u32 Z1215 32),Z5588,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2029 u119 119),Z6849,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z3208,Z7597,Z3208,Z3208⟩⟩,⟨⟨(R u74 Z498 74),Z4994,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u123 Z1406 123),Z6046,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u48 Z2260 48),Z7004,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3446,(R Z7845 u119 119),Z3446,Z3446⟩⟩,⟨⟨Z651,(R Z5145 u124 124),Z651,Z651⟩,⟨(R u32 Z1582 32),Z6374,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2428 112),Z7166,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4352,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u116 Z1024 116),Z5355,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1899,Z6738,Z1899,Z1899⟩,⟨Z2843,(R Z7479 u119 119),Z2843,Z2843⟩⟩,⟨⟨Z308,Z4927,Z308,Z308⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5745,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2076 112),Z6888,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7690,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z518,Z5021,Z518,Z518⟩,⟨(R Z1463 u124 124),Z6106,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2313,Z7061,Z2313,Z2313⟩,Z3498⟩,⟨⟨Z695,Z5189,Z695,Z695⟩,⟨(R u96 Z1643 96),Z6422,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2468 48),Z7323,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3758⟩⟩,⟨⟨⟨Z178,Z4742,Z178,Z178⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z5397,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z1954,Z6784,Z1954,Z1954⟩,⟨(R (R u123 (R Z3050 u115 115) 123) u124 124),Z7522,(R (R u123 (R Z3050 u115 115) 123) u124 124),(R (R u123 (R Z3050 u115 115) 123) u124 124)⟩⟩,⟨⟨Z359,Z4943,Z359,Z359⟩,⟨(R u74 Z1339 74),Z5816,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R (R Z2159 u10 10) u58 58),Z6937,(R (R Z2159 u10 10) u58 58),(R (R Z2159 u10 10) u58 58)⟩,⟨Z3333,(R Z7729 u119 119),Z3333,Z3333⟩⟩,⟨⟨Z557,Z5058,Z557,Z557⟩,⟨Z1511,Z6240,Z1511,Z1511⟩,⟨Z2346,Z7094,Z2346,Z2346⟩,Z3564⟩,⟨⟨Z742,Z5217,Z742,Z742⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6538,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2487 112),(R Z7366 u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z883,Z5270,Z883,Z883⟩,⟨(R Z1787 u33 33),Z6598,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2749,Z7413,Z2749,Z2749⟩⟩,⟨⟨Z258,Z4840,Z258,Z258⟩,⟨Z1147,Z5544,Z1147,Z1147⟩,⟨Z1997,(R Z6814 u119 119),Z1997,Z1997⟩,⟨(R Z3153 u121 121),Z7579,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R u65 Z446 65),Z4973,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u123 Z1390 123),Z5990,(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨(R u123 Z2229 123),(R Z6967 u119 119),(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨Z3424,(R Z7787 u119 119),Z3424,Z3424⟩⟩,⟨⟨Z632,Z5105,Z632,Z632⟩,⟨(R u96 Z1558 96),Z6330,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2388 112),Z7138,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4124,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5306,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u116 Z1858 116),(R Z6676 u119 119),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2782 u114 114),(R Z7449 u119 119),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R Z295 u69 69),Z4910,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1232 96),Z5653,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2045 48),Z6856,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3234 u59 59),Z7604,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨(R u74 Z502 74),(R Z4999 u124 124),(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u32 Z1419 32),Z6058,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2275 112),(R Z7012 u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3452⟩,⟨⟨Z660,Z5152,Z660,Z660⟩,⟨(R u96 Z1602 96),(R Z6386 u119 119),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2432 112),Z7297,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3701⟩⟩,⟨⟨⟨Z147,Z4536,Z147,Z147⟩,⟨(R u116 Z1030 116),Z5363,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1922 u69 69),Z6743,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u116 Z2879 116),Z7491,(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z321,Z4931,Z321,Z321⟩,⟨Z1283,(R Z5776 u124 124),Z1283,Z1283⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6894,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3318,Z7698,Z3318,Z3318⟩⟩,⟨⟨Z522,Z5030,Z522,Z522⟩,⟨Z1485,Z6126,Z1485,Z1485⟩,⟨Z2319,Z7072,Z2319,Z2319⟩,Z3527⟩,⟨⟨Z705,Z5196,Z705,Z705⟩,⟨(R u96 Z1647 96),(R Z6436 u119 119),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2474 112),Z7344,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3762⟩⟩,⟨⟨⟨Z185,Z4757,Z185,Z185⟩,⟨(R Z1116 u21 21),Z5455,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1960,(R Z6789 u119 119),Z1960,Z1960⟩,⟨(R (R Z3075 u58 58) u59 59),Z7530,(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨Z378,Z4947,Z378,Z378⟩,⟨(R u122 (R u74 Z1343 74) 122),Z5834,(R u122 (R u74 Z1343 74) 122),(R u122 (R u74 Z1343 74) 122)⟩,⟨(R u122 Z2170 122),(R Z6942 u119 119),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨Z3341,(R Z7737 u119 119),Z3341,Z3341⟩⟩,⟨⟨(R Z564 u67 67),Z5065,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1520 32),Z6258,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2350 48),Z7099,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3589⟩,⟨⟨Z764,Z5230,Z764,Z764⟩,⟨Z1712,Z6552,Z1712,Z1712⟩,⟨(R u51 (R u49 Z2588 49) 51),(R Z7373 u119 119),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3886,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z907 u17 17) u50 50),Z5275,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6612,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R (R Z2756 u50 50) u53 53),Z7418,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z263,Z4854,Z263,Z263⟩,⟨(R u85 Z1175 85),Z5551,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2016,Z6832,Z2016,Z2016⟩,⟨Z3158,(R Z7584 u119 119),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z452 65),Z4978,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1397,Z6010,Z1397,Z1397⟩,⟨(R u123 Z2235 123),(R Z6988 u119 119),(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3433,(R Z7799 u119 119),Z3433,Z3433⟩⟩,⟨⟨(R Z639 u9 9),Z5129,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1572,Z6348,Z1572,Z1572⟩,⟨(R u48 Z2402 48),Z7145,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4212,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z992,Z5319,Z992,Z992⟩,⟨Z1866,Z6717,Z1866,Z1866⟩,⟨(R u51 Z2793 51),Z7456,(R u51 Z2793 51),(R u51 Z2793 51)⟩⟩,⟨⟨Z299,Z4915,Z299,Z299⟩,⟨(R u96 Z1241 96),Z5720,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2061 112),Z6864,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u123 Z3250 123),Z7611,(R u123 Z3250 123),(R u123 Z3250 123)⟩⟩,⟨⟨(R u74 Z506 74),Z5006,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u32 Z1431 32),Z6070,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2295,Z7021,Z2295,Z2295⟩,Z3458⟩,⟨⟨(R Z669 u69 69),Z5164,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1606 96),Z6406,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2436 112),Z7302,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3708⟩⟩,⟨⟨⟨Z152,Z4644,Z152,Z152⟩,⟨Z1036,Z5375,Z1036,Z1036⟩,⟨Z1929,Z6765,Z1929,Z1929⟩,⟨(R (R u122 (R (R Z2994 u114 114) u121 121) 122) u124 124),(R Z7497 u119 119),(R (R u122 (R (R Z2994 u114 114) u121 121) 122) u124 124),(R (R u122 (R (R Z2994 u114 114) u121 121) 122) u124 124)⟩⟩,⟨⟨Z346,Z4935,Z346,Z346⟩,⟨(R (R Z1305 u81 81) u121 121),Z5805,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨Z2131,Z6923,Z2131,Z2131⟩,⟨Z3322,Z7705,Z3322,Z3322⟩⟩,⟨⟨(R Z533 u9 9),Z5035,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u85 Z1500 85),Z6136,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2338,Z7077,Z2338,Z2338⟩,Z3533⟩,⟨⟨Z721,Z5200,Z721,Z721⟩,⟨(R u96 Z1651 96),Z6498,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2478 112),(R Z7349 u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3813⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4769,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u85 Z1124 85),Z5476,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1972,Z6797,Z1972,Z1972⟩,⟨Z3108,(R Z7535 u119 119),Z3108,Z3108⟩⟩,⟨⟨Z385,Z4952,Z385,Z385⟩,⟨(R u74 Z1350 74),(R Z5870 u124 124),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u122 (R u74 Z2178 74) 122),Z6950,(R u122 (R u74 Z2178 74) 122),(R u122 (R u74 Z2178 74) 122)⟩,⟨Z3375,Z7747,Z3375,Z3375⟩⟩,⟨⟨(R u74 Z593 74),(R Z5070 u124 124),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1530 32),Z6290,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2360 48),Z7106,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3616⟩,⟨⟨Z773,Z5249,Z773,Z773⟩,⟨(R (R Z1736 u33 33) u50 50),Z6568,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R (R u116 (R (R Z2676 u114 114) u115 115) 116) u124 124),(R Z7388 u119 119),(R (R u116 (R (R Z2676 u114 114) u115 115) 116) u124 124),(R (R u116 (R (R Z2676 u114 114) u115 115) 116) u124 124)⟩,Z3867⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4032,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z932 u81 81) u114 114),Z5283,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1822,Z6628,Z1822,Z1822⟩,⟨Z2764,Z7436,Z2764,Z2764⟩⟩,⟨⟨Z269,Z4874,Z269,Z269⟩,⟨(R u85 Z1186 85),Z5561,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2025,Z6840,Z2025,Z2025⟩,⟨(R Z3184 u58 58),Z7590,(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨(R u74 Z491 74),Z4985,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u123 Z1402 123),Z6038,(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨(R u48 Z2247 48),Z6994,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3439,(R Z7814 u119 119),Z3439,Z3439⟩⟩,⟨⟨(R Z644 u9 9),Z5139,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1577 32),Z6362,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2406 48),Z7153,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4260,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u116 Z1019 116),Z5334,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1893 u33 33),Z6723,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u51 Z2804 51),Z7463,(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨Z304,Z4923,Z304,Z304⟩,⟨(R u96 Z1247 96),Z5730,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2070 112),Z6877,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7623 u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u74 Z510 74),Z5015,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u96 Z1445 96),Z6084,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2308,Z7055,Z2308,Z2308⟩,Z3491⟩,⟨⟨Z681,Z5183,Z681,Z681⟩,⟨(R u32 Z1632 32),Z6415,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2461 48),Z7312,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3724⟩⟩,⟨⟨⟨Z159,Z4708,Z159,Z159⟩,⟨(R u85 Z1083 85),Z5380,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1937,(R Z6775 u119 119),Z1937,Z1937⟩,⟨(R u123 Z3044 123),Z7514,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨(R Z351 u67 67),Z4939,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1312,Z5812,Z1312,Z1312⟩,⟨Z2136,Z6932,Z2136,Z2136⟩,⟨Z3326,Z7713,Z3326,Z3326⟩⟩,⟨⟨Z541,Z5046,Z541,Z541⟩,⟨(R u85 Z1506 85),Z6152,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2342,Z7086,Z2342,Z2342⟩,Z3559⟩,⟨⟨Z737,(R Z5205 u124 124),Z737,Z737⟩,⟨(R u96 Z1655 96),Z6516,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2482 112),(R Z7358 u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4778,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u85 Z1128 85),Z5499,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1976,(R Z6802 u119 119),Z1976,Z1976⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7542 u119 119),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z403,Z4960,Z403,Z403⟩,⟨Z1360,Z5951,Z1360,Z1360⟩,⟨(R u122 (R u74 Z2182 74) 122),(R Z6955 u119 119),(R u122 (R u74 Z2182 74) 122),(R u122 (R u74 Z2182 74) 122)⟩,⟨Z3384,(R Z7765 u119 119),Z3384,Z3384⟩⟩,⟨⟨(R u74 Z607 74),Z5078,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u32 Z1534 32),Z6298,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2364 48),Z7123,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3620⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5262,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1761 u114 114),Z6572,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u113 Z2712 113),Z7400,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3871⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3877,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u112 (R u96 Z819 96) 112),Z5267,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u51 Z1773 51),(R Z6586 u119 119),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u113 (R u85 Z2726 85) 113),Z7406,(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨(R u1 Z212 1),Z4821,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1138,Z5541,Z1138,Z1138⟩,⟨Z1992,Z6810,Z1992,Z1992⟩,⟨Z3145,(R Z7557 u119 119),Z3145,Z3145⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4970,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1377,Z5974,Z1377,Z1377⟩,⟨(R Z2210 u59 59),Z6963,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3397,Z7777,Z3397,Z3397⟩⟩,⟨⟨Z626,Z5097,Z626,Z626⟩,⟨(R u96 Z1549 96),Z6318,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2385 112),Z7132,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4084,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z957 u17 17),Z5303,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u116 Z1852 116),(R Z6640 u119 119),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2776,Z7444,Z2776,Z2776⟩⟩,⟨⟨Z292,Z4904,Z292,Z292⟩,⟨(R u32 Z1218 32),Z5611,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2035 48),Z6851,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3211,Z7598,Z3211,Z3211⟩⟩,⟨⟨(R u74 Z499 74),Z4995,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1407,Z6047,Z1407,Z1407⟩,⟨(R u48 Z2261 48),(R Z7005 u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3447⟩,⟨⟨Z654,Z5146,Z654,Z654⟩,⟨(R u96 Z1599 96),Z6382,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2429 112),(R Z7169 u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4384,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u116 Z1025 116),Z5356,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1905,Z6739,Z1905,Z1905⟩,⟨Z2864,Z7482,Z2864,Z2864⟩⟩,⟨⟨Z309,Z4928,Z309,Z309⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5746,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2083,Z6891,Z2083,Z2083⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7692,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z519,Z5024,Z519,Z519⟩,⟨Z1466,Z6110,Z1466,Z1466⟩,⟨Z2314,(R Z7064 u119 119),Z2314,Z2314⟩,Z3500⟩,⟨⟨(R Z697 u10 10),Z5193,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1644 96),Z6430,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2471 48),Z7324,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3759⟩⟩,⟨⟨⟨Z179,Z4745,Z179,Z179⟩,⟨Z1095,Z5403,Z1095,Z1095⟩,⟨Z1956,Z6785,Z1956,Z1956⟩,⟨(R u123 (R (R Z3051 u115 115) u121 121) 123),Z7524,(R u123 (R (R Z3051 u115 115) u121 121) 123),(R u123 (R (R Z3051 u115 115) u121 121) 123)⟩⟩,⟨⟨Z360,Z4944,Z360,Z360⟩,⟨(R u122 Z1340 122),Z5828,(R u122 Z1340 122),(R u122 Z1340 122)⟩,⟨(R (R Z2161 u10 10) u58 58),Z6938,(R (R Z2161 u10 10) u58 58),(R (R Z2161 u10 10) u58 58)⟩,⟨Z3335,Z7733,Z3335,Z3335⟩⟩,⟨⟨(R Z559 u67 67),Z5062,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u85 Z1512 85),Z6242,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2347,Z7096,Z2347,Z2347⟩,Z3566⟩,⟨⟨Z748,Z5223,Z748,Z748⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6542,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),Z7369,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z894,Z5271,Z894,Z894⟩,⟨Z1796,Z6600,Z1796,Z1796⟩,⟨Z2750,Z7414,Z2750,Z2750⟩⟩,⟨⟨Z260,Z4843,Z260,Z260⟩,⟨Z1148,Z5545,Z1148,Z1148⟩,⟨Z1998,Z6817,Z1998,Z1998⟩,⟨(R Z3154 u121 121),Z7580,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4974,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,Z5994,Z1394,Z1394⟩,⟨(R u123 Z2231 123),Z6970,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨Z3425,Z7790,Z3425,Z3425⟩⟩,⟨⟨Z633,Z5110,Z633,Z633⟩,⟨(R u96 Z1559 96),Z6332,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2389 112),Z7140,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3661⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4148,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5309,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u116 Z1860 116),Z6688,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2783 u114 114),Z7452,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨(R Z296 u69 69),Z4911,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1235 96),(R Z5669 u124 124),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2048 48),Z6858,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3235,Z7605,Z3235,Z3235⟩⟩,⟨⟨(R u74 Z503 74),Z5001,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u32 Z1420 32),Z6062,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2279 112),Z7015,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3454⟩,⟨⟨(R Z665 u69 69),Z5157,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1603 96),(R Z6388 u119 119),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2433 112),Z7298,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3703⟩⟩,⟨⟨⟨Z148,Z4604,Z148,Z148⟩,⟨(R u116 Z1031 116),Z5365,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1923 u69 69),(R Z6744 u119 119),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R Z2890 u119 119),Z7492,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z322,Z4932,Z322,Z322⟩,⟨Z1292,Z5785,Z1292,Z1292⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6897 u119 119),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3319,Z7700,Z3319,Z3319⟩⟩,⟨⟨Z529,Z5031,Z529,Z529⟩,⟨(R Z1488 u21 21),Z6130,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2331,Z7073,Z2331,Z2331⟩,Z3528⟩,⟨⟨Z706,Z5197,Z706,Z706⟩,⟨(R u96 Z1648 96),Z6446,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2475 112),Z7345,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3763⟩⟩,⟨⟨⟨Z186,Z4758,Z186,Z186⟩,⟨(R Z1119 u21 21),Z5459,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1968,Z6793,Z1968,Z1968⟩,⟨(R (R Z3077 u52 52) u59 59),Z7531,(R (R Z3077 u52 52) u59 59),(R (R Z3077 u52 52) u59 59)⟩⟩,⟨⟨Z380,(R Z4949 u124 124),Z380,Z380⟩,⟨(R u74 Z1347 74),Z5849,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u74 Z2171 74),Z6946,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3352,Z7740,Z3352,Z3352⟩⟩,⟨⟨(R Z588 u10 10),Z5067,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1521 32),Z6262,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2351 48),Z7100,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3613⟩,⟨⟨Z765,Z5237,Z765,Z765⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6554 u119 119),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7378,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3996,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z908 u17 17) u50 50),Z5277,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6614 u119 119),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7419 u119 119),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z265,Z4859,Z265,Z265⟩,⟨(R u85 Z1177 85),Z5554,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2018,Z6834,Z2018,Z2018⟩,⟨Z3166,Z7587,Z3166,Z3166⟩⟩,⟨⟨(R u74 Z486 74),Z4979,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1398,Z6012,Z1398,Z1398⟩,⟨Z2237,Z6991,Z2237,Z2237⟩,⟨Z3434,Z7802,Z3434,Z3434⟩⟩,⟨⟨(R Z640 u9 9),Z5132,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1573 32),Z6350,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2403 48),Z7147,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4216,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1016,Z5328,Z1016,Z1016⟩,⟨Z1871,Z6718,Z1871,Z1871⟩,⟨(R u51 Z2794 51),(R Z7457 u119 119),(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z300,Z4916,Z300,Z300⟩,⟨(R u96 Z1242 96),Z5723,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2064 112),(R Z6865 u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u123 Z3256 123),Z7613,(R u123 Z3256 123),(R u123 Z3256 123)⟩⟩,⟨⟨(R u74 Z507 74),Z5007,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u32 Z1432 32),Z6074,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2302,(R Z7027 u119 119),Z2302,Z2302⟩,Z3467⟩,⟨⟨(R Z670 u69 69),Z5167,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1607 96),Z6410,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2437 112),(R Z7303 u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3710⟩⟩,⟨⟨⟨Z153,Z4648,Z153,Z153⟩,⟨(R u85 Z1070 85),Z5376,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1930,Z6766,Z1930,Z1930⟩,⟨(R (R u122 (R (R Z2996 u114 114) u121 121) 122) u124 124),Z7500,(R (R u122 (R (R Z2996 u114 114) u121 121) 122) u124 124),(R (R u122 (R (R Z2996 u114 114) u121 121) 122) u124 124)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4936,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R (R Z1306 u81 81) u121 121),Z5807,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R Z2133 u121 121),Z6925,(R Z2133 u121 121),(R Z2133 u121 121)⟩,⟨Z3323,Z7707,Z3323,Z3323⟩⟩,⟨⟨(R Z534 u9 9),Z5036,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u85 Z1501 85),Z6138,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2339,(R Z7078 u119 119),Z2339,Z2339⟩,Z3553⟩,⟨⟨Z724,Z5201,Z724,Z724⟩,⟨(R u96 Z1652 96),Z6502,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2479 112),Z7353,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3816⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4773,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u85 Z1125 85),Z5479,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1973,Z6798,Z1973,Z1973⟩,⟨Z3109,Z7538,Z3109,Z3109⟩⟩,⟨⟨Z391,Z4956,Z391,Z391⟩,⟨(R u122 Z1351 122),Z5871,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u122 Z2179 122),Z6951,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3378,Z7749,Z3378,Z3378⟩⟩,⟨⟨(R u74 Z594 74),Z5071,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u32 Z1531 32),Z6292,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2361 48),Z7119,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3617⟩,⟨⟨Z774,Z5258,Z774,Z774⟩,⟨(R (R Z1737 u33 33) u50 50),Z6569,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),Z7391,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4056,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z933 u81 81) u114 114),Z5284,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1846,Z6634,Z1846,Z1846⟩,⟨Z2768,Z7437,Z2768,Z2768⟩⟩,⟨⟨Z270,Z4875,Z270,Z270⟩,⟨(R u85 Z1188 85),Z5562,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2026 u119 119),Z6841,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u122 Z3189 122),Z7592,(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩,⟨⟨(R u74 Z492 74),Z4991,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1403,Z6042,Z1403,Z1403⟩,⟨(R u48 Z2248 48),(R Z6997 u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3441,(R Z7823 u119 119),Z3441,Z3441⟩⟩,⟨⟨Z647,Z5141,Z647,Z647⟩,⟨(R u32 Z1578 32),Z6364,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2407 48),(R Z7154 u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4284,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1021,Z5342,Z1021,Z1021⟩,⟨(R (R Z1894 u33 33) u53 53),Z6724,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u51 Z2805 51),(R Z7464 u119 119),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z305,Z4924,Z305,Z305⟩,⟨Z1254,Z5731,Z1254,Z1254⟩,⟨(R u112 Z2071 112),(R Z6880 u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7626,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u74 Z511 74),(R Z5018 u124 124),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u96 Z1450 96),(R Z6086 u119 119),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2310,Z7058,Z2310,Z2310⟩,Z3493⟩,⟨⟨(R Z692 u10 10),(R Z5184 u124 124),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1633 32),Z6416,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2462 48),Z7313,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3733⟩⟩,⟨⟨⟨Z160,Z4720,Z160,Z160⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5389,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1943,Z6779,Z1943,Z1943⟩,⟨(R (R u123 (R (R Z3046 u115 115) u121 121) 123) u124 124),Z7515,(R (R u123 (R (R Z3046 u115 115) u121 121) 123) u124 124),(R (R u123 (R (R Z3046 u115 115) u121 121) 123) u124 124)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4940,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R Z1328 u10 10),Z5813,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2138,Z6933,Z2138,Z2138⟩,⟨Z3327,(R Z7714 u119 119),Z3327,Z3327⟩⟩,⟨⟨Z542,Z5053,Z542,Z542⟩,⟨(R u85 Z1507 85),Z6166,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2343,Z7087,Z2343,Z2343⟩,Z3560⟩,⟨⟨Z739,Z5211,Z739,Z739⟩,⟨(R u96 Z1656 96),(R Z6518 u119 119),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2483 112),Z7362,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4779,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u85 Z1129 85),Z5501,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1977,Z6805,Z1977,Z1977⟩,⟨(R (R Z3127 u53 53) u57 57),Z7545,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z404,Z4966,Z404,Z404⟩,⟨Z1363,Z5954,Z1363,Z1363⟩,⟨Z2189,Z6958,Z2189,Z2189⟩,⟨Z3385,Z7769,Z3385,Z3385⟩⟩,⟨⟨Z616,Z5080,Z616,Z616⟩,⟨(R u32 Z1535 32),Z6306,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2375 112),(R Z7124 u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3632⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5263,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1762 u114 114),Z6574,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u113 Z2713 113),Z7401,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3872⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3878,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u112 (R u96 Z822 96) 112),Z5268,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u51 Z1775 51),(R Z6587 u119 119),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨Z2734,(R Z7407 u119 119),Z2734,Z2734⟩⟩,⟨⟨Z247,Z4828,Z247,Z247⟩,⟨Z1140,Z5542,Z1140,Z1140⟩,⟨Z1993,Z6811,Z1993,Z1993⟩,⟨Z3146,(R Z7563 u119 119),Z3146,Z3146⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4971,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1385 u59 59),Z5978,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R Z2214 u59 59),Z6964,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3399,(R Z7778 u119 119),Z3399,Z3399⟩⟩,⟨⟨Z627,Z5100,Z627,Z627⟩,⟨(R u96 Z1556 96),Z6322,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2386 112),(R Z7133 u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3641⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4092,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z967,(R Z5304 u124 124),Z967,Z967⟩,⟨(R u116 Z1854 116),Z6650,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2780,Z7445,Z2780,Z2780⟩⟩,⟨⟨Z293,Z4905,Z293,Z293⟩,⟨(R u32 Z1221 32),Z5624,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2039 48),(R Z6852 u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3225,Z7600,Z3225,Z3225⟩⟩,⟨⟨(R u74 Z500 74),Z4996,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1413,Z6048,Z1413,Z1413⟩,⟨(R u112 Z2269 112),Z7008,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3449⟩,⟨⟨Z656,Z5147,Z656,Z656⟩,⟨(R u96 Z1600 96),Z6383,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2430 112),Z7293,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3697⟩⟩,⟨⟨⟨Z141,Z4440,Z141,Z141⟩,⟨(R u116 Z1028 116),Z5358,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1919 u69 69),Z6740,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2865 u52 52),(R Z7485 u119 119),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z310,Z4929,Z310,Z310⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5749,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2084,Z6892,Z2084,Z2084⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7693 u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z520,Z5028,Z520,Z520⟩,⟨Z1472,Z6114,Z1472,Z1472⟩,⟨Z2315,Z7068,Z2315,Z2315⟩,Z3503⟩,⟨⟨(R u74 Z702 74),Z5194,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1645 96),Z6432,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2472 112),Z7325,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3760⟩⟩,⟨⟨⟨Z180,Z4751,Z180,Z180⟩,⟨Z1108,(R Z5405 u124 124),Z1108,Z1108⟩,⟨Z1957,Z6786,Z1957,Z1957⟩,⟨(R (R (R Z3073 u52 52) u58 58) u59 59),Z7526,(R (R (R Z3073 u52 52) u58 58) u59 59),(R (R (R Z3073 u52 52) u58 58) u59 59)⟩⟩,⟨⟨Z372,Z4945,Z372,Z372⟩,⟨(R u74 Z1341 74),Z5830,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R (R Z2162 u10 10) u58 58),Z6939,(R (R Z2162 u10 10) u58 58),(R (R Z2162 u10 10) u58 58)⟩,⟨Z3337,Z7734,Z3337,Z3337⟩⟩,⟨⟨(R Z560 u67 67),Z5063,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1515,Z6250,Z1515,Z1515⟩,⟨Z2348,Z7097,Z2348,Z2348⟩,Z3569⟩,⟨⟨Z761,Z5225,Z761,Z761⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6544,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u121 121),Z7370,(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u121 121),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u121 121)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z3882,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨(R (R Z905 u17 17) u50 50),Z5272,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R Z1812 u115 115),Z6602,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z2754,Z7415,Z2754,Z2754⟩⟩,⟨⟨Z261,Z4849,Z261,Z261⟩,⟨Z1165,Z5546,Z1165,Z1165⟩,⟨Z2007,Z6829,Z2007,Z2007⟩,⟨(R Z3156 u121 121),Z7581,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4976 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u123 Z1395 123),Z5998,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u123 Z2232 123),Z6982,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3427,(R Z7793 u119 119),Z3427,Z3427⟩⟩,⟨⟨Z634,Z5122,Z634,Z634⟩,⟨(R u96 Z1560 96),(R Z6334 u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2390 112),(R Z7141 u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3663⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4172,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5312,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u116 Z1863 116),Z6713,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R Z2785 u114 114),Z7453,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R Z297 u69 69),Z4912,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1236 96),Z5693,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2050 48),(R Z6859 u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3236 u59 59),Z7607,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨(R u74 Z504 74),Z5002,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1426 32),Z6064,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2281 112),Z7017,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3455⟩,⟨⟨(R Z666 u69 69),Z5160,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1604 96),Z6398,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2434 112),Z7299,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3704⟩⟩,⟨⟨⟨Z149,Z4620,Z149,Z149⟩,⟨(R u116 Z1034 116),Z5373,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1924,Z6747,Z1924,Z1924⟩,⟨(R u122 Z2991 122),Z7493,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z326,Z4933,Z326,Z326⟩,⟨(R Z1301 u81 81),Z5791,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6918,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3320,(R Z7701 u119 119),Z3320,Z3320⟩⟩,⟨⟨Z531,(R Z5033 u124 124),Z531,Z531⟩,⟨(R Z1490 u21 21),Z6132,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2334,Z7074,Z2334,Z2334⟩,Z3530⟩,⟨⟨(R u74 Z714 74),Z5198,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1649 96),Z6494,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2476 112),Z7346,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3764⟩⟩,⟨⟨⟨Z187,Z4759,Z187,Z187⟩,⟨Z1121,Z5464,Z1121,Z1121⟩,⟨Z1969,Z6795,Z1969,Z1969⟩,⟨(R (R Z3078 u52 52) u58 58),Z7532,(R (R Z3078 u52 52) u58 58),(R (R Z3078 u52 52) u58 58)⟩⟩,⟨⟨Z382,Z4950,Z382,Z382⟩,⟨(R u122 Z1348 122),Z5864,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u122 (R u74 Z2172 74) 122),Z6948,(R u122 (R u74 Z2172 74) 122),(R u122 (R u74 Z2172 74) 122)⟩,⟨Z3359,Z7741,Z3359,Z3359⟩⟩,⟨⟨Z590,Z5068,Z590,Z590⟩,⟨(R u32 Z1522 32),Z6266,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2352 48),Z7102,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3614⟩,⟨⟨Z771,Z5242,Z771,Z771⟩,⟨(R Z1734 u33 33),(R Z6556 u119 119),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u116 Z2673 116),(R Z7379 u119 119),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3865⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4016,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z920,Z5279,Z920,Z920⟩,⟨Z1818,(R Z6616 u119 119),Z1818,Z1818⟩,⟨(R Z2758 u53 53),Z7422,(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨Z267,Z4868,Z267,Z267⟩,⟨Z1180,Z5557,Z1180,Z1180⟩,⟨Z2021,(R Z6835 u119 119),Z2021,Z2021⟩,⟨(R Z3181 u58 58),Z7588,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨(R u74 Z488 74),Z4981,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1400,(R Z6014 u119 119),Z1400,Z1400⟩,⟨Z2242,Z6992,Z2242,Z2242⟩,⟨Z3436,(R Z7808 u119 119),Z3436,Z3436⟩⟩,⟨⟨(R Z641 u9 9),Z5133,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u32 Z1575 32),Z6352,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2404 48),(R Z7148 u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4220,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1017,Z5330,Z1017,Z1017⟩,⟨Z1873,Z6721,Z1873,Z1873⟩,⟨Z2795,Z7460,Z2795,Z2795⟩⟩,⟨⟨Z302,Z4921,Z302,Z302⟩,⟨(R u96 Z1244 96),Z5724,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2065 112),Z6868,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3261 u119 119),(R Z7614 u119 119),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u74 Z508 74),Z5013,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u96 Z1440 96),Z6076,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2303,(R Z7033 u119 119),Z2303,Z2303⟩,Z3488⟩,⟨⟨Z671,Z5173,Z671,Z671⟩,⟨(R u96 Z1608 96),Z6413,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2456 48),Z7307,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3715⟩⟩,⟨⟨⟨Z154,Z4696,Z154,Z154⟩,⟨(R u85 Z1072 85),Z5377,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1931,Z6770,Z1931,Z1931⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),Z7512,(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4937,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1307,Z5809,Z1307,Z1307⟩,⟨(R Z2134 u121 121),(R Z6928 u119 119),(R Z2134 u121 121),(R Z2134 u121 121)⟩,⟨Z3324,(R Z7708 u119 119),Z3324,Z3324⟩⟩,⟨⟨(R Z536 u9 9),Z5042,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u85 Z1503 85),Z6142,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2340,Z7081,Z2340,Z2340⟩,Z3555⟩,⟨⟨Z735,Z5202,Z735,Z735⟩,⟨(R u96 Z1653 96),Z6506,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2480 112),Z7354,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3817⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4774,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u85 Z1126 85),Z5480,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1974,Z6799,Z1974,Z1974⟩,⟨Z3115,Z7539,Z3115,Z3115⟩⟩,⟨⟨Z392,Z4957,Z392,Z392⟩,⟨(R u122 (R u74 Z1352 74) 122),Z5879,(R u122 (R u74 Z1352 74) 122),(R u122 (R u74 Z1352 74) 122)⟩,⟨(R u74 Z2180 74),Z6952,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3380,(R Z7750 u119 119),Z3380,Z3380⟩⟩,⟨⟨Z599,Z5072,Z599,Z599⟩,⟨(R u32 Z1532 32),Z6294,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2362 48),Z7120,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3618⟩,⟨⟨Z775,Z5259,Z775,Z775⟩,⟨Z1749,Z6570,Z1749,Z1749⟩,⟨(R (R u116 (R (R Z2678 u114 114) u115 115) 116) u124 124),(R Z7394 u119 119),(R (R u116 (R (R Z2678 u114 114) u115 115) 116) u124 124),(R (R u116 (R (R Z2678 u114 114) u115 115) 116) u124 124)⟩,Z3869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4060,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z934 u81 81) u114 114),Z5287,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u116 Z1847 116),Z6636,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2769,Z7439,Z2769,Z2769⟩⟩,⟨⟨Z272,Z4878,Z272,Z272⟩,⟨Z1191,Z5583,Z1191,Z1191⟩,⟨(R Z2027 u119 119),(R Z6844 u119 119),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u122 Z3191 122),(R Z7593 u119 119),(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨(R u74 Z495 74),Z4992,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u123 Z1404 123),Z6043,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u48 Z2254 48),Z7001,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3443,Z7826,Z3443,Z3443⟩⟩,⟨⟨Z648,Z5143,Z648,Z648⟩,⟨(R u32 Z1579 32),Z6366,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2409 48),Z7157,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4296,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u116 Z1022 116),Z5344,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6727 u119 119),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u51 Z2806 51),Z7469,(R u51 Z2806 51),(R u51 Z2806 51)⟩⟩,⟨⟨Z306,Z4925,Z306,Z306⟩,⟨Z1255,Z5743,Z1255,Z1255⟩,⟨(R u112 Z2073 112),Z6886,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7629 u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z512,Z5019,Z512,Z512⟩,⟨(R u96 Z1451 96),Z6098,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2311,Z7059,Z2311,Z2311⟩,Z3495⟩,⟨⟨(R Z693 u10 10),Z5185,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u32 Z1635 32),Z6418,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2463 48),(R Z7316 u119 119),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3735⟩⟩,⟨⟨⟨Z164,Z4732,Z164,Z164⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z5390,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨Z1946,Z6780,Z1946,Z1946⟩,⟨(R (R u123 (R (R Z3047 u115 115) u121 121) 123) u124 124),Z7517,(R (R u123 (R (R Z3047 u115 115) u121 121) 123) u124 124),(R (R u123 (R (R Z3047 u115 115) u121 121) 123) u124 124)⟩⟩,⟨⟨Z353,Z4941,Z353,Z353⟩,⟨(R (R Z1333 u10 10) u58 58),(R Z5814 u124 124),(R (R Z1333 u10 10) u58 58),(R (R Z1333 u10 10) u58 58)⟩,⟨Z2141,Z6935,Z2141,Z2141⟩,⟨Z3328,Z7717,Z3328,Z3328⟩⟩,⟨⟨Z544,(R Z5055 u124 124),Z544,Z544⟩,⟨(R u85 Z1509 85),Z6234,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨Z2344,Z7088,Z2344,Z2344⟩,Z3561⟩,⟨⟨Z740,Z5212,Z740,Z740⟩,⟨(R u96 Z1657 96),Z6530,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2484 112),Z7363,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4789,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u85 Z1130 85),Z5505,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1981,Z6807,Z1981,Z1981⟩,⟨(R (R Z3130 u53 53) u57 57),Z7547,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z405,Z4967,Z405,Z405⟩,⟨Z1368,Z5958,Z1368,Z1368⟩,⟨Z2193,Z6960,Z2193,Z2193⟩,⟨Z3392,Z7771,Z3392,Z3392⟩⟩,⟨⟨Z618,Z5083,Z618,Z618⟩,⟨(R u96 Z1546 96),Z6310,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2376 112),Z7128,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3633⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5264,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1763 u114 114),Z6576,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u113 (R u85 Z2714 85) 113),Z7402,(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31837 ok31837)
