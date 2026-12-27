import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s26007 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1135024762163740739) (lf 90117) (lf 90117)) (node (lf 3825655849) (lf 97867339808782) (lf 3825655849) (lf 3825655849)) (node (lf 8389369933) (lf 137447141654542) (lf 8389369933) (lf 8389369933)) (lf 3211529)) (node (node (lf 82209907429036952849072140) (lf 9371765730346996776988) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 17114325179) (lf 17247879206) (lf 17114325179) (lf 17114325179)) (node (lf 66528037642281) (lf 9076599815166644076580) (lf 66528037642281) (lf 66528037642281)) (lf 3473729)) (node (node (lf 270367) (lf 9150485876150976970798) (lf 270367) (lf 270367)) (node (lf 6241755149) (lf 945832893064790028) (lf 6241755149) (lf 6241755149)) (node (lf 16577880243) (lf 1044932977064722482) (lf 16577880243) (lf 16577880243)) (lf 3211639)) (node (node (lf 11142328850567662002214) (lf 9372062992111659581512) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16443482325) (lf 9224470992137856385036) (lf 16443482325) (lf 16443482325)) (node (lf 13946306041455445884986) (lf 1126027458379628648) (lf 13946306041455445884986) (lf 13946306041455445884986)) (lf 981879282806915107))) (node (node (node (lf 4899282969) (lf 5829855753602429288464) (lf 4899282969) (lf 4899282969)) (node (lf 16711622825) (lf 141304022384654) (lf 16711622825) (lf 16711622825)) (node (lf 8523604055) (lf 1044919782924927002) (lf 8523604055) (lf 8523604055)) (lf 3424537)) (node (node (lf 12282224793) (lf 9371873817837565493278) (lf 12282224793) (lf 12282224793)) (node (lf 1548465) (lf 1157560356110778418) (lf 1548465) (lf 1548465)) (node (lf 9150666052578913616040) (lf 9076743930354720194596) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3490127)) (node (node (lf 10773132748219717271556) (lf 9372026949020989390894) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 100949364644900102929432590) (lf 9224065668171392303116) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9298276040563618382004) (lf 9224416969833048768562) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 3391869)) (node (node (lf 11879653521) (lf 9371927887421373104206) (lf 11879653521) (lf 11879653521)) (node (lf 1777753) (lf 909817289648668686) (lf 1777753) (lf 1777753)) (lf 8389566525) (lf 1135002771931029550))) (node (node (node (lf 42334217707533) (lf 9150296708473952649232) (lf 42334217707533) (lf 42334217707533)) (node (lf 16845856923) (lf 1107974029354909722) (lf 16845856923) (lf 16845856923)) (node (lf 106390194915959185433296928) (lf 1107970178647900186) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3309861)) (node (node (lf 50029859676187) (lf 8855337967672552390696) (lf 50029859676187) (lf 50029859676187)) (node (lf 15369674957) (lf 1157552661139882058) (lf 15369674957) (lf 15369674957)) (node (lf 1639371844128178220) (lf 1107983372787269670) (lf 1639371844128178220) (lf 1639371844128178220)) (lf 3375457)) (node (node (lf 57727112241189) (lf 9150512902146787754038) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027432137) (lf 1098955282677284876) (lf 14027432137) (lf 14027432137)) (node (lf 140204310192311) (lf 1108000964973576262) (lf 140204310192311) (lf 140204310192311)) (lf 981863889644314640)) (node (node (lf 133053390700723) (lf 9150666044325327929434) (lf 133053390700723) (lf 133053390700723)) (node (lf 14564270233) (lf 97861232902158) (lf 14564270233) (lf 14564270233)) (lf 1153061709118619870) (lf 1135007169977540662))) (node (node (node (lf 25840603766799) (lf 7600959357463881646096) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685058205) (lf 1125990077601628196) (lf 12685058205) (lf 12685058205)) (node (lf 876579) (lf 9224470999834437779482) (lf 876579) (lf 876579)) (lf 3162419)) (node (node (lf 85837127663781805736280076) (lf 9372026945722454507560) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127557846040777) (lf 1157560359734657128) (lf 127557846040777) (lf 127557846040777)) (node (lf 1974385) (lf 115456103563302) (lf 1974385) (lf 1974385)) (lf 3178861)) (node (node (lf 1523884) (lf 9371864826031473524794) (lf 1523884) (lf 1523884)) (node (lf 133055538446547) (lf 909804097925365772) (lf 133055538446547) (lf 133055538446547)) (node (lf 136905775554793) (lf 9224317903835385970762) (lf 136905775554793) (lf 136905775554793)) (lf 1134993975838007326)) (node (node (lf 16443154597) (lf 909815644810723340) (lf 16443154597) (lf 16443154597)) (node (lf 122610245001371) (lf 1044946171204288526) (lf 122610245001371) (lf 122610245001371)) (lf 3219847) (lf 1135019264605519939)))) (node (node (node (node (lf 548875) (lf 1135026961187029027) (lf 548875) (lf 548875)) (node (lf 3825639449) (lf 111061479538702) (lf 3825639449) (lf 3825639449)) (node (lf 16980353243) (lf 738675005982015514) (lf 16980353243) (lf 16980353243)) (lf 3195149)) (node (node (lf 114361021759633) (lf 7379481342685233922078) (lf 114361021759633) (lf 114361021759633)) (node (lf 12819226783) (lf 137449758998566) (lf 12819226783) (lf 12819226783)) (node (lf 1621361844068098088) (lf 1044925280483328036) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3211591)) (node (node (lf 1319071) (lf 8855364992568851546158) (lf 1319071) (lf 1319071)) (node (lf 121509793849485) (lf 1107962482066046988) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007157) (lf 7748542335944778924082) (lf 2007157) (lf 2007157)) (lf 3309943)) (node (node (lf 7583703087) (lf 9372026965513663807564) (lf 7583703087) (lf 7583703087)) (node (lf 48934106587207) (lf 801725399422943246) (lf 48934106587207) (lf 48934106587207)) (lf 139105067032763) (lf 1135001672419213347))) (node (node (node (lf 1188989886728962052) (lf 5829873768000938803216) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 11585104751533025091634) (lf 141297579245594) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8523603999) (lf 1125984577425555482) (lf 8523603999) (lf 8523603999)) (lf 3277083)) (node (node (lf 14429905049) (lf 7895990182247599030312) (lf 14429905049) (lf 14429905049)) (node (lf 1515681) (lf 115459526115398) (lf 1515681) (lf 1515681)) (node (lf 8255299691) (lf 9076843009546522525732) (lf 8255299691) (lf 8255299691)) (lf 3227987)) (node (node (lf 125906229469349) (lf 9371765743541136310324) (lf 125906229469349) (lf 125906229469349)) (node (lf 14899871951) (lf 7748371178268217606156) (lf 14899871951) (lf 14899871951)) (node (lf 2023543) (lf 9076897060438632464434) (lf 2023543) (lf 2023543)) (lf 3473791)) (node (node (lf 32439284441139) (lf 9372062995410194464846) (lf 32439284441139) (lf 32439284441139)) (node (lf 8120901717) (lf 1098968476816801806) (lf 8120901717) (lf 8120901717)) (lf 9445872513900345000124) (lf 927840484519739427))) (node (node (node (lf 81000834017453136398098442) (lf 7379454313390888255504) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8389107771) (lf 801730904430362660) (lf 8389107771) (lf 8389107771)) (node (lf 2105567) (lf 909811794506760218) (lf 2105567) (lf 2105567)) (lf 3227943)) (node (node (lf 120407194837147) (lf 9371864816135868874792) (lf 120407194837147) (lf 120407194837147)) (node (lf 15302557896) (lf 1157562556744679498) (lf 15302557896) (lf 15302557896)) (node (lf 69826572574799) (lf 127550328717350) (lf 69826572574799) (lf 69826572574799)) (lf 3514795)) (node (node (lf 7046766629) (lf 8855401025763917086774) (lf 7046766629) (lf 7046766629)) (node (lf 16174948497) (lf 7748434228663000907788) (lf 16174948497) (lf 16174948497)) (node (lf 9372063017957968232630) (lf 1108013059601662022) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 756688304778575896)) (node (node (lf 93091568025198314593337380) (lf 9298276037806919712880) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 67626072694859) (lf 97863917256718) (lf 67626072694859) (lf 67626072694859)) (lf 2105473) (lf 927851479636181027))) (node (node (node (lf 43432789794827) (lf 9150512881256066826256) (lf 43432789794827) (lf 43432789794827)) (node (lf 16980091037) (lf 97865192325158) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 909817289648685092) (lf 1990887) (lf 1990887)) (lf 3309875)) (node (node (lf 14832345229) (lf 9371864818334892130348) (lf 14832345229) (lf 14832345229)) (node (lf 99740291233316286277107722) (lf 141303753916526) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584161841) (lf 127550731649062) (lf 7584161841) (lf 7584161841)) (lf 3309933)) (node (node (lf 11068316686594672459788) (lf 9371873833230728282170) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1531274456747122770) (lf 8560235083095773691916) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 9445854497302812229816) (lf 9224416983027188301898) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 900812289283219496)) (node (node (lf 65424767508519) (lf 88520082178060) (lf 65424767508519) (lf 65424767508519)) (node (lf 138003407855771) (lf 1126010965704917006) (lf 138003407855771) (lf 138003407855771)) (lf 3285391) (lf 981897974504865827)))) (node (node (node (node (lf 2483134469) (lf 1117024657037197379) (lf 2483134469) (lf 2483134469)) (node (lf 12416639157) (lf 127554154201102) (lf 12416639157) (lf 12416639157)) (node (lf 14832803997) (lf 738675008666370074) (lf 14832803997) (lf 14832803997)) (lf 3326221)) (node (node (lf 14295670937) (lf 9297942726354516951070) (lf 14295670937) (lf 14295670937)) (node (lf 516153) (lf 909824992068845618) (lf 516153) (lf 516153)) (node (lf 128108608430249) (lf 1125990074983956516) (lf 128108608430249) (lf 128108608430249)) (lf 3342663)) (node (node (lf 303139) (lf 9371900848231422787630) (lf 303139) (lf 303139)) (node (lf 1695823) (lf 6567734521552385032204) (lf 1695823) (lf 1695823)) (node (lf 68727329169461) (lf 9076707909254282559538) (lf 68727329169461) (lf 68727329169461)) (lf 3506553)) (node (node (lf 7583703057) (lf 8043744299713359953998) (lf 7583703057) (lf 7583703057)) (node (lf 12618104422856315822162) (lf 1044919782924828686) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 1144052860663513274) (lf 918829986596020270))) (node (node (node (lf 1812062219) (lf 6198817656675055681552) (lf 1812062219) (lf 1812062219)) (node (lf 12685107355) (lf 141297579507738) (lf 12685107355) (lf 12685107355)) (node (lf 14967070879) (lf 8560090975604278968346) (lf 14967070879) (lf 14967070879)) (lf 3359007)) (node (node (lf 1761463) (lf 7379517376979811090472) (lf 1761463) (lf 1761463)) (node (lf 2105505) (lf 10805428294) (lf 2105505) (lf 2105505)) (node (lf 7584178253) (lf 1125990074984284196) (lf 7584178253) (lf 7584178253)) (lf 3391829)) (node (node (lf 125356406538405) (lf 8855337975369133785142) (lf 125356406538405) (lf 125356406538405)) (node (lf 5436448785) (lf 9076536751577721241612) (lf 5436448785) (lf 5436448785)) (node (lf 69826975031351) (lf 1044946171204288582) (lf 69826975031351) (lf 69826975031351)) (lf 711647908310794256)) (node (node (lf 1378133375436873762) (lf 8855419057754612645974) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 14564384981) (lf 4697931790) (lf 14564384981) (lf 14564384981)) (lf 69827243729007) (lf 1144013269854871604))) (node (node (node (lf 112711552868493) (lf 7379481334988652527632) (lf 112711552868493) (lf 112711552868493)) (node (lf 4094009373) (lf 1157536165915082788) (lf 4094009373) (lf 4094009373)) (node (lf 1810593) (lf 8560235090792355086362) (lf 1810593) (lf 1810593)) (lf 3375405)) (node (node (lf 119857371906203) (lf 9371873823335123632168) (lf 119857371906203) (lf 119857371906203)) (node (lf 12027664488512367419458) (lf 141301337931858) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 69826438324271) (lf 137447141326886) (lf 69826438324271) (lf 69826438324271)) (lf 3228003)) (node (node (lf 1044936280432255140) (lf 9298140897932261146678) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1522263958689046594) (lf 9224173754562449391628) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 2039929) (lf 137447141654598) (lf 2039929) (lf 2039929)) (lf 783712101566103580)) (node (node (lf 12416622771) (lf 17247248398) (lf 12416622771) (lf 12416622771)) (node (lf 104575551798932480008470554) (lf 111055641034766) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 1056881) (lf 1135017065582231619))) (node (node (node (lf 9961593097067841052682) (lf 6198808653873847435288) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 4228309039) (lf 8657616934) (lf 4228309039) (lf 4228309039)) (node (lf 15638241445) (lf 1098968476816818212) (lf 15638241445) (lf 15638241445)) (lf 3424567)) (node (node (lf 10551960966121102983182) (lf 7600869301964008489006) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 13826097355) (lf 1157562559563251828) (lf 13826097355) (lf 13826097355)) (node (lf 140753663295664) (lf 134148204118054) (lf 140753663295664) (lf 140753663295664)) (lf 3285391)) (node (node (lf 11611185293) (lf 9150512912042392404040) (lf 11611185293) (lf 11611185293)) (node (lf 14832804051) (lf 1044912086746726412) (lf 14832804051) (lf 14832804051)) (node (lf 69827377979499) (lf 9076897073632771997770) (lf 69827377979499) (lf 69827377979499)) (lf 1116985074618228776)) (node (node (lf 11437260579666835947558) (lf 1107974028415385612) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 9224371956933029675162) (lf 1108000964973576206) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3350935) (lf 1135020364117164099)))) (node (node (node (node (lf 4899282949) (lf 1135043453861691459) (lf 4899282949) (lf 4899282949)) (node (lf 12416622761) (lf 141303619682318) (lf 12416622761) (lf 12416622761)) (node (lf 1826911) (lf 801725399423041562) (lf 1826911) (lf 1826911)) (lf 3293455)) (node (node (lf 116560313417880) (lf 7600959365160463040542) (lf 116560313417880) (lf 116560313417880)) (node (lf 1564849) (lf 1157552659529269298) (lf 1564849) (lf 1564849)) (node (lf 9150666052579048063144) (lf 9076707901557701165092) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3260747)) (node (node (lf 29140078370853) (lf 9371909855430677545006) (lf 29140078370853) (lf 29140078370853)) (node (lf 61029271330891) (lf 8559982881516640485388) (lf 61029271330891) (lf 61029271330891)) (node (lf 1675407238955171892) (lf 9002956961756329164850) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3244411)) (node (node (lf 16174686383) (lf 9371909873022863589454) (lf 16174686383) (lf 16174686383)) (node (lf 135804653068499) (lf 1125984577425457166) (lf 135804653068499) (lf 135804653068499)) (lf 2072701) (lf 981880382318559267))) (node (node (node (lf 24740152582155) (lf 7379409277394614468624) (lf 24740152582155) (lf 24740152582155)) (node (lf 16845889723) (lf 1157540563290570778) (lf 16845889723) (lf 16845889723)) (node (lf 17114587343) (lf 945840589646643226) (lf 17114587343) (lf 17114587343)) (lf 3178789)) (node (node (lf 1777817) (lf 9371765736944066543656) (lf 1777817) (lf 1777817)) (node (lf 680003) (lf 137449758998598) (lf 680003) (lf 680003)) (node (lf 7583932461) (lf 945853783786012710) (lf 7583932461) (lf 7583932461)) (lf 3539287)) (node (node (lf 1324087979945549858) (lf 7822347328837284118582) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 14027448525) (lf 909804095509151756) (lf 14027448525) (lf 14027448525)) (node (lf 1684415537855774774) (lf 1126010965704917062) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 783705504496336912)) (node (node (lf 102266796671155) (lf 9372026971011221946454) (lf 102266796671155) (lf 102266796671155)) (node (lf 14564368585) (lf 7382286350) (lf 14564368585) (lf 14564368585)) (lf 115457138711704186097745982) (lf 1080963973643681827))) (node (node (node (lf 112161729937549) (lf 9297942718657935556624) (lf 112161729937549) (lf 112161729937549)) (node (lf 12685107373) (lf 141298250924068) (lf 12685107373) (lf 12685107373)) (node (lf 2105553) (lf 9224317877447106904090) (lf 2105553) (lf 2105553)) (lf 3408175)) (node (node (lf 1286173) (lf 8855419032465845207080) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 1126015366369067090) (lf 1646665) (lf 1646665)) (node (lf 13503584177088541573166) (lf 1098989367538040870) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3178857)) (node (node (lf 1044936280432255140) (lf 9372026953419035902006) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 133605361377491) (lf 1098955282677547020) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306077785) (lf 8560235117180634153034) (lf 66528306077785) (lf 66528306077785)) (lf 783713199668355102)) (node (node (lf 134702322573477) (lf 725164211797442572) (lf 134702322573477) (lf 134702322573477)) (node (lf 122610245066955) (lf 134148203790350) (lf 122610245066955) (lf 122610245066955)) (lf 2105585) (lf 1080976068271767587))) (node (node (node (lf 44531361898509) (lf 9371765728147973521432) (lf 44531361898509) (lf 44531361898509)) (node (lf 8523341855) (lf 115454224154657) (lf 8523341855) (lf 8523341855)) (node (lf 16577798375) (lf 7453286336677250744356) (lf 16577798375) (lf 16577798375)) (lf 3350935)) (node (node (lf 14966579355) (lf 9371765740242601426990) (lf 14966579355) (lf 14966579355)) (node (lf 5436448843) (lf 76968364195852) (lf 5436448843) (lf 5436448843)) (node (lf 16443662547) (lf 1126034055449444390) (lf 16443662547) (lf 16443662547)) (lf 3482023)) (node (node (lf 26941189316623) (lf 9371909869724328706120) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443416787) (lf 1098955282677874700) (lf 16443416787) (lf 16443416787)) (node (lf 68727731871803) (lf 1126015363751723090) (lf 68727731871803) (lf 68727731871803)) (lf 900814488306475052)) (node (node (lf 16577388723) (lf 90170758299662) (lf 16577388723) (lf 16577388723)) (node (lf 1810525) (lf 1108013059601661966) (lf 1810525) (lf 1810525)) (lf 3514795) (lf 1135023662652096579))))) (node (node (node (node (node (lf 286725) (lf 1144031961552699427) (lf 286725) (lf 286725)) (node (lf 3825655833) (lf 141299189956622) (lf 3825655833) (lf 3825655833)) (node (lf 8389369885) (lf 1126034055449444366) (lf 8389369885) (lf 8389369885)) (lf 3293449)) (node (node (lf 96767761850508) (lf 9372026939125384740892) (lf 96767761850508) (lf 96767761850508)) (node (lf 12819292335) (lf 141303619682342) (lf 12819292335) (lf 12819292335)) (node (lf 62129453998121) (lf 9224173767756588924964) (lf 62129453998121) (lf 62129453998121)) (lf 3522881)) (node (node (lf 270365) (lf 9371864819434403758126) (lf 270365) (lf 270365)) (node (lf 14027432139) (lf 1044912086343335948) (lf 14027432139) (lf 14027432139)) (node (lf 16846315731) (lf 97863917420594) (lf 16846315731) (lf 16846315731)) (lf 3228023)) (node (node (lf 12752126127) (lf 9372081006510169096264) (lf 12752126127) (lf 12752126127)) (node (lf 1810645) (lf 9224479999337111142412) (lf 1810645) (lf 1810645)) (node (lf 13946297033705294348346) (lf 9224480056511715786868) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 1080958476085461027))) (node (node (node (lf 1188972293469110276) (lf 6198790635077291409424) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 1531963) (lf 738678859909857306) (lf 1531963) (lf 1531963)) (node (lf 6376054815) (lf 84669777625114) (lf 6376054815) (lf 6376054815)) (lf 3490073)) (node (node (lf 14429708441) (lf 9372026940224896368670) (lf 14429708441) (lf 14429708441)) (node (lf 1548449) (lf 1157562555134066738) (lf 1548449) (lf 1548449)) (node (lf 909419) (lf 9224317882944665042980) (lf 909419) (lf 909419)) (lf 3244369)) (node (node (lf 10773132750418740527108) (lf 9298276001523035996206) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 122059751022794) (lf 738667307253137420) (lf 122059751022794) (lf 122059751022794)) (node (lf 9150688575524852891828) (lf 1098976173398802482) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 3416479)) (node (node (lf 16174686377) (lf 9150666037728258162766) (lf 16174686377) (lf 16174686377)) (node (lf 5973401685) (lf 945846087204503566) (lf 5973401685) (lf 5973401685)) (lf 114852675792889672658288700) (lf 1144009971319816227))) (node (node (node (lf 42334217805837) (lf 9297870661063897497616) (lf 42334217805837) (lf 42334217805837)) (node (lf 9224227824150620029082) (lf 1157560354500165658) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827037) (lf 1125984577425817626) (lf 1827037) (lf 1827037)) (lf 3326245)) (node (node (lf 50029725442059) (lf 9150485872852442087464) (lf 50029725442059) (lf 50029725442059)) (node (lf 125358554317000) (lf 141300801060938) (lf 125358554317000) (lf 125358554317000)) (node (lf 1639378441197944876) (lf 1125997771565187110) (lf 1639378441197944876) (lf 1639378441197944876)) (lf 3408225)) (node (node (lf 7046766631) (lf 9298086854736732602422) (lf 7046766631) (lf 7046766631)) (node (lf 16174948557) (lf 1107962482066243596) (lf 16174948557) (lf 16174948557)) (node (lf 135805189939383) (lf 1126015363751493702) (lf 135805189939383) (lf 135805189939383)) (lf 1080943082922860560)) (node (node (lf 1482805) (lf 9298239996915272777818) (lf 1482805) (lf 1482805)) (node (lf 16711884953) (lf 909824986230177806) (lf 16711884953) (lf 16711884953)) (lf 9445881521099733975230) (lf 1144014369366499382))) (node (node (node (lf 43432789811215) (lf 9371864802941729341456) (lf 43432789811215) (lf 43432789811215)) (node (lf 16980091061) (lf 1157562554194542628) (lf 16980091061) (lf 16980091061)) (node (lf 194620672196642) (lf 9224480007033692536858) (lf 194620672196642) (lf 194620672196642)) (lf 3195187)) (node (node (lf 10478164998020239958028) (lf 9372062974519473537064) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1663051) (lf 1157562558757945448) (lf 1663051) (lf 1663051)) (node (lf 7584211049) (lf 1098993765584617510) (lf 7584211049) (lf 7584211049)) (lf 3195245)) (node (node (lf 1523886) (lf 7896134307331279798330) (lf 1523886) (lf 1523886)) (node (lf 1744981) (lf 9002920912068589207564) (lf 1744981) (lf 1744981)) (node (lf 136905775554777) (lf 1044946171607187530) (lf 136905775554777) (lf 136905775554777)) (lf 1144001175226703902)) (node (node (lf 9002857885867424759972) (lf 945844441829752844) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 138003676356763) (lf 111058056986638) (lf 138003676356763) (lf 138003676356763)) (lf 3227907) (lf 1144026463994478627)))) (node (node (node (node (lf 1161964990027087876) (lf 1135026961187029059) (lf 1161964990027087876) (lf 1161964990027087876)) (node (lf 8120639541) (lf 141300800765966) (lf 8120639541) (lf 8120639541)) (node (lf 14832853149) (lf 7453223280784909303834) (lf 14832853149) (lf 14832853149)) (lf 3244301)) (node (node (lf 936845490254913676) (lf 7600842271570151194654) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 17114325167) (lf 141304022384678) (lf 17114325167) (lf 17114325167)) (node (lf 1621357445551554600) (lf 90167336026148) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3227975)) (node (node (lf 1319069) (lf 9150512897748741242926) (lf 1319069) (lf 1319069)) (node (lf 14027432077) (lf 1125976880843964428) (lf 14027432077) (lf 14027432077)) (node (lf 68727597867093) (lf 8560199075189475590194) (lf 68727597867093) (lf 68727597867093)) (lf 3408249)) (node (node (lf 3288702993) (lf 9298276018015710412876) (lf 3288702993) (lf 3288702993)) (node (lf 65426915254343) (lf 84667093172238) (lf 65426915254343) (lf 65426915254343)) (lf 140204578660539) (lf 1135001672419401772))) (node (node (node (lf 1006739467) (lf 6198808649475800924176) (lf 1006739467) (lf 1006739467)) (node (lf 12685107379) (lf 801729254693158938) (lf 12685107379) (lf 12685107379)) (node (lf 14967070935) (lf 801725400765317146) (lf 14967070935) (lf 14967070935)) (lf 3293467)) (node (node (lf 1499295) (lf 8855220874082240544808) (lf 1499295) (lf 1499295)) (node (lf 2105529) (lf 115457378631750) (lf 2105529) (lf 2105529)) (node (lf 7449960523) (lf 9224416962136467374116) (lf 7449960523) (lf 7449960523)) (lf 3277139)) (node (node (lf 98967590600869) (lf 9371864822732938641460) (lf 98967590600869) (lf 98967590600869)) (node (lf 14899863754) (lf 8560027917512914272268) (lf 14899863754) (lf 14899863754)) (node (lf 69827109511255) (lf 9224471013028577312818) (lf 69827109511255) (lf 69827109511255)) (lf 3506559)) (node (node (lf 11289668611578937106466) (lf 9372081009808703979598) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 5973385241) (lf 1107975676205760526) (lf 5973385241) (lf 5973385241)) (lf 1153060609606779068) (lf 981883680853491747))) (node (node (node (lf 81000834017453136196747268) (lf 8043537100045640073232) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4094074925) (lf 1157522971775352868) (lf 4094074925) (lf 4094074925)) (node (lf 1826977) (lf 9002920919765170602010) (lf 1826977) (lf 1826977)) (lf 3260711)) (node (node (lf 120409073885339) (lf 8043708250025619996712) (lf 120409073885339) (lf 120409073885339)) (node (lf 15302557900) (lf 1044950573076250706) (lf 15302557900) (lf 15302557900)) (node (lf 69826572574767) (lf 7382548518) (lf 69826572574767) (lf 69826572574767)) (lf 3539297)) (node (node (lf 128104984289445) (lf 9298122883533751631926) (lf 128104984289445) (lf 128104984289445)) (node (lf 1728595) (lf 8560090967907697573900) (lf 1728595) (lf 1728595)) (node (lf 9150697582724241866934) (lf 1126027458379579462) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 783709902542848024)) (node (node (lf 11363716799950966136882) (lf 9372063014101892137072) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 50033349713947) (lf 1098976173398310926) (lf 50033349713947) (lf 50033349713947)) (lf 1056895) (lf 1080973869248479267))) (node (node (node (lf 43433863536651) (lf 9371873810140984098832) (lf 43433863536651) (lf 43433863536651)) (node (lf 4228341815) (lf 141299189956646) (lf 4228341815) (lf 4228341815)) (node (lf 16242229476) (lf 945846087204519972) (lf 16242229476) (lf 16242229476)) (lf 3326259)) (node (node (lf 8117414157133615939724) (lf 9372026947921477763116) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 99740291233317385788735498) (lf 137449758998638) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 111225898279995991730552880) (lf 1099005860212703270) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3342701)) (node (node (lf 11879686309) (lf 8855419042361449857082) (lf 11879686309) (lf 11879686309)) (node (lf 12544308438262711230546) (lf 945832894944395276) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9445854497302006923448) (lf 1098989367538335818) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 927833887449874467)) (node (node (lf 34638307680295) (lf 141296640311308) (lf 34638307680295) (lf 34638307680295)) (node (lf 138003407790235) (lf 1044950569250865166) (lf 138003407790235) (lf 138003407790235)) (lf 3293443) (lf 1080977167783411747)))) (node (node (node (node (lf 2751602693) (lf 1135039055815114787) (lf 2751602693) (lf 2751602693)) (node (lf 12416639145) (lf 141302814277646) (lf 12416639145) (lf 12416639145)) (node (lf 16980353229) (lf 9002749782979330211866) (lf 16980353229) (lf 16980353229)) (lf 3162383)) (node (node (lf 14295670941) (lf 9371729702649489375262) (lf 14295670941) (lf 14295670941)) (node (lf 96718788214909369626001440) (lf 1157536166854606898) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 128108474212521) (lf 7748542328248197529636) (lf 128108474212521) (lf 128108474212521)) (lf 3162443)) (node (node (lf 319523) (lf 8043744282121173909550) (lf 319523) (lf 319523)) (node (lf 44535523106831) (lf 693631313126834188) (lf 44535523106831) (lf 44535523106831)) (node (lf 1675407239156768852) (lf 9224281861844227407922) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3187075)) (node (node (lf 11879702701) (lf 8855401038958056620110) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856315822150) (lf 84669777526798) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 1144052860663316666) (lf 927837185984806947))) (node (node (node (lf 5033287691) (lf 6420178585559972954128) (lf 5033287691) (lf 5033287691)) (node (lf 16845873339) (lf 909815645750247450) (lf 16845873339) (lf 16845873339)) (node (lf 14967038159) (lf 9076599809669085937690) (lf 14967038159) (lf 14967038159)) (lf 3408159)) (node (node (lf 117659959279768) (lf 8043600163634562908200) (lf 117659959279768) (lf 117659959279768)) (node (lf 9445588753034933305504) (lf 17247879238) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 7584178221) (lf 9224480012531250675748) (lf 7584178221) (lf 7584178221)) (lf 3424597)) (node (node (lf 125356406571173) (lf 9150485880549023481910) (lf 125356406571173) (lf 125356406571173)) (node (lf 7583965257) (lf 9224110704167666089996) (lf 7583965257) (lf 7583965257)) (node (lf 1684415537923154006) (lf 111058056986694) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 756683906732064784)) (node (node (lf 102816619602099) (lf 9150566962934502342742) (lf 102816619602099) (lf 102816619602099)) (node (lf 14564384969) (lf 111055640772622) (lf 14564384969) (lf 14564384969)) (lf 69827243728959) (lf 927841584031383587))) (node (node (node (lf 112711552966797) (lf 7600842263873569800208) (lf 112711552966797) (lf 112711552966797)) (node (lf 8389107757) (lf 945846092506480676) (lf 8389107757) (lf 8389107757)) (node (lf 1777873) (lf 945840591525789722) (lf 1777873) (lf 1777873)) (lf 3391789)) (node (node (lf 981886983952629915) (lf 8855401018067335692328) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1468216364308684866) (lf 1098993768604794962) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 61030076637231) (lf 945866977925742630) (lf 61030076637231) (lf 61030076637231)) (lf 3260771)) (node (node (lf 127555161366692) (lf 9371927874227233570870) (lf 127555161366692) (lf 127555161366692)) (node (lf 1522266157712302146) (lf 909804095509413900) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 66528440393833) (lf 1108019656671526982) (lf 66528440393833) (lf 66528440393833)) (lf 918820090991370268)) (node (node (lf 103915996995749) (lf 17247879201) (lf 103915996995749) (lf 103915996995749)) (node (lf 121510733439179) (lf 115454224416782) (lf 121510733439179) (lf 121510733439179)) (lf 2105599) (lf 927853678659469347))) (node (node (node (lf 9961593105863934074890) (lf 6198817661073102192664) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 4228309023) (lf 17247551526) (lf 4228309023) (lf 4228309023)) (node (lf 2007269) (lf 1107975676205776932) (lf 2007269) (lf 2007269)) (lf 3473719)) (node (node (lf 10551960982613844549658) (lf 7600878309163263246382) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 14631403723) (lf 1157562559697469558) (lf 14631403723) (lf 14631403723)) (node (lf 1153054011328954544) (lf 135247849963558) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3309935)) (node (node (lf 12684992653) (lf 9371873840927309676616) (lf 12684992653) (lf 12684992653)) (node (lf 14832804051) (lf 9003056020057410568204) (lf 14832804051) (lf 14832804051)) (node (lf 69827377979483) (lf 9224471026222716846154) (lf 69827377979483) (lf 69827377979483)) (lf 1134999473396146216)) (node (node (lf 12416639155) (lf 1125988426924900364) (lf 12416639155) (lf 12416639155)) (node (lf 9224371956933029609626) (lf 1126015363751493646) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3416479) (lf 1144027563506122787)))) (node (node (node (node (lf 2751668241) (lf 1144052852273938467) (lf 2751668241) (lf 2751668241)) (node (lf 12416622745) (lf 135250735710222) (lf 12416622745) (lf 12416622745)) (node (lf 6376087639) (lf 84667093270554) (lf 6376087639) (lf 6376087639)) (lf 3440913)) (node (node (lf 14228553880) (lf 7896134291938117009438) (lf 14228553880) (lf 14228553880)) (node (lf 1564833) (lf 97867340300338) (lf 1564833) (lf 1564833)) (node (lf 8855486620552901755048) (lf 9224281854147646013476) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3293515)) (node (node (lf 88253503491431971867082756) (lf 8855419035764380090414) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 61028197556239) (lf 693631315811188748) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104933028021) (lf 9224317890641246437426) (lf 139104933028021) (lf 139104933028021)) (lf 3277179)) (node (node (lf 11879686313) (lf 8855419053356566134862) (lf 11879686313) (lf 11879686313)) (node (lf 14967038163) (lf 90162503909390) (lf 14967038163) (lf 14967038163)) (lf 8389615733) (lf 1080959575597105187))) (node (node (node (lf 24740957888523) (lf 7600770206279531741200) (lf 24740957888523) (lf 24740957888523)) (node (lf 12550824091) (lf 1157552657918656538) (lf 12550824091) (lf 12550824091)) (node (lf 14966972575) (lf 1044919782925189146) (lf 14966972575) (lf 14966972575)) (lf 3195173)) (node (node (lf 1269787) (lf 7600959370658021179432) (lf 1269787) (lf 1269787)) (node (lf 14295867593) (lf 141304022384710) (lf 14295867593) (lf 14295867593)) (node (lf 8389238829) (lf 1044932977064558630) (lf 8389238829) (lf 8389238829)) (lf 3359067)) (node (node (lf 1324087980348203042) (lf 7896134305132256542774) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 14027448521) (lf 945832893064986636) (lf 14027448521) (lf 14027448521)) (node (lf 136905775538391) (lf 1044950569250865222) (lf 136905775538391) (lf 136905775538391)) (lf 918813493921603600)) (node (node (lf 1089973376620331187) (lf 9298276023513268551766) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 16711885013) (lf 134148203528206) (lf 16711885013) (lf 16711885013)) (lf 115457138711701987074490430) (lf 1080963973643788342))) (node (node (node (lf 112161730035853) (lf 9371729694952907980816) (lf 112161730035853) (lf 112161730035853)) (node (lf 12685107357) (lf 1157559255659610148) (lf 12685107357) (lf 12685107357)) (node (lf 1712289) (lf 1044919783328120858) (lf 1712289) (lf 1712289)) (lf 3440943)) (node (node (lf 33537051025421) (lf 9150566937645734903848) (lf 33537051025421) (lf 33537051025421)) (node (lf 7047028807) (lf 1157562557281550418) (lf 7047028807) (lf 7047028807)) (node (lf 13503521126143666798638) (lf 1107996566926999590) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3211625)) (node (node (lf 12550791341) (lf 9298276005921082507318) (lf 12550791341) (lf 12550791341)) (node (lf 119861130461395) (lf 1107962482066505740) (lf 119861130461395) (lf 119861130461395)) (node (lf 113643749955258445950812216) (lf 945866979804856394) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 927828389891694622)) (node (node (lf 16443154611) (lf 88520081588236) (lf 16443154611) (lf 16443154611)) (node (lf 138003676356819) (lf 135247849635854) (lf 138003676356819) (lf 138003676356819)) (lf 3162371) (lf 1080976068271767619))) (node (node (node (lf 3288473615) (lf 9371864807339775852568) (lf 3288473615) (lf 3288473615)) (node (lf 12819325111) (lf 115459526115366) (lf 12819325111) (lf 12819325111)) (node (lf 16510681319) (lf 7748434241857140441124) (lf 16510681319) (lf 16510681319)) (lf 3375425)) (node (node (lf 122608365592731) (lf 7600896323561772761134) (lf 122608365592731) (lf 122608365592731)) (node (lf 6241755211) (lf 801717702841450508) (lf 6241755211) (lf 6241755211)) (node (lf 16443662515) (lf 1126035154961088550) (lf 16443662515) (lf 16443662515)) (lf 3178869)) (node (node (lf 34637770711055) (lf 8855419050058031251528) (lf 34637770711055) (lf 34637770711055)) (node (lf 16443449557) (lf 1107962482066833420) (lf 16443449557) (lf 16443449557)) (node (lf 69827243630651) (lf 9076897078030818508882) (lf 69827243630651) (lf 69827243630651)) (lf 918828887084204067)) (node (node (lf 1107989974287311026) (lf 10804838414) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 6241869909) (lf 1126027458379579406) (lf 6241869909) (lf 6241869909)) (lf 3547567) (lf 981902372551442467))))) (node (node (node (node (node (lf 548869) (lf 1080983764853276707) (lf 548869) (lf 548869)) (node (lf 8120639543) (lf 10805100558) (lf 8120639543) (lf 8120639543)) (node (lf 14832853205) (lf 738675003834531866) (lf 14832853205) (lf 14832853205)) (lf 3326217)) (node (node (lf 114359947894924) (lf 7379454321087469649950) (lf 114359947894924) (lf 114359947894924)) (node (lf 12819292319) (lf 135250735710246) (lf 12819292319) (lf 12819292319)) (node (lf 66527500509225) (lf 909817289648947236) (lf 66527500509225) (lf 66527500509225)) (lf 3547567)) (node (node (lf 270361) (lf 7896134300734210031662) (lf 270361) (lf 270361)) (node (lf 14832738507) (lf 76973196034060) (lf 14832738507) (lf 14832738507)) (node (lf 16846315699) (lf 1098976173398474802) (lf 16846315699) (lf 16846315699)) (lf 3252619)) (node (node (lf 1450033) (lf 9371900864724097204300) (lf 1450033) (lf 1450033)) (node (lf 2007253) (lf 738675003700232206) (lf 2007253) (lf 2007253)) (lf 13946306040904549089338) (lf 1080958476085649452))) (node (node (node (lf 1188989885655154692) (lf 6862873421732043227152) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 67623924949019) (lf 1157515274522755098) (lf 67623924949019) (lf 67623924949019)) (node (lf 8523604047) (lf 1098962979258679322) (lf 8523604047) (lf 8523604047)) (lf 3195163)) (node (node (lf 1499289) (lf 7379481348182792060968) (lf 1499289) (lf 1499289)) (node (lf 2105533) (lf 141300800766022) (lf 2105533) (lf 2105533)) (node (lf 1007723) (lf 1044925280886259748) (lf 1007723) (lf 1007723)) (lf 3162451)) (node (node (lf 99517413531813) (lf 9372062977818008420398) (lf 99517413531813) (lf 99517413531813)) (node (lf 122059751022794) (lf 6567779557548658819084) (lf 122059751022794) (lf 122059751022794)) (node (lf 9298262528114529304756) (lf 1107983372787761202) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 3359103)) (node (node (lf 16174686353) (lf 9372026966613175435342) (lf 16174686353) (lf 16174686353)) (node (lf 5973401673) (lf 1044925280483049486) (lf 5973401673) (lf 5973401673)) (lf 1153060609606975708) (lf 1144009971319988270))) (node (node (node (lf 80999653353768227677749252) (lf 9371657637358869921808) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4094124085) (lf 1157562553523453978) (lf 4094124085) (lf 4094124085)) (node (lf 1827033) (lf 7748542322750639390746) (lf 1827033) (lf 1827033)) (lf 3162407)) (node (node (lf 10404369013426366930954) (lf 9298059825442386935848) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 14228750536) (lf 1157559258209747018) (lf 14228750536) (lf 14228750536)) (node (lf 69826572574827) (lf 111055641034790) (lf 69826572574827) (lf 69826572574827)) (lf 3440993)) (node (node (lf 3288670245) (lf 9371873831031705026614) (lf 3288670245) (lf 3288670245)) (node (lf 14027432081) (lf 1125976880844161036) (lf 14027432081) (lf 14027432081)) (node (lf 9372063017957968363734) (lf 127550731649094) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 1134986279256612880)) (node (node (lf 64324987412517) (lf 9372026973210245202010) (lf 64324987412517) (lf 64324987412517)) (node (lf 1794139) (lf 945853783786012686) (lf 1794139) (lf 1794139)) (lf 1153061709118423230) (lf 981886979388424227))) (node (node (node (lf 43433863553039) (lf 7896134284241535614992) (lf 43433863553039) (lf 43433863553039)) (node (lf 12684992669) (lf 97859890626593) (lf 12684992669) (lf 12684992669)) (node (lf 1892581) (lf 801730896981180452) (lf 1892581) (lf 1892581)) (lf 3227955)) (node (node (lf 10537361549) (lf 9372080988917983051816) (lf 10537361549) (lf 10537361549)) (node (lf 99740291233317385855918146) (lf 141303619682414) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584211025) (lf 1108000964973576230) (lf 7584211025) (lf 7584211025)) (lf 3244397)) (node (node (lf 1417261) (lf 8043708259921224646714) (lf 1417261) (lf 1417261)) (node (lf 64327403610195) (lf 9076707888363561631756) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905775456473) (lf 9003056054142271029322) (lf 136905775456473) (lf 136905775456473)) (lf 774711499381112872)) (node (node (lf 1499191) (lf 1157540562351046668) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 1098989367538040846) (lf 138003407855819) (lf 138003407855819)) (lf 3252619) (lf 1144026463994478659)))) (node (node (node (node (lf 106501) (lf 1144034160575987747) (lf 106501) (lf 106501)) (node (lf 8120639529) (lf 115459526115342) (lf 8120639529) (lf 8120639529)) (node (lf 14832804045) (lf 7748371185964799000602) (lf 14832804045) (lf 14832804045)) (lf 3260685)) (node (node (lf 12147990681) (lf 8855220868584682405918) (lf 12147990681) (lf 12147990681)) (node (lf 17114325151) (lf 97867339972658) (lf 17114325151) (lf 17114325151)) (node (lf 1621361843598065704) (lf 1098968476817080356) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3260743)) (node (node (lf 1319065) (lf 9298086850338686091310) (lf 1319065) (lf 1319065)) (node (lf 14832738445) (lf 6051225687487578062860) (lf 14832738445) (lf 14832738445)) (node (lf 68727597867061) (lf 909824988646293554) (lf 68727597867061) (lf 68727597867061)) (lf 3424633)) (node (node (lf 3288670225) (lf 9372062994310682837068) (lf 3288670225) (lf 3288670225)) (node (lf 52232641470535) (lf 909811792090447886) (lf 52232641470535) (lf 52232641470535)) (lf 138005018534075) (lf 1144008871808360492))) (node (node (node (lf 1812045835) (lf 7600761199080276983824) (lf 1812045835) (lf 1812045835)) (node (lf 103916399648923) (lf 1157522971104264218) (lf 103916399648923) (lf 103916399648923)) (node (lf 14967070927) (lf 7453286331179692605466) (lf 14967070927) (lf 14967070927)) (lf 3391773)) (node (node (lf 1761439) (lf 9150368779262130241576) (lf 1761439) (lf 1761439)) (node (lf 1450145) (lf 141301337702470) (lf 1450145) (lf 1450145)) (node (lf 8255266891) (lf 1098968476817408036) (lf 8255266891) (lf 8255266891)) (lf 3293523)) (node (node (lf 1026919682631073957) (lf 9372026952319524274228) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1712209) (lf 738667312084975628) (lf 1712209) (lf 1712209)) (node (lf 69827109511223) (lf 9224480020227832070194) (lf 69827109511223) (lf 69827109511223)) (lf 3539327)) (node (node (lf 1378131176279400482) (lf 9372026969911710318676) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 8120901705) (lf 1125990074983677966) (lf 8120901705) (lf 8120901705)) (lf 1153060609204125884) (lf 1080962874132160564))) (node (node (node (lf 95118293082253) (lf 9150341744470226436112) (lf 95118293082253) (lf 95118293082253)) (node (lf 4094074909) (lf 90170758578212) (lf 4094074909) (lf 4094074909)) (node (lf 1810641) (lf 9076707896060143026202) (lf 1810641) (lf 1810641)) (lf 3309863)) (node (node (lf 120409073901723) (lf 8855364989270316662824) (lf 120409073901723) (lf 120409073901723)) (node (lf 47834058006599) (lf 1157552661676752978) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129856700463) (lf 134148203790374) (lf 62129856700463) (lf 62129856700463)) (lf 3162467)) (node (node (lf 128105521160357) (lf 8855419040162426601526) (lf 128105521160357) (lf 128105521160357)) (node (lf 50033618231379) (lf 9002812825677532119052) (lf 50033618231379) (lf 50033618231379)) (node (lf 9372063017957162926262) (lf 134148204118086) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 981868287690563608)) (node (node (lf 11363716799950966136868) (lf 9372081028500401651824) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 67626072694811) (lf 1107983372787269646) (lf 67626072694811) (lf 67626072694811)) (lf 1056893) (lf 1080973869248479299))) (node (node (node (lf 43433863667727) (lf 9372026932528314974224) (lf 43433863667727) (lf 43433863667727)) (node (lf 4228341807) (lf 4697931809) (lf 4228341807) (lf 4228341807)) (node (lf 16443580645) (lf 1044925280483065892) (lf 16443580645) (lf 16443580645)) (lf 3391797)) (node (node (lf 1302559) (lf 9298276000423524368428) (lf 1302559) (lf 1302559)) (node (lf 120410416455883) (lf 141304022384750) (lf 120410416455883) (lf 120410416455883)) (node (lf 140753663492304) (lf 1108013059601661990) (lf 140753663492304) (lf 140753663492304)) (lf 3211631)) (node (node (lf 11879686285) (lf 9371864833728054919240) (lf 11879686285) (lf 11879686285)) (node (lf 1531287651155116117) (lf 9002956940865608237068) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 9445854496202495295672) (lf 1107996566927294538) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 981877083783626787)) (node (node (lf 65424633258023) (lf 1157559254048997388) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675210) (lf 115456103563278) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3318163) (lf 1117005965339246627)))) (node (node (node (node (lf 4899086341) (lf 1135039055815114819) (lf 4899086341) (lf 4899086341)) (node (lf 12416639129) (lf 10805428238) (lf 12416639129) (lf 12416639129)) (node (lf 14832738461) (lf 9076536759274302636058) (lf 14832738461) (lf 14832738461)) (lf 3211535)) (node (node (lf 12080873624) (lf 9150404802561591132190) (lf 12080873624) (lf 12080873624)) (node (lf 1564861) (lf 945853789087875122) (lf 1564861) (lf 1564861)) (node (lf 136904835670185) (lf 8560199067492894195748) (lf 136904835670185) (lf 136904835670185)) (lf 3195211)) (node (node (lf 417827) (lf 8855401021365870575662) (lf 417827) (lf 417827)) (node (lf 61028197556295) (lf 7453178237092054122508) (lf 61028197556295) (lf 61028197556295)) (node (lf 1675407239156768820) (lf 8560235103986494619698) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3195259)) (node (node (lf 11879702697) (lf 9150548944137946316878) (lf 11879702697) (lf 11879702697)) (node (lf 135804250415315) (lf 1098962979258581006) (lf 135804250415315) (lf 135804250415315)) (lf 1135045111048782010) (lf 927837185984978990))) (node (node (node (lf 5033385995) (lf 6641539514444890226704) (lf 5033385995) (lf 5033385995)) (node (lf 12819325107) (lf 1157536165243994138) (lf 12819325107) (lf 12819325107)) (node (lf 17114587351) (lf 9224173762259030786074) (lf 17114587351) (lf 17114587351)) (lf 3490079)) (node (node (lf 1253401) (lf 8855256902879259574312) (lf 1253401) (lf 1253401)) (node (lf 581699) (lf 141303619682374) (lf 581699) (lf 581699)) (node (lf 8389533773) (lf 97861232902182) (lf 8389533773) (lf 8389533773)) (lf 3359063)) (node (node (lf 30239724216359) (lf 9371846809433940754486) (lf 30239724216359) (lf 30239724216359)) (node (lf 7583965201) (lf 801717702841647116) (lf 7583965201) (lf 7583965201)) (node (lf 1684415537923153974) (lf 1098989367538040902) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 774698305241579536)) (node (node (lf 133603213615283) (lf 9371927891819419615318) (lf 133603213615283) (lf 133603213615283)) (node (lf 16711885015) (lf 115454224154638) (lf 16711885015) (lf 16711885015)) (lf 115457138711704186634747998) (lf 963870381587324982))) (node (node (node (lf 94568470151309) (lf 8855220860888101011472) (lf 94568470151309) (lf 94568470151309)) (node (lf 8389107741) (lf 1157552658589745188) (lf 8389107741) (lf 8389107741)) (node (lf 2105561) (lf 9002956948562189631514) (lf 2105561) (lf 2105561)) (lf 3457325)) (node (node (lf 119859250954395) (lf 9150548923247225389096) (lf 119859250954395) (lf 119859250954395)) (node (lf 1468220762355195970) (lf 1157559258746617938) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 69826438094895) (lf 1044946171204288550) (lf 69826438094895) (lf 69826438094895)) (lf 3309923)) (node (node (lf 127555698237604) (lf 9150666024534118629430) (lf 127555698237604) (lf 127555698237604)) (node (lf 1522266157846519874) (lf 945832893065248780) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 66528440393817) (lf 1126034055449444422) (lf 66528440393817) (lf 66528440393817)) (lf 981870486713819164)) (node (node (lf 12685058227) (lf 141303619682337) (lf 12685058227) (lf 12685058227)) (node (lf 138003542139091) (lf 127550328717326) (lf 138003542139091) (lf 138003542139091)) (lf 2105597) (lf 963882476215304227))) (node (node (node (lf 9961593105864873598986) (lf 8043537104443686584344) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 4228243487) (lf 111061479538726) (lf 4228243487) (lf 4228243487)) (node (lf 16443547813) (lf 1125990074983694372) (lf 16443547813) (lf 16443547813)) (lf 3391803)) (node (node (lf 10551960982613844549646) (lf 7896026214343152943150) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 14631420107) (lf 693631310173945868) (lf 14631420107) (lf 14631420107)) (node (lf 16577896691) (lf 137447141654566) (lf 16577896691) (lf 16577896691)) (lf 3375473)) (node (node (lf 846773498580074636) (lf 8855401035659521736776) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16443416787) (lf 9076842996352382992396) (lf 16443416787) (lf 16443416787)) (node (lf 69827377979451) (lf 9224480033421971603530) (lf 69827377979451) (lf 69827377979451)) (lf 1144006672785104936)) (node (node (lf 135802102669491) (lf 88521021014030) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224362949183415074970) (lf 127550731649038) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3449251) (lf 1117009263874179139)))) (node (node (node (node (lf 4899151889) (lf 1144052852273938499) (lf 4899151889) (lf 4899151889)) (node (lf 16711622837) (lf 141303753916430) (lf 16711622837) (lf 16711622837)) (node (lf 6376087631) (lf 909811792090546202) (lf 6376087631) (lf 6376087631)) (lf 3490065)) (node (node (lf 14228553884) (lf 8855364983772758523934) (lf 14228553884) (lf 14228553884)) (node (lf 2105535) (lf 141299190448178) (lf 2105535) (lf 2105535)) (node (lf 9150634525732254580904) (lf 8560235096289913225252) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3342667)) (node (node (lf 10773132750418941878306) (lf 9371927869829187059758) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 61028197523471) (lf 9002704739286475030540) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298276040563618513108) (lf 9003056040948131495986) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3309947)) (node (node (lf 11879686289) (lf 9150566958536455831630) (lf 11879686289) (lf 11879686289)) (node (lf 16577650899) (lf 801730896981164046) (lf 16577650899) (lf 16577650899)) (lf 68727732084797) (lf 1080959575597277230))) (node (node (node (lf 24740957921293) (lf 7895918111459421437968) (lf 24740957921293) (lf 24740957921293)) (node (lf 16845856947) (lf 88521021702170) (lf 16845856947) (lf 16845856947)) (node (lf 17114587295) (lf 84669777887258) (lf 17114587295) (lf 17114587295)) (lf 3227941)) (node (node (lf 17044376608779) (lf 7896107275837910876200) (lf 17044376608779) (lf 17044376608779)) (node (lf 15369609417) (lf 945866983227408458) (lf 15369609417) (lf 15369609417)) (node (lf 1639378441600843852) (lf 97863917256742) (lf 1639378441600843852) (lf 1639378441600843852)) (lf 3440987)) (node (node (lf 1384489) (lf 8043708257722201391158) (lf 1384489) (lf 1384489)) (node (lf 16174948559) (lf 1044912086343532556) (lf 16174948559) (lf 16174948559)) (node (lf 140204444672231) (lf 115456103563334) (lf 140204444672231) (lf 140204444672231)) (lf 927820693310300176)) (node (node (lf 133053122248883) (lf 9372062999808240975958) (lf 133053122248883) (lf 133053122248883)) (node (lf 14564368537) (lf 135247849373710) (lf 14564368537) (lf 14564368537)) (lf 140204578889951) (lf 1116992771199623222))) (node (node (node (lf 25839664226315) (lf 9150404794865009737744) (lf 25839664226315) (lf 25839664226315)) (node (lf 16980091067) (lf 1107975679092113444) (lf 16980091067) (lf 16980091067)) (node (lf 9445732885817342951584) (lf 1107970178648227866) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3457327)) (node (node (lf 51129237069837) (lf 9371927866530652176424) (lf 51129237069837) (lf 51129237069837)) (node (lf 15638077641) (lf 141302814326888) (lf 15638077641) (lf 15638077641)) (node (lf 13503584177088541343790) (lf 1126010965704917030) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3309929)) (node (node (lf 12483674284) (lf 9372062982216054931510) (lf 12483674284) (lf 12483674284)) (node (lf 133055269994707) (lf 1125976880844423180) (lf 133055269994707) (lf 133055269994707)) (node (lf 113643749955258445145505848) (lf 9002956974950468698186) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 981871586225446942)) (node (node (lf 12416622757) (lf 801729253753634828) (lf 12416622757) (lf 12416622757)) (node (lf 122610245066907) (lf 137447141326862) (lf 122610245066907) (lf 122610245066907)) (lf 3187075) (lf 1117004865827602467))) (node (node (node (lf 5435957263) (lf 9372026936926361485336) (lf 5435957263) (lf 5435957263)) (node (lf 12819325103) (lf 141301337702438) (lf 12819325103) (lf 12819325103)) (node (lf 1908841) (lf 8560090981101837107236) (lf 1908841) (lf 1908841)) (lf 3408193)) (node (node (lf 14966841503) (lf 7600959373956556062766) (lf 14966841503) (lf 14966841503)) (node (lf 5167996941) (lf 76970511679500) (lf 5167996941) (lf 5167996941)) (node (lf 16846348531) (lf 909824986230341682) (lf 16846348531) (lf 16846348531)) (lf 3277173)) (node (node (lf 61026049777679) (lf 9150566955237920948296) (lf 61026049777679) (lf 61026049777679)) (node (lf 1777877) (lf 1125976880844750860) (lf 1777877) (lf 1777877)) (node (lf 69827243499579) (lf 9224471030620763357266) (lf 69827243499579) (lf 69827243499579)) (lf 918828887084392492)) (node (node (lf 1515577) (lf 8657354766) (lf 1515577) (lf 1515577)) (node (lf 8389369941) (lf 134148204118030) (lf 8389369941) (lf 8389369941)) (lf 3383707) (lf 1080981565829988387))))) (node (node (node (node (node (lf 286731) (lf 1117012562409111587) (lf 286731) (lf 286731)) (node (lf 3825639465) (lf 17247551502) (lf 3825639465) (lf 3825639465)) (node (lf 14832853197) (lf 6567779565245240213530) (lf 14832853197) (lf 14832853197)) (lf 3178765)) (node (node (lf 936845490254913676) (lf 9150341752166807830558) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 17114325175) (lf 141303753916454) (lf 17114325175) (lf 17114325175)) (node (lf 1621361844068098120) (lf 945846087204782116) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3162439)) (node (node (lf 270353) (lf 8043708253324154880046) (lf 270353) (lf 270353)) (node (lf 13758980237) (lf 1098955282677088268) (lf 13758980237) (lf 13758980237)) (node (lf 16309182643) (lf 1125997771565350962) (lf 16309182643) (lf 16309182643)) (lf 3277175)) (node (node (lf 3288719377) (lf 9371909871923351961676) (lf 3288719377) (lf 3288719377)) (node (lf 1761367) (lf 84664945688590) (lf 1761367) (lf 1761367)) (lf 140204713140443) (lf 1116987273641484332))) (node (node (node (lf 1188989886728896516) (lf 8043465042451602014224) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 11584834534455804051482) (lf 88521021112346) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6375989279) (lf 1107970178647638042) (lf 6375989279) (lf 6375989279)) (lf 3244315)) (node (node (lf 1761433) (lf 7600842277067709333544) (lf 1761433) (lf 1761433)) (node (lf 1515697) (lf 115454224416801) (lf 1515697) (lf 1515697)) (node (lf 876619) (lf 9003056033251550101540) (lf 876619) (lf 876619)) (lf 3195219)) (node (node (lf 125905692598437) (lf 9372080992216517935150) (lf 125905692598437) (lf 125905692598437)) (node (lf 13960339658) (lf 738667309400621068) (lf 13960339658) (lf 13960339658)) (node (lf 9298276040562678857908) (lf 1125997771565678642) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 3383707)) (node (node (lf 1466419) (lf 9298276019115222040654) (lf 1466419) (lf 1466419)) (node (lf 8120901719) (lf 90167335747598) (lf 8120901719) (lf 8120901719)) (lf 1153060609606975676) (lf 918833285130903604))) (node (node (node (lf 81000834017446539126980612) (lf 6862945479326081286160) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4094124061) (lf 90170758316068) (lf 4094124061) (lf 4094124061)) (node (lf 1827025) (lf 8560199061995336056858) (lf 1827025) (lf 1827025)) (lf 3211559)) (node (node (lf 10404369013426501148682) (lf 9371846801737359360040) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 15302492360) (lf 1157560357721391178) (lf 15302492360) (lf 15302492360)) (node (lf 62129856929871) (lf 115454224416806) (lf 62129856929871) (lf 62129856929871)) (lf 3473761)) (node (node (lf 3825541157) (lf 9371900852629469298742) (lf 3825541157) (lf 3825541157)) (node (lf 16174948553) (lf 801717704183922700) (lf 16174948553) (lf 16174948553)) (node (lf 9372063017957968363702) (lf 1099005860212703302) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 1143993478645309456)) (node (node (lf 64325524299813) (lf 9372063002007264231514) (lf 64325524299813) (lf 64325524299813)) (node (lf 52232909905995) (lf 1044932977064558606) (lf 52232909905995) (lf 52232909905995)) (lf 1153061708849987774) (lf 1080966172666970147))) (node (node (node (lf 25840603750411) (lf 8043708236831480463376) (lf 25840603750411) (lf 25840603750411)) (node (lf 16980091053) (lf 97867339808806) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 90164651409444) (lf 1990885) (lf 1990885)) (lf 3277107)) (node (node (lf 12684861595) (lf 9371765739143089799212) (lf 12684861595) (lf 12684861595)) (node (lf 99740291179273090748661770) (lf 135250735710318) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584161873) (lf 1126015363751493670) (lf 7584161873) (lf 7584161873)) (lf 3260781)) (node (node (lf 3020201997) (lf 9298086856935755857978) (lf 3020201997) (lf 3020201997)) (node (lf 64327672045651) (lf 9224281840953506480140) (lf 64327672045651) (lf 64327672045651)) (node (lf 9445854497302812360920) (lf 9076843030437243453514) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 783718698635870248)) (node (node (lf 31339772796967) (lf 1044923633632083980) (lf 31339772796967) (lf 31339772796967)) (node (lf 120410684874907) (lf 1107996566926999566) (lf 120410684874907) (lf 120410684874907)) (lf 3260675) (lf 963883575726948387)))) (node (node (node (node (lf 303109) (lf 1117024657037197347) (lf 303109) (lf 303109)) (node (lf 8120639513) (lf 141301337702414) (lf 8120639513) (lf 8120639513)) (node (lf 16980353237) (lf 8560027925209495666714) (lf 16980353237) (lf 16980353237)) (lf 3293453)) (node (node (lf 14295474329) (lf 9150368773764572102686) (lf 14295474329) (lf 14295474329)) (node (lf 9371806279240076607646) (lf 141299190120498) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 136904835915945) (lf 1107975676206039076) (lf 136904835915945) (lf 136904835915945)) (lf 3293511)) (node (node (lf 1319057) (lf 9371873826633658515502) (lf 1319057) (lf 1319057)) (node (lf 990906280989769868) (lf 693631310979350540) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 66528305913909) (lf 9002920932959310135346) (lf 66528305913909) (lf 66528305913909)) (lf 3449251)) (node (node (lf 7583703081) (lf 9372081008709192351820) (lf 7583703081) (lf 7583703081)) (node (lf 65426781003847) (lf 945840589646282766) (lf 65426781003847) (lf 65426781003847)) (lf 1144052860663513306) (lf 819750794189783086))) (node (node (node (lf 5033271307) (lf 8855139796094808195088) (lf 5033271307) (lf 5033271307)) (node (lf 138001394393267) (lf 88521021374490) (lf 138001394393267) (lf 138001394393267)) (node (lf 17114587355) (lf 7748434236359582302234) (lf 17114587355) (lf 17114587355)) (lf 3440925)) (node (node (lf 14429905055) (lf 8855247895680004816936) (lf 14429905055) (lf 14429905055)) (node (lf 2105521) (lf 141302814277702) (lf 2105521) (lf 2105521)) (node (lf 8389533803) (lf 1107975676206366756) (lf 8389533803) (lf 8389533803)) (lf 3342675)) (node (node (lf 125355869667493) (lf 9372080995515052818484) (lf 125355869667493) (lf 125355869667493)) (node (lf 5436465169) (lf 9002749775282748817420) (lf 5436465169) (lf 5436465169)) (node (lf 66528440148023) (lf 945866977925742662) (lf 66528440148023) (lf 66528440148023)) (lf 702640711203520528)) (node (node (lf 1378133375302656034) (lf 9372081013107238862932) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 8120901657) (lf 97859890626574) (lf 8120901657) (lf 8120901657)) (lf 2089087) (lf 1135006070465912884))) (node (node (node (lf 112710479126669) (lf 9371702673355143708688) (lf 112710479126669) (lf 112710479126669)) (node (lf 8389107765) (lf 909817295487451172) (lf 8389107765) (lf 8389107765)) (node (lf 2105565) (lf 9224281848650087874586) (lf 2105565) (lf 2105565)) (lf 3326247)) (node (node (lf 102265185861787) (lf 9150512894450206359592) (lf 102265185861787) (lf 102265185861787)) (node (lf 12027664488512367419458) (lf 115459526344786) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 69826438324303) (lf 135247849635878) (lf 69826438324303) (lf 69826438324303)) (lf 3195235)) (node (node (lf 101166882300068) (lf 9150566945342316298294) (lf 101166882300068) (lf 101166882300068)) (node (lf 12470404365078758056002) (lf 9076599801972504543244) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 9372058511608756486326) (lf 135247849963590) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 774704902311346204)) (node (node (lf 101716973740197) (lf 9372081032898448162936) (lf 101716973740197) (lf 101716973740197)) (node (lf 67626072629275) (lf 1125997771565187086) (lf 67626072629275) (lf 67626072629275)) (lf 1056889) (lf 1117002666804314179))) (node (node (node (lf 9961448981879765196810) (lf 9372080975723843518480) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 8523341883) (lf 10805100582) (lf 8523341883) (lf 8523341883)) (node (lf 1908965) (lf 90167335764004) (lf 1908965) (lf 1908965)) (lf 3424565)) (node (node (lf 52228882915343) (lf 9372080991117006307372) (lf 52228882915343) (lf 52228882915343)) (node (lf 119860593524939) (lf 1157560360539963508) (lf 119860593524939) (lf 119860593524939)) (node (lf 140753663492272) (lf 1126027458379579430) (lf 140753663492272) (lf 140753663492272)) (lf 3244399)) (node (node (lf 12684992677) (lf 8855365006862502707272) (lf 12684992677) (lf 12684992677)) (node (lf 14564368595) (lf 9076743917160580661260) (lf 14564368595) (lf 14564368595)) (node (lf 2056315) (lf 1126010965705211978) (lf 2056315) (lf 2056315)) (lf 1080956277062393896)) (node (node (lf 65425170161703) (lf 1107962482066202636) (lf 65425170161703) (lf 65425170161703)) (node (lf 8191345281055680184474) (lf 1098993765584617486) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3326211) (lf 1135020364117164067)))) (node (node (node (node (lf 4899151877) (lf 1144046255204073507) (lf 4899151877) (lf 4899151877)) (node (lf 16711622839) (lf 17247879182) (lf 16711622839) (lf 16711622839)) (node (lf 16980353181) (lf 9224110711864247484442) (lf 16980353181) (lf 16980353181)) (lf 3244303)) (node (node (lf 14228357272) (lf 9371765731446508404766) (lf 14228357272) (lf 14228357272)) (node (lf 1564857) (lf 1157540564901183538) (lf 1564857) (lf 1564857)) (node (lf 9150666052579048063176) (lf 909817292064899108) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3244363)) (node (node (lf 1351717) (lf 9150548926545760272430) (lf 1351717) (lf 1351717)) (node (lf 43435743043599) (lf 7748326142271943819276) (lf 43435743043599) (lf 43435743043599)) (node (lf 1675405039931916340) (lf 945853785665323058) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3219847)) (node (node (lf 11879702673) (lf 9298122896727891165262) (lf 11879702673) (lf 11879702673)) (node (lf 14564384979) (lf 1107970178647539726) (lf 14564384979) (lf 14564384979)) (lf 1144052310303523002) (lf 954858784151855150))) (node (node (node (lf 1155085) (lf 6715326490739862650896) (lf 1155085) (lf 1155085)) (node (lf 12819325083) (lf 945844442769276954) (lf 12819325083) (lf 12819325083)) (node (lf 14967038111) (lf 909811792090808346) (lf 14967038111) (lf 14967038111)) (lf 3522847)) (node (node (lf 1261056277933719577) (lf 9150404808059149271080) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 614467) (lf 141303753916486) (lf 614467) (lf 614467)) (node (lf 8389533741) (lf 909824986230177830) (lf 8389533741) (lf 8389533741)) (lf 3424599)) (node (node (lf 1324083581899038754) (lf 9371864823832450269238) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 101553901283135817486237712) (lf 76970511876108) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1684412239320891446) (lf 1107996566926999622) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 783705503086960656)) (node (node (lf 133603213631667) (lf 9150666042126304673878) (lf 133603213631667) (lf 133603213631667)) (node (lf 14564384921) (lf 127550328455182) (lf 14564384921) (lf 14564384921)) (lf 115457138711704186634616894) (lf 981884780365135907))) (node (node (node (lf 112160656195725) (lf 9150368766067990708240) (lf 112160656195725) (lf 112160656195725)) (node (lf 12685107381) (lf 90170758905892) (lf 12685107381) (lf 12685107381)) (node (lf 1777825) (lf 9076743924857162055706) (lf 1777825) (lf 1777825)) (lf 3359023)) (node (node (lf 119859250970779) (lf 9371909852132142661672) (lf 119859250970779) (lf 119859250970779)) (node (lf 1468220762757849154) (lf 1157560358258262098) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 13503584177088541573198) (lf 111058056986662) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3342691)) (node (node (lf 127555698294953) (lf 9298239977124063477814) (lf 127555698294953) (lf 127555698294953)) (node (lf 120410953392339) (lf 76973196492812) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528440393785) (lf 1126035154961088582) (lf 66528440393785) (lf 66528440393785)) (lf 1134992876326379548)) (node (node (lf 12148170917) (lf 88520081391628) (lf 12148170917) (lf 12148170917)) (node (lf 138003542139083) (lf 7382548494) (lf 138003542139083) (lf 138003542139083)) (lf 2105593) (lf 981896874993221667))) (node (node (node (lf 1140973581) (lf 7600842268271616311320) (lf 1140973581) (lf 1140973581)) (node (lf 8523341871) (lf 141300800765990) (lf 8523341871) (lf 8523341871)) (node (lf 1876133) (lf 801730898323456036) (lf 1876133) (lf 1876133)) (lf 3522875)) (node (node (lf 12819095707) (lf 9150404811357684154414) (lf 12819095707) (lf 12819095707)) (node (lf 1679437) (lf 738667307118739468) (lf 1679437) (lf 1679437)) (node (lf 16846332147) (lf 1108019656671526950) (lf 16846332147) (lf 16846332147)) (lf 3457393)) (node (node (lf 1433647) (lf 9150548940839411433544) (lf 1433647) (lf 1433647)) (node (lf 1745107) (lf 9224416948942327840780) (lf 1745107) (lf 1745107)) (node (lf 68727732002875) (lf 1098993765584846930) (lf 68727732002875) (lf 68727732002875)) (lf 783720897659125804)) (node (node (lf 12819292339) (lf 141297579147278) (lf 12819292339) (lf 12819292339)) (node (lf 9224371956382669815962) (lf 1099005860212703246) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3482023) (lf 1135023662652096547)))) (node (node (node (node (lf 4899282961) (lf 5756068777307456864272) (lf 4899282961) (lf 4899282961)) (node (lf 12416524441) (lf 137449758998542) (lf 12416524441) (lf 12416524441)) (node (lf 6376054863) (lf 945840589646381082) (lf 6376054863) (lf 6376054863)) (lf 3408153)) (node (node (lf 1302681) (lf 9150512888952648220702) (lf 1302681) (lf 1302681)) (node (lf 1548473) (lf 1157559256599134258) (lf 1548473) (lf 1548473)) (node (lf 9150666052579047833768) (lf 945846089083928612) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3359055)) (node (node (lf 10773096719422698307588) (lf 9150666020136072118318) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 100949364644900102929465414) (lf 9076491715581447454732) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9298276040563618513076) (lf 9076843017243103920178) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3342715)) (node (node (lf 16174686381) (lf 9298140911126400680014) (lf 16174686381) (lf 16174686381)) (node (lf 1108007568621101266) (lf 90164651393038) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 8389566557) (lf 1116988373153112110))) (node (node (node (lf 42333143965709) (lf 8855148803294062952464) (lf 42333143965709) (lf 42333143965709)) (node (lf 138001260109979) (lf 141297579835418) (lf 138001260109979) (lf 138001260109979)) (node (lf 778329) (lf 1098962979258941466) (lf 778329) (lf 778329)) (lf 3260709)) (node (node (lf 32437673631771) (lf 8043681228427855724584) (lf 32437673631771) (lf 32437673631771)) (node (lf 15369674953) (lf 1157540566511796298) (lf 15369674953) (lf 15369674953)) (node (lf 1639378441600843820) (lf 1098976173398310950) (lf 1639378441600843820) (lf 1639378441600843820)) (lf 3318163)) (node (node (lf 2751782949) (lf 8855364996966898057270) (lf 2751782949) (lf 2751782949)) (node (lf 14027448465) (lf 76973196230668) (lf 14027448465) (lf 14027448465)) (node (lf 140204310323415) (lf 1098993765584617542) (lf 140204310323415) (lf 140204310323415)) (lf 981863889644052496)) (node (node (lf 133053390684339) (lf 9372081014206750490710) (lf 133053390684339) (lf 133053390684339)) (node (lf 16711885001) (lf 137447141064718) (lf 16711885001) (lf 16711885001)) (lf 140204578693311) (lf 1135007169977434147))) (node (node (node (lf 43431850270731) (lf 9371765723749927010320) (lf 43431850270731) (lf 43431850270731)) (node (lf 12685058221) (lf 1157560355171254308) (lf 12685058221) (lf 12685058221)) (node (lf 876611) (lf 1125984577426145306) (lf 876611) (lf 876611)) (lf 3506479)) (node (node (lf 10478164998020239958042) (lf 9298239969427482083368) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 15638143177) (lf 1157559260223012968) (lf 15638143177) (lf 15638143177)) (node (lf 13503584176538449985582) (lf 1044950569250865190) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3342697)) (node (node (lf 1425580) (lf 9372080996614564446262) (lf 1425580) (lf 1425580)) (node (lf 133055538430163) (lf 8560199054298754662412) (lf 133055538430163) (lf 133055538430163)) (node (lf 113643749955257345633878072) (lf 9076743951245441122378) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 1080950779504255006)) (node (node (lf 12685058213) (lf 88520081850380) (lf 12685058213) (lf 12685058213)) (node (lf 138003676356811) (lf 945866977925742606) (lf 138003676356811) (lf 138003676356811)) (lf 3195139) (lf 1135019264605519907))) (node (node (node (lf 5436219409) (lf 6420178592157042720796) (lf 5436219409) (lf 5436219409)) (node (lf 12819325087) (lf 141302814277670) (lf 12819325087) (lf 12819325087)) (node (lf 66528037642313) (lf 801730901007810596) (lf 66528037642313) (lf 66528037642313)) (lf 3440961)) (node (node (lf 999903581619609754) (lf 8855337970971087274030) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 5436448781) (lf 909804095508955148) (lf 5436448781) (lf 5436448781)) (node (lf 16577880275) (lf 945853783786176562) (lf 16577880275) (lf 16577880275)) (lf 3162487)) (node (node (lf 11142112670088899641358) (lf 9372026963314640552008) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 16443449557) (lf 9076897039547911536652) (lf 16443449557) (lf 16443449557)) (node (lf 13946306041455445885018) (lf 9224480037820018114642) (lf 13946306041455445885018) (lf 13946306041455445885018)) (lf 927836086473162787)) (node (node (lf 3825655861) (lf 17247289358) (lf 3825655861) (lf 3825655861)) (node (lf 6241820701) (lf 135247849963534) (lf 6241820701) (lf 6241820701)) (lf 3178761) (lf 1135024762163740707))))))
set_option maxRecDepth 524288 in
private def p26007 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd8c16482cb05b20bdc2fe8a9909c6121c28584bc8bfb11e455085e5871e2a3a2dcc5d508d211942eb85b886cf002c6d08122835718e41e2856f0226175c2ea85d30f8211942348591044606ac1b384b115aa16e61c2851c89671354265893e896311a423281130bae175415c84b106aa0d4c1c383630a3a12cc0d886630bc2191c2878a188b6b050c09c450f82263692259c5d70ba607940f6854915dd12c615c846908ca044c2eb85d50ba61a9c35685e10bda1a2433481b1035e07940f681c30a3e2bbc23c8549156a2b7c1c38de886cf175c2ea8ad115ca0ae428e851f06c6070c4e741ab889e11241f7822308d20f1408985d70ba61ed415c88ed147e06ac2318dc31b7a1b4c57481e50bd21524355838706a90d961c78ddc8357274c11187b508ca044c2e484b1035612cc1b1836506ce0b2c164830705b227ac016850f036237743308665084217742f286d90c4e031c13c85b90e4a17f436084410b6a2b7423c8dd68b6b139c243450f88b211540f68ae908f20b82259c2b908ca044c1a986a50d5a17742f686d90df619a428b8513036237240e181ed14b212bc574847902622b7409e848883570ae42328113055e0aac6cf81ab06a61a9435685dd0bda1bec3348519036237240e181ed14b22ba423c8157026106ae4e982b908d2119408985d70ba617241b1850f035e198c332866905960b242f085e50bda0c1c16c86890c4e1ab44f58355005a0e1c210852b018e2ba42da82790a921cac55981e50bf20b4c31a81ab00da03d2258c2230f6a14240d381130bb217542e982ab054a0a744d38d9f139a12c4287892f0966078c477815b024a249c47281350902257c56e847903f512c62e985d90baa273415c811306a626bc35685ed0cd206c425881ed131e2ba415d8479130611fc56e4d9f8572143428589cf835e376c1a949c98d7e1ab24d3c5d90bae17542e989cb095e273a476c2230f6a0ae447686670bd21b4c4c5c4a31b3d23b6111844f08920fbc1e281130bb2175c2ea85d3035e128c6f98df51392273c26584c91246269c0ad82ed11da12e44c54df58572143c6f84def9bde118a6f9c2b90a2237c623183531bdf1b4c52fc6f10d551ed623481130bae174c56887b508f22ab456682b514be07942a483871bd637b634485e10d9e362a6f5c2b51bd30b6c16a4a5f82261ef62518dbc8f6b069c08985d90bae0aac14e81fb15ae07b40d886630cce17842f486470d121c0436987b5159a154c3de853514be25523dac465022617642eb85d308aa11241cf8aad0f6a04e409d813d09420b6416984cd09aa25623e0c7c10b1a378a6f3c5d90bae174c4ae8955099225026f2c4630c8e1c5c3674de3855e0a746f0c18302c5297e26284628f8318e41e281130bae17542e98591044611ac3e081e503da151c5748ad70572297c6efc5e91bb31b4c6c5c4a308c5297e15c85d70baa199c35581af06a6070c1b1852115de372423b8a5e8f83069c2ec85d70baa174c155829d1bb2377c0fd8d8b05721eec3de87c10f862b4426584730356143456a4ddf8226175c2e98545070e377455682b51b79377615c83550362376e35686bf0cd1376608985d70ba6117c0d886690bda1ab46ed83551bb20e1c2a24ddb89462b426ecc113036219a42f686ad08be0d542518dd795d2373e1c78ab29b4b05f409d47b58bae174c15c87bd0f861ed42958ad69b17044c6de4639878a17542e9850307ca1644111823d0c7237046d28d8a9b97050409c4da59b1a36945618ac70946370a6d2c4a71b4a370c5214da5806a36941758dc315d20c5455b4dc3822607b46dec4631b7a06c26c5c3c502262a7454982b70956362a6e0c5d70ba60e742a246398baa174c281859107ca08f46e18639152612ac15b83c50226362e23186d10bca1a5c6c54ac58c8e178433181b08c73140c1f285d50ba6164411e83c51b86113c11186391b9e0a9415880eb06ee025c053835c8357044c0d5813b14a3363c33146398946119408982ab054a37040f18639158a29446e58aef1bab07b40d84dcb958a176422c8449055e0aac23c8323156a054452d8adf062a138c4664a51856e372a512c6d308c518e62ec85d5144a29440e28dc90cc2199c2ee85e90c721b4c23180050f5a1ebc25b8122944b0adc23186d30bd2199c512846505ee36d2512cdc91b8a00d45124dd38cc2374638986389b9f0abc14e81710306057a6e6cdc91b9736f42314dc9838a06ba6e1c3c5022637246e146078e26181a6e4c2f7147e2b0c01a8dc49b8f0ddc04e4dc5856e129c6d34dc388ca36d26e0c5d70baa0de428e4dbf835e36f63698dbb8de2199a6dcc2e91b6f002c34b87050bc536d61bb82ca9b6711e45744db18a6224926d7c52f135107662eb85d503b2147a6d6cda305d536ae1758da98d7e1a6a6d3cda305d1296e52d814115bd36960898da39b2e1a5a48ec2d70f4b366c34a479f856e118a3c7c5d70ba61e3c3d2852d0f3d246e15b85d90ba6246c48e84c905d5368631c87130bb5367e08984629b3b1b3c6cdc7170d11366651f8ac307962b426cbc5e51b2b1b4423148f18bae1754478890b0a1a24326c9c9a10996266a6c8c7050da1363e38b86469b1b0ad415b8aa49b172a745168a93151e0adc2558d89806a0c541754d87822604ea6c2c11503590d3e15c834e86670ccc0c7848309d5) (q (ReplayFast.packedGroup 6 0x17de2ea85d703c2149e1c28520894317dc37b449f8942119424f45218a4e119c290470d855e0736155815681c3174c2ec89590baa257c39585d30bb225642ea895f096a24dc2e980e110f21c3449a801d139e217a070c8e70ba617644ac85d712ba1c3449a847f075a17544af85c9055e0a9472089470122023c4948881049e082c2af80e10e1605d42f981170399251e47385d30bae25742ea894712bd39062e985d912b21754395895e928f14344a340e1806e174c2ec89590bae2574386893508fe0eb42ea895f01c212d442f8051126d251e048892891cf174c2ec89590bae2574386893508fe17544af89470a160b24702847315bd22e623484968e1b174c2ec89590baa257c38684b5126d225e23982ca8e1b0aec2e985d912b2175c4ae88e71172120410685d512be17244a3850b07520ff472240e18baa174c4af8255080617644ac83350322041c2eb895d0b920ac42af870b0e1a17cc2fa862d0c361b140708081088202ec0778e27112d239e2e985d512be39042eb895d0b920aec4a3850b07520ff4473847d1c8b157c38585f30d620db2473c5d50ba6257c15d89470bae257428582bd0bb2256425b88e7055e0aac0ac81250a4e2b7c721c4e315c939062e985d912b217544af84b711ce175c4ae82ab041a082c45c855d12512afe1e78abe9c7f1c8c3904e3d854a0a740d582429c23140c7084e3b8a0a08fc0e04e3988ce070271bc2b700660b9a71acabb062a2bb2719c47503b313ec0ec4e3186aa38be00586ab0de2179a716c0270c8a17fe38985fe9c57379409d4e118baa174c2c783e9035524be327892f05a919fe2e9843908b915760cd8125029d09c61d385cf040a09c429782930aba384433f4e0d9c1a038a714c4490651389e14e844901fd389623782ca839b19b40e64e2388ee04c2710c4710261385619d842d1c3a385422e82ed07720b2a279c5d9068e13ca70fc5d909e5387620284070595386e17683249c3319f41494e1789c6136a70ac33b0649226644c806500c6222244cc89900c223f2709c12502b115262a484690a9917ee2fd86ca9c2317d43864e0d888218b439186c288370fec20d46538e46194a20dc41b1c19383e085841500a603aa706c3a3069a11041b486c31c171c8c3584e0999460f2c64d4e07877e15aa702c46f0591298e28281c084f709ec0b1466f94c2298c159462f81c60734317870f0cdd380e27e846a9c0304946ffc25f03c537f620985ac9bf7075c0df4df983ae02526fbc2cf0d511c7635f871c9beb363c34a4dcf84aa373a6f9c6490c2f1c1430b4ddf83ae06f26ebc23d02c516ee2e584250b753756264857e9b9f1734201829301c619f4391862c9b83174427582930dee1be43404db786ee0d7a6d2c0050002031c31485e90d320baa6d0c6a9158b1c1438c4a5982e2015237ac50108d51ad639386b48d3f1bd4393869e8dc31c4c3704a2d9bca04da490c6cf08c5240e2ec85d50ba6249c49084b5120527ae1e68724939f116415882af00a2021a4d7c4ff1b81269e3e182d293071afc34749579b6e0baa2f1c5e30015254e6e886448f7717642eb87ba8bdb002c2f5c5ed0bd5251617587a505a517c62f8864e927f193c16b892f8be21a4247cc2b90e01185638b861491df070c476c3630139190e15a83170c8523960898ac5027522be15a81130bb2175c24b849905b204f416981370f871a3c35f864c8f83198c2dac5e10c8e16d23dec5d90bae120c24289548e4b0ae439247bb890612144db47b585b60b4a392c38f0e030b5c1aa86978d121c5c3534643894e36b2167c7050d2d06ae2ea85d30356164c2c7846709ee13f42818505059d176e2ed800a8b1b05c409942cf8446190c14e82ab03f6044c2ec85d3059e2a5c56b81ed06a6198c33385e10bd2191c3698d8b0f761f0c265813a859f0ae4111864302261634167435382263752167c2230c861c04089845908920b3c0f68a4306a62b1c2f2c32905e90d4e15c803507960d4c1b182cb05ee3712167c2b90bae174c55082cf0f820d542978531138d0b3e15c811305ea0c4425184630d9e178434485e505720d441b182c905b20b3c54747018572088c321829d055607ec08987b50e4a0d443de87010946118c36785e10c8e143c50147bd85721ef454f47c195260f2c51647018bb217540d886630bc21c0429c85370a1636f426289568f6b0ae43de8aa08e4b0ae415282230226113c158872505e60c1c07587c10f6a1ef451647c18bae174c4a7852b12a51ed62ec85d7055e0a743da852b12aa132c0c188f68f6b174c22482b1053a220406080ff112d1c962ec85d50ba61c946f3852b12b225144af84cd11f2056c395c4b711cd1c9622c84490645190e14e82ab03f6044c54e8ad115ca2ba40f681b10cc619a42f085ed0e021ab46e78ad105722ba42ea8455089214dc1a8850b073e252a31cc5e9144916e62f886428b1b377c35541ab835616e4157829d08d616346f041ab8c7206ac39283c5022617642ea85d3055e0aac152846708ee11cc237859102a208f454e8a4b03c62a7c54c84a309c605044578df311bd1c962ea85d3152e1a962828627847a16422dcc5d50ba611a42c8823d0b7117f618382ca8bbb0ae41a945b9835618e41e285b902262a5c54e8a9f0572119425184630d9a1b4c2ee85e90db21b84355835306aa) (ReplayFast.packedGroup 6 0x37e0fc8548814701ec2f9862d0baa174c2ec89cd0806040c02685d71396116415882af011621b405189ad01be1434496885f007a23ac09280e30122093a071c04d0ba6176422c82af0562022c43685d5139a100c081807b0be618b442f803f04e2028c15d89ac81bf17642e9807b0be6028c4d687210c5a17544e68255080617242d1856f0ba617642ea89cd04aa100c081844f0892037c05d838506ee0fc456a83cd1389028e2e985d90d6217544e684030bae272c28583a906d902862e985d90baa273412a84030206038a03dc5d30bb2040c2eb89cb0c3e01ec43e83af041e02da03dc04d0ba6176422c82b1055e01ec03ec08b10d901ee2e985d70bb2272c03d89b9074e1b0c31985d5139a100c08185c901460a4410280e10142228c211844100fa03d2051c70b0ba617642eb89cb00f626e41d385c91206156c297862e80f7174c2ec807b125a1c2c33e85d5139a0954081804d0bae272c2e4845905620abc05180a91146038410282730526240c048808b135a21b41d4818d0316157c47088eb08fa232203dc5d30bb2013422c82b1055e021c43685d30bb2175c4e58159074e26e421f861f07fa21f4105867d0c6617544e682550206172405180a911460384139829300f603d20acc5d30bae17644e5820b0baa273428685c90e16157c0ac847d0ba6175c2ec89cb03860364026845905620abc155808b10da00fc138840102ae199a200c2bb0139056623e85d30bae17644e5820b0baa2734286825508060abc15581c9022e05640a488e087fb082c08183af016d023e0b8812e80ff17542e985d9139a100c1fe8883012626b2027c17102bd01362e985d70bb2272c03f887d041e0ebc2ea89cd0b92023c20183fd0802220c4d6804d0126013c496886d0a1a109c2af847d00361c344704427820a1c442fc86f6866326b4049892c811f174c2eb85d9139601fc43e820f075e041401b85d5139a172422c8449056202dc30f86210be617d431686c510be220c0728e271146023c220842706522692047c5d30bb2116415782b1011221b4224832f066226940268307064901fe01b85d50ba617644e685d71396172422c82b1055e027c05280a7011e228c07089b90112220c080820504e60e9c211886d080609546e7807f1c19240e2ea85d30bb227342eb89cb0a1614344d680911259023e2ea85d30bb227342eb89cb011e17a44d6850b0ba6175c2ec89cb014a029c0708549137214bc57746238e221b2431148e988061102473caaf15820c5456e485f84aa038a333c5d90ba6199c23f885e8ccf17642e9866712fd232615782ab1c25225e310870f0d89220618a89a88c631c9c318487b844a36f2431c111022a292a2f3c5e70015217e24288e08cdb11d409846678902231a2f4c5d70baa023c0468520849f17642e9887d11c200844bf404d809a072e1c28896835b090c0b1404d8cce17642e989890baa263c25b88e904e219b40268863020e06b40d385e908fa175c4c685c9049e26141d4850b0396157c4958711011a17e443d86f78c4602da336c27108b20ac4157808900ad093e2f4847d0bae174c4c685d5131e1724047809310f624ac1d781cb8a1a093c0e5855f0cda1c8c38546678bae174c4c6820f040a21ec317c0a501c106b631781ad05560abc0a7462f8ba606b415582a503c624ac2eb898d0baa263c28685d90bd22a7c33385f788de1262138c2af035a174c2ea898f0bb22624152817504e117a60d685d70ba626342ec89890bd223242408a55027e29fa2f4c1ad055e0aac0ac41ad8ba617544c785d9131206b413845e19b3a118a0d6c17103590726081862e835b175c2e9898d0bb226240d68481119207242f081270ba617644c482cb070a390a2f0c5d30bb226242ea8271131d12be23a81e1026507262e985d7131a17644c481ad090223242ea898f0a1a178449541ad8ba617544c785d91312072449585e10bee174c0e4892b08e21f8c3f285d7131a17544c785d91312126423484790dee142c4c282ab053a075c0fd80e110be142c257859b08c61b4c2f48879150e0ddc0d68a7c90f317542e981ed0e562bca42fc5d50ba629ac2cd8aa30e57164412081aa8def17dc2ec84710bae12642e986f7039224ac33381d7153d1bde2e981c903c224aa2f0c12504e312dc47441c98bae174c2ea898f038617dc23887e30fca17644c4845905620abc155829d095e0724719851f09ea13e404581fb10c60384083819108c6070c2ea85d70a42174c2ec8989131e12dc474824f0fca263422a84490da617a435585e1035225840ad890304e20e7c4c345e186c62a843958a968393174c2ec89890baa263c25785d7131a082c127850d038617dc23881170fc61f942e486f7039219b42f9870b0abe0eb44b68463026212442f046f78bee175c2e9898d0baa263c28685d9131212bc3f187e50cce17842314667834e0aac14e847915062bbc0fd863983da03822f0c6cf0bc21a2432385d70ba626342ea898f0a1a275412785f708e21f8c3f285d91312116415882af0932125c09e82d901162a0c43181370272064413882d5156917de2e985d9131217544c784af0fc61f942eb898d0bee2b7c286859b0a162b8c37b85030a0a13f45668a9915c218e40d6c6670d5606b4395c52f06a11bde2ea85d30b22088c11e84631b7e2a62366c6cd08c5))) (q (q (ReplayFast.packedGroup 6 0x58c11d83f101e211641948aed15660bd44a4897b862e2b0a4bcc115036125de38b868912eb0ad416949738b62138c02648bd86ca25dc24088bc92a316c45408a9d15a22b0c08981ed12a1253e4a68abf147125361e683c9146922ce2ec85d7129e253424088b291bb175c2e9804d138e120446e496d890625f24b5c5d70ba616c429789c692a303842eb85d5079225444a785750a5637724b4c5d90baa01344e1857512d503c623485d50ba603c42c88241035627fa4b3c94b0d152596254859b1b1625862c18ac50da1257e252846291a7199c3de84cb11a6236453e83cd1451037e2eb85d301bd24fe15a893f1b0d244e2ec85d3111628ec56683cd122626d426589b092bb17642e9861c92b717542e98997133215cc4c84959856a269c6c3494b8e0a1bba47fc5d311fe2a024a4cad113d628fa499c5d90ba62ba45638ad7062a0f244994931856a112422783f115162bcc56d8aed02260e3c4a3893105e9251e4a38e351591251e5798adb148a2b241e58724926b053c24f4931862237b416b492d94762b042568035079e0baa078c0f108b21124157829d144227fc503892d08f2060c50b83291426058c11d89f7126a0f144988223142e12a423c8a13056a044c2ec85d70ba615240f284630d9e1b4438b87050d12191c38c813b0272161435884cb05a624de24289a2926b17642e982f514160c541e789339b26241a498c38702c6088c25482b5022617642eb83c508c61b3c36887170e0a1a24323871905ae0b542c286b10992247c2428136925b03c44968a20925f0244059492d943a281c15a89ff0226174c22c8449055e0a740c18a170652058c25485b1044624b417a8a0b062a268411d83cf13ed24b61e2892b8b0a365c38c4929822a36f2493c4a908c524665688355094a37ba48bc31105e923662ec85d712f6270424288d8915717642eb88aa922b089451d45eb801617ac326487b822a21ea481c29d055607ec2ea8aed15022ba454e8ad1022607b41c780e1129615d4480c5731bb923fe53e8a290b620e3c1e689b48c730a7415581fb15662aec55b8a730c722a3a47bc463001617ac36a463795da2a045748a9d147e07b411288e481e3175c2e9845908920abc152829d144227fc5038a0302260ad44678183142e0ca40b184a90446090c0788a0f0c6e1ae41c388c99192152235cc2b50226228a31bc3c507920bd450543a78bb223da078c0bb02c6285c29489d108d217642eb85d3069623fc2a188d706c2282c06683150c5a21f421180f10c6e1a1435c8391074e26a448584cb134521f62ec85d310fa241247fc5d70ba623f61ce854891ef239425980e0919f233c51048f58aea256a475c5d70ba601344de847f12f1237e49d852d132922a62ec85d7136e14b44a4488b8cce22a426583658bb2222a03dca99155e2b8403d83651599234e2ec85d5026a132c46f857311b1222e46987bb12e9199e2eb85d3009a199c4458483130123562c28da106a923362eb8ab315ba2ba456887bd071e233429688d50f7625da454c5d90bae22a2474c48109062402455c91f1156121447f48e38ae61c0246bc46907ce0d82467c29d055607ec50b89ff143a280c31cc5b10c7123362eb85d3009a26f424088d6919307946de48a9922e22a4240891490ab1a2442a48b7856a0b5c005857b8d121c5c2ef45778aee15ec12748a39bde0d523dec5d90bae228c3de8931090224ca356c6ad06a922d653f807b1163239454c48a38bb2175c45a88b708fe22c244ecde50271225e46688cf08fe22ea445c5d70ba6199c47144df8b62137a2afc5d70ba6157a441c5d90bae242c484847f11f921f64cc84cb1325157e2af887d0a5a14ac47a487d8ba6175c2af80e10a5e2462376c7170dd921be155829d03f601ec070486d88fe2352430c1ed152d217e36b846290ab0e1c16b479f88b2115417047218afa15e412747118dee26842ba899e8e17119416346f78baa174c4b289690ae6259a362c4c910aa018c44646b189aa1334026467d947e0f3c57646338da21e7a317c113145918b62ec85d311422274265888a8c471fcc231462188c63674169461d91fa25cc265896e8bf3226443045f5833a021a2f9c4ab09b60b9c6d486f28bd310bc2e3455f91ee36c448b455b86920694044452784d216aa21fc3391c35109e1a0840708b90ff62218447061d0ebe1d98433067611721d4c1030b9a23a21bcc4f906f20d7a107c20f075e110444b80b686db13f42c84331925e04e2148c50708d5062e27f818a84e30c1c02b424f840a174c2ea827110de0abc14e89ab049e060c2ea85d31356249c0328a1684e71b2430e4271856211641578088849f17542e9804d055e0a742668183124d081622c8e28831b064419a80808317175c2e984790a89056627a846d014711e423540a1892211aa045c105041e0ebc05b86230abd01fe27a846a80fb11cc235407b94fe2b840f68a98809b0284026807b00fa27b203dc5d50bae149c2ec85d300f6220c04989ad00fe175c4e585e910fa083c1d780a10b92116422a847306da0b2435882e10be611f4385855e80fb174c2ec8459055e0ac4026808b10da01f4050c5d30bb201ec44185d5139a175c4e5850b0a1a0cc203ec077143101ee03d85f30c5a02842e985d9009a0a9415780a302ea23ac22c82b1007a01f2071c4770591) (ReplayFast.packedGroup 6 0x150c3cf88d71166226a2abc47b1c7a1e7c456451f8a3e07e423d451f81be175c2e988fd08f5063e2ab852901e2174c22c844905560a740c78329150222ac48781e90b6207ec3138a8a831f155c294816301be03c422c844905560a740c781fb1c7a0ca40f488b303df0f9c17a418f81be38442ab815f02c611a423285d90bae175422c844f08920a9411d894d08fa127c19482d9031e06cc28f886d07e60bc470781ef0a1702a41ab809883df037c23482bb06b9063e224845901e20ca406f8e1108d211942eb85d50ba6157c0c781e911660c7417a8abb06ae16c428e824f124a24442858ab483d32134479418f8abe0e1c3c7844908b203c419480df1c22044c23484650bae17542e989d315662bb416a86890d1e1c5c35f86950c9a257409d813705ea07bc0f483570a3a2b944268313031e14b4127850b1221063e2ec85d70baa247c491818f0b3921362eb85d3121e14b4485455782c603c42ec85d7129a127c16c8557109a29cc54088ab14d60ad416981150d121c5c34a86cf110e09044938a8a910f03c423485d50ba60a9414e82431452163c4808031078a29dc25582ea909b14a414e82ab03f6175c2ec849f05b2088c06f80f11c2205f471e8639153a0ad40f6884d070e221c16a484d81c2037c224845901e20ca42eb88d7116624ec316c52b1281155e224845901e20ca40b185d305620abc313823b1c4e155c54088ab151618b42d88061011221aa2abc2b101e2058c11d8e2701be189c2eb85d9129a127c16c844908b20ca423e815f08d211942ea82a502fa274c5598aed056a25641c382d50d121c5c34a895d05e20bd44e78e0f06ae14745728557036602a404c455782f205ec0be85d90bae1754426855711a201940368313108620fc2cec59d1b8123462ea85d311a2250c285893891a304d429688d092bb28fc0188ab3056a2bb44598ac30cfa12b4175495981be189c2248459065211a4227836106ba0fcc15d82f0929b14a423d490181be11a42ea85d3112b0f942c748878d121c5c33183528e0f1bc4383485d92be12942cd89608e371bc438d47bd8a621ef2426c84d026a2254030885c909b221c030884c914f17642eb88a71216120448448e38bae174c487852b1215237e1f581aa9137050c44b48659136018443248b191be266241ec7bb15d11f9e032806d10791f062eb85d50ba626643f38995132e21f45748a9d15a22bb429689008963112422783f108aa0e7c2ec85d70ba605dc25888e9129e26744cd89a10a56132c57444b190fa258c57640df8ba6175c25888e3070e15240f2829d055e060c0b1822301be11e43cf870d0f8222944588a7e8f8312c423c80df0e1a1e7c2e985d711c60e1c2a481e501e20a74157818302c6088c49b811302fa2a7456e87c10361238e078829d055e060c0b180df08d217542e988e30b1e09041e28e3d14e629f445588f891c703c414e82af0962060c0b1844908b20ca406f84790baa174c15282430f3e1c344a688a5155e2b745718acd056a0c7448788e3121922962eb88a4929b03c414e82af0306058c0af8479126e05f44568add0a860d9249bc29d055e060c2248459065217642eb8a8114fe22ac4ae8667112e132c49b48ad88921164078832908f205f456e87bd026a225c459806500da0bc417a89cf019a20c244bc5d90bae225a258c0f1053a0abc0c1844908b20ca406f82ab03f611541cf85d70baa174c0b18223115a18e44988903117a23a418e811302fa157c487890b121a2a8456b85731b3e12c2456c0f1053a0abc0c1816301be09044568e3d115524c614e82af0306112422c832908aa0e7c31c8903063a21f2474cabb12622bca45ec8bd150d21e643c8aa291b72abc570838f159922fe2eb88be915b037c23485d50ba6163c12083c51c7a29cc4ac8a86915729cc18e8a8090db112422c80f1065217542e982f51166243c486890711e215cc57840df81e20a74157886d0306112422c832908f2113c313816304760fc417a88b301be150c38688ab1159037e06f886c916725f44bd8ab2915b112422783f10bb2175c484890b120e229c4a7848115c522ae224844f07e2116419485d90ba622ac5398a8114fa2a2c18e894d1b2522ae2248459065205f45598add1b322b0c4598317026a232a452c8ab11d222b423f88a490db21b455b8459089e1124157829d0c4e2bcc194818302c608ec1f882f5126522fe46c88db08fe22fa4c0c70d06c925fe11d81c092c717542e9844f089226644cb895b0aea0fc411d8962917b29cc1c78a7c86cb175c1b288bc92b31c9453e486d8892119422c844f055e0a74436862708f60ca40c1815f02c605c411d83f105ea0c3c4ac81b302621244163497d86360c74552462788d217542e9862692b311a46ef49498b362ad2436c2af053a060c43649358156035a498c38f15b521b622a8449073e03c42ec85d708b2113c15782ab02c6375c11d83f1129207940d9847b06520bd447f886d05b224d247fc44908b20ca45768ab315861eec18b895a90db112422783f108b203c419482f508d2175423285d70a3e21b45398aa5156a05f418d88f090db112422783f108aa0e7c078831d126223fc0be89588f772acc1c78ad086cb175c1b287bb10d92526224844f1bae058c11d83f108aa0e7c078855f129205f453988ff15152526224844f1bae)) (q (ReplayFast.packedGroup 6 0x2502148c45908920c8c0da8e11011611ac2838639053a0aac0fd84f90bae17542128add15d22b941d382910aa623d40704425856a044c25484b115c22b1c18a842489630a7415581fb0bae174c2d8886f01c207b454f8a930aa62202148ce110a0e18e415a8a9d15d22b0c2568dc283b30a4471e81ab0c720a7415581fb036a022c2ec85d708d613e40b1817703b218dc25884a915462bcc57881ed0aa60384262895489630ad40a1862e874f2a740f68ae8852306d40458290866b08ec49a81c0809b2acc55b8aaf157618b42d8804c836f0a741578182836b0a741578de1055e0a740da818300f738f4120845508920e7c31c89030446044c0db820505ea0f1403d8335063a233a19ac63908aa11241cf8903040a0aac15788cf02fa055c45341b788aa11241cf863912060a7415581fb08b20c8c0db8aa315e607b41d341b7889e11241f68903053a0aac0fd893312a2157c07086b1066a1f020dac08b08d6175c2e9844f089203c411d84fb07e206d45598ab7155e2aec5188aad156a16c42a983cd138d06d6224844f01e208ec1f884590bca1884078823b011611ac0da81b709f6088c06f8113128e12c44a781770e1a04b425284630d9e1b4438b87050c8e1c6409b85830b36296a310c449089e03c411d83f1011611ac0db84fb01be056c31087170d1212c417a831105a60b5c38682d9107a236c47488d3114912c6224844f07e211541cf85d708b20c8c4a3894f1266157c25888e70d621eec572855313651886224844f01e20fc422a839f0d9e1c343108aed15c623a43cf888a8c43037c0898621124e20f2310c70d08aa11241cf845905c2244c4664619811626ba285c4ff0476142a2fbc4fd0b1d17266de846303ca1b3c2a6871710a9155e11d851f8a02142e0fc81c089d707941c3854c8943175c2e986890c8e0b5c2ab8d8689232a1c08a8a73056a17542e9845508920e7c53e88bd05ae1a2438b86630d4e0d541a883c5092206bc11187210b262a2a248c3630bae17540e185211506154c28889ba88fb022c23dc46f115d10962f083ad856a1ed21d4c5d50ba6090446f8592866b0e3c430431381160ac20f4c08b115e119c0f442b188de11aa105c2231bb907a604585d70ba6151c2a281e5070e24fa0eccae30c422a620e6c6bf0c3104a615782ab025205420c8c501031f07e42a3417b811617642eb85f682f3147c33340f18baa174c35240df856a0ae4556408b8116037c078845908920abc14e83290306058c0bc88b3115607bc71e4179853a0abc0c1816308921164194808b01be11a40bd847902f207bc1208d8d0c72063c0c880cd015a0d820c7c47901e20a7415781830116063c09e85d50ba62a842ae8db3150e2b1c5798115121e243409b84a9006615cc32782eb0cf21a720c8c0f1053a022c155847903f60abc0c1818f027a17642eb85d3056211640f4878f05ae1a3c35f864d011221a4426852d0f6612cc09c8a8082f30a7404582ab02f611e40fd82af0306058c2248459065238f45398a81150e0ad4443878f1239022e224845901e20ca414e82af03060ac4152862702be058c11d8e2702f2022c45982f1139e383c0c8817b08f236cc18e8ab6832303c414e82af030622ac089818f027a04dc32786790dae17642ea85d30a5211ec23e84910322018c42d873910b21b14576857108c506462eb81cd0bb217542e985c91066224c4468891111221fc19a8191084a1b141d683a909d6128436341cd911e018c42b408b82f20a74157818308921164194818f027a17642e98795121e24243c9808b02f611e46d98a87098a28b20bdc2af039a063a045c1790c4e0a7415781830a52022c23e847a82f30ac4078829d055e060c0b1823b1c4e057c22484590652063c23285d90bae17542e982ab054a142c45988ab00ca01b435882f102f605e44e98ab3139e383c1898843105220fc422884104aa082c6d9815103b20494572850d1069082e294852d08f620dc23e81b31b82082c41a450b81e20abc0c782ab0a16157423c81568abb2a1c0be8ae88a170ac4078829d055e060c0b1823b1c4e057c313844908b20ca406f85d70ba6113c15287bd07e60bc44e78e0f0aba06cc42688690a56142c432486991420184435484d913e018443447bd81be11a41b080b10abb0a74157818302be063c23482ab0aba06f23c7c5d70ba61e3c6d780e08f1f14ac29889408117112422c83290bae242c2e481e9109a238c3c78905036602a4478808b10ed1e3e2ea85d3121e243447d88e30aea2a2c49f8aba8c5b138c559418f855e0a740c1818e8c43245445a459d8c5a24fa29bc5530a6d150e2ec88970a861214240896e8a8717642eb89a3090625c228fc7bd06c9063e0c780f108b211242a1851f150e11e419488ab114e29fa28fc543031e058c06f80f10bb2175c2ea85d308b21124708851f1c7a0ca40f78d8d1166243c453890d1212167423c849f1b662adc5798ac705b213142b980331289167607888b31b1a037c70885d70ba611ec5578add15c62b04262857300660bac34a87170d12191c16b850f0aaf0e1c0f285488a3f037c70880f10226063c2ec85d70a3e11e424f8db3156e2bcc16c82b5063a12a43104543831e03c422c84550a862a1c23c82e1126d150e0c7816302be037c0788459089205f46d9851f1c7a11ec1948add0aae) (ReplayFast.packedGroup 6 0x58c1118205070e1c041e283c905ea29da102c1150bae174c464407f8baa174c105820500fe140c44a407f80fe013454542bf863a1c92102c07f009a2a2c105820505ea0f14178845508920e7c15f82b5009a022c2ec85d70ba62a0453f8a8714d622f453e8335022a0d5435586f10da60d9423584f71506154c23189b7098a26f21b2c2bd08c6133c4754335857e013453f849114d50afe03f804d01e22a2a105c07f009a076622c844906460ad42ea85d308aa0aac14e8a81150e29dc54584ab062a03c40fd8a6b022a05e41cf85030b1e0f141f4846314521b5401a8daa82f31e3c2eb85d3116101fe03f804d14fe25cc543413b8b0a1c7434d4129801615ec1d64127889e11242b783ed08aa0e7c45e8a77062a256a03fc04d150101ee11d83f0809b17542e9807f08ce013403d872b157501ee03d808b022601fc02682b50962175c23385d30a8e07942a2838715da04ec38b86cf1b162bb203dc2b5009a01fc233811305560a7403d81fb025238445798aed10f203840db8127070e04ec38b86cf08c6133c268893e824f013403f8e1115c6119c15782ab06c20d741f382bf1c7a05e40b0812702a106de0708aed0bb2175c22c844906462b242598e350b3904a60db8129075206aa094c07b009a04a20dbc07b009a02c40db8129031f09040b1412991d224c446740b18356251a03dc2b5009a03c45768ae300f60e1c16d82d50d121c5c36782b5131501ee03f807b009a03c4579870d15c62bb415a846702260d7415f83650cce14c425184630b6a1b3a03dc04d00fe03c4233845508920abc14e839f11d201ec6f0804d00fe03c4571844f089208ec1f882f3057a260203dc44f08920fb419a8946809b01fc23381130116175c2e9807b1566013425485470a8a07941c380b1151e26bc06f8aad08c61b546de86bf0e421ab2058c5d700fe119c04585d3025201ee03f84670226022c2eb85d3056a01ec2a38545135e07941c3818f01621c8448c418f856a044c275413b856a044c09d40b18bae01fc233808b0ba601ec2a381e5031e0ad408981d9153901ee6f1818f016238f403d83e70849063e03f84670116175c2e9818f041504ee344864705ae1ac409d44eb895213ac14882d689d712a415a81130bc1082e15a807f0226082c11185771c72058c23181e502ee1b3c6c78d86841710941e282b50226082c56e8ae1094312a42d8892a8417082c1c382b50226129423186cf0e2e1a246f4420b80fe1c3410584670bb20d7415f866706ca13ac25082cd0992050c46044eb8cce175c574852b09420b340a188c28943116422483290a851096058845908921792105c2af053a082c11d8de084171124058856f08b2113c1f885e4816301fc23381130116175c2e980b1154a01342a3854503ca0e1c21289af151e2ab41e4820b1bc510962eb807f08ce022c2e980b10253063c026c56f009902c603f812908ce175c2e9808b0a8a02c42a342918d6238aa094c113036a363409484630d9e1c5c344829d055607ec22c8449064615bc157829105ae0b4c3c782d915d22b840c188cf02fa220a148c8b3119d04a6157829d025237820dac4a9095a2b0a03dc1b700f504a66c6845908920c8c2b7807f08ce113c11d83f3036a0d7c1b082bf070e04a44738291062a2b1c2d8870d0ccd0a46227844907e6175c561867d0e1a22fc46c848112d904a6233811305ae1a2434787170d7e1a54326892d0a8604f4094813903ca06f20dac44f0ade11241f9894f036a22cc4738a17062a2b1c2d8870d11b906d622a8449073e363422c83230ade17542e989631342267c41e88db0ae2109203fc1b5011611ac27e807f15c608145768abb08b21154157829d030628840be831d05c2220a03fc1b5011601fc23584f5135e037c089829115662abc55a84a908c61b4438286e5040a0bc417b862d0b3612f2148c2af053a37840da808b00fe0a444d780df0226175c2e982230b9212a410282f5078a128418e8a0f140636f427586b88b9306d404589af00fe11ac27a80df0226175422c8455055e0aac56e8ae50b920c4417a83c51232166c0ab82e1059a050c46245c9836a022c03f8291135e2b4454e822301be044c2eb85d3040a0bd41e28701070e15240f281d9894a36f203fc07f036a076455d84b1835609041b641d983b2378a212c5d90bae174c4d0899d13361204265862e86db17542e9836c83b301fc0da808b052226bc06f81130bae174c1118e3d04822b245768aa31c6a12ac2e4407f83b22a940da808b135e2ab41e48aaf089e11242b783ed00fe18b44b4407f83b22a940da808b135e2ab41e48ab301be044c111896500fe2ad20ecc291036a022c4d784250962113c224856f07da1164191855f0dee1c840ec44b1811626bc06f84b10abf22cc18a8a0a8963088c25484a18226175c2e984630d9e1c5c34484a105ae05f41c388c9140510960da8291011626bc5688ac30792113c224856f07da1164191842509620762212c08b135e2b4456183c9153a113c224856f07da1164191811304461094258c8b3142d109604585d70baa267c4ce846b1b3e13d45724291836a064604585d70ba606420ecc5d50ba61c420dac1b503b211642248291065207ba148c29d055606d4045846b0a0e07ec27c8e110bae1164224832305222b245518af315c62bc471a81ed0aa6)))) (q (q (ReplayFast.packedGroup 6 0xac231ac2f70c5b0d8c165462b88de381416383b1081a1172314c3b5064d189e1e283548c47154424b462180222cda30cc1c51b09184616c83630591183e2d785908c0b0b5416c86050591171e2e384628be717cc071460b8cd23612302c36306a1180e23b81328c030d1404443c38786026a0efc1df026517ee18682ca8beb01dc02345f385b20b522f7c1490bd3003c08f411d827a04722f2c2eb1bee16da2f0c26706b1177e03b800d0bc613ac02345d9838a36142ebcdd302451756008811e80fb13dc03e45d3844616aa2e5c0e500b5172623b82ca847f141411f81be8b8f27241a845c585ce0b6417b82c68b870bf417345a789061302220c5a7088117060e181228b6f0f2c1aa45b59b520baa2d6c31705ad16ae29c83550b5e0f142cb424d85722352107c2b70be50416082820e839309340e445a98b9616da08fc111023d0b4615a82d085ab0ad416a411b8222046a091c111024504860888120823b044408e4081820e020205bc105016d168e2e685a285cf0adc17342e9856e0ba2172c2b705c90bae15b82ea8b4f1a1433b45a58d921a822cec6c90c69002e33c800a8af719e433545778cf218422b8c6790c0915b635f862a8ad71afc30745698d7e180a2b3c6f90cb9157e37c86548abb1c3c35b455b8e1e1aca2a6c70f0ce1150e39186748a4f1c9c35d44f18de21bf2277c6f10c510cde382833689db1c1437244eb8e0a182a26fc7170db5134638b8600898b1c4c37d44b38e261b62231c6d508c51106365844089631b0c22044918d82110219bc6a3066d0a4e3408292801717bc005447d8bbe002a1a8c2b906a10d5615c835481e70404079447b822a37220d7c115035d04e60898138826f044c09b42d7856a0b5a07ac10101e910fe216843e88b3174c2f444558bae381a227c5d50a4d112608785f4831b041c0c644258baa37f2200c2191c01021608780848107043c0414089821e0222043c10f010d03ae08580ea8753176427843a78bb213ba1b6c5d909d90cce2e8833286b317542d643358bae15b2198c5d30b8d0cae2eb856a864f175c2b443138bae159a07fc10901fd0b4e2e985c4855f174c2e142ab8ba61702152c5d50b550a762ea85a8852317542d3424f8baa1692105c10f0ab507a61328e0e83b30a4c22085fb0d0506d607280d4836319ec14941ad85261a14341418b8226372a058c2b5071e082a045c4631b221bba03dc32b088e0c9a026c04d00f6022c1ce818a811701ec026808b016206ae28182b0832300cc32140e18952137a058c07b009a022c0588ab315762adc31c85b10a0e093c235846d129102c603d845908920abc152829d01c202c4194818303de06b20bdc17702c505e615a81b081c311642248323056a01ec026808b055e0a740c180b1119e22cc0bd81b501c205e41c3835905ae11ac34484710e2e218c490417988b21124191829d055602c40fd88cf116601340458179150e157423d40e1836a0a7415581fb056a17542e980e1032206ac1c382d70d121c5c34a86cf03b22b1c2ae8033121e246c2b9890c83b3174c2d88622836f13e423541ab81160d840bc8467150e15744574191874e2a02070c5d501c2250c2b9893c82f70a7415581fb036d049e3938656816301ec026808b0a0e0ac203dc04d00f602c427e831281e30c1c0ba40df9b3618ea058c45508920e7c03d80f108b20aac14e81fb01622acc5478ab714e607b40d580e107520c8c0bc8de7099214ac45440b180f603c414e82ab03f61154224839f08b202c419482f511be2a0454389ff063a05e2058c07b053a15bc15781d9016209046f0407b824e01ec0c88a8f022a2aec55984a901be013453984630d9e1c5c3238a0702fa04dc09e817a80f7049c22c844f08920abc14e863903d20ca40c1807a83d3049c539811315762acc55b85b108aa11241cf8aad0952037c2e98459089e0c8c55283ed079226d44d0896b052106c60898330824f049c0c8804d0362056422c844f08920abc155829d0652060c17882f502c6057c1f880cb02f63804026808b0bb2175c18984670802125a0d8c127009a06c45768a8b1442157c0f441b1853a0abc0c1844f08920fb422c8323024e064406f804d011617642eb85d305560db40b1855f04460564212815f08ce125c24c82d9029e05c419a830f05960d8c16986890e2e198c35381b10a9a0e1c1a88a7d141e07a60be81e8836304540f281b0884b0c4c026436d836a2a045688ac302260f241b6838711450db6089808b0bb2175c2e985450a92119c0f28499027a2272093c44908aa0e7c02681271206233c498831d117a05f423e4127853a0abc0c1844908b20ca4227812700f70bd403d8162824f0a741578183089211641948455073e049c57688e90abe21f2093c44f08920fb414e82af030611641948455073e049c49988ff142d06de5458aa315e607b40db41278892116419180df024e12a408984631bc61b4438287190daa1afc34d84a9044608ec4a785850b622b1c6c48a42840b088c03fc16502c101360268a73040a186403f43658476058a102c07f009a022c2eb85d50ba6064410284fd06da163c2a3854504460f140f2838714d629f408a8ddc866b175454b8a9f15260f242cd899e84170f24380420588921164194807f03220ad402682af053a2a045458a6b14fa060c4ff84a9063a) (q (ReplayFast.packedGroup 6 0x5c459a80d3196e2994534889f0e4e161c2b783eb07be162440b8c1908ba1f1c06e80db074209bc2208228835b045408988c9113e034c65b847711aa138c182830302e22cd40b5816f0a522994534846106220bb42478e1709ae1ff40bb8277030e10840b185a30e4e15bc0c782390b523064159872d01b607f40d645a38b5e201408a8113102615cc2fb8cc28a1b045408988c9113e034c65b847711aa05ac18183a9197a0c140b7816508c2056423c8cbf084a11ac70184ff198632e42cd84c310261b9c278871b0a1a0bb424788090ffe0d343fb85130576188a286c46105ea1fbc1e28dd4896310ac22e83b30762038a247c3af0866038c1d8845c878f11dc2e482f3058e0ee42168405067611721d2c42b115d0cc627184c081a7045408980d311ba32f2173c06500c61d62069c8c9113e034c0b8887902be058423b825582e2023c46988d7026504961e4867081a723c408a81131192001c2308b3508ee23ac17e82e70d261a6430386e1098a297c092825502ca04cc0e188df197e14642cc859b1986024c069425585fa045408980070006118402584c301b216641c28cbf0b36330c069c0d306ee32e2069c115022617741e283cb1832063c120859501a6164c27e828908760cc2092c00708c204540898b3505fa0b9c34c8a5f0d261314370860711e223ac464847705c6299453480030fa60aec20687c9061e0cb422983430efe059402584c308060954092850906ea32e41a885dd074a0f241e384b10b45049608a8113119232fc2cd8cc3024a1ea4098850d0fda088419a8327091e380a092c7eb1192045408981c3024a145c3b585510902127c65d477f822a044c59a82fd0fa60b8c475840d061e0d0c464847702661dfc46f86ac91ab05840af812f0266235412b88d891e30d8c47548d784ae235a475c11502262324003846101c6172416c82f705ce1a546cd88e992ea32d2473c4e31979238e12080d491bf12bc46448dd822a044c18d8bae91b705840af88d984fa235e0ca82b291ab04cc10c812e8aef001c0018461008e13042bb86ea91a705c404782190265234603b8026919f1a1c259865c8fbf103422e47d982de0582300c60100a91e0e12e81608eff1dfc3f584b70fdd1dee3c187d90ef612dc3ef46018c02016a3c4c115022632f466185b119811e0e3c184b9096a1e223c1c7830976204a12dc25b02c1233621c82d29193044408a811318c9231621c83309187138c296c7b9102e14b440748bf8aa6225424648bd885a10cc1b048b5871e1792459c16304b2057a458c23101ce033a457c3b3084d22b618d82ea9157090406b423384660582454c16302be229e0cd82590565229610982b2914705ac0af48a18212042c11d80ce913f227c44e81150226299a44fc1110226291a44ec10b021a37e2341c23d07e1191609f81370d06191244dc10b021a025a44bc50706b922564c186dc9127118422f800d08f90db61a3836c91230ec4447c43308b9223628281be911712b41e782ea91130adc6d648879b1e366c16a852f0271220e28281bc86570ed41954881873a13fc1ae4541886a0a1c2a082ae8e4f099c15244938286123439381388143124c050487f85be127243ec3e505e521e60af827d02c121be203840d06bd1b4602d8057033a0222026c04d0da118ae026862a87b701341ed4427809a109a1d7c04d075d21b60268e1488bb013422e42b3809a0aca168c38f05a121ae6dd847a90d3088c0b1486582fa2392431c02b0bd9218609e813090b7248426f865c90b30fa406848578482058242ac113113921360bb8845828604da421c4fb08d5210630a8072907b0f2c2ee4837806a0baa172cda305c9022e04580e0906b2894419cdbb1b0920a60b082f30f83088c1e285828f7b05dc0af47bb81ca02723dac23b01ad1ece1f382f28f4b0c1c178479f894e18ca37cc3170df238da3cac50308d51a1634284c28f1f050409b47058e0a06ba395c953026d1c9e2f886de8e470adc6d346bf827a1afa313c62705e914ce2a985328e43260c4ba471d8e36161238cc17d026d1c5e01885ec896338fc2584713822a118a388c3c906a91c3e0898d948e1b03ac04a45f5805617d22efc02b0bbd1c166ed85dc8e0318ec6c781388dfb137c24646fb85ce1be64bb86948def03ac130809a8de310141f946ef8a0a37ea372c19907511b6e271868509811b6616c849a8daf0e3c16b46d583da04e2369c3e90cf9115611084548da3097c0c982b28d9f165c2c884090d591b2e4f289e305651b2651c8a3705651b1e0f68d848d8b154c28a46c3825e04f409b46c1833e0ea235fc1c3026119de0f68139027a19dc09846bb871e0b52279c47709e6068c0cf812e8d73077409846b786c60f142ee46b38aa21472358c37706b9163e2cb858f04ba0d62356c26306b11aae10b83268d4b140c1ae45c5862e17144ba46a3870e0b52350c14302710dce1b9835e8d3711cc1ba82ca8d1f0f141c3867c8d130ddc70243db87aa0f6c22e46858dc21b32341cdd10bd11a061ba835c8cfb140c1b0467b862e19e64c182d68cef070c6c2463385ce0b3c3194675867a0ea2338c2eb0cd737dc2ee466793060b5232ec4e30915195e27b846d08d517961e585e48cab0d8c2ee45e9827e17a2327c31505ad191e00785ec8c870b641b18e048c731e9417546378a0a) (ReplayFast.packedGroup 6 0xc4005437b86f60e0422e47c98226002a2f2c0350bc91f1e179833905e91efe203830e8f73137c31d47a988ee36d23cdc2b70636255a3c9c23b03ae06e40df846706ca05840988193050605bc45246a98cca1aa40d788ef0bb91e2611d81608eff101c071834109611dae0df821103811d6e18382ee8e6f048c398c205035d19f619c850310de140c33e889106bd1b6e1b78e048d73128c366469788f20ac2311c29504720f1c1c545d59b2a252c70b405d857237c201dc4a31995001e00384510896188c1a583ef07da042c0848241019d001e311810f0212042c08683c5000e0bb401d889b06c6015c02e802b0072228450080950386033c111870480bb0d8c188805d021204341c3838f016627c40f281f913b627742ee86a70d5e363c035c57b0e59019e0b385d480bb0b5c34b834e8077001c17686b900d500e601c802b0062276201cc9d7005a27d2003c067021e042c0038a11005609c44f3400785e20bdc033810f0216116c1568007001209c470f805d13ae00b44fa83eb143e129450a84e30db600ec01c882e8e5b361c4bc806982ee21a202ec06708b60ab470f810f021609c40038009005600c402e89d907d627cc2528d95129627a4087810909c6385c034805f107d1c2e25186da80cf019c311834b08ae112c084810d0ce2188c033870a83f70aa414d81fa8e170d2c15482ad053607ec0c188a1089611446eb83f08ce30e7c059453b8536060a126c38f1409019e23c82b1078a188c228844b069613f41f8870b00ce01ae4ef802b1409019e03389db005627ea033c10902161cc4280867109fa001c004853b00ba287c12681e512f236ec50a84a914490176087810900ce01ac02e883a849b13f4084810d143e02cc1c388f9142a134c26a824c8a7714043388109021a14ec47281e5016519c64ee802b140114ee2338479070e14ec1aa86a71b36363c16a813705b204f424e46238c4619c4016802b0e6d19c6396862313ae00c4338475985b62b2a39ec7c312e91cde50683e713e91cc611180ce8dc7042c08686e28e5b188c385c10f021609c2338c2a905460ab414d86cb07ce2762311c10f0212042c3118a09005600c44f08a3314b2293c06788a104462a44087810b021a01540b286710dc7070c04a4671800219c235cc10f0216015a338c5d7035d188e084810b006a00cc4fa8a0d0c46033c4508223140227ec084810d0012370c4948a1b03ca0e7405946238212042c25684ab15d6216451e42e5800e002425682e48bef166c34245a989f606f22d1c06113f1021e19f80868af3075c71041df82de077a2bbc3cd06a915ce1d9839e8a5b084c0ca8156815f141c05781c104fe03fc1cd852c815f141c14280af01fe14b621883608a4f0f342ee450d860e1c2a26bc19305650c4e1da831288b317fc0134441885a0ca2210c0e5019d0a36146843d01fd0b9e20482a481a7034c3ad82e70e61034e069873700da1cf2069c06105ce1e4a001c8c9113e045408980d3196e000c17b80dc84ab05c412a440388e20e8623c8e0284ab057c0b0887904a906b620981ac810f065c043427b8aea15f4404426f874209bc3cd84d50fd509be26584c90f25036e217858b055d000e08a811301a632dc464889f08ee037418180db045205bc0b5800305ea09bc13d83c785160a040b1427b822a044c464889f01a632dc114816b01ba0c0c23b816f05ea09bc1d48cbd04f6056c11c878907431fcc40b84cd0f4509ee08a811301a632dc4648477113e03741818307045205bc0b582f504de09ec660816305122ebc22483a10f120eee3f9876300c61d1a1d0c1150226232444f80d3196e08a40b580dd060611dc1d48cbd02de0c141ef845d074214b42718cbb05be038c24b837b08d210942c843a1877e0eec071427b850609ea137c8c9113e0acc35c8115022633044648221029a084c65d8e1f197a1164461400391920454089889f01a632dc114816f02ca037406d8cc1060a0c0c23b82ed091e000c137816307160a2c462438b8b26165c27b835884df045408988c902d605bc44f8239056609bc0988221029a084c65d8e1f197a138c3fe880f0a5e1ee2137c1dd119108a623b88d48007045408980d3196e227c46480dd060a06b4661831101b6330423080030c1218342b58d9b14be1ba4261859b197e08a407182d911d106b639387830549000e00381150226034c65b889f119203741838b350006012c02383050606123c17680db1982299453481ad08ba19fc20c843b0f1232d45d7881b0ec62034401838b00f2100c060838f0922149c1e841ad82260454661889f1192034c65b80dd060a0c0c24780db198206b4071836306f609bc65f41ad82260454661889f1192034c65b80dd05da0b7c65d84f311ce06b2137c4610b36130c3ff86e709e2144c297852b0f7e206c21c8287055d08a61b18113022a0dd465c8351071e32d20d6c805102615cc2bc88170f8e10e414082ae81bb0f1c17840db822a044c464889f01a632dc23b88d502e22cd40b58165000e000c2308303060a32f41d4850d1976138c26085770dc61ba426f86ed0ad6272402581ad05ea1fac258832f0ffa107c06d881301ba330c2cd8cbf09ea32d416687cb090e0aec35940dd878a036408a81131192227c0698cb707ca0f7c65c845d0bba0d8c07183c1012d036e08a81131192))) (q (q (ReplayFast.packedGroup 6 0x4440898c6917360c6c6374255886e1fec21e880d08761fa417a825513d614c405587b684ab00dc001889f0222044c28081f90a9e119412a89b117360c7463749eb82262ef4679831b19b527a614c8197033a03fc4f3c23b02b9279611a823d055d278627c835d08e627424edc28303320aca4ebc057067e1b424eac2f306be0d84206888f8762223a202c405076210ac22e49d193a20b221e1c3c30a4519fe3e3867f05e9274e1d28305075e0bd24e8c2cb074a0d7a3efc2c9058e0ec43ef49cf860e0b1a4e6c1931389272e0e187048cdb0784336460181ca180242ec2b910b9264619d899092e700cc4b94981856e26024e3c2b50bd9243615b890c91b30ae446c47eb856a1faa3bfc77f0b91271606b82890305270e10d81e293832ae412a8b5c937b0d1c36049bb80622f8a4dcc1c3016a026a38fc71f0b0512f60f684bc89b7136c36c49b7816a02ca2f2c4ab0bc926d634686911b7619de2f8867690c30e3c43046d99b36363c4ba86d9026d26ce2d7854880d70e3c0f6806b12a112f60358690890f138c25e84869363319c5378255166d26be2518b56925b128c6a74861925a0d4435386af1b1e15ec36381c303522182496c38f125a0d4a4d5c343135526b624e89ab83460ea24d4c38f06a1269e2518b7c934b128c67a4931894a24c24c3c4f51b761c6c0d789870b05028e28080a28f1f17c43c745e5871e0c542f249a3862a02c24d0cc9b0952325a4cfc1130222301241bc3cb106d26760d08088933710d415546d9827a1b62473c8e706a51ffe25487fe89b7138426d499983da143a4cbc03500622f7a48ec3cb0cd6247235ac4ab0952313a1c9c6b507251e6e14d82a3048614ea359c0330f3518f61e58cdc823f18f408f44bd8d6612f23c7c1410f1d265621a82d29327128c6b747ff944a1c1c3ff4991889a111c1a083f105dd263e019802f15f1158627a8560931b00b40188b048ac31584291445583c212bc098816509861664292852109ea125422a498b8ac21512474c11311d121864308138931309540b8893a8d671664359432b8a4a147410e832a92af044c4ab446b88d6140c62749878b32070c29245eb822205042f5407582fa01d24a2c4a31af11ee625189448cbb1ee432e496f894e25ba2f5c5eb0e31261618d8d3c930312ac231497d87d60bca26ec5af09b9022e254808a92f7193409c460f8b32183a107c31b041d253e16c894e923b00d448e4977842e0cd24b9c3170c7216b24a2c4e3128925c60bb804e90d7088c435496f8946335a4b6c56b0c8101ae2f8806a92d701a423d496989d6012a4b2c02b1709217608a83cd044a2172396c64d0cd21cb24b1c19f1c3d25860cd817492bf29446c2495d8c2a01c2474c8e910bd256e25188f692b30fac17a4701827e1c040904957806223da43dc4a510f51c5e15a871692ab0e3c0f68955027123fe0a086410c9a1e3e08f88ff0f1d2556482864c87030ad41c049538946316a4a8c6910d5e189a4a7c1410cb91cde2dc857b0e6d253663e814318c9252e25184a51961233e46789748c7b18f42604949844a129442d471f8af61c7a4a3c23d02c123761e5803511b9251626d88910f1d250e07280969283067c0d28058927f119c11a81c10506058a49ec21d066924ee085810f00a9098606c80c480b7098412f805b0542098412f808900a901fe6e8822300fe048a49cc2f1085a0fc249bc44d065124d612f825702c124ce09184c30c7b13b431e49318b36160a06fc0df12e924b66ed835092570a0c026405b80b60d1402a488f85ea1f1c447413b862a04ea494c10d02160252493c197011124960b2805890670484419863e92471024127491f8b5e160248ec3cb05d1246e0cb81829233044442f85b9027e17a447f862e922b128c2528c00922705dc0c743d787ae0bca488c405081a0bca487c4a31771243601a800a921707143634909813602d4014490593062724313c2d70622189a481c23d115d2406320864d027e17a409b88ff82ca1ef247ec8f3175d19f61f2887d0cfa0bd2330cdd10cc211ea47dc3cb006a36e247ac13f024123ce11d81be91e31f2442f48ef894a129c5f448eb879212b402e48e98be224a4473c0691b0d23960b0887990f2090a119c1730465237e1e282f705e5237671785dc8b8b00cc2e2479b89561e6a41ac1151069175625185d48b8f0ae42e348d9822a38c242dc1111b9909ae251885a848b09ac12248d7822a0e0245ac0351169191e0888dd88b9f044432341058b9e0412340c4f90d011f2615a87c88beb00342fa48938056224a43fc46f10fd234e239838505910556283836082a7055415381528db70b7c36d488b806a222a409c2811025036e14080da9193104c39348c58a0e0702461c477058d22be28381be889f105c2274887910e1232452c3c5070e0d821fbc31d02fa24fa1fac3f708860fd2448c94b0c91216628081f903790a76204829c848b09140ff8292907f2f545fa831517c120be2328303058e205e19d82f09027162c21782d28c3f382c30f480f898a1462401c5950b2613f446247ff8b6214e23fec4fb03b606fa3fbc6ed09b10b9617287228a770ab429d81628bef12942fb47ef88b60ab41d447ed88b6112c194413b895600d411283cf111616c409d47eb8f921a444ba47d3832605d23e5c22b02c1102e20580ea8703) (ReplayFast.packedGroup 6 0x14b20c3c1d710b1060620382ed07e5040606d8051000605a411e8235045608ec00d889f01a6060415981cf0112084c080800302d208d4115889f03020acc00d823b047a014406980db039e022410a815f02e2102c04a41818302000c06d816b032a0cba0c0c8a301b701440018169047a08d411d801b0222044c5cd80ff01b6034c4098181022a06220c0c7630fe60eec036891b0f45036e06d8051065104b60fc854e81b7006c0b48003047608f4028823501fe11341f880db022b22041ce81f9125e216206dc113022231cc00d816901b60c4400182350476014407f8b9b047a31d4111846118de06243b185850e2a1bb407080610e8e0cfc19440d3830e0fd2028c12d00a205a400d842d085e10c421583d901a6111c0ad86c1022904b60b4801b085a10bc218842b00a20f640698445000608f411a818102bd0456088811304de31ba069c00303ae000c11a822b113e044c044812d0256084c15981950342068c0698114825b111c00182350456227c089815b02d605c415983fd03ea085c360826f19e62cfc66b82fd0fc61f7429587d480a3006c218842f085a111c00181690226014409682a7039e388c0a681f102b605c422480d31c3e04520f8c051025a000c0b481cf03e206f4028889f08ce2352096c169000601440f882350456227c159816b11b6075c09641f1800608d4115889f0366388c10988a711b501460018169047a08ec00d83f5000605a400d842d05e210ac218842f088a111c11e82350222044c5cd818101a6057c0288448830304440898b9b0006060c15381810fe60624280885903f215242a781db08f20cd20c0c111022631bc18e8c6682d3006c0b181810222044c0f8856f000605a40c1829505060a2c0e084fb0a0231c414e81890b36206a0b4c16902c507f634a86ed01c107c60b181810222044c001889f18ea298c44682830422074e02689468363099c3e541a58b36304a0cccc150b6230420c0c003033206e4141816102d606020ccc1d70005062608881130331061e1f8840705e106160f981d103710606001889f0fb20acc0e781f3037105fe0c181698326058208ac26f177104060ad812a8113141c0de4081846a058a00dc0030112045400d81d30201006e044800303ae045407a8081113e000c11a82b30112045400d815b039e04cc0b48002825b04b40b4c46703790456040801b0506227c0018089022a049e0f982b2822b08ac3ec4101845606e207ac1b90005023620b80ea8113022400d80810305022600d80030222044c11a828905060a2c3e287b50eba267c40680bf0eaa298c227827b18e9006e3cc801b0312061c402820b0e7d006e3cc81010102000c44f811301121cfc0b4875d00c205fc32d854d011a08ac11a82b301ea1edc10982150eda006c3a640f583fa045408981f0811b1e64089810101121cfc0b4875d00c205fc32c8543024e041c04080f3113e04543e280f50eaa060422788090b9a09240d881fd011a0aca0c0c26502b9023608a8799020205a43ae811301121cfc030817f0cb2150c3e280f50eaa159c093810701e606043db87c5089e20242e68249048a06c43d58203011a1d320c0c7c50f32022439f81690eba018400187b501e6044c143880d170e2efc05f820704f505a63cc80890e7e058c08080810006227c08a8113047608ac11a82b301fe07f40f9843b0f6e1fa40f880650ce6159c0bf4101800609dc1368275101a1f143ae823b051903ce6eb80028113000c6eb808102be03cc04440f5817e091c11340f3889a0d141a487d7100a12d439388088103000c0898185054203cc040873f034a06740d0876d040203d43ae89e908760bd43f48cd717720c5c66540f58006279c3c087990222044c08082750302196407a8653006e05a44a3825304a22024103c44f0ea90806040873f034a201407987990532000c26584cd101a1fa46eb88cc81eb20142e8878102221964093865301ea1d5412881b102d2081c1068043096e1eac40387d71012146c21240f581d6105420b877a810303cc3cc82a1030a000c08980f50eda066c0d1878113ce2014040875d00c209d40bf865f04e6063401b803d00821d543eb841501d503d60798799030a000c088811304022e6c0b5878113ce02043ae89fd01e908060798799000601843ae8365010103d607a801b04961d32040c0f30f320a6400180af051a03fc4068419087610dc12a87e90ff602043aa40f5820e044c030827502fe006c32f81270e9a16740d880f50402108c3db80a90ff503ce14c800303260c84079880d128e0b4a0cccc7318ea16c463740f385320c840c98197032a1db40cc88050ba210f407f875d085209e439f81070f020614088801b0e9a092c07987ab040e06c414986310abe03d403b816881e71e040c2873f00361d3412584d5085209e40838003022200f40b486510ca618c470c80f3040202fc3db81b30f89092e12582510f5613560468754887b1e240014321800610f43da843b064110f60cb873f032a064c001843d00aa09543ae8059065e04440898b9b00c61fa4183807a887b110c3c082a10006044408980eb0eaa00f4591832f83ae04aa12ac44305420954075432185ea10f43f44081865e0614088811300ca09dc26a81810cbe159c13985a50e52020419085bb007a0e3c3c0816b174510f6001889f0f26)) (q (ReplayFast.packedGroup 6 0x3400789d914b2288a2fbc10f021615dc50f8381001a003c4f98a5914c1167603188a1144e29ec2bb8a8886a3018c08481f9021a1a8c059406380c60d443f682f480c7018c0788a95151a0ad41a8810f021604341e2800704e2277404b800d06c616722afc2b50baa04da1a8c06306a22774087810b151a015c17b8a9114020c5c49d84a71c6e1a4c6e88a59149205942f48a6686a3018c500855f078a018c548802f021204345468317153612ac1a882eb01661a540f28d8f0a1e299a2f6c31b0bcf12ac41b455f80c6157c5158a910896116c5468a01064a0c5c03b810f0212042c416883b0182219a0d9c1b3125117566c78292849b093450d45c7827e046a29dc89d14a514b652f82788803366c1374351870e018c4b98a8c83f709b4305406380c603c6085810d06ee025a036c3771101018e0d3810902160d440fd85c701e229ec49485d50a762834031840100da001c068440181e207ec0d383510b8e175429d8a0d021a042c04b82d9057610043458ac50a5a2b4c084810b12fa033c0688ad90bb7088c1e28930880325d4188831705e22af2036c2a905462b4c087810b055a0a6c2ed813d0802015436580770f7a04dc2f3864d00da073403745e780e637cc09b406d8212042c188831700da2af409b895905ea19240678ad9078a2b1411189308bb711e43f7849a80c7283453d845708960aa408781090216116c1568acb0eb20b840ab81431092221403b806313c622ec13883248a7729ec15a85db08f22b3c56587590a7503c60fd81a70baa03c22f1c00f027e177e0dd81208bab0aa4151892908ee078a078c5c703f6042408580f1019e034411183c50ba903c60d385db08f21fb42ef82f5078a0bc415482ad02ae115c22d82e10536060c0af8163044603c22efc45708b6176c23c82e10552043c08582a308a224a40f182c714b20c3a2edce030f35175644d83630dc61c12123c4ab062a1bea0fdc1a708ae112c084810d03f61754084810b019e0904084810b0baa03441e280cf04460d44225845107da11cc15482ad02b2055c22b845b05c2112c14d87ed05a6060c12382f102be1d64078c0f10592388c1b189ca848f116c1568e1f0552055c14d8183048e27ec50a8a110c3a050c46084c9118d121e25184868bab069c2e385d50f3611e403e45d588b6115c2e8c2e111a5171e0d384570896042408681fb83f619c229dc14304d50d4655481090216043404b892906c6070c5378a0506a20e1c05981e51b0a198c6c7850f15610d461a886af0af606bc111853a8b7718242fa45a5801a09b22cec5dd00161aba129c2fd04a5124e2a984928b2f14dc2b3c70704f1157e084810b01a115364ba800b0d21150e18b89748a5b112c084810b08a20344067824107d906ee136864081e30a8c15680f08007000c0dd452b8006218a0d8c003036104a600181288a37000c3ff44d7800623c226ac00311d51336001895a8943000c4c0436780060d9a23ec0030e2d0e06001838088c7000c4e34461800623ea21ec00311b910de001890c8853000c2fb442380061a1220cc00311ed105e00186b280bb000c02e441180061ae2205c0030ba90ef600188888777000c6ec434980061e7a135c00304d50cd600185c68117000c045432f80061c8a190c0030e150b9600184a0853b000c3194293800611f2146c0030bb50a1e00185e2850b000c2f3427b8006217a13cc003144909de00186cc84eb000c6ca42738006118a137c003124109b600185ec8017000c0054255800622da0c8c0030321094e0018dc484a30c7416b424b83da1762124c0030bbd091e08781091132091c428806d1071091e08781090bf109161be838308b908be00184ad05c9089e28081bc842f088410ac19b02ad083616d848d112a0b52105c42f02a9081e1db83bd06b9080e1da893c84032ecc5dc8315176107d619d82e083e308bc44641d383a6350c1e78c3883a70f2c1e48c42839f05c40ae41bb90c625ea0d8c2b90bd905a610889471256375a089c1f503a206f2088c0950136104407540f3811222bc098813303e607dc453408188de0b7424d401b801e04fc395812080070444040801b078a000c11e85050b2e227c08980f303760a1c0b084d702c503ce04080f30226020400d83c5000608f42828597113e0a2c0e94127847a1bba089c081000608f4282876a8223000c040850500360f1411e81b10b2903d606d8c17181a0f2460540db9c120f3c1e68c92810303d4040801b078a000c44f81110226267c63a83cf079a31a406d8c6a81eb006c1e28003113e1ed4093816901ea0a140e7804d0f11073e1b2800282d3000c0e88127800608ec00d83c501aa1ed444f81b9050a0d940b0819304ca049a040c003113e1e4c0b480810006073c71181f1043e0a7c0b8870c83e3000c04081cf00360f140f882f31222105404e40f58006006c1e287b50476227c0dc836502c20a2402640818006227c0b4816b02de0acc11a80810506075c07a40818102000a0f8c00300360f1408981810a0e0dca0c0c18119ce307c1e78cd2830306041e683c91839060631e8c2882d3227c11441018a0e0d7a06dc50713a90146488888e8037036c00d800302d208ec11e8051020206040f886f10b9107c600180db02d2227c00d823b047a0144080818101b9062619e86e48257057c09581bd08e2) (ReplayFast.packedGroup 6 0x148e15a8272842f0784257866d042e148a140c54b0a8e0a044ca47c388de18723dbc37104991eae239861c8f47119423485228f3f02f418e86788f3711bc25847998a0e18723c9c5030c391e0e239837505911e06164877f88ce0d723bdc6cb05e1157e256855e8b530bf41a441e383b616a202dc05b03c51db621583f287ef07b41fb476b92ce0b5a14ec31700660a741654763930636a42e2475d806612ac456475b805601dc4ae82928eb31414395475582d60f1c0d9474d877e0c9a3a4c195054e0a641ed44b1886612c23a3c47913151cfe1bd82bb07be0bca399c4a504f21c6c498472b847a1ca60df860b038100e61b180388e4f0ddc6db846705e60b2415d845706b51c8e27d809b014a06f237ec5530dfa09ba305c2110c16058a0fbc1f7046a06e20d0c1df026204cc0cd81b280cb019409b40838342020a350c1ed0d411c7610f815681bf0b6c06f85ee8e2f0b1c164833904891c560b389328e1b07b4249470b815a035a382c3150e42128237dc4a512891bde1f588e28de3321c0e28d3e8ddf0c5c1a446e38616172a366c6f7012d019603280268d9703944eb46c9857200b40068284887f10b421f82c505960cec23383250a170d741e9829a80a305540288100822b142c05781148d730adc17e84288d6706fc3b5804c8d47141471d816911e51a1e134809c8d0b19cc14842af85160aba341c3710596119c1b9467f8586119c1af425984b208e40d9467d85be3812339c2670f05095e12b827d036519c61e4832e8cdf0dbc126465f92b20fac12088028cb717f4202875a8cb30bc413882f28cab0c1c06e4653856a100435d420786de0f0410384670591116e1ba845a8ca300b44b246498e3a09e231eccf1038a32f2319cce9029231ba318c94d027e052465d429d85ee0a72315c2b7083118761bb853a83a325fc479823b06ca0744305c161050601320fec4a9063607f417545f989c61fdc13745f78672171e16e82c68b8713e41ba853a855b11bc163830b055916ae14f82190221168e1d8839e8abf0f241de453b8a760d72079c7c305ad001e00380f28a77001c4e844b1800e1f7a122c0070489123e00389da80a3001c028445d800e19fa22dc00713c105a60038168880b001c2024457800e274a228c0070cf90dee003837a8897001c3c943a5800e0e92213c0070efd0f6e00388a8875f001c46d4351800e229a174c00709610ace003848e8453001c11440dd800e0372026c00700990ab6003862a8553001c1ed42a3800e109a14dc007075d09c6003886c849b001c22e41b3800e0aca08dc4ab07960cba087c4ab0779043625382e8821725b42fa410988ee04ba078c6550589030e1e482e8817b128c1394063894a09ca01cc2d901c500860e28832803b363c1374019805e129c2e140178a0a08f40e04015847a2312003c01500c622840038a27002e03c4010401780c6228400a8007144e043c085824d148e03c453d82b9113624a41b181c3087a048453a864104e200e40d840158366018c154810f055a043400b8015003202f44114007800e06cc03188a10896043c22d82ad0536043451789f5147a0ca40c1831d02fa21dc00e8852804306cc03188a10896043c084810b08a2043400f8021103e208406080bf104e1a0c41240078366018c450844b021e04240858451021a001c00f8021103e208406080bf104e209411e80f107e1001e03182a9055a001c05ec89d029d001e00380631142112c154810f0212042c1518451055a0a6c05e882b106202fc0608847109608f41f8811513ca213c1268a5d0cde16c452b40bd8366018c084810b021a00744388873017a227452685a30abd001e0d982a902160ab40868117027e053c08d800706a2007443880c310e90d46003810f021620ac061884a823706cc09f82ad0552045c0a7810f06a20074399811a86a304343a4811b84da018c22b844b02120434320864d027204dc0f2817702be059408d81c310b2022433841b380c62284154810f02160ab408681b3113a053c1a880971252015c49d81c302ca28bc5378a4d05762814018813f001e1da41b34351855a018c154889d029e06cc450810f0a7600e44ef8a6f06a2293403b813f0e66009c2ff828c8b3b38b409c453b836628121a8c9df00222932126c89d00c506ce084810d036607941a88457089603c433841b3849a06cc0788a7a836709342ce853b070e0ab414d81b30d2225d418883170306093403188a1089611446eb80f107e20bd455e41b3821a042403180b30be206ca29dc24d00c605e409f80f10a7516760788a0c8367361c0bb81b302c509361a880631142115c225810f0212042c086834b073e19c40f2824d144e27d42fc8a41071e1aec0bc8691027e17c45118d8714b21f9c01c87ea849b0d442ce838f049a2a1401885ab0fd60c7457345ab821e042c006800f13e2296452e459d821a0424031845708960d441a5867103ca0b54346869114be1c1c2f885f70a0a08f46eb85ab02ee361c54243518212018c08a83510d222284154810f02160a8c156829b0b3a1b245068381001a003c3658a5914a516760848063022a04340fc80b3070e14040e0823d06a21a3452f859d0d0e37446cd869110b2070c15a88a10bee17e42e380390525171e2fc80631142043c0858a591276288c0b285c68bf3018c450810f0216))))) (q (q (q (ReplayFast.packedGroup 6 0x19fa104c2b5056e34c469b80411a720ddc4698209062634d411fc59b0aa6206210ec1bd08de07c434486db05ba07d61cd824c83e30dc42fd41bd856e044615c82b51a5d03be07788110f9e120c3b840ef81de1da423f876e81df121424087cc808b0874314404181de010402240ef808a140c15881f501de163a082c261013903be15a82b7008a0f941ab8427190a07d469a85030a7611bc69880ef02ca058400a82230ace33f2077c04507ca0ad415b850306ae07d4213853b08de34c46428d35056200140778d370626154c3fa87870bc2164440c82230a22048c31f823d1b7611ec67e40ef808a0f9415b82b501de2d4c2818357084e14ec2378d31190a0e54154881f05b234cc2f781490cb903be022835707d200dc05386cc808b0ad415c82b71a5e01141598c86808b011415b82b5057234bc18283d6808b0ad415c81110c76363c0de8b5503ea34fc15880450b1e141467f85d70446164c339838a808b011415b82b5057234bc21581110c76137c07783b10b461e7c27e8697058e34ec69e894f198d03be16580c7874a0b22022c2b505720adc69783eb0856044431d8d8f037a2d54268846f1a7601140a483b7056a0ae415b8d2f000a0dcc1628bd305b22342022c2b5057211bc69d8467056e34bc1f58c39078a044431d8d8f037a2d5431f84f10c8215b42b584d103ea34fc1588009000a0d8c202832d17a6059c0a480770bea0114011830101b202d404a81c30d9e145c111810501de031a0dec2b7056a0ae469787a5060e10cc1eb829b055a34ec69e8bd30fde331a088c2b7056a0ae469781110f4a0c1c21982f307ae0a6c16282ad080a34ec19f89250bdd044608b82b5057207d40028b5502ce048c0e184d90a0a08fc0f881bd01520442158c1f5056e0ae415a845f070e16bc21a82b10a7e34bc2d18d3f1a820e7c2b980e3076a321c164846f1a76154c29987cf0e061bfc2768dd1058a0bdc1838b5502ce169c033453f8a060ac42d781f5056e0ad4002838708a234d469b879308de11dc6988313190a154c29986ff1ba20ddc6db87f50b0e206428881210282331226cc2b9056a1bc467f42b18a7e1cfc70184fd0b5e07d415c82b50eb2114467f8d3f1a7a0ac423b8d3b190e138c3f5845f0c7618fc3768dbb12d613623a7c67306b11cfe15b82b505720e74697428b8516058a0fac1f509ee1eaa1eac7d302c50bbe239873e83eb0adc15c82b51a5e11cc39f82b7056a0ae469788d308ae234c27b82b7056a0ae4697807d16aa0f54177839f02b207d417843d5856a0ae4239800508be0ecc1da83b1058614743d180e305ee16640e18715190d0dce18287ca8083140c1ea8372807b010401e803f0ef901063a980410e9d0bbe215843305dd194e40b82c2876f0edc3664335866a18443294821847a07040df86cf03ca2082428c4770c3918ae253862a8e431f9c18e8720909f13fc30e41bb801e06ea425c47113111fb61ec87ec909318e417a48478286122a10cc2dd08de0b1a04cc219043e026241dc38f0b5920e625184a716c120ce25384a51325142e359875907e10c8e2338833064620c4285835e9067119c45e483192220ee4126482d80622be2415c03500662bd21e7c2b7079e1cca413c5b10bf120961018546904712b413d420d82920832410c5af0a691c8e15b803304d909a6134808d889e25f404641db83b61c8a058c317016117a61c78950837706ec2f446b388ce24fc359481f86160b1240dc3b70c71095e10c825684cf099c3e9480d84360132330c213043202222b3c6610fd5044e11a8113036514d62a985670a691cb60f6872c901307b44734807970e00d45d94805894612946c045f9894617e23ffc03513751f760a487dc8ff70c3416247f7894e20da3c7c5b90f1d1fce0f687008a5b0adc253827a893b0f242964497893a26ac24b47ef82861c62153c9ad092d0a7e153829f02ea23923f6c3d304991fae0e2854c841f00cc0be820e8fd30b6c0a184df110d1c0600787008f3f0c0c31c432588660c922a6c149001e04821e1c2b50a99046e01a811a82530ad4094437f86fe0f0a057c0af011105a625581688c67045c3194401856a10021d5c2b50f3d02de1d580b68ddf00cc377475b801a1d6a3aac16f0ea907f601981fc8ce312b43384125895a04922d2c2b50b491e6e2c4879a825b14040964723870a1c8a3f3c2b501791d1e1f387268bef13d43a3458988de17da2b0c46d0ac1097612e858888ab11d422a44d7856a135a230c2b708c110f615b843c815f225c057892e8fc7059c2f4452d8a5a0d52389c35904fd199e19c832889230ae40d8871287270e4c248427f851609f42c840ff886209fc06680fe885f165421785908c73101c215824c88030c74254840105ad175e0e2816708f600442eb43318cce148a174c4a306610ace06e8303060a0ba415982f482d30c5431c864e802b00540b489028d6708ec1b286b302c108b6073822d019d1f7e1a186c08fbb138c16c836d0ede09aa1b0c4ff06c11f6616582c7067609123ebc2db0e42148a3b5c23b03711ab607280548d0f1dac070461f9b1e1c621b5c3c90321082646982c508261ab43438424816f08241b5861f016d18ce09f86328b13162417347d585460f7c1fe47cb8606093239fc7a5139e17f419d873e8f8b0ae413b454b82fa102a1adc37706b5) (q (ReplayFast.packedGroup 6 0xaec12780ef0fa2202c3b987f1065a0d0c20e881509060544698814f0102127c29e899a808b002415a82b70126020c00283791a6a011400482b7056a070c0e28e231909011600482b5056e024c0208d39010a00141bc8d350b36030405d82b906ee36dc27f86851a6e202c3d787f10ff20fec022841d10320f442aa829e81270d6c002c009056e0ad45e88085080e0fa469c800519fa031c69a80b901260c2c1a28923043a2d4a05cc009018e101c1d280ef068a02e2063c4730d020dd4063400580120adc15a830100120ad415b808507d234e417b800508be03ac1d2835701de038c2cd830b190a2d4c0e2871481d703ac15a8009056e0ddc1ae84ff023e34da075c15501d613fc358415580120adc15a8005074a0d5c07780e3061632145a981670bb2234c69a40eb80120adc15a8d37056e002415a80850d0234d41ee80e705b20a8c16f8d3109263312042c009056e0ad461b808501d60af415d889719fa0d6c3408793109e0f1469a8d391a6e08940aa89790cca2b144984155856e0ad408fc1ed198903ae04280e786ee1e02042c00900820214077844d088e0d141f983790171021600482b5056e010469c8bd106820ecc1d283791a6a166c0fa830d08262d4c04282b08183002419c832481730ad415b80411a72020c69a824f0b3602e205fc4650f3102e63a287d1003e1dca049c155112e0f7433740798a0e1ca2038c345124d012e1b787ec808f232415282630c05002608f8047001207bc1828303060e0d6c1bb87ed040e1b32004c30705720ad45aa82c100e20c1c15a82b916aa0c0c08f800907c20dcc122867d1a76012c06580c901ce05840b187d30552038a025c0b9012d002617b8303056a0ae4183807900e200246a183df06e60c14122867d1a76012c12286eb0b721b3415c82b50cfa34ec1e080e30bde321a025c2e91a79002615c82b518720f145aa82f70012001422f80bf0986166c69f80930c7e183402580d9070a234c22a8c870246070c04e4093844a00242778dbb018a06bc06c81c3012502fe112800905720ad400286e90dd61b9c2b5857b0e36012c0d7893101b2070c69f8093870a027203cc2b9056a30e403883c5008e0bdc22f8cff00f215bc06981ad0862024c261878b0ec21b9c0f4871b0eae02fc2c1409385720ad42cd81db1a7d01e615a82b919fe1d646a1407185ea011e08f82f705720ad418882ed0cce10e421d830706b634f45e980471872035c06882231156036415c82b506b62aac5aa8aa71a86113c0388c8708ee03040e1809303c2075c1648d3f19fe0b642cd81af101620043fc86650836139403c833681830ad415c8b55001200143018e2302ca04f402586090c3e331a038c35b00120ae415a800508be059c025860d0ad636ec37482e9098634ec2cd87b51a7e33fc2fb89791a8207b46634047860e199c22180bb008e07a412d80ea808f047c176835b060e0ce418882f705720ad45e98b55010a011c03b872e808f0ad415c8b55010a011c03b80c10e81011e00482b9056a001403b80710c26181c02382c182ca059c1148c8685530ae415a800505b20f0405981e517a6331c03b81430b390a7e1b4855b0d79054615b82b50ee61fc43e8831f0d3e0cca0a7c40f1029047e181830501de0a6c1d282f481df03bc15b82b9056a047c18383771a5d047e077840d058212c420282f5061d03be70280ef056e0ae415a8d2f0592119c239835f05520e5431c40ef823e0c1c18280ef05ea0f9c40d86cc81df3814183811f01c60bdc424808305720ad41da80ef190d047e07182b9056a053c0a88c8708660dcc1da830705ee020c14f80ef85720ad4002845f16aa34ec0b380ef09c2258c08f8779090a1e1a14fc3b50106010415c82b510fe127c23c87df1a862d546a08d3d1336059c2d8878c82a30adc088814f8866053c1d7886e829f10cc1268395029e1e6c16484730551053e21982ed0761020e0418351029e10cc0a88235053e0c14176829b07630d7c1d7c4670e2d0a7e1a8814f0866054411a8083058a0ecc14d87ed0d0508d61d887b682a3053c19d8339058a053c19c808306a20d5c179414f8082020c1a883af07660ec417a814f0f4a11bc1f380e3046a0a7c1ed819502a10f6e1ed815f11660a640ba414f875e0ec4041835108a60ecc17a83e70cb6038c0208235053e053c14c819507b50ebe04183af06062122207c81d09921fc2204cd510b3635321ebcd5109c6352a1dbc46508d218721d7c2f101050e7e25a878486a30ae415a8351198e0ad415c808305662d5409e8c8700ce18ec6c7813702ee057c459896086a3020c1a8846f08ee054a1a8c3070cb2273a11ac5070e521984115823506a20eba1b8c81d096a1f92195c46f0f310c4e23b884e843b166c158420988e613e4195840906f106f615b82b5008234e42cc859b1a6a11cc27c832a810708fc15b82b504122d4c5e880411a7206f40418077043a1d142cd830188b634d210ec1bd0082116c10e824f08ce104c16542b180ee1d1211fc3770379087615b82b51a7234d42cd874512460d7a104c1bd073a08220f8c24d03e2087423782e0843b0dc43fd4209843a06f402082b7056a34e469b8d3104120ecc170844d06161a6c1898d35049e08fa104c20903790aa615a82b71a6234dc0208d39062634d42cd85531032248c127840f0826) (ReplayFast.packedGroup 6 0x11dc4da8038820302bc0808c4b0212311c60e8143186e04661c782db117e37aa084c4770af205340eb81f7034104060ed81011859026e1c2809a8203307405780bf820204f436a864d130602fa080cc1d015e388c0e186c70cc6366c05fcc37007311dc43080390d75012e605800f183a04fc626804b185a1b54326864b0ad236ec36381c3038a312c1c288d305b22422025cc0b183a04fc0578c4d186e0e3c05f81e5027202dc025864b0e0e14e42678c48817f31346058c37017e070c057838f1106313c5c68401189102fe00280af071e003c60e813f0242006c31d8dd11b3609dc08c82d6816f001442a40af988a040460e8005188a02bc62680bf016e1a0423b87a90f26313c084813d0daa363c62486b504dd042600282f7189604240b284288233134c62440af988a02bc080c4ff017e0d741bb8c44816f311405f8c2d06ee225a057cc4d1816307461b80bf188a02bc0808c2d112e046462382db092602da080c0bf188a1a0462581c50e0102be05f8c4503ca07b40578c2c81ff001441a40f38946312205fc387188a30740808c47017e03fc616814f181611dc0a88c4b01e630dc62285370e12260c1bb85f282a30e1c60e8101188e02fc07f8c2d029e302c23b85c31889053e61b8141031605e432582d91b76234c30c8c4a81ff311407f8c0b08ee1e6207fc387183a040462380bf186e050416d8178817f307462281e501fe30b404481d7183a311407f8c2d017e31140a78c4d0202079460e80ff185a02240f182031896231428385471b6e001411183c50b161ccc627414f870e040462381e5188a307407f8c2d186e302c0f18c4b0aa60832080cc1d188a053c08084690f85053e622811189fe1a5a080c11108de040208cc46f0f323112088c46f188a03fc3cc8c2c82030e1c6268c49000a311428d846a81ff07b41ce8c4c81e7213c62640eb800a175428740c782fa312205bc375189502a616d87051821023e00284a704f1023617b82d9048d021e1c386808107140c187837506de11742c74061907e01846b183171a89018618e831b1a610136002862e809703cc09c40418cf2148a01ec33b1061002616d873d1089001601e8377007a010404381010106001413182e6800b020c01e8087000a023446282110506013407f81d5091d0016004803d010e225c030804b000a1e443d081bd097612d423787770f3a26f4161408d801200f40438897020210ac020823b02b60fcc07f844d0dc9020e041803d010e225c15a8009056e010469c80611a6e02242a0808d0f61020e00482b7056a00f40438897020210ac28380411a72012c15c81c3011206fc12e88f301060fcc3cb87a101520fe42cd80b70e95020e01e80870202141c0e181bf04ba02240418009056e0ad400285c9190a0464115815b01d607cc247408380120adc15a803d010e225c080842b0106010469c80611a6e012c3b382af0eea02362d88d32810f002415b82b500c234dc67e80050b9232140438d35038a331402581ed12be361a020c03d00821a92043c45b0079018601e839d007a0014021403f8a8a25dc2a7403d856e0444004c00505e20bcc216800908e61f62004c03d0012064c0a78005018e03740ba8265126a0bc40c482f3085a056c3ec8467037e027426c8911011d00f606382b50572053c5aa8005007e00f41348009000a03fc0c482f0807b001401e403f8012053c002808705e100260af80050096053c0308739000a031c15a82b9029e00240258b550f2200fc3a8826504321b043ce84b5011a1e82030c449067e0bc2004c0c7056a0ae40a78b5500960014030879d0012321c0b3877712c60cf41784061800a012c3c884b500c21e820a7c0c7056a0ae40a78d3d009600143d280dd062216246438d3b0f72331a0a7c00505e611043d2411f8542060a07fc00501d603fc25b84bb0fb503fe00287e109722052063c005018d021604282f081df08940d7408580860ddc14d82c48097012c0028085018f0bc41bb80c1858a0b2c19d8322811f00140604085818e0adc15a8085190a012c04780051c4a010c1628d3101061f72063c377009503063d387ad096a1d3c3d740858182012e04282b505720adc69780c7011e05dc0028bd305e2058c216881301fe0ca419f804b09960dc2075c0050f160e7c3be4085856a0ae415b80851a5d031e15b82b9056a34bc0bb800500c30bcc12e816280870ddc3bf82ca807b00f439d872f00861cd2025c04b0e8601843af40c1800a1ea2025c08f056e0ad40258cc502fa2f42025c0050182001402582c708de0e9c0cf87bc80970014063823f000a031c1a389bd075204244a080eb00960bca075c2b9056a331c5aa8c8702ce04fc3b240c7859611bc1b640c1834619d4178408f811e05dc15c82b51a7a0ddc15a80c7057234f4060800501261a0414d82f081830ad400282b91a7a024c2e48c8b01823534204824f01d6340c0e287af02c6057c4598dff0f660a5c12140eb856a00142e48c8b018e0ae469e88970202020c1d987730fda052416e8d44818f001416282b505720ddc69e40c1800a21f205cc659058d024e1e98682811f0adc15a8d32810b0014179400989e6230a002c009056e0ae415a80051a5d020623b8988808b11dc047400580120adc15a800506f234d404980410106030469c859b008a33f4283810110de))) (q (q (ReplayFast.packedGroup 6 0xb420fac2db0e090666010804b08f20ce40cc8c271846306c60f84ab0349066601084790672012c23481f5180a30546068c09182206641c7864f0d1a36ec52f87070e56301c0f685d306a503860be80e086730edc01043378956068a0d2c38f03490cd645283bc8333305460b8c0903323032199c20504f50cb61bb835d1b6e0e1c1e28168864b0d8c239898686470b641c380e6864319ec291431f8aa60524246430d862a00cc2af42b1838a0ac2180c31b0abd0bae1e4841685d3095434782e4834b0b0c32740a98066093a010c04b0152301401081a500662e1a0d2cc29095a05ea0a7c2d905ee121a044c3150abd00860548c050042012c0d284a700fa309410885b90112053a15ec191078a36da0d2c0a918420af401040a9809606940aa80a8834b06940258155181d0b9e1bd851c815302a460442d78fd616e410842c39b3606f20bfc17f02c50b06111891e8377059c0dd428185b60c5446741a5834a11bc010804b05020af4160815905860b5c25684d506c60b9c0e282e905ee0b2a174c4ad0f8a3744338800111e90b9e0f1846f187e1d8c5ca42e585d60b3c11f42d788de310c25381e30ec62e62161c46f186a30ac25681bd03c6366c6d485c517110b060d2804b00420af41a580f5181206445c2428188de1bd401041a588de008402582bd0222316425681a48383140414081c0857b11bc70142bb8066118a15cc1b70c990ade04381bc800b001441141bb800a06ea15ac005104d0ac600285de855f00142a5401d800a0072154c0050b2d0a960028948817b001405e42a3800a1cca14fc0050eb50a6e00285f883f700140fd4063800a018a001c00500050a5e002852a85270014474428d800a17aa143c00512ad0a1600284cc8507001443d427b800a0d9a13cc00511ad09de002842884eb00142114273800a1042137c005081509b6002864684d700141dd4269800a09aa045c0050115098e002870e84bb0014190425b800a0b92127c0050b9d09260028292848f0014146423f800a0a1a10ec00505090846002827a841b001413c4209800a09da0f7c00504e9078e0028272837b001413741b7800a09b2005c005001506ae0028248825b21640fc8825025905ee007815b800a1062044c4fd0e55021e37684da8043012c0108087183e02246148005184e12b413c8a5f03c6306a044c0050042012c613807d184a02246108c05094e09ec2dc81ef029f1fac60c408780420224602804b029e306c0ad80871849056e002804b184230a441185b90fd6054460c414f984e308460284a7183600140a482db0dfa01f461240898042012c0448c1f184e11bc60d8101894e03ca044c00500423014007846f009606ac61484ad1836148c0448418810f012c61484ad0f060b64043833081131d8c40340218096056c0108c63182a12b40028273001e1c8c5cb4029870a3892010c15b00960224014814f0202008402584a7000a09ec2bd817b079209e452f826f1b1e04fc36a819f185505ee61a890b18c10406025817b095a11cc1c282cb05ee040433881ed00662e220bdc04b02f630d20a7c0290112056c0a7804a833f0e3c1988643069d05e623780f2829f001409f800f029e12b441181010b7204840e1800503ca12b413c8a5f079206e411186490a621c420a7c4a7000a310c1378d9b10762e62014c08902b600a40a78179009600860028021033e12b40f6826f18621fa4615419f837a00820bcc0050112056c014814f0096054462c8c5118aa12b40a086fd05b630e20a8c50706ee36dc44b839707360fcc226886f05c20b120a7c15b011200a4025815108b631646288c2f095a05040a7415188e6210a014c0050096067c0a8802918b2315461784ad02f100a60258005027e003c344837705b2008441185710b7200a44dc81208043003c09f8c35004231820a8c04b041a316461784ad02a1067e237804b033e12b419581a5987200141398da904de366c2e28b8e833f11bc3cc8c588113056c0448c17009630240ccc9a318210226002815b182e012c2568c0d0422303c0448c0703da067c60981990a69067e6068473036d02260028c0f182e012c25682091826154c13c84f1034a1b1428981c306c6022444b81e5033d08261ba868106f208243b64211981a012c0ad8c17095a0ddc3448e2505b20bdc60486f91709083627c87c2840700142f1415b82b607d60aa804a83e707143f9415b809630540ad8005181e129c1378d8f00fa304c0f786a1180d07be00285051041056e60a804b000a18dc60381ed094e056a0eac005095a07520f1c38f0e2107561c7849c837b12b408041a3800a24620cfc3870b2d062e002885a804307b4010417b894e05420bcc1c503da20d20adc26f1b1e361c0bb88691b85055600284a71231054609f814f83da02da080c13f016d03ce1c78334818f15d425f404b81e60014025847704e6262458a800d0a562e3205fc0050852166c17b862d0a3102be23b84f503c20e142b082168097302c0578c2d183a04fc05f8c470096312c2b387eb044618ec6c7817b026d012e60e804b08e613d4469838505960d04170837f0386006c0638b8c817f003c60e813f0096056462581c50242006c31f81771b7621a40d740af9816001402588590386003c60e813f024237440798276809702bc6268c1d0096040405f8c2c8073) (ReplayFast.packedGroup 6 0x1234245802717ca107c2ac8553072206321a8cbe105b6003c09f835300da2f9a101c03504050ba618a84ab05d10d16146801f17a20cf601a800f0c550a36007803101d6007c0058691051a0d441b8834506790a36018837f051a00c4315428d803e0a321bfc35101d50dc62d683230a850d4628187c2867b06dc1b8433b8be215ec404428d9a660a3469840eb801e007c19e833b132e03ac3e4852d17bd0cce3b181e281d70cf400f833b01d6265c1bf40eb932e03ac0db835081d7265c3ac8d09043a09246dd8d8f1012357c27e83331aba11b40758d5a8677007c19d437f894e135a0a0cbf5179205045fe433b86760d3c3ff435186a20dc647f8d6281d711e423e86f30062092418e817d01d6095436c81e5070e138426e854e810f0c740be8086867b0cf45e9801f067a34bc3918900867b0cf400f8bd1006a0a145eb410583860412101c505047a080c0df433f85fa037a158c4ab02b505060a082b081bf129c230401f88a2007a02ccc9d193e00a616d8058803f007c0148ba301be3274643839f193d037e13880de8573138c16d85a50dba211a094c00d00ee0b6c0a18459048d037e00f802916520034014801f193e01a4606837f165100a622880df0052007c0948053171d04a600f802901be014c3d28271062231441578c5281bf01a406f410b82ce042c3f140df8052007c06f8451162e2e3c008802b06660d5c19b8c5518ae056462840df8052007c3ac8451185d007e094801f00a725f437b805310ad01660a18268803f0164094801f170a302413882b880b3007c09483710f4a0c1c17983df04e20c44194833f00b2059406f895303450dc63d2831104e230ec5c582af1879099e2a88548825301a400f81290eb22e14603801f0252099c0358c1509fa1a5c15ccc0f073e3042133c069003e04a460441bb87661f9a094c069037604a400f8af504ce01ac58f84fd0d2e2c641cf8b1a837701a415c80110252007c03581bb00562e5c27e869717221e3c10884a317250ae603480110252007c3ac8b890056002c19b8c3108de0e842f48c328253007c094806905710da64b4823e85732c4c5c5801100560d5c1998337188230fc0ac8c3a825301a409442678eb22c42094c01f0eb230aa034c3eb0482063c42b80d704ce03dc32f403f83da0a4a00fc34b00520da400f827106e20c1c3d2807d05e60c441e2872511f20e1c0948029060e0dc403e87a504e200fc654839f195d007e00f802900d203c60068af680d301a427e8697003e0da4014800d16560e7c5964069803e0da4034802900d60eba00fc36900d200a400f827106e20c1c3d2807d05e60c441e2872511f20e1c0788129975600fe27e803e81e300c413c80f0803f01a41b48029076e007c1428ba6803f00a41db82b909fa1a5c12385ff0362193400f8ca5028604a215cc02906ae007c657412982520b6c032401f847e185c18e82b902fa0f0c00f807286d30da401482710f4a0c446458b9f055e32221b4c02906d20f1e0068b2686d300a41b48c8a87770a141dbc02d00622bda1b4c029076e0da457b43b7805202ec3288284876b148c1d9c9c913060e3c31343af801a2cc2034c02907660ebc03480290eb231f41cf8c7e875f09c41d743b38eb22e721d7c029076200a43ac8b9d164a0ebc0068031005231f40d8864d0fde31fa1d8c75918f50ebe03480290eb231ec5ce8b25006211bc1d08c81074b17a400687c880d300a43ac8c76805311441d2802900d2003c13883a717d623fc4c187a506220eb21c8c3910aba186a1d2c029074a01a201fc2f307be0ca4229833f007e01641e3858b02da37821d2c3070f4a0bcc18883c51202260c4e483a4874f11f4480410586c60d3408240f187861abc07843a592ea03c616c80f0872b03b4059436782ce09ea041cb4f02b22d32014c0690eb20d9c014808286bf2da428183948107020c581800f02820cdc47f878f13061b7c10882db12ea122c263898c8107003c0188337068a2dc2014c36708de0e840148afb1612020c580813f12a900a61b3846f074200c4014835f001e0d5c0418b6e86bf020c5a4402980620d9c23783a106be003c23783a106ae0ccc0148b7e86bf2d3c2f4800f0701020e1f2850310fa020c1af4029870a00a4469867d05b21f5448b83c2866706dc33481c5066611ea1cac39516d10e7e18e82ae872b0f946db437b9352184435d4083860610341f280828407070c10143538f92092436f8886867b00c419dc1b112010ae601882b880d3003c034424b89460842034c24b06f61d6403e8353067a0cec5e081c50ace01a400d433d97aa3404018833c86a72f6419d8d468497092c138c3070f4a0bcc2378271058d092e1ca837b0eb20d4c32b8b571a9a353c681816704950d4e1a9839589fa1a5a1a9c37b0eb2195c1ca8285005a2d641a98b5a872b2d1c1bfc02d05090dee1a7837106ce2d5a1b8c4650a1a0c1c32c436980620a12075c03101d50d9e01681ba86af06dc3964353838a07b425180fe86a300c41a2434f8946068a1a3c011052e24021a2c00f027e0ae615c8718867b0714101433b80620cda0fec1c30a9906660be81fc804300840cc8c22866f06dc47f4199809600840aa8c108043012c010819903ea306a0ccc02103323082010c3370096008460484ab08ca12843b18b84866f0cdc02542d185b2)) (q (ReplayFast.packedGroup 6 0x11cc0ac82bf07c2080c17687d8819b03dc066817e84070bc423e8303035a080a15fc2f50f8e0ca4143c4450ba100a6188831d05e20bd45d68b9b05ee0f141028ba902b200a45d242058546081413b425584ce1452101c47309ea158c17341bb805616920dbc315063a2e8206dc3b31296078a035c06b01b606dc01081bb194231ac64983e5095611bc19d86910d3a17145d141bb8376080c64c41bb871e17945d083f718d106de06d81b7194231ac64981ed062a12ac1b88ba30a1e0f1401985b50c9906de42b818f032609040db8c9906e2060c5d583c50512105c21083ae836f0dc41e282bf0e4a0c5420e413b88da095418a8ba081b7007c63981bb18d50226016800a80a7014c034406b836e01ac20480db02760224143803519310a1e15f845e8277328c650813b192501ae0db80bb00d6252c074848507cd03a618387a505e6275c21680e907e101ae4a5848100d631cc1438baa80d701ac0ad8031173506de0db8001090e10242408089834a32cc0448c98834b0e3c22f81a5193611546344487836e121c6068c1500d63012243c94b06f603c41d78485194611d46354485876a0eba0dbc1b7090212146598c990792105c5d544858812056c22f80331936120e23a8c6888bf117c5d041b7836e12066508ca318d611d45d141b7836e12040dd8c1489030dec23f806b175600ac598447f973600ac591447d85e20bd41f08372836f002c0db8951071e018c659447593322244070410f821e0082236c31d04a911ae1c78454846b0b7411a446189fe0b94452825488bf268c5d6432d82ca117a046c32d06ee119c165808d0591016e3dd89430436016a22ec00d00ee21041244459805e082a1cdc6170c2a1a2c34a85c485830a8c1e2872684b711cc12d42278d121b6c16e8093049a1fb41cd835a8383089c16081c088ab0c740be868681c30c74070443f863a1b5a1bdc3070ef504561bd8c79022a1d6464d4115894a04521d6c14302310dee1d68114845b1abc1bd40ab845a02ac3b543ad875a319463784a90eb231d21d6c01f12950b060e185510a29096e1c285fc825b147c160812c80cb0b6c0a1800d00ca25d20e8c3770e4e024c21f83d90f4a0bc4366820706e5045622a804d022903060608c94809b016422a81d1009a31f4644801f04b63292131c31d00620f0a12dccab181e0f345d282bf1952147c11181db0546329a026c455009a096c63b404d88aa01640268c8b06962e9c0948b2d016f0c1c3d282f30172275c21680e90a1501360e8845500b20eb46048143003e32441e684e3017a09cc131804d016e27242598ac502ee07942bb848902c60e1c2a8852f0446323c4d98584875b11540f18983075a0c4417882f7042217c412e8165109a057a0e8c45500b2116422e8c89003e32ac65285570f1232a41b281d102ca0e3c0bb84fb0d0e329c18882f108bf0bdc13b445d86ca05dc21d445988b231da12dc02918fd016622a8059022b321464a8c9701830e7c5d0405988aa016463b8c8b190e030408a8c8e8183007c12d8c9081170c1c1bb80c10f49016622a808b00b10ae601682b881171154045845998fe2e741b6c39f18f9082e006815a82a70e7c5d6408b803e116c0458cb1195a166c22e820c8117007c0a98cab174a0c740be808b022a32a20a9c01f02a6045410582db02861164463836d09c6238222ec71b00f21f040284459873e2eb42d88baa88ab31bc6368c6717360b6c39041b1806a06c213dc24f0cd21cc413d4141933237d40a0444f85fa19c2226c033005e2c020fdc0030d7e07ea1f2c3e501d63272224c57b0ced083e271820e887b00bc315443b82860132204c409134110d625289a488672cf412e8b3e8857088c0b08163085305940bb84e30536183c25f429783562c3a13ec00d052d047e0af816104fa047c43c42ab801a109a12dc07904b60142105c99b04160aaa12dc223078a096a213c1b700c5108e0be84a90099107e39b8210883b2ecc0758ba0839f05dc11181ce883700744cc441983da104e05b86bf01fd03c600780f0882300345a5440f801a2d12206c33b0009085609882150265102e0ee8e2080eb00cc18d8074881312ac2568cb0880f141c0e84405851a201a1a2c52f068a1452200c327092d08ae0a58600825300ac094412d8a0204b2089c22b02250fee2198666843f087c2d543f98606194a023c413008d024e182809284af00bc4154195832a095a075c11701d5085e23a821680ff0714104807f03150fce25684ab19e90fa601a83cb05c90f9e0068b2887cb03ac6438c9f02860a02157c31b055d0e8e1e5832f80ba18d41974393894634ca18cc31907460e4a1edc4610c6a10f2087c3cb021d0ade23c84ab062a0ada1e9c4a31ad90e46120818f0722215a1e8c79317d50ef60be831d056d0e460da842107220f1414485dd101a0d8c4a143918f761adc0da437f878a0b921b8c241031e273442b43518482063c42b819306a2043a1a9c241031e215c1de819306a30f144e24345898a0822161c2c310750a361f486d304821c2a075c01f01d600840c7885702ee05943224203879600d4087c315021d063618a85e682830c6c2558e3681d7007c075828d068a0dfc0c680350406003c28182e90c3a11cc0a0420384060636007813f06962f8416d8351005a1e3c47f86910dbe15a422d8deb12ea) (ReplayFast.packedGroup 6 0xc02013c2eb190a072c18380b1164d004e00b8027003e32140198c8b02fa0c6c0378073181217b434a86151b1e004a039c017004e322c00f8c85063612ac019835280df005c013801f190a322c18d84ab0066036c0698c08804f005c0138c9100660c046454013802601ca013c017190a009c00b811504e22c9c0158271164e00342138c90804f005c64280171922005c646885d00c630241bd827d164d009611e87fc80470e1c0f282470bfe08fc30b807700460b340138025026a02d41ca806e80470794015800d048e17fc03b817f053e04d407689b70045074618183050053091433e824c800b116c00b800500da319c00f8c850a063234647801518ee07b41bb835d0f860e1c64484a705510016048806d002e32446428c8d18ce323c00285f1005231dc0f682831b0e30240bb837702be22cc0b281d10d722c9a15bc2db0e190ac62538294855b141c03d42ab863a1f5a14ac33308ce0a52153c4a50946349a131c03104c508b6005822c853b129c14e42a185fa1bba0d8c1b103c50a762518d0c845b1a441164299894a34b214ac31700660cd4190405f804e017c4ba40a388de028a142c033062e0f2425682e4846701a44be830912b20fac11982410c460d64401426780560d9a131c02b1621092616d831e84870b6c0a48268846b0c5c44541f1863a05fa0e8c94313861eea0e6c71f08f506de18387a50d9603a20d2c3c105c1066625289a6832b26145e94169894e128c6ad4153894e0f4a09dc4a70725049601a83a2823f00d419740f587920cba078c2db06610386229856505be0a9a06dc31b07d1034e1bf8370818332240ac8c8e816300ac142407b8f860542014c5070f321f0c3598150802f00a43ac80170052010628387990f861acc0e881508053005c0208503005201ec64b82bd174d0106014807b192e2e9c18b801718de31fc2048041007e32ba03dc01708a200a400b8059195a32c463f82c10e8e08946084075850e0302014c017005201d4000808d08a22e843908323075501d6014801700ea0004046407580f601d400b80918e8e0742014c029002e02441468451067200d41744091802e0a3422883391742098c0188323027500a60148091002e12ac18a804189fe0ddc020835c814713fc29d836f01460d841ee81f10616171a051c399046a0ab2048c029056200cc5ce8bab175a10345cd4041870e0102014c02900f701b400b4029805201d663c8c9b1932120c5d04029802e1d1c4a5808b0052056a02cc47306ea0de4340809307f20f641cb824c809b0e042f44029876e194458640178052327c0268059192e2e9c03d8caf03f2005c03a407b871e02c441d8cb10d1a1a8c52f85b7182101660148ba7193e013417181a718de0454237827101462cb4657802b07490136014804d193e325c5d3805918220f2c0c84059992e0c5c63f8c6f00b232bc03a818f09fa05dc34b8009194901d664b8033062e157c6584059897a20ea026c029174e0134637801f023e05940748b2d025206ac65282f708de02e2026c02900a60dec6588b2d00560aaa014c029009a0ec4014804d0eb200a4026805918f22e746328075190213f434b836c80eb12ac18a838f116a25cc01083c506e1016600f8c64809b013463d805919260c54651807b174631ac0be8075194214040fc88590a3e25fc07a83f5120e065434b88cb0286327203ac0e103321bcc1e280f5039a1ed4076807480b30b8c0268ca3095231ec02c8c6b08de028c6508ba304e20c740be80e116521bcc0158077039a01ca026c0db009a1024092850103f225fc07a850103f225fc010851f0446216420481b701e20fa40c680351b4a1a540b480ed1b360e1c4ba80b305b2024470280d281e304540788c68824b320c6328c7907922e741cf875d18fa1a542378479010d036e02680db193232cc1e481911755036e20481a4809b0b8c026811508de11e437a8c6508de252c0de808717390136171894b01b601341da8cb304e22cc401685a500c5036e06d8c81182a0d943c4837b050e1f4a087c3650fa61e22066c3150249030608f87d302ea058c14c824280d711e424d4029805201ac06684fd0d2e030464983e518d5030627e869701820924019810f00660d42060c0c118d103360668c93174631ac0be839f193a11bc15b40cd836e102406680d381a6054c060830d049307d45d2415398d20dac5cd40d398ea054c65540cd88de11e406680d301e204961e4822f0c6a0172078c47908de0ef45d040d398d22e6c019812506c60a72066c46f036e326c63a8bad00661d8c1cd817d010e193403982490027004c38c402980d600a427e869700a6007c0668c6d05b625d44c180bc819b0c4418e87a5170a03c41dd402980d600a465184a9174631ac1cf8c9d08de11e41de402980d60a1c0d3802901a6033408f816504ce0f1407482e6850f0a5415081831165099e17982f7060e0a1c13b82be819b00a40698267078a0334458837b05cf0afc2548287057e0814151826b0b360bdc111871b07aa20a2133c02905e60bd43e3894b05ee0c1c1fd832908720a1c02082bf05ce0814135859b069a0a4c278851303ca099a173cb2308fe0aaa15fcbad1666080c63a4287975231c4597820382fa05fe015845c81a705fc10180d3085a24dc1f840d382b20bc40698303050d080e0ac82be82ff)))) (q (q (q (ReplayFast.packedGroup 6 0xfe42fe81db01360b8422283c1077e148403a832905ea025c06580c90c1602ca04dc1cb05ee234c16c8473070a17f40ed867d00ea11f4188809b12ea260c0f18915033200ac00883c28037021c05681b70036000205bc02d1715006e03980b7068e2f3c00d8c02816f2d4400d8b80816b11bc0e880b8815b021c0568001050e02dc0878073016a068c48a81990062004419b8804816b0d3c62f40ad810e0004237828704e202e417b809b021e01cc056800f03460e9c48a40ad9732042c590409b80e62f740858b5c810f000441981a280f3129c1994073894a068a00dc1c5027e003c00d812102ee18fc435816280c700bc127404f83a2230c2e482dd0489008e011800100c6013c039822902ca037417b808704ee01e45fb408780c6013c03980dd05ee08a40b28bfb04ba300203cc25d17f901ce0318083009e08a40b5801308ee077c0d9816501ba074417b807317e609dc5f740738452059406e830705ee018c039827717962c1c00680fd03f62e541e682250d9200b446c84ef1b76297c0d781050a4d01ce06e830717ba300458580fd0fce16940fd802d1731018e03c801e809f013c5ef8bf308ee018c5e98989089a1694580404f8106013c477808700e62f845e8814305b609a45f1407388ee026c07a802f016a0f2423b808f0546084420984f10e3601cc22480b102ee10ec5fc409b87922f1c5e58027054610ec0e78afa810f2fec5f48bdd03ea3002039c223035202fc0ae404f810e020c039809b009e11dc0568027016b262458340ad8792129423b8063011e047c4e484f10e362e240cf841301622e5a04dcbd9178221745c54073894a004c23b81df052201cc04d8bc317a22f945f180390b3609ac5f384131b7613c438d80b1078a02b40d781c3034208dc07b80d6815b0f14111857d0352035c28c80ad01f203dc1a682d3137d02c60f280631392166c25282a306aa15fc0d483870b5e095204dc3c901360f24252806f019a2c1204dc06f15f9021e23b808711de2fa40928b98810f2fa45ee8c01062a1f9c6d4801900e62c2a041c47700ef077c0eb813302d6112c711858d043e07dc0d9404f97ca2f0c42e804a80470004011804f010e007c04182e301ba08a417b830702ca026c25280b501b601dc06082b7016103065c181291aad02d668382991a4234ac1d68d1a813711dc04d827700cb06f410881e31b3613446c780b5021211246a9806516fd02d66828d1d0fd234a204dc477018206f410880db1b3613446c78449170601946ab4083810e020c2528477037a08440f18d9b09a2363c069809b131203b4062844900ca2d9204dccfd1a221fa468540838136020a043c4770896075c711858d043e085200fc4af0cda007c0cd871c809f008c000804f016a02bc04380dd04520bdc183816504ee074c12e81ab16e504265b981bb1a8d021e25281bd03c6363c04381151ac610ec4b8813481db09f45a940c59a6206ec5af404f816a031406e822905ee0c1c0b280db009e09740cc81291aa1013e06d81ef03c613b426083d7073e013a06dc1ab16ed031669c8d69073e35ba05ac0db013700cc25384770666056c00689c0810f35943f78d6a809f09f45be4023800201e4011804f0212021c06e822905ee0c1c0b2809b04ee02d469f8d7b1aee11d468c40b584ee02d40e981f102fa11d418e817f16fd02d66828d2908d6044a04dc079009e0424043822902ca037418382f7016a026c0628d7f0df6106c6bc40c5807206ac5c1409b854e0302043c833010605040438d711a6a00e4687408788ee04541088d6d08923432041cd751ac234e401c8d12809f11dc253804f0135008e000807908ee11e401184a501da020c06280810282037411482f702ca09dc69f8d7716da021c2dd41419ab604546ae40c588f2000403c800108ee077c2528013028226240a680dd04520bdc0e8816502d606cc0e9817d03e20c7404386250cc61a9c0bf80fd03f62c741e68031044a03bc062852710ca07fc1ff81c883f70f8411b80d683e306ac5ac41d383562de20a6cd6b1a6a2d8c0be81f0828311dc08a8063131204d406e832d045104d669981bb16c104c6015800d0921020e23c81870a52044c2528477022a343c68280dd0452021c17b830702ca16ec041411588ee09ac21184f1027a04c409781c3017f059405f4113894a343469180dd0452166c17b816504e903b606d802281c324c456286a881b71294069c477009f0ccc01984a508ee034c0de8d8f02b600345aa8171009e05dc36140d38066129423b80f48047061c04d80b501a60a9c37d84771312008c06e822905ee05940d58198804711dc5b3802b112600340fd8d9b043a297c011860481a7026c05a847908ee262423b81bd03c6021c0dd8b7c818311dc68980dd045226240f782f702ca2d4427585f4816b34e406e822905ee0c1c0b280b183562d7204dc4a7006611dc19982111a86002c19781d3001a2d74039c17100e501e61c288d30cda072c0f08047892a011c29040779aaa360c01c8d7c80e708ac097406f805e094a028c47901c1009e017844e804b1404089401f83c2026a009c14d0815001602885db00f100060008017173d00060028017190e005c6338013002e0004645802518ee007c64281cb05ee050410780c0800332446458027000232140e58307078d000664880270002) (ReplayFast.packedGroup 6 0xc540de8d9b07921354117836305ee25d416c82c480df0fcc0f1806d001e1c8c5da403b80de32d401d8cb7197a12ac6608baf058600cc0468cb880df00ec4b7803b00de336c0f180a9177901be01d81e300de33140548bb080df01bc66b8bb905860a54670406f83c6260c0378bb3063a10fc12889750646334a037c315001e078c4c182bb00fe2eec22d88d305a22ed201dc03b00de330465a83b5012232e2037c03b00de332c67983b519c2114402c8cf519e20a943a38c2280df00ec0378ccf03c62ef40dd831d0fae2d0c1388cec80df01c40378cc708a21d1c22d8cd118360a94666406f801e078c20f81c50122338c12d806e80e301c403ac00f083d01c61da81c5199a072c17b8307166e059c0d58bb080df2cec5da802b08c500ee01d843508a201c201dc06f00761e94183831105e60f14392807480df045c21a806900de00ec0328011005a002c2f48075894633ca026ccf7009a3332039c4a3197901c62518ce080df128c611406589462cfa030c061170e00ac5874061805a20b201fc1c3007d017e25680c280930b6c4c1856900bd010e17b80dc807f0d8c011402988ce2622011c59b094a203c104401b80361ab200ec58d02e2119c095401b80e2057a001c01b01d6000c004c79308ee0002001c003003603ac00040038046006c00e8003024e002468080dd04520bdc0b2825d1a05008e00d8023003b11dc00d89890006049c0048cff19fa2d1c006833f13122d1c6158371078a01ba001c01b00061954004803f003a0374114803905ee0594014892d0e5a15ac4d7800d0bea02dc1ab4029852606f40f68d8f1a922f6c3f78d4e8007002401f801d08ee2624014804303da129c5e88b531a62050c00680028087129c69b403f803a006c004802308ee262409d802988ee106469b8bdb16b600cc105401d8036007c23b801d0742012404c401d88ee262400d84770806077c00f8009027607bc0f182cf003a00a40928b55032a0062014c03f005230f201fc18f10ae064c032402997160abc61d401d801203b45e84009803603ac00084771312006c0758001003e007409384770012077c42b803902d601940148bc5178604045e64029803603ac0008477003a007c0ef885702d6019401c8009024e01e46888d09071e0eac686401f89ee028400f4009803a006c075800108ee00a40ef885702d6019401c80090192010c253803e80730fac1b84009803603ac0008477003a077c42b816b00ca063c0bb802900c20c5c01c800905422da201cc317001200e45ba84a7026101960c784fd06e2060c70e8712807f00fc056406180e601846af82b71ab9018601c80b8809325f418180b306522562014c01d003603ac00084770026100c0ef818f0136060c1b88e1d07c60d64014827f08a60b7410c8469080100fe01c8b0908b22f9a00fc385042d007600d80eb000211dc4c48061003603ac000803f003a049c23b801f013201245e28bcb01822f1a024c263017e0e7c0a18d251a46046468b403f815e018400e801b01d6000406e822905ee059401f80c904ba032a01fc01b01d6000400e8061015e033401f839f018900fe00d80eb0002007403080af019a007c0938031007e012409480748093006c07580010072128c0948b7a807f012401f812916dd0126114816501ba0bdc23b803903de078c149806504ea13ac276890503d6079c2e6859f0b4213041c6838909ce13a40ec8107020601244f740cd8452059406e82f703560d7c01c8b74815b02b45f840cb97fe00e45f640c981d6000423b83d100722fe2062cc5d0072314a059c4fd08860f7c2de858e815f006c0758001003a018404cc0af09fa11dc06e822905660c0c0f480b31c4608541108213013215242de82448167077405940c1875a2f3205fcd151a3e104411640739ab200e46b3406180e6129c03040ad856e2fba030c01d00c202b205ccd6702522d92030c01d00e60184094883880c32d7c03082031ac502d623b833280e7007403980ad04ae02d41058b00816b007403980ad016a0f2c5c981f5172102d600e801b01d6000423b8073015a095c19740b3816604bc3a48156816705ac3aa82590d9d02b65f0804b17c60ae457f4073803603ac0008477003a0ccc0f18135073e0312021cbdf00722f9a00ec01b01d60004009847703be020c01180b501660b7402185c907060914075800108ee026c0d985bf08061d3416e823906b20e2c217843108d20ea40398499027a00740564043803602d416e8477008502ce00d80eb000211dc0ef8013016a026c0d982390806008c07188c306fa0e0c19383fd061e10941f780b2816b13dc050c8d3014219b2059c595068622e2056c139026e07940bb828e80e705a414e803902a5010e0ef8013013606cc11c87bf084a0a2c2c9402388ee077c00980dd060a08a405a816b0eaa0f7c12c838a8037008c040801a80831ea423b813303d2371a00dc01b06ee008c07187a90682010402180ad061d01061bb80930e8e1b3411380408087039c021834100861efc1ad404186ee069407382c9058a119c40d8db68047006c020800102aa006c22d8091016601cc01140b380da006a056c415014e025a011cd751a2607cc6b9401b8036045c011409b82d6052c097408781f607ea03acb6b16d20e7c580401b810e000400d81cb035a234c22b8473070a)) (q (ReplayFast.packedGroup 6 0xbdc09e81c3038a138411182c7059632e40df81b9077211a43558498803f008c00f8c69004e014c65b40238046010466c402380ca009c65b8cd5004611dc037402380ca33540138cb7004601be16b8c68804701940f18cc513122ce401185a4803f331442580611671001e238801f000d018600281bb007d0106020802300ca01041058b388083009c2398cb71312014c634403780ca0842013c027006e334a013c02719b60d2c030402780ca076c66c8187041a13c466b8041004e15bc2cd8cd508f207e40e0406180ca334c662838f01e205e466a404783560012020c75919b900de02080370d661e6402040378082141c01b807a8083010401d8c68808301041898cda808332dc0238c6908ee0102023c065196e026403a4041811a331401b8cdd06ee019429189830b360b2416582d905ee09dc0b2813303860b541a280fe806f00dc3c98477001e31a201bc79300ca11dc6348759196e026420f402b805a01ca013cc6904863312011cb390056001200bc01718cd00160028026800f19b40f083850596011c469400580ca2ec4030800700822ef401b8bbf037a366c03780050046070c42c8baf038a00040998165008609da002c037177e00145da836305920b2c16c82f705aa0d34102406f80ca00145da8037177e08343e28dd100c2001c0208bbd08ca11dc2378001176e166c2a680650e36001c0e2812d175d01860328041177a00145da84f5177201845db87c509661b840374061808205645de403780fa00dc32a8af8806f00dc006803900c201ca03ec759001101660328208804f009c5d88bb3176e07d45dc4027976601f402c847908de00240138e03177d009e0028bb51766009c0408af880fb019402c8005176a11bc0c380010a3e003c1ed823b170d01b6029800080b32ef4020cbb100ca00145da838f01e22edc032846f000a03cc5da403f80ca078a004c03b0001001e0018bba800b01042838005000200245df847708b614ec003803f177501065d7807d00ca00245df82110af62e1c07781c3000a0104000400580ca01b40048bbf03de2b1403e8b8700b22eec1528005175d016602c806c80fb1d1c036c0650136116c5dd8081000201b4283807f175d01b603e8b8708b6026c0408001177601b40e181c511f901b60048bbf00da2ef422d8bbb1766023c278859b00461b141b18bb708de14ea04dc06515f200345d9898f02b501f603e8baf065601f45d780bb0012054203ecbb300122efc03e845b177501f611283ce801301f4007800880fb01940ad800308a21012039c15b00cb01cc0d3800300fa00ec000865504520374032816505ee06ac487407381361d6400180728137000c21a407d800625ba038c1c304cd01ae0b38b40809b3094671804d177501a661282771851014e0d3803a80a30bcc22082f0809724e4179403b809232f401d8cb5009632dc007811700a632e4007811700a211e42378e0319860bac5d74053862a12ac02980711669014e028847908de028c3ca8c19198600d42134051997618c4140404b809232d465e87e7048632ec1388b3503762eba024c04b0092006466b803b09fa1a5c08b80510c7a08cc611800f00a5014608b805080a709ec0188bb880a301f417781cb070a234c4178069060a06943664049809633d421a801919ae00ec024869702b213fc31e8cf119c2166c0358c2306f62cfc00882671771012621a8ccb19d2078c3198bb9001e0124127404b8076012c00c8053198a13f434b8cd509460142029c4a30076012c27e80530d2e13f466481bd0412137c370806f199a10ac0c540538076012c27e86970096090c029406f88e6072c1c2814f11a5014e108811700a62edc610800f04f101461558bb28097006401d8435009633146688091198e01446648159199a166c0358c1b06f618840e2837b166e099c5d8406b844a0f340e6405184e60844370857b00a206bc20f8011015901460e181c501363332025c435003200ec050805119ba092c3f3826d0b7215ec4e484f10e360444669804b001e056466c81c503161864058812304460f140b381b51671014601d846f02b2014421a821103c616e42bd898300de11f418880a9035e088c0b1816112ea06240b282d9023a01aa054c1e3038a0dec5a081bb177501be21a80a90075012e6698cdd009606040378225064a149a050c00f014102b6111816102ca058c0bb826f015a0c443d28b44815b138c063829a8143107c0e280a1048633aa050c0a1083d02a60078211083e07140508c2507022eea050c1c3013713d423981cb070a06b42924099838a023622d8cd880ff071403a406f99ba0a9466c4019803200ec03784fd094e1a5c674807f19c214b40f185b919960234611885702ca17ba046cda905c60f2c3fb8191040101fe146833d1845006601d806f003229b453884ab09fa0b8c29481170d2e33240368cc704e602f43708da9139201fc0108857048210a40c7407f8956046c41b883d0b6e0bec17c8318803313f434b806d0956078c4e48da905c6045c00c808d031a01fa046c1f519bd006618a801905c62cec59e818d04de244c010407f87220082038c02f08c101be0378cf5199600ec0388ce106d62ee2038ccf5073a220434083630c7a008c678406f807601bc1f981e31b5201c466883c90eba2ec2038c1e300e2003c3918bbe80e3) (ReplayFast.packedGroup 5 0x1d6418385fd058a1acc4c880508067006c59d4027804e007c6688033000900ae049872706ee1d1c1ec86cd040e0dcc04240278056009c0458ce6804f0d2c01a83070396009a01ac65518e9009e00a8cd1004e339c0a4811900b2013467d8dd1198607f442c4033856200cc18b82e30322060400d85a91689009e6778027168a3344033805b003d009e02f8c2900ce007c01a846f1312009c63a406780be019c6738037011630a45a2840f0111019e02f846f069600ac025c5fd060e2444025402b80be30a45a2840f0055017e02f8cd080c3021c0d9405f803601845a2405b805e0bf41a4831519e9002e005869d00bd007600e804998ce016c0134029996a00a40248c66805300a4428405b806a006c60d405780f20012022c43d003d008e040802b167500463ac8ce70ade011401b85b90022020c00040119676004408b81db002a008c67281670b822162022c00500ce307c2b7803f1b5208d4074801e8037016c072837b00360e0c02b842101a209041f68447008a006c1c2806700b6015c210824101ca03441e2822306c6000c1bd8001003e001400a803300d60bdc08686930d320b3c262871b00de071435485190b36339a037c931198501ae072805701a20dec00d838300b6108412083ed088e1b4202bc067003603e412286e302e2000c004404594b22674022401b9286027c4a187bb0436108411882370366015c0b6801a80b70ddc033808100b6250c053868080cf08ec210878902c605b40b98289030a06ca02bc0e500ae06742e54065814a06e202ec2b10009015603281b0809b019416b402780ca05ea012c06512390066032805c802b33340328025003e001400a8019016a31c200acccd002a30943518cf9004a007c0138ce303aa155c67b4027802a101c6124015999a020c638800f002a338c0138004802b009400a80bb055900c61e4866b00bd009e0328025003e0c5c1f48285184a1a8c67c4025804a31c406e8307004e0bdc0238b40804b0134671802500610136045803180620244671403180760d2c5a08011022e00140388859009a02ac087402584e2009200ec1d7003900960328cf119d6019c3ac8cf90f8a078c6e8856d004a33dc15a817702be05940b885ef18e100963ac8cf90a02155c6128729079a088c012816d02be065c002805500620982033ccbf00920204638404180ca0ed2013c16500d608a4638402380ca29e46738b3b18d6331c0078211041216e425986e10492337c01381670b3609dc0338023024612fc17f8145028e16cc0e38dc0804f339c2d8802380ca11bc0f78ac504121b8410885b90a5214240b3859b04ee019c09184bf0b02))) (q (q (ReplayFast.packedGroup 4 0x1c6638001003e009460d8009166e00bc42b8241002203541e285dd1bee0432008c16501b20da2004c001003e020402440078002007c0048007166e00740144007801a001a004c00100ba007a003c04500030004015808b0003000400481a70002001c59d801313120042009c00108ee004601d8c6a800f000400380099972004466340078002001c0298c6a800f000402184770452077c0b2816b001a008c60f8ce104ba337c0098061009d00060048759004e001c000834b03b6005400c801b044608ec01a8b0f02ce0a8c46f806880371d64394816102c6119c0c9802d02ea006c025402d84be0994032809480331d6401383cd03b6005400c82230546009a00cc759004e0f3405d800706961ca40b0816308ce064c02581750032097c13288ec80130024003c03d08ee01dc114816b02de11dc4c48007166a32d402780130366021c60c802d0b4a1f9c65e400780da010423889890072001c59b822902ca011a020c039000e01b41148165199209746654039808601b2003c06d007a001c036822902ca0054020803904ee009a020c01500da001401e822902ca11dc4c480dd052e07a40d5804116860e840138225079a038201ec22902ca037417b8477131200140d58432806b1e9418382f3085a0d2c01d8035122200f428589ce806b) (ReplayFast.packedGroup 2 0x2e0048001003e009c1e4819100090026000801f00122cdc17e8009166e0034000801f000e331c00580df1835002e000801f00122cdc0098363005e002c42b8241031e00440678097013a0a24406400b8002007c0038cc700122cdc017800b004d004e000801f00122cdc0178007198e004c01880268027)) (q (ReplayFast.packedGroup 1 0xdc21b8c1f00c600ca002c00508ee00240008079003d002e00580090002007c00b847700ad002e00781170002007c00580550041002e00586a30075) (ReplayFast.packedGroup 0 0x6002c003800518d6003c0058007000a31ac000801f007e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26007 : (runProg 6 (evenMask 217) (s26007,get4 s26007 0) p26007).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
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
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [15] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h50 h51 h54 h57 h69 h74 h75 h85 h98 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u68 := (R u4 Z141 4)
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u67 := (R (R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81) u97 97)
  have u71 := (R u75 (R u67 (R u65 Z125 65) 67) 75)
  have u83 := (R u75 (R u67 (R u65 Z128 65) 67) 75)
  have u99 := (R u75 (R u67 (R u65 Z129 65) 67) 75)
  have good : Claims4 f s26007 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4687,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z1418 32),(R Z6126 u71 71),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2362 48),(R (R Z7169 u71 71) u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3352⟩,⟨⟨Z377,Z5137,Z377,Z377⟩,⟨(R u96 Z1602 96),(R (R Z6436 u83 83) u119 119),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2646,Z7520,Z2646,Z2646⟩,Z3617⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5548,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u54 Z1944 54),(R Z6894 u71 71),(R u54 Z1944 54),(R u54 Z1944 54)⟩,⟨(R u113 Z2934 113),(R Z7699 u99 99),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3852⟩,⟨⟨(R Z1170 u21 21),Z5787,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u98 Z2179 98),Z7035,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R Z3127 u57 57),(R Z7839 u119 119),(R Z3127 u57 57),(R Z3127 u57 57)⟩,Z4349⟩⟩,⟨⟨⟨(R u4 Z161 4),Z4734,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u96 Z1457 96),(R Z6168 u71 71),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2407 48),(R Z7417 u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3434⟩,⟨⟨(R u75 Z544 75),Z5291,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1649 96),Z6528,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2680,Z7550,Z2680,Z2680⟩,Z3686⟩,⟨⟨(R Z907 u50 50),Z5583,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨Z2002,Z6945,Z2002,Z2002⟩,⟨Z2995,Z7722,Z2995,Z2995⟩,Z3874⟩,⟨⟨(R u96 Z1244 96),Z5831,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2242,(R Z7087 u71 71),Z2242,Z2242⟩,(R u54 Z3176 54),Z4415⟩⟩,⟨⟨⟨Z263,Z4781,Z263,Z263⟩,⟨(R u85 Z1512 85),Z6342,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2471 48),(R Z7459 u99 99),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3495⟩,⟨⟨Z622,Z5378,Z622,Z622⟩,⟨(R u98 Z1755 98),Z6608,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u54 (R Z2757 u50 50) 54),(R Z7586 u83 83),(R u54 (R Z2757 u50 50) 54),(R u54 (R Z2757 u50 50) 54)⟩,Z3758⟩,⟨⟨Z993,Z5684,Z993,Z993⟩,⟨(R u112 Z2067 112),(R Z6968 u83 83),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3044,(R Z7780 u99 99),Z3044,Z3044⟩,Z4031⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5863,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2286 112),(R (R Z7119 u71 71) u99 99),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R Z3258 u119 119),Z4507⟩⟩,⟨⟨⟨Z308,Z4860,Z308,Z308⟩,⟨(R u96 Z1557 96),Z6398,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u49 Z2501 49),Z7487,(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3553⟩,⟨⟨Z695,Z5414,Z695,Z695⟩,⟨(R (R Z1869 u68 68) u99 99),Z6668,(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,⟨Z2840,(R (R Z7614 u83 83) u119 119),Z2840,Z2840⟩,Z3810⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5724,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z7012 u119 119),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3080,Z7802,Z3080,Z3080⟩,Z4247⟩,⟨⟨(R u74 Z1353 74),Z6070,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2336,(R Z7146 u71 71),Z2336,Z2336⟩,Z3320,Z4615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4701,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u32 Z1425 32),(R Z6138 u71 71),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2377 112),(R Z7402 u99 99),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3373⟩,⟨⟨(R (R Z404 u68 68) u71 71),Z5225,(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨(R u96 Z1606 96),(R Z6446 u83 83),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7533 u99 99),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3644⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5562,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1959,(R Z6899 u71 71),Z1959,Z1959⟩,⟨Z2946,Z7705,Z2946,Z2946⟩,Z3856⟩,⟨⟨(R u32 Z1210 32),Z5813,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2191,(R Z7071 u71 71),Z2191,Z2191⟩,Z3141,Z4361⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z4751,(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,⟨(R Z1488 u21 21),(R Z6300 u83 83),(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u48 Z2411 48),(R Z7422 u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3446⟩,⟨⟨(R u75 Z548 75),Z5334,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1653 96),(R Z6574 u99 99),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u49 Z2692 49),Z7555,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3701⟩,⟨⟨Z924,Z5597,Z924,Z924⟩,⟨(R (R (R Z2028 u71 71) u99 99) u119 119),Z6952,(R (R (R Z2028 u71 71) u99 99) u119 119),(R (R (R Z2028 u71 71) u99 99) u119 119)⟩,⟨Z2999,Z7730,Z2999,Z2999⟩,Z3884⟩,⟨⟨Z1255,Z5836,Z1255,Z1255⟩,⟨(R u48 Z2254 48),(R Z7092 u71 71),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3207,Z4437⟩⟩,⟨⟨⟨Z271,Z4789,Z271,Z271⟩,⟨(R u32 Z1523 32),Z6358,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2475 112),(R Z7464 u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3501⟩,⟨⟨Z648,Z5389,Z648,Z648⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z6628,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨Z2795,(R (R Z7599 u83 83) u99 99),Z2795,Z2795⟩,Z3763⟩,⟨⟨(R u4 Z1005 4),Z5694,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u112 Z2076 112),Z6985,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3048,(R Z7785 u99 99),Z3048,Z3048⟩,Z4059⟩,⟨⟨Z1329,Z5869,Z1329,Z1329⟩,⟨Z2312,(R (R Z7124 u71 71) u119 119),Z2312,Z2312⟩,Z3264,Z4557⟩⟩,⟨⟨⟨Z315,Z4880,Z315,Z315⟩,⟨(R u96 Z1561 96),(R Z6407 u83 83),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u113 Z2512 113),(R Z7493 u83 83),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3560⟩,⟨⟨(R u74 Z715 74),Z5480,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1896,(R Z6696 u119 119),Z1896,Z1896⟩,⟨(R u54 Z2853 54),(R (R Z7619 u83 83) u119 119),(R u54 Z2853 54),(R u54 Z2853 54)⟩,Z3816⟩,⟨⟨(R Z1116 u21 21),Z5731,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R Z2158 u10 10) u34 34),Z7016,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨Z3101,Z7807,Z3101,Z3101⟩,Z4275⟩,⟨⟨Z1369,(R Z6086 u119 119),Z1369,Z1369⟩,⟨Z2340,(R Z7151 u71 71),Z2340,Z2340⟩,Z3324,Z4629⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4711,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1440 96),(R Z6146 u71 71),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2387 112),(R Z7407 u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3380⟩,⟨⟨(R u74 Z501 74),Z5233,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1628 32),Z6502,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2664,(R Z7538 u99 99),Z2664,Z2664⟩,Z3651⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5571,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1977,Z6935,Z1977,Z1977⟩,⟨Z2965,Z7710,Z2965,Z2965⟩,Z3863⟩,⟨⟨(R u32 Z1221 32),Z5823,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2212 u11 11),(R Z7076 u71 71),(R Z2212 u11 11),(R Z2212 u11 11)⟩,(R Z3153 u117 117),Z4387⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4768,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u85 Z1500 85),(R Z6316 u99 99),(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2431 112),Z7438,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3460⟩,⟨⟨(R u75 (R u67 Z558 67) 75),Z5353,(R u75 (R u67 Z558 67) 75),(R u75 (R u67 Z558 67) 75)⟩,⟨(R u96 Z1657 96),(R (R Z6586 u99 99) u119 119),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u54 Z2737 54),(R Z7563 u119 119),(R u54 Z2737 54),(R u54 Z2737 54)⟩,Z3708⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5668,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u48 Z2045 48),Z6957,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3018,(R Z7770 u99 99),Z3018,Z3018⟩,Z3981⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z5853,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u112 Z2269 112),(R (R (R Z7098 u71 71) u83 83) u99 99),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3222,Z4467⟩⟩,⟨⟨⟨Z289,Z4816,Z289,Z289⟩,⟨(R u32 Z1533 32),Z6372,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2480 112),Z7468,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3527⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5396,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R Z1787 u3 3),(R Z6640 u119 119),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2802,(R (R Z7604 u83 83) u99 99),Z2802,Z2802⟩,Z3769⟩,⟨⟨(R Z1037 u83 83),Z5700,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6991,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3052,(R (R Z7793 u99 99) u119 119),Z3052,Z3052⟩,Z4135⟩,⟨⟨(R u74 Z1336 74),(R Z5882 u71 71),(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2317,(R (R Z7137 u71 71) u99 99),Z2317,Z2317⟩,(R u48 (R u32 Z3284 32) 48),Z4583⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4905,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1577 32),(R (R Z6415 u83 83) u99 99),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u113 Z2552 113),(R Z7498 u83 83),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3575⟩,⟨⟨(R Z746 u11 11),Z5513,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6708,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2890 u118 118) u119 119),(R (R Z7627 u83 83) u119 119),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z3823⟩,⟨⟨(R u85 Z1127 85),Z5765,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u98 Z2167 98),(R Z7023 u119 119),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3107,Z7815,Z3107,Z3107⟩,Z4303⟩,⟨⟨(R Z1381 u11 11),Z6094,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨Z2344,(R Z7156 u71 71),Z2344,Z2344⟩,Z3328,Z4643⟩⟩⟩,⟨⟨⟨⟨(R u4 Z157 4),Z4723,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u96 Z1450 96),(R Z6160 u71 71),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2401,(R Z7412 u83 83),Z2401,Z2401⟩,Z3388⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5269,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1645 96),Z6512,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2676,Z7544,Z2676,Z2676⟩,Z3666⟩,⟨⟨Z894,Z5576,Z894,Z894⟩,⟨Z1991,Z6940,Z1991,Z1991⟩,⟨(R (R Z2971 u50 50) u57 57),Z7715,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3869⟩,⟨⟨(R u96 Z1236 96),Z5827,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2227,(R Z7081 u71 71),Z2227,Z2227⟩,Z3158,Z4401⟩⟩,⟨⟨⟨Z250,Z4774,Z250,Z250⟩,⟨(R u85 Z1507 85),Z6324,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2435 112),(R Z7454 u99 99),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3488⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z5362,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6598 u99 99),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u54 Z2750 54),(R Z7581 u83 83),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z3724⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5680,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u112 Z2058 112),(R Z6963 u83 83),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7775 u99 99),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3995⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5859,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2279 112),(R (R (R Z7103 u71 71) u83 83) u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3235,Z4497⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4824,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1547 96),(R Z6388 u119 119),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2484 112),Z7473,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3538⟩,⟨⟨Z671,Z5408,Z671,Z671⟩,⟨Z1818,Z6650,Z1818,Z1818⟩,⟨(R Z2809 u51 51),(R Z7609 u83 83),(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3793⟩,⟨⟨(R Z1041 u68 68),Z5704,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z2121,(R Z7006 u99 99),Z2121,Z2121⟩,⟨Z3066,Z7797,Z3066,Z3066⟩,Z4197⟩,⟨⟨Z1342,Z6042,Z1342,Z1342⟩,⟨Z2332,(R (R Z7142 u71 71) u99 99),Z2332,Z2332⟩,(R u112 (R u96 Z3310 96) 112),Z4605⟩⟩,⟨⟨⟨Z357,Z5001,Z357,Z357⟩,⟨(R u32 Z1582 32),(R Z6421 u83 83),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u113 Z2603 113),Z7514,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3613⟩,⟨⟨(R u75 Z763 75),Z5531,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u54 Z1927 54),(R (R Z6888 u71 71) u83 83),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u113 Z2927 113),(R Z7631 u83 83),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3830⟩,⟨⟨Z1154,Z5778,Z1154,Z1154⟩,⟨(R u74 Z2172 74),(R Z7031 u119 119),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3115,(R Z7829 u119 119),Z3115,Z3115⟩,Z4331⟩,⟨⟨(R u75 Z1402 75),(R Z6114 u71 71),(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2348,(R Z7161 u71 71),Z2348,Z2348⟩,Z3337,Z4667⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4689,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u32 Z1419 32),(R Z6128 u71 71),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2364 48),(R Z7171 u71 71),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3357⟩,⟨⟨(R (R Z400 u68 68) u71 71),Z5189,(R (R Z400 u68 68) u71 71),(R (R Z400 u68 68) u71 71)⟩,⟨(R u96 Z1603 96),(R Z6440 u83 83),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2647,Z7521,Z2647,Z2647⟩,Z3619⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5558,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u98 Z1951 98),(R Z6895 u71 71),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u113 Z2936 113),(R (R Z7701 u99 99) u119 119),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3853⟩,⟨⟨(R (R (R Z1199 u71 71) u83 83) u119 119),Z5788,(R (R (R Z1199 u71 71) u83 83) u119 119),(R (R (R Z1199 u71 71) u83 83) u119 119)⟩,⟨(R u98 (R u74 Z2180 74) 98),Z7036,(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,⟨(R Z3130 u57 57),Z7852,(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z4353⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z4735,(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨Z1466,Z6294,Z1466,Z1466⟩,⟨(R u48 Z2408 48),(R (R Z7419 u83 83) u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3437⟩,⟨⟨(R u75 Z545 75),Z5309,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1650 96),Z6532,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u54 (R u49 Z2682 49) 54),Z7551,(R u54 (R u49 Z2682 49) 54),(R u54 (R u49 Z2682 49) 54)⟩,Z3691⟩,⟨⟨(R Z908 u50 50),Z5584,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R (R Z2024 u99 99) u119 119),(R Z6946 u83 83),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨Z2996,(R Z7727 u119 119),Z2996,Z2996⟩,Z3875⟩,⟨⟨(R u96 Z1245 96),Z5832,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2243 48),(R Z7088 u71 71),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3181,Z4417⟩⟩,⟨⟨⟨Z267,Z4782,Z267,Z267⟩,⟨Z1515,Z6344,Z1515,Z1515⟩,⟨(R u112 Z2472 112),(R Z7460 u99 99),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3496⟩,⟨⟨Z627,Z5379,Z627,Z627⟩,⟨(R u98 (R Z1759 u97 97) 98),(R Z6616 u119 119),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u54 (R Z2759 u50 50) 54),(R Z7587 u83 83),(R u54 (R Z2759 u50 50) 54),(R u54 (R Z2759 u50 50) 54)⟩,Z3759⟩,⟨⟨(R u4 Z999 4),Z5685,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R u112 Z2070 112),(R Z6969 u83 83),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3045,(R Z7781 u99 99),Z3045,Z3045⟩,Z4035⟩,⟨⟨Z1307,Z5864,Z1307,Z1307⟩,⟨(R u112 Z2287 112),(R Z7120 u71 71),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3260,Z4511⟩⟩,⟨⟨⟨Z309,Z4875,Z309,Z309⟩,⟨(R u96 Z1558 96),Z6400,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z7488,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3555⟩,⟨⟨(R Z697 u10 10),Z5416,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1871,Z6672,Z1871,Z1871⟩,⟨(R u54 Z2841 54),(R Z7615 u83 83),(R u54 Z2841 54),(R u54 Z2841 54)⟩,Z3811⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5726,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z2136,Z7013,Z2136,Z2136⟩,⟨Z3081,(R Z7804 u119 119),Z3081,Z3081⟩,Z4249⟩,⟨⟨Z1355,Z6074,Z1355,Z1355⟩,⟨Z2337,(R (R Z7148 u71 71) u119 119),Z2337,Z2337⟩,Z3321,Z4617⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z4703,(R (R (R u1 Z18 1) u3 3) u9 9),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨(R u32 Z1426 32),(R Z6140 u71 71),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2378 112),Z7403,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3375⟩,⟨⟨(R Z405 u68 68),Z5227,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u96 Z1607 96),(R Z6448 u83 83),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7535 u99 99) u119 119),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3645⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5563,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u98 Z1963 98),(R Z6900 u71 71),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2958,Z7706,Z2958,Z2958⟩,Z3859⟩,⟨⟨(R u32 Z1215 32),Z5814,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2197,(R (R Z7073 u71 71) u99 99),Z2197,Z2197⟩,Z3147,Z4363⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4752,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u85 Z1497 85),Z6306,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u112 Z2428 112),(R Z7435 u99 99),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3447⟩,⟨⟨(R u75 (R u67 Z555 67) 75),Z5336,(R u75 (R u67 Z555 67) 75),(R u75 (R u67 Z555 67) 75)⟩,⟨(R u96 Z1654 96),(R Z6575 u99 99),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u49 Z2693 49),Z7556,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3703⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5624,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R (R Z2029 u71 71) u99 99) u119 119),Z6953,(R (R (R Z2029 u71 71) u99 99) u119 119),(R (R (R Z2029 u71 71) u99 99) u119 119)⟩,⟨Z3005,Z7731,Z3005,Z3005⟩,Z3885⟩,⟨⟨(R Z1275 u9 9),Z5837,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u48 Z2255 48),(R Z7093 u71 71),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R Z3208 u118 118),Z4449⟩⟩,⟨⟨⟨Z272,Z4794,Z272,Z272⟩,⟨(R u32 Z1530 32),Z6360,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2476 112),Z7465,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3503⟩,⟨⟨Z654,Z5392,Z654,Z654⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z6630,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨Z2796,(R (R (R Z7601 u83 83) u99 99) u119 119),Z2796,Z2796⟩,Z3764⟩,⟨⟨Z1028,Z5696,Z1028,Z1028⟩,⟨Z2083,Z6986,Z2083,Z2083⟩,⟨Z3049,(R Z7786 u99 99),Z3049,Z3049⟩,Z4067⟩,⟨⟨(R Z1330 u10 10),Z5870,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2313,(R Z7125 u71 71),Z2313,Z2313⟩,(R u48 (R u32 Z3274 32) 48),Z4573⟩⟩,⟨⟨⟨Z316,Z4882,Z316,Z316⟩,⟨(R u32 Z1573 32),(R Z6408 u83 83),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R Z7494 u83 83),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,Z3561⟩,⟨⟨Z721,Z5505,Z721,Z721⟩,⟨Z1897,(R Z6698 u119 119),Z1897,Z1897⟩,⟨Z2865,(R Z7620 u83 83),Z2865,Z2865⟩,Z3817⟩,⟨⟨(R u85 Z1122 85),Z5743,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z2159 u10 10),(R Z7018 u119 119),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3103,(R Z7812 u119 119),Z3103,Z3103⟩,Z4281⟩,⟨⟨Z1371,(R Z6088 u119 119),Z1371,Z1371⟩,⟨Z2341,(R Z7152 u71 71),Z2341,Z2341⟩,Z3325,Z4633⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z4713,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u96 Z1444 96),(R Z6148 u71 71),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2388 112),Z7408,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3382⟩,⟨⟨(R u74 Z504 74),Z5234,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1642 32),Z6504,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2670,Z7539,Z2670,Z2670⟩,Z3661⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5572,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1984,(R Z6937 u99 99),Z1984,Z1984⟩,⟨(R (R Z2967 u50 50) u57 57),Z7711,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3866⟩,⟨⟨(R u96 Z1229 96),Z5824,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2214 u11 11),(R (R Z7078 u71 71) u119 119),(R Z2214 u11 11),(R Z2214 u11 11)⟩,(R Z3155 u117 117),Z4389⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4770,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u85 Z1501 85),Z6318,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2432 112),Z7442,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3462⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5358,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1658 96),(R (R Z6588 u99 99) u119 119),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u54 Z2738 54),Z7566,(R u54 Z2738 54),(R u54 Z2738 54)⟩,Z3710⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5669,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u48 Z2047 48),Z6958,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7772 u99 99) u119 119),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3987⟩,⟨⟨Z1281,Z5854,Z1281,Z1281⟩,⟨(R u112 Z2273 112),(R (R Z7099 u71 71) u83 83),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3224,Z4481⟩⟩,⟨⟨⟨Z293,Z4818,Z293,Z293⟩,⟨(R u32 Z1534 32),Z6374,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2481 112),(R Z7470 u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3528⟩,⟨⟨(R Z668 u69 69),Z5404,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R (R Z1788 u3 3) u51 51),Z6642,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2803,(R Z7605 u83 83),Z2803,Z2803⟩,Z3771⟩,⟨⟨(R (R Z1038 u68 68) u83 83),Z5701,(R (R Z1038 u68 68) u83 83),(R (R Z1038 u68 68) u83 83)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z7001 u99 99),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3054,(R Z7794 u99 99),Z3054,Z3054⟩,Z4155⟩,⟨⟨Z1338,(R Z5938 u119 119),Z1338,Z1338⟩,⟨Z2326,(R (R Z7138 u71 71) u99 99),Z2326,Z2326⟩,(R u112 (R u96 Z3300 96) 112),Z4589⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4921,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1578 32),(R (R Z6416 u83 83) u99 99),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R Z7499 u83 83),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3577⟩,⟨⟨(R Z747 u11 11),Z5524,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6712,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R Z2892 u118 118),(R (R Z7628 u83 83) u119 119),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3824⟩,⟨⟨(R u85 Z1129 85),Z5767,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u74 Z2169 74),Z7024,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3108,Z7816,Z3108,Z3108⟩,Z4307⟩,⟨⟨(R u75 Z1389 75),Z6098,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2345,(R Z7157 u71 71),Z2345,Z2345⟩,Z3331,Z4645⟩⟩⟩,⟨⟨⟨⟨(R u4 Z158 4),Z4729,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u96 Z1451 96),(R Z6162 u71 71),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2402 48),(R (R Z7414 u83 83) u99 99),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3394⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5286,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1646 96),(R Z6518 u119 119),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2677,Z7545,Z2677,Z2677⟩,Z3668⟩,⟨⟨Z904,Z5577,Z904,Z904⟩,⟨Z1993,(R Z6942 u119 119),Z1993,Z1993⟩,⟨Z2985,Z7717,Z2985,Z2985⟩,Z3870⟩,⟨⟨(R u96 Z1238 96),Z5828,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u75 Z2228 75),(R (R Z7082 u71 71) u83 83),(R u75 Z2228 75),(R u75 Z2228 75)⟩,(R u54 Z3163 54),Z4405⟩⟩,⟨⟨⟨Z255,Z4776,Z255,Z255⟩,⟨(R u85 Z1509 85),Z6328,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u112 Z2436 112),(R Z7455 u99 99),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3489⟩,⟨⟨Z618,Z5374,Z618,Z618⟩,⟨(R u98 Z1749 98),(R Z6600 u99 99),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u54 Z2754 54),(R Z7582 u83 83),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3733⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5681,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u112 Z2061 112),(R Z6964 u83 83),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3028,(R Z7776 u99 99),Z3028,Z3028⟩,Z4015⟩,⟨⟨(R Z1302 u81 81),Z5860,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2280 112),(R (R Z7104 u71 71) u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3236,Z4499⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4825,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1548 96),Z6392,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2485 112),(R Z7475 u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3539⟩,⟨⟨Z679,Z5409,Z679,Z679⟩,⟨(R u4 Z1828 4),Z6652,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2810 u51 51),(R Z7610 u83 83),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3794⟩,⟨⟨(R u85 Z1070 85),Z5705,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7007 u99 99),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3075,(R Z7799 u119 119),Z3075,Z3075⟩,Z4221⟩,⟨⟨(R u74 Z1343 74),(R Z6050 u83 83),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2333,(R (R Z7143 u71 71) u99 99),Z2333,Z2333⟩,Z3317,Z4607⟩⟩,⟨⟨⟨(R u4 Z359 4),Z5028,(R u4 Z359 4),(R u4 Z359 4)⟩,⟨(R u96 Z1599 96),(R Z6422 u83 83),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R (R Z2626 u83 83) u99 99) u119 119),Z7515,(R (R (R Z2626 u83 83) u99 99) u119 119),(R (R (R Z2626 u83 83) u99 99) u119 119)⟩,Z3614⟩,⟨⟨Z766,Z5534,Z766,Z766⟩,⟨(R u54 Z1932 54),(R Z6890 u71 71),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u113 Z2928 113),(R Z7632 u83 83),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3842⟩,⟨⟨Z1165,Z5779,Z1165,Z1165⟩,⟨(R u98 Z2176 98),(R Z7032 u119 119),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3120,Z7830,Z3120,Z3120⟩,Z4333⟩,⟨⟨(R Z1408 u83 83),(R (R Z6118 u71 71) u83 83),(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u48 Z2349 48),(R Z7162 u71 71),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3339,Z4673⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4693,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u32 Z1420 32),(R (R Z6134 u71 71) u99 99),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2375 112),(R Z7398 u83 83),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3359⟩,⟨⟨(R (R Z401 u68 68) u71 71),Z5198,(R (R Z401 u68 68) u71 71),(R (R Z401 u68 68) u71 71)⟩,⟨(R u96 Z1604 96),(R Z6442 u83 83),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2648,(R Z7531 u99 99),Z2648,Z2648⟩,Z3620⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5560,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u98 Z1955 98),(R (R Z6897 u71 71) u119 119),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u113 Z2937 113),(R Z7702 u99 99),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z3854⟩,⟨⟨Z1201,Z5801,Z1201,Z1201⟩,⟨(R u98 (R u74 Z2182 74) 98),(R Z7068 u71 71),(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,(R Z3131 u57 57),Z4355⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z4740,(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨Z1485,Z6296,Z1485,Z1485⟩,⟨(R u48 Z2409 48),(R Z7420 u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3443⟩,⟨⟨(R u75 (R u67 Z546 67) 75),Z5330,(R u75 (R u67 Z546 67) 75),(R u75 (R u67 Z546 67) 75)⟩,⟨(R u96 Z1651 96),(R Z6572 u99 99),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u54 (R u49 Z2686 49) 54),(R Z7553 u119 119),(R u54 (R u49 Z2686 49) 54),(R u54 (R u49 Z2686 49) 54)⟩,Z3697⟩,⟨⟨Z920,Z5585,Z920,Z920⟩,⟨(R (R Z2025 u71 71) u99 99),Z6948,(R (R Z2025 u71 71) u99 99),(R (R Z2025 u71 71) u99 99)⟩,⟨Z2997,(R Z7728 u119 119),Z2997,Z2997⟩,Z3880⟩,⟨⟨(R u96 Z1247 96),Z5834,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2247 48),(R Z7089 u71 71),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R Z3205 u118 118),Z4419⟩⟩,⟨⟨⟨Z268,Z4783,Z268,Z268⟩,⟨(R u32 Z1520 32),Z6348,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2473 112),Z7461,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3498⟩,⟨⟨(R Z643 u9 9),Z5380,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z6620,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨Z2789,(R (R Z7597 u83 83) u99 99),Z2789,Z2789⟩,Z3760⟩,⟨⟨(R u4 Z1001 4),Z5686,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨(R u112 Z2071 112),(R Z6970 u83 83),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3046,(R (R Z7783 u99 99) u119 119),Z3046,Z3046⟩,Z4043⟩,⟨⟨Z1316,Z5865,Z1316,Z1316⟩,⟨Z2295,(R Z7121 u71 71),Z2295,Z2295⟩,(R Z3261 u119 119),Z4533⟩⟩,⟨⟨⟨Z310,Z4877,Z310,Z310⟩,⟨(R u96 Z1559 96),(R Z6405 u83 83),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u113 Z2506 113),(R Z7490 u83 83),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3557⟩,⟨⟨(R u74 Z702 74),Z5417,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1892,(R Z6692 u119 119),Z1892,Z1892⟩,⟨(R u54 Z2843 54),(R Z7616 u83 83),(R u54 Z2843 54),(R u54 Z2843 54)⟩,Z3813⟩,⟨⟨Z1095,Z5727,Z1095,Z1095⟩,⟨Z2139,Z7014,Z2139,Z2139⟩,⟨Z3086,Z7805,Z3086,Z3086⟩,Z4255⟩,⟨⟨Z1360,Z6076,Z1360,Z1360⟩,⟨Z2338,(R Z7149 u71 71),Z2338,Z2338⟩,Z3322,Z4619⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4705,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u32 Z1431 32),(R Z6142 u71 71),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2385 112),Z7404,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3376⟩,⟨⟨(R u74 Z497 74),Z5231,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1608 96),(R Z6498 u99 99),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7536 u99 99),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3647⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5564,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u98 Z1968 98),Z6932,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2959,(R Z7708 u119 119),Z2959,Z2959⟩,Z3860⟩,⟨⟨(R u32 Z1218 32),Z5815,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2200,(R Z7074 u71 71),Z2200,Z2200⟩,Z3150,Z4367⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4760,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1498,Z6308,Z1498,Z1498⟩,⟨(R u112 Z2429 112),Z7436,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3452⟩,⟨⟨(R u75 (R u67 Z556 67) 75),Z5337,(R u75 (R u67 Z556 67) 75),(R u75 (R u67 Z556 67) 75)⟩,⟨(R u96 Z1655 96),(R Z6576 u99 99),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u49 Z2698 49),(R Z7561 u119 119),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3704⟩,⟨⟨(R Z931 u81 81),Z5649,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z2030,(R Z6955 u119 119),Z2030,Z2030⟩,⟨Z3006,Z7732,Z3006,Z3006⟩,Z3886⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z5849,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u48 Z2259 48),(R Z7094 u71 71),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R Z3210 u118 118),Z4455⟩⟩,⟨⟨⟨Z287,Z4796,Z287,Z287⟩,⟨(R u32 Z1531 32),(R Z6366 u99 99),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2478 112),Z7466,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3505⟩,⟨⟨Z660,Z5393,Z660,Z660⟩,⟨Z1770,Z6632,Z1770,Z1770⟩,⟨Z2797,(R (R Z7602 u83 83) u99 99),Z2797,Z2797⟩,Z3765⟩,⟨⟨Z1030,Z5698,Z1030,Z1030⟩,⟨Z2084,Z6989,Z2084,Z2084⟩,⟨Z3050,(R (R Z7791 u99 99) u119 119),Z3050,Z3050⟩,Z4101⟩,⟨⟨(R Z1333 u10 10),Z5871,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2314,(R Z7126 u71 71),Z2314,Z2314⟩,(R u48 (R u32 Z3280 32) 48),Z4575⟩⟩,⟨⟨⟨Z320,Z4900,Z320,Z320⟩,⟨(R u32 Z1574 32),(R (R Z6413 u83 83) u99 99),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u113 Z2550 113),(R Z7495 u83 83),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3564⟩,⟨⟨Z724,Z5506,Z724,Z724⟩,⟨Z1899,(R Z6700 u119 119),Z1899,Z1899⟩,⟨(R (R Z2887 u118 118) u119 119),(R Z7621 u83 83),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,Z3820⟩,⟨⟨(R u85 Z1124 85),Z5760,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R Z2162 u10 10) u34 34),Z7019,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨Z3104,(R Z7813 u119 119),Z3104,Z3104⟩,Z4293⟩,⟨⟨Z1375,Z6092,Z1375,Z1375⟩,⟨Z2342,(R (R Z7154 u71 71) u119 119),Z2342,Z2342⟩,Z3326,Z4637⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z4715,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u96 Z1445 96),(R (R Z6154 u71 71) u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2389 112),Z7409,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3384⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5255,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1643 96),Z6506,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2674,Z7540,Z2674,Z2674⟩,Z3663⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5573,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1989,Z6938,Z1989,Z1989⟩,⟨(R (R Z2968 u50 50) u57 57),Z7712,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3867⟩,⟨⟨(R u96 Z1232 96),Z5825,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2218,(R Z7079 u71 71),Z2218,Z2218⟩,(R Z3156 u117 117),Z4391⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4771,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u85 Z1503 85),Z6320,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u112 Z2433 112),Z7443,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3465⟩,⟨⟨Z565,Z5359,Z565,Z565⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6592 u99 99),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u54 Z2748 54),(R (R Z7579 u83 83) u99 99),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3716⟩,⟨⟨Z941,Z5671,Z941,Z941⟩,⟨(R u48 Z2050 48),(R Z6960 u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7773 u99 99),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z3991⟩,⟨⟨Z1287,Z5856,Z1287,Z1287⟩,⟨(R u112 Z2274 112),(R (R Z7100 u71 71) u83 83),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3232,Z4491⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4822,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1535 32),Z6380,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2482 112),Z7471,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3531⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5405,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R (R Z1789 u3 3) u51 51),Z6644,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z2807,(R Z7606 u83 83),Z2807,Z2807⟩,Z3773⟩,⟨⟨(R (R Z1039 u68 68) u83 83),Z5702,(R (R Z1039 u68 68) u83 83),(R (R Z1039 u68 68) u83 83)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z7002 u99 99),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3055,(R Z7795 u99 99),Z3055,Z3055⟩,Z4169⟩,⟨⟨(R u74 Z1339 74),Z5942,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2327,(R (R Z7139 u71 71) u99 99),Z2327,Z2327⟩,(R u112 (R u96 Z3306 96) 112),Z4597⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4947,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1580 32),(R Z6418 u83 83),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u113 Z2557 113),(R Z7500 u83 83),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3591⟩,⟨⟨(R Z749 u11 11),Z5526,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z6886 u71 71),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u113 Z2921 113),(R (R Z7629 u83 83) u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3826⟩,⟨⟨(R Z1147 u118 118),Z5775,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u98 Z2170 98),Z7025,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3109,Z7817,Z3109,Z3109⟩,Z4311⟩,⟨⟨Z1390,(R Z6110 u71 71),Z1390,Z1390⟩,⟨Z2346,(R (R Z7159 u71 71) u119 119),Z2346,Z2346⟩,Z3333,Z4663⟩⟩⟩,⟨⟨⟨⟨(R u4 Z159 4),Z4731,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R u96 Z1452 96),(R Z6164 u71 71),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2403 48),(R Z7415 u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3397⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5288,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1647 96),(R Z6520 u119 119),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2678,Z7546,Z2678,Z2678⟩,Z3670⟩,⟨⟨(R Z905 u50 50),Z5580,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1996,Z6943,Z1996,Z1996⟩,⟨Z2993,Z7720,Z2993,Z2993⟩,Z3871⟩,⟨⟨(R u96 Z1241 96),Z5829,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u75 Z2231 75),(R Z7084 u71 71),(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3165,Z4407⟩⟩,⟨⟨⟨Z261,Z4778,Z261,Z261⟩,⟨(R u85 Z1510 85),(R Z6334 u119 119),(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u112 Z2437 112),(R (R Z7457 u99 99) u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3491⟩,⟨⟨Z620,Z5376,Z620,Z620⟩,⟨(R u98 Z1750 98),Z6602,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u54 (R Z2755 u50 50) 54),(R (R Z7584 u83 83) u119 119),(R u54 (R Z2755 u50 50) 54),(R u54 (R Z2755 u50 50) 54)⟩,Z3737⟩,⟨⟨Z989,Z5682,Z989,Z989⟩,⟨(R u112 Z2064 112),(R Z6965 u83 83),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3030,(R (R Z7778 u99 99) u119 119),Z3030,Z3030⟩,Z4017⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5861,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2281 112),(R (R Z7105 u71 71) u83 83),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3249,Z4503⟩⟩,⟨⟨⟨Z303,Z4846,Z303,Z303⟩,⟨(R u96 Z1549 96),Z6394,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2487 112),(R Z7484 u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3540⟩,⟨⟨Z680,Z5411,Z680,Z680⟩,⟨(R u98 Z1856 98),(R Z6660 u119 119),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R Z2812 u51 51),(R Z7611 u83 83),(R Z2812 u51 51),(R Z2812 u51 51)⟩,Z3799⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5706,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7008 u99 99),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3077,Z7800,Z3077,Z3077⟩,Z4233⟩,⟨⟨(R u74 Z1347 74),Z6058,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2334,(R (R Z7144 u71 71) u99 99),Z2334,Z2334⟩,Z3318,Z4609⟩⟩,⟨⟨⟨(R u4 Z360 4),Z5053,(R u4 Z360 4),(R u4 Z360 4)⟩,⟨(R u96 Z1600 96),(R Z6424 u83 83),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2628,Z7516,Z2628,Z2628⟩,Z3615⟩,⟨⟨(R u75 Z769 75),Z5543,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R u54 Z1934 54),(R (R Z6892 u71 71) u99 99),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u113 Z2930 113),(R Z7697 u99 99),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3847⟩,⟨⟨Z1167,Z5780,Z1167,Z1167⟩,⟨(R u98 (R u74 Z2177 74) 98),(R Z7033 u119 119),(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,⟨Z3121,Z7831,Z3121,Z3121⟩,Z4335⟩,⟨⟨Z1413,(R (R Z6119 u71 71) u83 83),Z1413,Z1413⟩,⟨(R u48 Z2360 48),(R (R Z7167 u71 71) u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3341,Z4677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4697,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u32 Z1424 32),(R (R Z6136 u71 71) u99 99),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2376 112),Z7400,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3372⟩,⟨⟨(R Z403 u71 71),Z5205,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u96 Z1605 96),(R Z6444 u83 83),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7532 u99 99),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3642⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5561,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u98 Z1957 98),(R Z6898 u71 71),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2939 113),(R Z7704 u99 99),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3855⟩,⟨⟨(R u32 Z1209 32),Z5806,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2189,(R (R Z7069 u71 71) u83 83),Z2189,Z2189⟩,Z3134,Z4359⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z4746,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R Z1487 u21 21),(R Z6298 u83 83),(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u48 Z2410 48),(R Z7421 u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3445⟩,⟨⟨(R u75 (R u67 Z547 67) 75),Z5332,(R u75 (R u67 Z547 67) 75),(R u75 (R u67 Z547 67) 75)⟩,⟨(R u96 Z1652 96),(R Z6573 u99 99),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u54 (R u49 Z2687 49) 54),Z7554,(R u54 (R u49 Z2687 49) 54),(R u54 (R u49 Z2687 49) 54)⟩,Z3699⟩,⟨⟨Z922,Z5586,Z922,Z922⟩,⟨(R (R (R Z2026 u71 71) u99 99) u119 119),(R Z6950 u99 99),(R (R (R Z2026 u71 71) u99 99) u119 119),(R (R (R Z2026 u71 71) u99 99) u119 119)⟩,⟨Z2998,(R Z7729 u119 119),Z2998,Z2998⟩,Z3881⟩,⟨⟨Z1254,Z5835,Z1254,Z1254⟩,⟨(R u48 Z2248 48),(R (R Z7091 u71 71) u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R Z3206 u118 118),Z4435⟩⟩,⟨⟨⟨Z270,Z4788,Z270,Z270⟩,⟨(R u32 Z1522 32),(R Z6350 u83 83),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2474 112),Z7462,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3500⟩,⟨⟨(R Z644 u9 9),Z5381,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z6624,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨Z2790,(R (R Z7598 u83 83) u99 99),Z2790,Z2790⟩,Z3761⟩,⟨⟨(R u4 Z1003 4),Z5692,(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R u112 Z2073 112),(R Z6983 u99 99),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3047,(R Z7784 u99 99),Z3047,Z3047⟩,Z4045⟩,⟨⟨Z1325,Z5867,Z1325,Z1325⟩,⟨Z2306,(R Z7122 u71 71),Z2306,Z2306⟩,(R Z3262 u119 119),Z4537⟩⟩,⟨⟨⟨Z314,Z4878,Z314,Z314⟩,⟨(R u96 Z1560 96),(R Z6406 u83 83),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u113 Z2508 113),(R (R Z7492 u83 83) u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3559⟩,⟨⟨(R u74 Z703 74),Z5453,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1894,(R Z6694 u119 119),Z1894,Z1894⟩,⟨(R u54 Z2852 54),(R Z7617 u83 83),(R u54 Z2852 54),(R u54 Z2852 54)⟩,Z3814⟩,⟨⟨(R u54 Z1114 54),Z5730,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z2142,Z7015,Z2142,Z2142⟩,⟨Z3099,Z7806,Z3099,Z3099⟩,Z4259⟩,⟨⟨Z1362,Z6078,Z1362,Z1362⟩,⟨Z2339,(R Z7150 u71 71),Z2339,Z2339⟩,Z3323,Z4625⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4709,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u32 Z1432 32),(R Z6144 u71 71),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2386 112),Z7405,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3378⟩,⟨⟨(R u74 Z498 74),Z5232,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1624,(R Z6500 u99 99),Z1624,Z1624⟩,⟨Z2663,(R Z7537 u99 99),Z2663,Z2663⟩,Z3649⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5565,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1974 u118 118),(R Z6933 u83 83),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2962,Z7709,Z2962,Z2962⟩,Z3861⟩,⟨⟨(R u32 Z1219 32),Z5816,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2203,(R Z7075 u71 71),Z2203,Z2203⟩,(R Z3152 u117 117),Z4375⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4764,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1499,(R Z6314 u99 99),Z1499,Z1499⟩,⟨(R u112 Z2430 112),Z7437,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3454⟩,⟨⟨(R u75 Z557 75),Z5348,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1656 96),(R Z6580 u99 99),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u54 Z2736 54),(R Z7562 u119 119),(R u54 Z2736 54),(R u54 Z2736 54)⟩,Z3706⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5652,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u48 Z2039 48),Z6956,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3009,(R Z7769 u99 99),Z3009,Z3009⟩,Z3979⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z5852,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u48 Z2261 48),(R (R Z7096 u71 71) u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3211,Z4463⟩⟩,⟨⟨⟨Z288,Z4798,Z288,Z288⟩,⟨(R u32 Z1532 32),Z6370,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2479 112),Z7467,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3506⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5394,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R Z1786 u51 51),(R Z6638 u119 119),(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨Z2801,(R (R Z7603 u83 83) u99 99),Z2801,Z2801⟩,Z3767⟩,⟨⟨(R (R Z1036 u68 68) u83 83),Z5699,(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,⟨(R Z2105 u9 9),Z6990,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3051,(R (R Z7792 u99 99) u119 119),Z3051,Z3051⟩,Z4131⟩,⟨⟨Z1335,Z5872,Z1335,Z1335⟩,⟨Z2315,(R Z7127 u71 71),Z2315,Z2315⟩,(R u48 (R u32 Z3283 32) 48),Z4579⟩⟩,⟨⟨⟨(R Z321 u3 3),Z4903,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1576 32),(R (R Z6414 u83 83) u99 99),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R (R Z7497 u83 83) u119 119),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3566⟩,⟨⟨Z739,Z5508,Z739,Z739⟩,⟨(R (R Z1919 u69 69) u97 97),Z6704,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R (R Z2888 u118 118) u119 119),(R Z7622 u83 83),(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,Z3821⟩,⟨⟨(R u85 Z1126 85),Z5764,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u98 Z2164 98),Z7020,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3105,(R Z7814 u119 119),Z3105,Z3105⟩,Z4299⟩,⟨⟨Z1378,Z6093,Z1378,Z1378⟩,⟨Z2343,(R Z7155 u71 71),Z2343,Z2343⟩,Z3327,Z4641⟩⟩⟩,⟨⟨⟨⟨(R u4 Z156 4),Z4717,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u96 Z1446 96),(R (R Z6156 u71 71) u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2390 112),Z7410,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3385⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5257,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1644 96),Z6508,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2675,(R Z7542 u119 119),Z2675,Z2675⟩,Z3665⟩,⟨⟨Z883,Z5574,Z883,Z883⟩,⟨Z1990,Z6939,Z1990,Z1990⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7714 u119 119),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3868⟩,⟨⟨(R u96 Z1235 96),Z5826,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u75 Z2219 75),(R Z7080 u71 71),(R u75 Z2219 75),(R u75 Z2219 75)⟩,(R Z3157 u117 117),Z4395⟩⟩,⟨⟨⟨Z247,Z4772,Z247,Z247⟩,⟨(R u85 Z1506 85),Z6322,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2434 112),(R Z7453 u99 99),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3467⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5360,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6596 u99 99),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u54 Z2749 54),(R Z7580 u83 83),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3719⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5679,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z2053,(R (R Z6962 u83 83) u99 99),Z2053,Z2053⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7774 u99 99),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3993⟩,⟨⟨Z1293,Z5857,Z1293,Z1293⟩,⟨(R u112 Z2275 112),(R (R Z7101 u71 71) u83 83),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3234,Z4493⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4823,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1546 96),(R Z6386 u119 119),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2483 112),Z7472,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3536⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5407,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R (R Z1791 u3 3) u51 51),Z6648,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R Z2808 u51 51),(R (R Z7608 u83 83) u119 119),(R Z2808 u51 51),(R Z2808 u51 51)⟩,Z3774⟩,⟨⟨(R (R Z1040 u68 68) u83 83),Z5703,(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,⟨Z2110,(R (R Z7005 u99 99) u119 119),Z2110,Z2110⟩,⟨Z3056,(R Z7796 u99 99),Z3056,Z3056⟩,Z4183⟩,⟨⟨(R u74 Z1341 74),(R Z6030 u71 71),(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2329,(R (R (R Z7141 u71 71) u99 99) u119 119),Z2329,Z2329⟩,(R u112 (R u96 Z3309 96) 112),Z4601⟩⟩,⟨⟨⟨(R u4 Z354 4),Z4971,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨(R u32 Z1581 32),(R Z6420 u83 83),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z7513 u99 99),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3596⟩,⟨⟨(R u75 Z762 75),Z5529,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1924,(R Z6887 u71 71),Z1924,Z1924⟩,⟨(R u113 Z2924 113),(R Z7630 u83 83),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3829⟩,⟨⟨Z1148,Z5776,Z1148,Z1148⟩,⟨(R u98 (R u74 Z2171 74) 98),Z7026,(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,⟨Z3114,(R Z7827 u119 119),Z3114,Z3114⟩,Z4315⟩,⟨⟨(R u75 Z1398 75),(R Z6112 u71 71),(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨Z2347,(R Z7160 u71 71),Z2347,Z2347⟩,Z3335,Z4665⟩⟩⟩,⟨⟨⟨⟨(R u4 Z160 4),Z4733,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u96 Z1456 96),(R Z6166 u71 71),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2406 48),(R Z7416 u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3433⟩,⟨⟨(R u75 (R u67 Z543 67) 75),Z5289,(R u75 (R u67 Z543 67) 75),(R u75 (R u67 Z543 67) 75)⟩,⟨(R u96 Z1648 96),Z6524,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2679,(R Z7548 u119 119),Z2679,Z2679⟩,Z3680⟩,⟨⟨(R Z906 u50 50),Z5581,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1998,Z6944,Z1998,Z1998⟩,⟨Z2994,Z7721,Z2994,Z2994⟩,Z3872⟩,⟨⟨(R u96 Z1242 96),Z5830,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2236 u99 99),(R (R Z7086 u71 71) u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,(R u54 Z3175 54),Z4411⟩⟩,⟨⟨⟨Z262,Z4780,Z262,Z262⟩,⟨Z1511,(R Z6336 u119 119),Z1511,Z1511⟩,⟨(R u48 Z2457 48),(R Z7458 u99 99),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3493⟩,⟨⟨Z621,Z5377,Z621,Z621⟩,⟨(R u98 Z1752 98),Z6604,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u54 (R Z2756 u50 50) 54),(R Z7585 u83 83),(R u54 (R Z2756 u50 50) 54),(R u54 (R Z2756 u50 50) 54)⟩,Z3756⟩,⟨⟨(R u4 Z992 4),Z5683,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R u112 Z2065 112),(R (R Z6967 u83 83) u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3042,(R Z7779 u99 99),Z3042,Z3042⟩,Z4029⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z5862,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2285 112),(R (R Z7106 u71 71) u83 83),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3253,Z4505⟩⟩,⟨⟨⟨Z304,Z4848,Z304,Z304⟩,⟨(R u96 Z1556 96),Z6396,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u49 Z2500 49),(R Z7485 u119 119),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3542⟩,⟨⟨(R Z694 u10 10),Z5413,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u98 Z1858 98),Z6664,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R Z2813 u51 51),(R Z7612 u83 83),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3800⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5707,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z2134 u73 73) u97 97),Z7010,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3078,Z7801,Z3078,Z3078⟩,Z4239⟩,⟨⟨(R u74 Z1350 74),(R Z6066 u99 99),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2335,(R Z7145 u71 71),Z2335,Z2335⟩,Z3319,Z4613⟩⟩,⟨⟨⟨(R u4 Z372 4),Z5059,(R u4 Z372 4),(R u4 Z372 4)⟩,⟨(R u96 Z1601 96),(R Z6428 u83 83),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2645,(R Z7518 u119 119),Z2645,Z2645⟩,Z3616⟩,⟨⟨(R Z774 u71 71),Z5547,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u54 Z1940 54),(R Z6893 u71 71),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u113 Z2933 113),(R Z7698 u99 99),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3850⟩,⟨⟨(R Z1169 u21 21),Z5785,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u74 Z2178 74),Z7034,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R Z3126 u57 57),Z7832,(R Z3126 u57 57),(R Z3126 u57 57)⟩,Z4337⟩,⟨⟨(R u32 Z1414 32),(R (R Z6120 u71 71) u83 83),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2361 48),(R (R Z7168 u71 71) u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3351,Z4685⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26007 ok26007)
