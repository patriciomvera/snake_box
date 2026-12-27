import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s27864 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 3416479) (lf 2113542) (lf 2113542)) (node (lf 163831125213227) (lf 9150422824656682041388) (lf 163831125213227) (lf 163831125213227)) (node (lf 12249052440094493409292) (lf 1157562556342026308) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 139104933028021) (lf 1098969576329035814) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 112711552835723) (lf 7600977371862391160848) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879702673) (lf 9150566947541339553850) (lf 11879702673) (lf 11879702673)) (node (lf 1098997070630109380) (lf 1107960283043577864) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 9298289549712696230074)) (node (node (lf 30238650327047) (lf 9371657643955939688476) (lf 30238650327047) (lf 30238650327047)) (node (lf 11585104751533025091610) (lf 1157509776025010188) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8389369933) (lf 7748398200965493506062) (lf 8389369933) (lf 8389369933)) (lf 3440913)) (node (node (lf 86441664369572614550765582) (lf 7822230222052832739358) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105533) (lf 882790198017556506) (lf 2105533) (lf 2105533)) (node (lf 16443547813) (lf 9224119719063502241818) (lf 16443547813) (lf 16443547813)) (lf 3227973))) (node (node (node (lf 1122313) (lf 7379382255796850196496) (lf 1122313) (lf 1122313)) (node (lf 59926403964965) (lf 9298140892434703007788) (lf 59926403964965) (lf 59926403964965)) (node (lf 1712209) (lf 137449758998638) (lf 1712209) (lf 1712209)) (node (lf 66528440148023) (lf 1107978974741250090) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1171471) (lf 6862900447727854010392) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 9298239990318203011150) (lf 1482805) (lf 1482805)) (node (lf 14430134423) (lf 7231862344203410636812) (lf 14430134423) (lf 14430134423)) (lf 1153060609204125884)) (node (node (lf 1677910025) (lf 7600842270470639566876) (lf 1677910025) (lf 1677910025)) (node (lf 8389107771) (lf 1157560353560641548) (lf 8389107771) (lf 8389107771)) (node (lf 8523604059) (lf 1107963581578461198) (lf 8523604059) (lf 8523604059)) (lf 3244315)) (node (node (lf 1319065) (lf 7896107270340352737310) (lf 1319065) (lf 1319065)) (node (lf 117111478853765) (lf 1157518573728776228) (lf 117111478853765) (lf 117111478853765)) (node (lf 136354744303784) (lf 747687705345048612) (lf 136354744303784) (lf 136354744303784)) (lf 3293523))) (node (node (node (lf 110511187370117) (lf 6198817656675055681552) (lf 110511187370117) (lf 110511187370117)) (node (lf 846771849111306380) (lf 9371927869829187059758) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16174948557) (lf 9224011622776840503304) (lf 16174948557) (lf 16174948557)) (node (lf 2039929) (lf 1126015363751723090) (lf 2039929) (lf 2039929))) (node (node (lf 927828394321764490) (lf 7379508360984463310872) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12819292327) (lf 9372081028500401651824) (lf 12819292327) (lf 12819292327)) (node (lf 14564384981) (lf 945832894944395276) (lf 14564384981) (lf 14564384981)) (lf 1056881)) (node (node (lf 1270064576834273307) (lf 8855274910680699322396) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4228341815) (lf 88520216395790) (lf 4228341815) (lf 4228341815)) (node (lf 14966972575) (lf 747680008763654166) (lf 14966972575) (lf 14966972575)) (lf 3195173)) (node (node (lf 1368103) (lf 6641602578033813061672) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 141298385125414) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826572574767) (lf 9002956954059747770404) (lf 69826572574767) (lf 69826572574767)) (lf 3178861))) (node (node (node (lf 1171595) (lf 7527055287578597376016) (lf 1171595) (lf 1171595)) (node (lf 855780697969082534) (lf 9372080995515052818484) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 133055538446547) (lf 7748380183268449107976) (lf 133055538446547) (lf 133055538446547)) (lf 1702429936701104186)) (node (node (lf 7674638256168252850312) (lf 9372026936926361485336) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639529) (lf 1157532865501102088) (lf 8120639529) (lf 8120639529)) (node (lf 14832853203) (lf 6125057700878335901710) (lf 14832853203) (lf 14832853203)) (lf 3449251)) (node (node (lf 4093878299) (lf 9372026939125384740892) (lf 4093878299) (lf 4093878299)) (node (lf 12819226783) (lf 88520753250326) (lf 12819226783) (lf 12819226783)) (node (lf 2105565) (lf 1098960780236013590) (lf 2105565) (lf 2105565)) (lf 3457325)) (node (node (lf 101716168335525) (lf 9371729710346070769708) (lf 101716168335525) (lf 101716168335525)) (node (lf 14698537165) (lf 1157559256062263338) (lf 14698537165) (lf 14698537165)) (node (lf 16577880275) (lf 9224137740059081523238) (lf 16577880275) (lf 16577880275)) (lf 3309941)))) (node (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (node (lf 129204361732267) (lf 8043699245025388494892) (lf 129204361732267) (lf 129204361732267)) (node (lf 14832738501) (lf 1157559258746617938) (lf 14832738501) (lf 14832738501)) (node (lf 139104664330421) (lf 9224471006431507546150) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 95118293082253) (lf 9298140877041540218896) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879653521) (lf 9372026955618059157562) (lf 11879653521) (lf 11879653521)) (node (lf 65426915254355) (lf 7748272099076415275020) (lf 65426915254355) (lf 65426915254355)) (lf 68727329366109)) (node (node (lf 10256777031044749778950) (lf 6420241642551826022428) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 103916399583387) (lf 765700456734605324) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853197) (lf 9076563774274997141518) (lf 14832853197) (lf 14832853197)) (lf 3178773)) (node (node (lf 7010483411371519295630) (lf 9371765731446508404766) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1450145) (lf 141297579819034) (lf 1450145) (lf 1450145)) (node (lf 974887) (lf 9076680874462378754074) (lf 974887) (lf 974887)) (lf 3424585))) (node (node (node (lf 40133852209159) (lf 9371630615761105649680) (lf 40133852209159) (lf 40133852209159)) (node (lf 90673421238059478307651596) (lf 9298276000423524368428) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436465169) (lf 1126035157578367094) (lf 5436465169) (lf 5436465169)) (node (lf 140204444672243) (lf 9076743947946906239044) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 43433863553039) (lf 6862945483724127797272) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685058213) (lf 9298239993616737894484) (lf 12685058213) (lf 12685058213)) (node (lf 9076798002144061571222) (lf 9224110704167666089996) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 69827243728959)) (node (node (lf 828750302635278472) (lf 8043591149838238384156) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8389107757) (lf 725164211931660302) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 6051225692985136201750) (lf 6376054815) (lf 6376054815)) (lf 3391773)) (node (node (lf 160531650773029) (lf 8043699237328807100446) (lf 160531650773029) (lf 160531650773029)) (node (lf 125908377182341) (lf 141298250924068) (lf 125908377182341) (lf 125908377182341)) (node (lf 16846250155) (lf 9224119724561060380708) (lf 16846250155) (lf 16846250155)) (lf 3359067))) (node (node (node (lf 110512261243017) (lf 7379409277394614468624) (lf 110512261243017) (lf 110512261243017)) (node (lf 25841409253391) (lf 9372080992216517935150) (lf 25841409253391) (lf 25841409253391)) (node (lf 16174948497) (lf 9076473698983914684424) (lf 16174948497) (lf 16174948497)) (node (lf 13872528070710125068344) (lf 1108019656671527022) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 9346855575561) (lf 7379517368183718068248) (lf 9346855575561) (lf 9346855575561)) (node (lf 16577388711) (lf 17247862817) (lf 16577388711) (lf 16577388711)) (node (lf 14564368585) (lf 1107962482066833420) (lf 14564368585) (lf 14564368585)) (lf 2105585)) (node (node (lf 102814874558603) (lf 8043681221830785957916) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228309039) (lf 1157559254183215118) (lf 4228309039) (lf 4228309039)) (node (lf 761945) (lf 9224119716864478986262) (lf 761945) (lf 761945)) (lf 3326245)) (node (node (lf 3154436103) (lf 7379535391378320605224) (lf 3154436103) (lf 3154436103)) (node (lf 12101460473106039078920) (lf 1107976778603741222) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7449731119) (lf 1125990074984267812) (lf 7449731119) (lf 7449731119)) (lf 3342701))) (node (node (node (lf 1155085) (lf 7822230214356251344912) (lf 1155085) (lf 1155085)) (node (lf 855780147877691534) (lf 9371900852629469298742) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5704933445) (lf 9076545756577952743432) (lf 5704933445) (lf 5704933445)) (lf 140204713140459)) (node (node (lf 5704687641) (lf 6641539521041959993372) (lf 5704687641) (lf 5704687641)) (node (lf 12416639129) (lf 88519813742600) (lf 12416639129) (lf 12416639129)) (node (lf 16846151899) (lf 9002749776382260445198) (lf 16846151899) (lf 16846151899)) (lf 3383707)) (node (node (lf 990895282853224602) (lf 7379454321087469649950) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 516145) (lf 1098966829831716886) (lf 516145) (lf 516145)) (node (lf 1777825) (lf 9224480004834669281302) (lf 1777825) (lf 1777825)) (lf 3359035)) (node (node (lf 11879653543) (lf 7527082324569524437036) (lf 11879653543) (lf 11879653543)) (node (lf 14698520715) (lf 1157562554597195818) (lf 14698520715) (lf 14698520715)) (node (lf 1990867) (lf 9002893904764476096550) (lf 1990867) (lf 1990867)) (lf 3408249)))) (node (node (node (node (lf 13221798021) (lf 3473791) (lf 13221798021) (lf 13221798021)) (node (lf 129205167055019) (lf 8855364991469339918380) (lf 129205167055019) (lf 129205167055019)) (node (lf 1695823) (lf 17247879276) (lf 1695823) (lf 1695823)) (node (lf 9298276040563618382004) (lf 9002893906963499352106) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 112711552835717) (lf 5829873772398985314328) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308953269) (lf 9372026963314640552008) (lf 16308953269) (lf 16308953269)) (node (lf 12617996333166656897046) (lf 6124994649384040972300) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 114852675792889672121417788)) (node (node (lf 118208171548823) (lf 7822194192156302082076) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550758555) (lf 945844441829752844) (lf 12550758555) (lf 12550758555)) (node (lf 16980353237) (lf 945833994456023054) (lf 16980353237) (lf 16980353237)) (lf 3211543)) (node (node (lf 8191210140627843072142) (lf 7822257243650597011486) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1613893) (lf 1157559254988521498) (lf 1613893) (lf 1613893)) (node (lf 15369576617) (lf 1098962979259252762) (lf 15369576617) (lf 15369576617)) (lf 3391821))) (node (node (node (lf 40134926016521) (lf 6420169578360718196752) (lf 40134926016521) (lf 40134926016521)) (node (lf 103915460059301) (lf 9371765740242601426990) (lf 103915460059301) (lf 103915460059301)) (node (lf 7583965257) (lf 6051171642093026263048) (lf 7583965257) (lf 7583965257)) (node (lf 136905775308983) (lf 1098986069003452484) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 9961593105863934074886) (lf 6641602569237720039448) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 65424633159703) (lf 9372026971011221946454) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901719) (lf 747674511205515276) (lf 8120901719) (lf 8120901719)) (lf 115457138711701987074490430)) (node (node (lf 972878685320454280) (lf 7379517370382741323804) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685107357) (lf 1157516373229092878) (lf 12685107357) (lf 12685107357)) (node (lf 14967070935) (lf 7231862349700968775702) (lf 14967070935) (lf 14967070935)) (lf 3522845)) (node (node (lf 125905692598437) (lf 8855419026968287068190) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026937276696404100) (lf 1125990077601628196) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 62129722466349) (lf 9076563786369625047076) (lf 62129722466349) (lf 62129722466349)) (lf 3318163))) (node (node (node (lf 900812294652502148) (lf 6420241635954756255760) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 91277957943850287122137102) (lf 7822338320538517733428) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 185823505580115) (lf 693629116787933192) (lf 185823505580115) (lf 185823505580115)) (lf 16712114393)) (node (node (lf 82208726765350394861289480) (lf 7822320290746845429784) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 135801968320663) (lf 1157502079175065608) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564270233) (lf 7748308128972945932302) (lf 14564270233) (lf 14564270233)) (lf 3227907)) (node (node (lf 120409073901723) (lf 8043735265026314502172) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341855) (lf 1157562552718147598) (lf 8523341855) (lf 8523341855)) (node (lf 106390194915959185433296928) (lf 882787997585014806) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3424553)) (node (node (lf 11678318759) (lf 9372026945722454507560) (lf 11678318759) (lf 11678318759)) (node (lf 13490495625) (lf 1125991174965772326) (lf 13490495625) (lf 13490495625)) (node (lf 13577380161132323012656) (lf 9076897052742051069988) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3441009))) (node (node (node (lf 42334217805837) (lf 8043618164838932889616) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703087) (lf 9372080996614564446262) (lf 7583703087) (lf 7583703087)) (node (lf 121510330785989) (lf 9002776794681489833992) (lf 121510330785989) (lf 121510330785989)) (lf 139105067163835)) (node (node (lf 151738242203676) (lf 7526983236581629083676) (lf 151738242203676) (lf 151738242203676)) (node (lf 16711622837) (lf 1157560353292206088) (lf 16711622837) (lf 16711622837)) (node (lf 16846119067) (lf 7231871352502177021966) (lf 16846119067) (lf 16846119067)) (lf 3244301)) (node (node (lf 17044242358287) (lf 7527046288075924013086) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564861) (lf 1125988427595989014) (lf 1564861) (lf 1564861)) (node (lf 1925349) (lf 9224110711864247484442) (lf 1925349) (lf 1925349)) (lf 3408193)) (node (node (lf 11879653541) (lf 8043591158634331406380) (lf 11879653541) (lf 11879653541)) (node (lf 15772278923) (lf 141300398391364) (lf 15772278923) (lf 15772278923)) (node (lf 66528305913909) (lf 945847188595556390) (lf 66528305913909) (lf 66528305913909)) (lf 3506553)))) (node (node (node (node (lf 2617319431) (lf 5829855753602429288464) (lf 2617319431) (lf 2617319431)) (node (lf 1053944578930204810) (lf 9150539918246993887276) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 14027448463) (lf 141304022384748) (lf 14027448463) (lf 14027448463)) (node (lf 8523817079) (lf 9076743933653255077930) (lf 8523817079) (lf 8523817079))) (node (node (lf 7527046280383705464964) (lf 8043483061248158040088) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 133053390700724) (lf 9372026965513663807564) (lf 133053390700724) (lf 133053390700724)) (node (lf 14564384919) (lf 6125012663782550487052) (lf 14564384919) (lf 14564384919)) (lf 1153060609606975708)) (node (node (lf 117658348617879) (lf 9371720694350722990108) (lf 117658348617879) (lf 117658348617879)) (node (lf 1548349) (lf 141296640311308) (lf 1548349) (lf 1548349)) (node (lf 16980353181) (lf 78072708431886) (lf 16980353181) (lf 16980353181)) (lf 3424537)) (node (node (lf 270361) (lf 9150422816960100646942) (lf 270361) (lf 270361)) (node (lf 178126521434181) (lf 1157562553523453978) (lf 178126521434181) (lf 178126521434181)) (node (lf 16711753897) (lf 9076897047244492931098) (lf 16711753897) (lf 16711753897)) (lf 3162451))) (node (node (node (lf 84122371432581) (lf 7600761199080276983824) (lf 84122371432581) (lf 84122371432581)) (node (lf 6936768500368374268044) (lf 9371864819434403758126) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448521) (lf 7748272096877392019464) (lf 14027448521) (lf 14027448521)) (node (lf 1144050661371822294) (lf 1098993765584830546) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 113811198713999) (lf 8043555118842196099096) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639127) (lf 9372026973210245202010) (lf 12416639127) (lf 12416639127)) (node (lf 5973385241) (lf 9224119711366920847372) (lf 5973385241) (lf 5973385241)) (lf 2105473)) (node (node (lf 50031738724379) (lf 7527109337371195686940) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091061) (lf 1157532865903755278) (lf 16980091061) (lf 16980091061)) (node (lf 14967038159) (lf 9224110709665224228886) (lf 14967038159) (lf 14967038159)) (lf 3473695)) (node (node (lf 1026919682631073957) (lf 9298239963929923944478) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1687752) (lf 882796797234806822) (lf 1687752) (lf 1687752)) (node (lf 1639378441399271468) (lf 9002893903664964468772) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3473761))) (node (node (node (lf 11476770955) (lf 7822194185559232315408) (lf 11476770955) (lf 11476770955)) (node (lf 105015105904807) (lf 9371900851529957670964) (lf 105015105904807) (lf 105015105904807)) (node (lf 1089990970954121427) (lf 9076536749378697986056) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 69827377979483)) (node (node (lf 82209907429036952849055752) (lf 9371864807339775852568) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825639465) (lf 738678858701897736) (lf 3825639465) (lf 3825639465)) (node (lf 67626072694811) (lf 6051225688587089690638) (lf 67626072694811) (lf 67626072694811)) (lf 3318163)) (node (node (lf 981886983818403978) (lf 8855419025868775440412) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 17114325179) (lf 1157516373765963798) (lf 17114325179) (lf 17114325179)) (node (lf 2105567) (lf 9076743922658138800150) (lf 2105567) (lf 2105567)) (lf 3309867)) (node (node (lf 22542605918217) (lf 7600842279266732589100) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646729) (lf 945849391041364010) (lf 1646729) (lf 1646729)) (node (lf 16846332147) (lf 765703203366191142) (lf 16846332147) (lf 16846332147)) (lf 3539313))) (node (node (node (lf 1207006484530167821) (lf 7896107262643771342864) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 7583703081) (lf 8855364999165921312826) (lf 7583703081) (lf 7583703081)) (node (lf 134705007206597) (lf 9076743914961557405704) (lf 134705007206597) (lf 134705007206597)) (lf 9372081034555501134042)) (node (node (lf 47830836387863) (lf 8043492070646436053020) (lf 47830836387863) (lf 47830836387863)) (node (lf 1531963) (lf 1157503178955145228) (lf 1531963) (lf 1531963)) (node (lf 6241869901) (lf 9002758783581515202574) (lf 6241869901) (lf 6241869901)) (lf 3211535)) (node (node (lf 52231030431771) (lf 7822203200455068467230) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105535) (lf 1157516374034399258) (lf 2105535) (lf 2105535)) (node (lf 2007269) (lf 747682207786909722) (lf 2007269) (lf 2007269)) (lf 3522881)) (node (node (lf 1400875) (lf 9371765739143089799212) (lf 1400875) (lf 1400875)) (node (lf 128657491853450) (lf 1157559257807093828) (lf 128657491853450) (lf 128657491853450)) (node (lf 1675407238955171892) (lf 91266847965222) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3244411))))) (node (node (node (node (node (lf 1138821) (lf 3473789) (lf 1138821) (lf 1138821)) (node (lf 163831125229611) (lf 9297996777246626889772) (lf 163831125229611) (lf 163831125229611)) (node (lf 100344827939109294114897932) (lf 115459526328402) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136905641074869) (lf 1107976775717994534) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 86321394720901) (lf 9371864802941729341456) (lf 86321394720901) (lf 86321394720901)) (node (lf 16174686383) (lf 9298140900131284402234) (lf 16174686383) (lf 16174686383)) (node (lf 1098999269653364932) (lf 1125974681821495304) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9372076526007534436538)) (node (node (lf 47830836371463) (lf 6862945485923151052828) (lf 47830836371463) (lf 47830836371463)) (node (lf 12685107371) (lf 738678858970333196) (lf 12685107371) (lf 12685107371)) (node (lf 6241755165) (lf 765690009226657806) (lf 6241755165) (lf 6241755165)) (lf 3457297)) (node (node (lf 87421577519247) (lf 8043591150937750011934) (lf 87421577519247) (lf 87421577519247)) (node (lf 1515697) (lf 945844442769276954) (lf 1515697) (lf 1515697)) (node (lf 15369543845) (lf 765696606430642202) (lf 15369543845) (lf 15369543845)) (lf 3260741))) (node (node (node (lf 13745036271623) (lf 7600743184681767469072) (lf 13745036271623) (lf 13745036271623)) (node (lf 59926403964941) (lf 9371927868729675431980) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436465229) (lf 141304022384750) (lf 5436465229) (lf 5436465229)) (node (lf 8523800663) (lf 1125993373519167530) (lf 8523800663) (lf 8523800663))) (node (node (lf 17043571204103) (lf 7379409281792660979736) (lf 17043571204103) (lf 17043571204103)) (node (lf 7852171301) (lf 9372026966613175435342) (lf 7852171301) (lf 7852171301)) (node (lf 135804116164759) (lf 7748371178268217606156) (lf 135804116164759) (lf 135804116164759)) (lf 2089087)) (node (node (lf 3825410071) (lf 9371729701549977747484) (lf 3825410071) (lf 3825410071)) (node (lf 4094074909) (lf 1125988426924900364) (lf 4094074909) (lf 4094074909)) (node (lf 6376087583) (lf 1125977980356378638) (lf 6376087583) (lf 6376087583)) (lf 3277083)) (node (node (lf 1319057) (lf 8043681222930297585694) (lf 1319057) (lf 1319057)) (node (lf 125908377247941) (lf 882795697723179044) (lf 125908377247941) (lf 125908377247941)) (node (lf 136355549610152) (lf 747687705479266340) (lf 136355549610152) (lf 136355549610152)) (lf 3342675))) (node (node (node (lf 92919001391241) (lf 6346391609265000529936) (lf 92919001391241) (lf 92919001391241)) (node (lf 846773498580074636) (lf 9298239972726016966702) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027432081) (lf 6124994647185017716744) (lf 14027432081) (lf 14027432081)) (node (lf 13872528070710259515480) (lf 134148204118124) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 927837190414786698) (lf 7822230218754297856024) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12819292311) (lf 9372081032898448162936) (lf 12819292311) (lf 12819292311)) (node (lf 14564384969) (lf 76973196804108) (lf 14564384969) (lf 14564384969)) (lf 2105599)) (node (node (lf 1270064576834289691) (lf 9150422815860589019164) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4228341807) (lf 78073983516686) (lf 4228341807) (lf 4228341807)) (node (lf 17114587295) (lf 747680008897871894) (lf 17114587295) (lf 17114587295)) (lf 3227941)) (node (node (lf 3154452519) (lf 7379508369780556333096) (lf 3154452519) (lf 3154452519)) (node (lf 48933166948361) (lf 91270270533670) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856700463) (lf 9076743930354720194596) (lf 62129856700463) (lf 62129856700463)) (lf 3244397))) (node (node (node (lf 11476885643) (lf 7822203192758487072784) (lf 11476885643) (lf 11476885643)) (node (lf 792729753094504590) (lf 8043618185729653817398) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1744981) (lf 747672312182259720) (lf 1744981) (lf 1744981)) (lf 1702428837122097210)) (node (node (lf 7674638256168252833928) (lf 9298275989428408090648) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639513) (lf 945844441561317384) (lf 8120639513) (lf 8120639513)) (node (lf 16846135515) (lf 7231862345302922264590) (lf 16846135515) (lf 16846135515)) (lf 3482023)) (node (node (lf 6241361947) (lf 9298275991627431346204) (lf 6241361947) (lf 6241361947)) (node (lf 17114325167) (lf 141297311383574) (lf 17114325167) (lf 17114325167)) (node (lf 1810593) (lf 1107967979624972310) (lf 1810593) (lf 1810593)) (lf 3506477)) (node (node (lf 92919941079177) (lf 6715425585324827770924) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772278989) (lf 1107978977626996778) (lf 15772278989) (lf 15772278989)) (node (lf 2023667) (lf 7748515307749944885286) (lf 2023667) (lf 2023667)) (lf 3342709)))) (node (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (node (lf 102815948431499) (lf 8855355984270085161004) (lf 102815948431499) (lf 102815948431499)) (node (lf 13758931085) (lf 1108000967859552338) (lf 13758931085) (lf 13758931085)) (node (lf 134705544077493) (lf 9224480013630762303526) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 112711552868493) (lf 9371927853336512643088) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686377) (lf 9298276008120105762874) (lf 16174686377) (lf 16174686377)) (node (lf 65426915254295) (lf 639588120282644492) (lf 65426915254295) (lf 65426915254295)) (lf 68727329366077)) (node (node (lf 10256777044238889312262) (lf 6641602571436743295004) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12819325099) (lf 1157518572118163468) (lf 12819325099) (lf 12819325099)) (node (lf 16980353243) (lf 882783599672721422) (lf 16980353243) (lf 16980353243)) (lf 3277077)) (node (node (lf 8191075032088930599054) (lf 7379535385880762466334) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 2105521) (lf 88521021702170) (lf 2105521) (lf 2105521)) (node (lf 16712081637) (lf 945840591525789722) (lf 16712081637) (lf 16712081637)) (lf 3457353))) (node (node (node (lf 40134925950983) (lf 5829873768000938803216) (lf 40134925950983) (lf 40134925950983)) (node (lf 90673421238059478307602444) (lf 9372062976718496792620) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436448841) (lf 1157562559697469558) (lf 5436448841) (lf 5436448841)) (node (lf 136905775538391) (lf 107759522381892) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 43432789794823) (lf 7379454317788934766616) (lf 43432789794823) (lf 43432789794823)) (node (lf 16443154597) (lf 9372026969911710318676) (lf 16443154597) (lf 16443154597)) (node (lf 1777753) (lf 6272640659568023879692) (lf 1777753) (lf 1777753)) (lf 69826975227999)) (node (node (lf 972865490711134344) (lf 9150395794262824747036) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8389107741) (lf 1157509776159227918) (lf 8389107741) (lf 8389107741)) (node (lf 8523604047) (lf 693636813369327638) (lf 8523604047) (lf 8523604047)) (lf 3440925)) (node (node (lf 160532187643941) (lf 9371864810638310735902) (lf 160532187643941) (lf 160532187643941)) (node (lf 1026937276964864197) (lf 1157559255659610148) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1925291) (lf 7231889378995314442276) (lf 1925291) (lf 1925291)) (lf 3391835))) (node (node (node (lf 756688309946753156) (lf 7526983229984559317008) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 61026049810471) (lf 9371765743541136310324) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728595) (lf 6051225685288554807304) (lf 1728595) (lf 1728595)) (node (lf 16712130805) (lf 1126035154961088622) (lf 16712130805) (lf 16712130805))) (node (node (lf 26939175854093) (lf 9371765728147973521432) (lf 26939175854093) (lf 26939175854093)) (node (lf 16577388695) (lf 17247879201) (lf 16577388695) (lf 16577388695)) (node (lf 16711885013) (lf 1125976880844750860) (lf 16711885013) (lf 16711885013)) (lf 3162371)) (node (node (lf 120409073885339) (lf 7822338307344378200092) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228309023) (lf 1107974028549603342) (lf 4228309023) (lf 4228309023)) (node (lf 761937) (lf 7748398205363540017174) (lf 761937) (lf 761937)) (lf 3162407)) (node (node (lf 10846928735012546469894) (lf 8043618178033072422952) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 14027399365) (lf 1157560355305472038) (lf 14027399365) (lf 14027399365)) (node (lf 69826438094895) (lf 1098968476817408036) (lf 69826438094895) (lf 69826438094895)) (lf 3285391))) (node (node (node (lf 24740957921293) (lf 7379517363785671557136) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719405) (lf 9372026953419035902006) (lf 3288719405) (lf 3288719405)) (node (lf 7852433491) (lf 9224119709167897591816) (lf 7852433491) (lf 7852433491)) (lf 140204713140443)) (node (node (lf 5704687645) (lf 6715326497336932417564) (lf 5704687645) (lf 5704687645)) (node (lf 16711622839) (lf 1098966828892192776) (lf 16711622839) (lf 16711622839)) (node (lf 14967070875) (lf 9076536752677232869390) (lf 14967070875) (lf 14967070875)) (lf 3178761)) (node (node (lf 8117414157133615939724) (lf 8043537107742221467678) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 499761) (lf 1157559254720086038) (lf 499761) (lf 499761)) (node (lf 2105553) (lf 6125057707475405668378) (lf 2105553) (lf 2105553)) (lf 3522875)) (node (node (lf 101716168335497) (lf 7600869300864496861228) (lf 101716168335497) (lf 101716168335497)) (node (lf 15772262539) (lf 945863684692525124) (lf 15772262539) (lf 15772262539)) (node (lf 2007157) (lf 9076680881059448520742) (lf 2007157) (lf 2007157)) (lf 3424633)))) (node (node (node (node (lf 882795696314450053) (lf 3506559) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 129205167022219) (lf 9298086849239174463532) (lf 129205167022219) (lf 129205167022219)) (node (lf 1504262754990161999) (lf 141303619682412) (lf 1504262754990161999) (lf 1504262754990161999)) (node (lf 9150688575524852891828) (lf 9076680883258471776298) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 112711552966797) (lf 6198808653873847435288) (lf 112711552966797) (lf 112711552966797)) (node (lf 16308986037) (lf 9372081006510169096264) (lf 16308986037) (lf 16308986037)) (node (lf 12618104422856315822102) (lf 675616917301673996) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 114852675792886373586534460)) (node (node (lf 118209782161559) (lf 8043555121041219354652) (lf 118209782161559) (lf 118209782161559)) (node (lf 16845856939) (lf 1157540562351046668) (lf 16845856939) (lf 16845856939)) (node (lf 14832803997) (lf 9002956941965119864846) (lf 14832803997) (lf 14832803997)) (lf 3277079)) (node (node (lf 1318945) (lf 7896044219945569435678) (lf 1318945) (lf 1318945)) (node (lf 46734412161093) (lf 1107974029354909722) (lf 46734412161093) (lf 46734412161093)) (node (lf 16712081609) (lf 1107970178648211482) (lf 16712081609) (lf 16712081609)) (lf 3457357))) (node (node (node (lf 40134926082057) (lf 6862891436130552741904) (lf 40134926082057) (lf 40134926082057)) (node (lf 95119232770189) (lf 7600896323561772761134) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436416017) (lf 6124958618387998687240) (lf 5436416017) (lf 5436416017)) (node (lf 140204310421719) (lf 1107993268392411204) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 9961593105864873598982) (lf 6862963498122637312024) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 11437260579666835849238) (lf 9298276023513268551766) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 5973401625) (lf 747674511339733004) (lf 5973401625) (lf 5973401625)) (lf 9445881521099733975230)) (node (node (lf 1269787) (lf 8043600157037493141532) (lf 1269787) (lf 1269787)) (node (lf 16980091067) (lf 765700456868823054) (lf 16980091067) (lf 16980091067)) (node (lf 14967070927) (lf 7748371183765775745046) (lf 14967070927) (lf 14967070927)) (lf 3359007)) (node (node (lf 99517145063557) (lf 9150566932148176764958) (lf 99517145063557) (lf 99517145063557)) (node (lf 1026937276964839556) (lf 1157562554194542628) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 68726792233005) (lf 7748515306650433257508) (lf 68726792233005) (lf 68726792233005)) (lf 3375457))) (node (node (node (lf 900812294652559497) (lf 6641602564839673528336) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 97318524510375) (lf 9371864822732938641460) (lf 97318524510375) (lf 97318524510375)) (node (lf 185823505596499) (lf 9076491713382424199176) (lf 185823505596499) (lf 185823505596499)) (lf 16712114361)) (node (node (lf 82209907356971112272592904) (lf 7896107267041817853976) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 9076653869361651826838) (lf 725157614459142152) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711884953) (lf 675618016813301774) (lf 16711884953) (lf 16711884953)) (lf 3252619)) (node (node (lf 837756402579759242) (lf 9150539909450900865052) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819325111) (lf 725164212468531222) (lf 12819325111) (lf 12819325111)) (node (lf 1827037) (lf 882787997719232534) (lf 1827037) (lf 1827037)) (lf 3522857)) (node (node (lf 12215189671) (lf 9372080988917983051816) (lf 12215189671) (lf 12215189671)) (node (lf 1712329) (lf 1157562554328760358) (lf 1712329) (lf 1712329)) (node (lf 13577380161132188794928) (lf 9224480012531250675748) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3457393))) (node (node (node (lf 1206988891270283277) (lf 9297996761853464100880) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 3288702993) (lf 8043681238323460374586) (lf 3288702993) (lf 3288702993)) (node (lf 134705007206611) (lf 882780301137838088) (lf 134705007206611) (lf 134705007206611)) (lf 139105067032763)) (node (node (lf 1237015) (lf 7600770212876601507868) (lf 1237015) (lf 1237015)) (node (lf 12416524441) (lf 1125988426656464904) (lf 12416524441) (lf 12416524441)) (node (lf 9224371956933029675162) (lf 7748380186566983991310) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293453)) (node (node (lf 34636696870935) (lf 7600833264370896437278) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564857) (lf 738678859909857306) (lf 1564857) (lf 1564857)) (node (lf 1990885) (lf 6272640667264605274138) (lf 1990885) (lf 1990885)) (lf 3440961)) (node (node (lf 12416524453) (lf 8855247897879028072492) (lf 12416524453) (lf 12416524453)) (node (lf 128657491869900) (lf 107762944950340) (lf 128657491869900) (lf 128657491869900)) (node (lf 68727329169461) (lf 9002956955159259398182) (lf 68727329169461) (lf 68727329169461)) (lf 3539321)))) (node (node (node (node (lf 1543626759) (lf 6198790635077291409424) (lf 1543626759) (lf 1543626759)) (node (lf 1053944579064422538) (lf 9298113870836938735660) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1827023) (lf 141303619682414) (lf 1827023) (lf 1827023)) (node (lf 69827109511255) (lf 93465871220778) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7527046286980976582794) (lf 6198817661073102192664) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16241836212) (lf 9372062994310682837068) (lf 16241836212) (lf 16241836212)) (node (lf 14967038163) (lf 693631315811188748) (lf 14967038163) (lf 14967038163)) (lf 1153060609606975676)) (node (node (lf 117659959230615) (lf 6862972507520915324956) (lf 117659959230615) (lf 117659959230615)) (node (lf 4094124085) (lf 1098966829160628236) (lf 4094124085) (lf 4094124085)) (node (lf 1826911) (lf 1098956382189486094) (lf 1826911) (lf 1826911)) (lf 3490073)) (node (node (lf 270353) (lf 9297996769550045495326) (lf 270353) (lf 270353)) (node (lf 178126521466949) (lf 747687708901818404) (lf 178126521466949) (lf 178126521466949)) (node (lf 136355549839560) (lf 6272640672762163413028) (lf 136355549839560) (lf 136355549839560)) (lf 3195219))) (node (node (node (lf 92918464454789) (lf 7822122127965194256400) (lf 92918464454789) (lf 92918464454789)) (node (lf 846773498580123812) (lf 9298086850338686091310) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16174948559) (lf 639585921125171208) (lf 16174948559) (lf 16174948559)) (node (lf 1144050661371822262) (lf 1108000964973789266) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 96217938911371) (lf 9297933715856727310360) (lf 96217938911371) (lf 96217938911371)) (node (lf 16577405111) (lf 9372081016405773746266) (lf 16577405111) (lf 16577405111)) (node (lf 8120901705) (lf 765688909849247756) (lf 8120901705) (lf 8120901705)) (lf 1056895)) (node (node (lf 50031738740763) (lf 7822257242551085383708) (lf 50031738740763) (lf 50031738740763)) (node (lf 12684992669) (lf 945844441963970574) (lf 12684992669) (lf 12684992669)) (node (lf 17114587351) (lf 6272640665065582018582) (lf 17114587351) (lf 17114587351)) (lf 3490079)) (node (node (lf 1026915284316102788) (lf 9372026940224896368670) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1753288) (lf 1157532867514368038) (lf 1753288) (lf 1753288)) (node (lf 8523751535) (lf 9076680879959936892964) (lf 8523751535) (lf 8523751535)) (lf 3490145))) (node (node (node (lf 1155211) (lf 8043555114444149587984) (lf 1155211) (lf 1155211)) (node (lf 96218744414351) (lf 9298239976024551850036) (lf 96218744414351) (lf 96218744414351)) (node (lf 119861130461395) (lf 9224110701968642834440) (lf 119861130461395) (lf 119861130461395)) (lf 69827377979451)) (node (node (lf 79724190736521) (lf 9371873814539030609944) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825639449) (lf 747686057956655112) (lf 3825639449) (lf 3825639449)) (node (lf 12765570287955625000986) (lf 6125012664882062114830) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3326211)) (node (node (lf 981886983952621706) (lf 9150566931048665137180) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12819292335) (lf 765700457405693974) (lf 12819292335) (lf 12819292335)) (node (lf 1826977) (lf 82470754942998) (lf 1826977) (lf 1826977)) (lf 3326251)) (node (node (lf 10920724719606218145800) (lf 7822203208151649861676) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14027399365) (lf 141298653560874) (lf 14027399365) (lf 14027399365)) (node (lf 16443662547) (lf 765703203500408870) (lf 16443662547) (lf 16443662547)) (lf 3178869))) (node (node (node (lf 95117487743115) (lf 8043681215233716191248) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583703057) (lf 9371873833230728282170) (lf 7583703057) (lf 7583703057)) (node (lf 9003002018649834406084) (lf 74774173548552) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9372081034555501134010)) (node (node (lf 30238247673863) (lf 8855148809891132719132) (lf 30238247673863) (lf 30238247673863)) (node (lf 67624059232299) (lf 725162012774154252) (lf 67624059232299) (lf 67624059232299)) (node (lf 8389369947) (lf 9076545759876487626766) (lf 8389369947) (lf 8389369947)) (lf 3244303)) (node (node (lf 86441664234464075638292494) (lf 8043564129339985739806) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1548473) (lf 765700457674129434) (lf 1548473) (lf 1548473)) (node (lf 1876165) (lf 747682207921127450) (lf 1876165) (lf 1876165)) (lf 3547567)) (node (node (lf 1342104577880981547) (lf 7379535393577343860780) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 128657491869834) (lf 1107993271278157892) (lf 128657491869834) (lf 128657491869834)) (node (lf 139104664576213) (lf 1098969576329019430) (lf 139104664576213) (lf 139104664576213)) (lf 3309947))))) (node (node (node (node (node (lf 1130628) (lf 3506557) (lf 1130628) (lf 1130628)) (node (lf 102816082665643) (lf 9371783753541599313964) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027432133) (lf 141301337915474) (lf 14027432133) (lf 14027432133)) (node (lf 139104664461525) (lf 1125991174495911974) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 95117487743109) (lf 7822347307946563190800) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879686313) (lf 9371927876426256826426) (lf 11879686313) (lf 11879686313)) (node (lf 1098999269854716100) (lf 6124958620587021942796) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 2072701)) (node (node (lf 47832447049751) (lf 7379454319987958022172) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107355) (lf 1157515273583230988) (lf 12685107355) (lf 12685107355)) (node (lf 8389369885) (lf 765690009360875534) (lf 8389369885) (lf 8389369885)) (lf 3490065)) (node (node (lf 105014032031887) (lf 7379517371482252951582) (lf 105014032031887) (lf 105014032031887)) (node (lf 1515681) (lf 1157540563290570778) (lf 1515681) (lf 1515681)) (node (lf 974959) (lf 9076563780872066908186) (lf 974959) (lf 974959)) (lf 3293509))) (node (node (node (lf 22541129293831) (lf 7822104113566684741648) (lf 22541129293831) (lf 22541129293831)) (node (lf 33538124849165) (lf 9298239971626505338924) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436465225) (lf 1157560360539963508) (lf 5436465225) (lf 5436465225)) (node (lf 8523800631) (lf 9076897056040585953322) (lf 8523800631) (lf 8523800631))) (node (node (lf 25840603766799) (lf 7600770210677578252312) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416622757) (lf 9372081009808703979598) (lf 12416622757) (lf 12416622757)) (node (lf 16577716439) (lf 738667312084975628) (lf 16577716439) (lf 16577716439)) (lf 69827243729007)) (node (node (lf 5973155865) (lf 6862999529118679597084) (lf 5973155865) (lf 5973155865)) (node (lf 8389107765) (lf 1157562552583929868) (lf 8389107765) (lf 8389107765)) (node (lf 6376054863) (lf 9076897040647423164430) (lf 6376054863) (lf 6376054863)) (lf 3293467)) (node (node (lf 1351717) (lf 9298059819944828796958) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 945846092506480676) (lf 117111747289221) (lf 117111747289221)) (node (lf 1117024664285675688) (lf 9002758795676143108132) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3359063))) (node (node (node (lf 110511187435657) (lf 6641539514444890226704) (lf 110511187435657) (lf 110511187435657)) (node (lf 1433647) (lf 9372026949020989390894) (lf 1433647) (lf 1433647)) (node (lf 16174948553) (lf 7231799291609604079624) (lf 16174948553) (lf 16174948553)) (node (lf 113643749955258445950812216) (lf 135247849963628) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 927837191354310794) (lf 9150395792063801491480) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 16577454263) (lf 141296371245064) (lf 16577454263) (lf 16577454263)) (node (lf 16711885015) (lf 1098955282677858316) (lf 16711885015) (lf 16711885015)) (lf 2105597)) (node (node (lf 102815008792731) (lf 9297996768450533867548) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341791) (lf 141296774529038) (lf 4228341791) (lf 4228341791)) (node (lf 778333) (lf 9002758787979561713686) (lf 778333) (lf 778333)) (lf 3260709)) (node (node (lf 2751782919) (lf 7379517376979811090472) (lf 2751782919) (lf 2751782919)) (node (lf 12101460473106039078920) (lf 141298385141798) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 8523735119) (lf 90167336337444) (lf 8523735119) (lf 8523735119)) (lf 3260781))) (node (node (node (lf 1269899) (lf 9371729694952907980816) (lf 1269899) (lf 1269899)) (node (lf 855780697969082510) (lf 9371846809433940754486) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 64327403610195) (lf 747672312316477448) (lf 64327403610195) (lf 64327403610195)) (lf 1702429936633724986)) (node (node (lf 3557007385) (lf 9372080980121890029592) (lf 3557007385) (lf 3557007385)) (node (lf 12416639157) (lf 1157540562082611208) (lf 12416639157) (lf 12416639157)) (node (lf 14832853147) (lf 7748371179367729233934) (lf 14832853147) (lf 14832853147)) (lf 3514795)) (node (node (lf 85837127663781805736280076) (lf 9372080982320913285148) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17114325151) (lf 88520753266710) (lf 17114325151) (lf 17114325151)) (node (lf 1777873) (lf 1125982378402889750) (lf 1777873) (lf 1777873)) (lf 3359023)) (node (node (lf 11342766245) (lf 6862999537914772619308) (lf 11342766245) (lf 11342766245)) (node (lf 13893214347) (lf 1157560355573907498) (lf 13893214347) (lf 13893214347)) (node (lf 16846315731) (lf 882796793678037030) (lf 16846315731) (lf 16846315731)) (lf 3252619)))) (node (node (node (node (lf 11074117765) (lf 3408255) (lf 11074117765) (lf 11074117765)) (node (lf 129205167038635) (lf 9298077842039919706156) (lf 129205167038635) (lf 129205167038635)) (node (lf 14832738445) (lf 1157560358258262098) (lf 14832738445) (lf 14832738445)) (node (lf 9298276040563618513108) (lf 7748515309948968140842) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 95118293049477) (lf 9372026932528314974224) (lf 95118293049477) (lf 95118293049477)) (node (lf 16174686353) (lf 9372080998813587701818) (lf 16174686353) (lf 16174686353)) (node (lf 65426781003799) (lf 9002650696090946486284) (lf 65426781003799) (lf 65426781003799)) (lf 114852675792889672658419804)) (node (node (lf 10256777044239291965446) (lf 6862963500321660567580) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12819325083) (lf 882794047046451212) (lf 12819325083) (lf 12819325083)) (node (lf 14832853149) (lf 9076680867865308987406) (lf 14832853149) (lf 14832853149)) (lf 3293461)) (node (node (lf 8191210140627843104918) (lf 7527109338470707314718) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 2105505) (lf 141297579835418) (lf 2105505) (lf 2105505)) (node (lf 16711983305) (lf 9076743924857162055706) (lf 16711983305) (lf 16711983305)) (lf 3490121))) (node (node (node (lf 22541666230281) (lf 6198808649475800924176) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318390292645) (lf 9372080991117006307372) (lf 97318390292645) (lf 97318390292645)) (node (lf 7583965261) (lf 6124949611188743929864) (lf 7583965261) (lf 7583965261)) (node (lf 140204444672215) (lf 1098986069003436100) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 43433863667727) (lf 8043537104443686584344) (lf 43433863667727) (lf 43433863667727)) (node (lf 1098981675520925860) (lf 9298276022413756923988) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973401685) (lf 7231871351402665394188) (lf 5973401685) (lf 5973401685)) (lf 115457138711704186634616894)) (node (node (lf 972878685320454294) (lf 9297969746852769595420) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12685107381) (lf 738678859104550926) (lf 12685107381) (lf 12685107381)) (node (lf 6375989279) (lf 9076491721079005593622) (lf 6375989279) (lf 6375989279)) (lf 3473693)) (node (node (lf 160532187676709) (lf 8043735266125826129950) (lf 160532187676709) (lf 160532187676709)) (node (lf 954875284611965060) (lf 1107975679092113444) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 68727060930637) (lf 7748398213060121411620) (lf 68727060930637) (lf 68727060930637)) (lf 3490139))) (node (node (node (lf 900803498022609028) (lf 7822131135164449013776) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 61026049810447) (lf 8043618184630142189620) (lf 61026049810447) (lf 61026049810447)) (node (lf 1522266157846528083) (lf 6125012661583527231496) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 16712130777)) (node (node (lf 44531361898509) (lf 7379535382582227583000) (lf 44531361898509) (lf 44531361898509)) (node (lf 105015642742935) (lf 137449759055994) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368537) (lf 6051207674188580175886) (lf 14564368537) (lf 14564368537)) (lf 3187075)) (node (node (lf 102815008776331) (lf 8043699236229295472668) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228243487) (lf 1157560353694859278) (lf 4228243487) (lf 4228243487)) (node (lf 1056857) (lf 765694407407386646) (lf 1056857) (lf 1056857)) (lf 3211559)) (node (node (lf 100617059377319) (lf 7822320299542938452008) (lf 100617059377319) (lf 100617059377319)) (node (lf 14564270277) (lf 1125991174495322145) (lf 14564270277) (lf 14564270277)) (node (lf 1974385) (lf 1107975676206366756) (lf 1974385) (lf 1974385)) (lf 3375473))) (node (node (node (lf 42333143965709) (lf 9371765723749927010320) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288719401) (lf 9298276005921082507318) (lf 3288719401) (lf 3288719401)) (node (lf 7852433477) (lf 7748398197666958622728) (lf 7852433477) (lf 7852433477)) (lf 139105067229403)) (node (node (lf 151736094523416) (lf 6862900449926877265948) (lf 151736094523416) (lf 151736094523416)) (node (lf 12416622761) (lf 1157559253780561928) (lf 12416622761) (lf 12416622761)) (node (lf 16846119123) (lf 9224110705267177717774) (lf 16846119123) (lf 16846119123)) (lf 3211529)) (node (node (lf 990895282853224588) (lf 6641602572536254922782) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1056817) (lf 1107974029086474262) (lf 1056817) (lf 1056817)) (node (lf 1712289) (lf 738675008666370074) (lf 1712289) (lf 1712289)) (lf 3350935)) (node (node (lf 12416524455) (lf 7822230229749414133804) (lf 12416524455) (lf 12416524455)) (node (lf 15772377295) (lf 1157540566109143108) (lf 15772377295) (lf 15772377295)) (node (lf 68727597867093) (lf 9224254833649393369126) (lf 68727597867093) (lf 68727597867093)) (lf 3449251)))) (node (node (node (node (lf 1006706695) (lf 3539327) (lf 1006706695) (lf 1006706695)) (node (lf 837765199746654346) (lf 9371873825534146887724) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1712335) (lf 141303753916524) (lf 1712335) (lf 1712335)) (node (lf 9298276040562678857908) (lf 945849387618811946) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 6346382602072256233604) (lf 6862891440528599253016) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16308986039) (lf 8855419052257054507084) (lf 16308986039) (lf 16308986039)) (node (lf 14564384979) (lf 9076473701182937939980) (lf 14564384979) (lf 14564384979)) (lf 139105067245757)) (node (node (lf 118209782210711) (lf 8855211860285916020764) (lf 118209782210711) (lf 118209782210711)) (node (lf 16845856923) (lf 141296640294924) (lf 16845856923) (lf 16845856923)) (node (lf 16980353229) (lf 9076743918260092289038) (lf 16980353229) (lf 16980353229)) (lf 3326231)) (node (node (lf 270367) (lf 8043618172535514284062) (lf 270367) (lf 270367)) (node (lf 1459212463857270853) (lf 1157560354500165658) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16712081577) (lf 1098962979259269146) (lf 16712081577) (lf 16712081577)) (lf 3490125))) (node (node (node (lf 9740061028098951421958) (lf 7379400270195359711248) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 97318390243469) (lf 8855274920576303972398) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583965201) (lf 6272532570977943535624) (lf 7583965201) (lf 7583965201)) (node (lf 135805995245751) (lf 1126007667170328644) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 96217938927759) (lf 7527046284777389129752) (lf 96217938927759) (lf 96217938927759)) (node (lf 11437512784544570728470) (lf 9372081014206750490710) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 5973385289) (lf 9002758782482003574796) (lf 5973385289) (lf 5973385289)) (lf 1153061709118423230)) (node (node (lf 32437673631771) (lf 9371765730346996776988) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685058221) (lf 1157518572252381198) (lf 12685058221) (lf 12685058221)) (node (lf 17114587355) (lf 738672809643114518) (lf 17114587355) (lf 17114587355)) (lf 3408159)) (node (node (lf 99517413499013) (lf 9298140884738121613342) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430101705) (lf 765703206922960934) (lf 14430101705) (lf 14430101705)) (node (lf 1639378441600868396) (lf 882795694166409252) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3408225))) (node (node (node (lf 9597722763) (lf 6862963493724590800912) (lf 9597722763) (lf 9597722763)) (node (lf 97318524510351) (lf 9150539922645040398388) (lf 97318524510351) (lf 97318524510351)) (node (lf 120410953392339) (lf 6125057697579801018376) (lf 120410953392339) (lf 120410953392339)) (lf 9445854497302812229816)) (node (node (lf 82209907429036952849072140) (lf 8043681219631762702360) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825655833) (lf 725162012505718792) (lf 3825655833) (lf 3825655833)) (node (lf 1794139) (lf 9076473702282449567758) (lf 1794139) (lf 1794139)) (lf 3260675)) (node (node (lf 981871590655615114) (lf 9298113862040845713436) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12819325103) (lf 738678859641421846) (lf 12819325103) (lf 12819325103)) (node (lf 1827033) (lf 9076680872263355498518) (lf 1827033) (lf 1827033)) (lf 3162411)) (node (node (lf 12215238823) (lf 6641611587432091074604) (lf 12215238823) (lf 12215238823)) (node (lf 1777865) (lf 882798996258062378) (lf 1777865) (lf 1777865)) (node (lf 140753663295664) (lf 7231889380094826070054) (lf 140753663295664) (lf 140753663295664)) (lf 3482023))) (node (node (node (lf 1207006483456327693) (lf 9371783738148436525072) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 7583703085) (lf 8043699252721969889338) (lf 7583703085) (lf 7583703085)) (node (lf 134704470319301) (lf 9076680864566774104072) (lf 134704470319301) (lf 134704470319301)) (lf 140204578791611)) (node (node (lf 17044108140551) (lf 7822131141761518780444) (lf 17044108140551) (lf 17044108140551)) (node (lf 16711622825) (lf 1157562552315494408) (lf 16711622825) (lf 16711622825)) (node (lf 1810525) (lf 747675610717143054) (lf 1810525) (lf 1810525)) (lf 3326221)) (node (node (lf 34636696870927) (lf 8043555122140730982430) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564849) (lf 1157515274522755098) (lf 1564849) (lf 1564849)) (node (lf 1990891) (lf 7231871359099246788634) (lf 1990891) (lf 1990891)) (lf 3473729)) (node (node (lf 11342749833) (lf 9150395803058917769260) (lf 11342749833) (lf 11342749833)) (node (lf 119860593524874) (lf 141300398407748) (lf 119860593524874) (lf 119860593524874)) (node (lf 1675407239156768852) (lf 9076743931454231822374) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3187075)))) (node (node (node (node (lf 2617368583) (lf 6346364587667236257808) (lf 2617368583) (lf 2617368583)) (node (lf 1417261) (lf 9371900847131911159852) (lf 1417261) (lf 1417261)) (node (lf 1695887) (lf 135250735710318) (lf 1695887) (lf 1695887)) (node (lf 69827109511223) (lf 1098971775352274986) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7527046286980775231620) (lf 6346391613663047041048) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16241868980) (lf 9372081008709192351820) (lf 16241868980) (lf 16241868980)) (node (lf 122609976631447) (lf 9076491715581447454732) (lf 122609976631447) (lf 122609976631447)) (lf 9445872513900345000124)) (node (node (lf 963870386419859607) (lf 7379481341585722294300) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4094124077) (lf 1157559254048997388) (lf 4094124077) (lf 4094124077)) (node (lf 6376087639) (lf 1107963581578444814) (lf 6376087639) (lf 6376087639)) (lf 3162395)) (node (node (lf 1319071) (lf 9371783745845017919518) (lf 1319071) (lf 1319071)) (node (lf 117111747322053) (lf 1157516374705487908) (lf 117111747322053) (lf 117111747322053)) (node (lf 136355549839528) (lf 7231871364596804927524) (lf 136355549839528) (lf 136355549839528)) (lf 3227987))) (node (node (node (lf 110510650499205) (lf 8043483056850111528976) (lf 110510650499205) (lf 110510650499205)) (node (lf 792728653582860428) (lf 8855419035764380090414) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448465) (lf 639585921259388936) (lf 14027448465) (lf 14027448465)) (node (lf 1117028513516011702) (lf 1098993765584846930) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 113811198828687) (lf 7379481339386699038744) (lf 113811198828687) (lf 113811198828687)) (node (lf 101717107859607) (lf 9298276037806919712880) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973286937) (lf 9002776796880513089548) (lf 5973286937) (lf 5973286937)) (lf 1056893)) (node (node (lf 1270046982769180699) (lf 7896044218846057807900) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 16980091053) (lf 88520216379406) (lf 16980091053) (lf 16980091053)) (node (lf 14967038111) (lf 7231871356900223533078) (lf 14967038111) (lf 14967038111)) (lf 3522847)) (node (node (lf 1026919682362613892) (lf 9298275992726942973982) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1753294) (lf 945847192018108454) (lf 1753294) (lf 1753294)) (node (lf 7584210991) (lf 945846088949710884) (lf 7584210991) (lf 7584210991)) (lf 3514795))) (node (node (node (lf 10403045515) (lf 9297933711458680799248) (lf 10403045515) (lf 10403045515)) (node (lf 105015105904783) (lf 9372026952319524274228) (lf 105015105904783) (lf 105015105904783)) (node (lf 133055269994707) (lf 6272640657369000624136) (lf 133055269994707) (lf 133055269994707)) (lf 68727731871803)) (node (node (lf 7674566190327676371080) (lf 9150539907251877609496) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8120639541) (lf 765700456466169864) (lf 8120639541) (lf 8120639541)) (node (lf 104576584825608357357961242) (lf 693632415322816526) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3350935)) (node (node (lf 1286173) (lf 9298140883638609985564) (lf 1286173) (lf 1286173)) (node (lf 12819292319) (lf 882794047717539862) (lf 12819292319) (lf 12819292319)) (node (lf 1810649) (lf 1098960780235997206) (lf 1810649) (lf 1810649)) (lf 3375405)) (node (node (lf 10920724719606218129416) (lf 8855220876281263800364) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14564270277) (lf 93469293789226) (lf 14564270277) (lf 14564270277)) (node (lf 2007283) (lf 9002776811174164250662) (lf 2007283) (lf 2007283)) (lf 3228021))) (node (node (node (lf 112709673787531) (lf 9150485859658302554128) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879702701) (lf 8043735281518988918842) (lf 11879702701) (lf 11879702701)) (node (lf 990910679573217476) (lf 1098953083654602760) (lf 990910679573217476) (lf 990910679573217476)) (lf 9372081034555501002938)) (node (node (lf 47830433718279) (lf 9150296715071022415900) (lf 47830433718279) (lf 47830433718279)) (node (lf 67623924883483) (lf 1157507577001721868) (lf 67623924883483) (lf 67623924883483)) (node (lf 6241869853) (lf 9224119712466432475150) (lf 6241869853) (lf 6241869853)) (lf 3293455)) (node (node (lf 86441664369572614550798358) (lf 6862999530218191224862) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548465) (lf 1157518573057687578) (lf 1548465) (lf 1548465)) (node (lf 1876133) (lf 9002758790178584969242) (lf 1876133) (lf 1876133)) (lf 3178821)) (node (node (lf 1342104577880981547) (lf 7527109346167288709164) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1679437) (lf 1157560357318737988) (lf 1679437) (lf 1679437)) (node (lf 139104933028069) (lf 1107976775717978150) (lf 139104933028069) (lf 139104933028069)) (lf 3342715))))) (node (node (node (node (node (lf 9463472261) (lf 3539325) (lf 9463472261) (lf 9463472261)) (node (lf 96218878664843) (lf 8043681230626878980140) (lf 96218878664843) (lf 96218878664843)) (node (lf 14027432077) (lf 141301337931858) (lf 14027432077) (lf 14027432077)) (node (lf 139104664461493) (lf 9076897053841562697766) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 112709673787525) (lf 9371900831738748370960) (lf 112709673787525) (lf 112709673787525)) (node (lf 16174686381) (lf 9298239979323086733370) (lf 16174686381) (lf 16174686381)) (node (lf 1761367) (lf 6272532573176966791180) (lf 1761367) (lf 1761367)) (lf 68727732084845)) (node (node (lf 10256632915856673923078) (lf 8043537106642709839900) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 16845873339) (lf 747686058225090572) (lf 16845873339) (lf 16845873339)) (node (lf 14832853205) (lf 9002776797980024717326) (lf 14832853205) (lf 14832853205)) (lf 3522833)) (node (node (lf 122606218076303) (lf 8043600158137004769310) (lf 122606218076303) (lf 122606218076303)) (node (lf 2105529) (lf 88521021685786) (lf 2105529) (lf 2105529)) (node (lf 909351) (lf 882790196742488090) (lf 909351) (lf 909351)) (lf 3342661))) (node (node (node (lf 40133315338247) (lf 8043465042451602014224) (lf 40133315338247) (lf 40133315338247)) (node (lf 59926403915789) (lf 9372026947921477763116) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965263) (lf 1157562559563251828) (lf 7583965263) (lf 7583965263)) (node (lf 69826975031351) (lf 945863681269973060) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 43432789811215) (lf 8043492068447412797464) (lf 43432789811215) (lf 43432789811215)) (node (lf 16443187381) (lf 9150666041026793046100) (lf 16443187381) (lf 16443187381)) (node (lf 16577650839) (lf 9002749775282748817420) (lf 16577650839) (lf 16577650839)) (lf 69827243728991)) (node (node (lf 84628054252200188107210760) (lf 7379508363183486566428) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094009373) (lf 725162012908371982) (lf 4094009373) (lf 4094009373)) (node (lf 8523604055) (lf 9224480000436622770190) (lf 8523604055) (lf 8523604055)) (lf 3375389)) (node (node (lf 1315079681447624741) (lf 7600977379558972555294) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 125907840311429) (lf 141298250907684) (lf 125907840311429) (lf 125907840311429)) (node (lf 2056427) (lf 9076545771971115532324) (lf 2056427) (lf 2056427)) (lf 3424599))) (node (node (node (lf 110512261177481) (lf 6862900443329807499280) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941189349415) (lf 9298276001523035996206) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027399313) (lf 675614718278418440) (lf 14027399313) (lf 14027399313)) (node (lf 13872528070710259286072) (lf 137447141654636) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1187857) (lf 9297969744653746339864) (lf 1187857) (lf 1187857)) (node (lf 12282290327) (lf 88521021857818) (lf 12282290327) (lf 12282290327)) (node (lf 14564384921) (lf 1098955282677874700) (lf 14564384921) (lf 14564384921)) (lf 2105593)) (node (node (lf 120407194837147) (lf 9371783744745506291740) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341883) (lf 1098966829294845966) (lf 8523341883) (lf 8523341883)) (node (lf 778329) (lf 9076545764274534137878) (lf 778329) (lf 778329)) (lf 3309861)) (node (node (lf 3691372583) (lf 9371765736944066543656) (lf 3691372583) (lf 3691372583)) (node (lf 1477229061658451976) (lf 1157559255793827878) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 8523735087) (lf 1098968476817391652) (lf 8523735087) (lf 8523735087)) (lf 3309933))) (node (node (node (lf 1400971) (lf 7379508356586416799760) (lf 1400971) (lf 1400971)) (node (lf 855780697969049742) (lf 9371864823832450269238) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 64327135158341) (lf 9002758780282980319240) (lf 64327135158341) (lf 64327135158341)) (lf 140204713140467)) (node (node (lf 5704491033) (lf 6346391615862070296604) (lf 5704491033) (lf 5704491033)) (node (lf 12416639145) (lf 141296371859464) (lf 12416639145) (lf 12416639145)) (node (lf 14967070931) (lf 738668411596603406) (lf 14967070931) (lf 14967070931)) (lf 3547567)) (node (node (lf 121506572230797) (lf 6862945487022662680606) (lf 121506572230797) (lf 121506572230797)) (node (lf 516153) (lf 141297311399958) (lf 516153) (lf 516153)) (node (lf 2105561) (lf 9076897045045469675542) (lf 2105561) (lf 2105561)) (lf 3359031)) (node (node (lf 97318121824393) (lf 7379508371979579588652) (lf 97318121824393) (lf 97318121824393)) (node (lf 15772377293) (lf 1125993376136511530) (lf 15772377293) (lf 15772377293)) (node (lf 2056435) (lf 882796793812254758) (lf 2056435) (lf 2056435)) (lf 3375481)))) (node (node (node (node (lf 13221601413) (lf 3441023) (lf 13221601413) (lf 13221601413)) (node (lf 129204227498123) (lf 9371864818334892130348) (lf 129204227498123) (lf 129204227498123)) (node (lf 990906280989720716) (lf 1157562557281550418) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 9298276040563618513076) (lf 882798992835510314) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 112710479093893) (lf 9372080975723843518480) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550856885) (lf 9371864833728054919240) (lf 12550856885) (lf 12550856885)) (node (lf 12618104422856315822162) (lf 9076437672385918910476) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 114852675792889672658288700)) (node (node (lf 100615985504407) (lf 7527046286976412385308) (lf 100615985504407) (lf 100615985504407)) (node (lf 16845889723) (lf 882782501436162060) (lf 16845889723) (lf 16845889723)) (node (lf 14832804045) (lf 945833994321805326) (lf 14832804045) (lf 14832804045)) (lf 3326229)) (node (node (lf 8191210140627843104910) (lf 7600896314765679738910) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9445588753034933305504) (lf 1098966830100152346) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16711983273) (lf 84669778198554) (lf 16711983273) (lf 16711983273)) (lf 3539273))) (node (node (node (lf 40133852274697) (lf 6346382602065745772560) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318390292621) (lf 7379508373079091216430) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436448785) (lf 5534662808028219293704) (lf 5436448785) (lf 5436448785)) (node (lf 140204444672183) (lf 1107993268392394820) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 9961593097067841052678) (lf 6420241640352802766872) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 1499191) (lf 9372081013107238862932) (lf 1499191) (lf 1499191)) (node (lf 5973401673) (lf 7748380185467472363532) (lf 5973401673) (lf 5973401673)) (lf 115457138711704186097745982)) (node (node (lf 7969822190145161576584) (lf 6863008536317934354460) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685107373) (lf 747686058359308302) (lf 12685107373) (lf 12685107373)) (node (lf 8523603999) (lf 6125057705276382412822) (lf 8523603999) (lf 8523603999)) (lf 3490077)) (node (node (lf 99517413531813) (lf 8043744273325080887326) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026932878649892996) (lf 1157560355171254308) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 68727060930605) (lf 765702103988781092) (lf 68727060930605) (lf 68727060930605)) (lf 3539291))) (node (node (node (lf 900812294115631236) (lf 8043492064049366286352) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 61026049777679) (lf 7822320306140008218676) (lf 61026049777679) (lf 61026049777679)) (node (lf 185823237144659) (lf 7231817306008113594376) (lf 185823237144659) (lf 185823237144659)) (lf 16712130745)) (node (node (lf 26939175854089) (lf 8043618169236979400728) (lf 26939175854089) (lf 26939175854089)) (node (lf 135802505322663) (lf 725156514947497992) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885001) (lf 6124994650483552600078) (lf 16711885001) (lf 16711885001)) (lf 3195139)) (node (node (lf 120407194820747) (lf 9371864809538799108124) (lf 120407194820747) (lf 120407194820747)) (node (lf 8523341871) (lf 1125988427059118094) (lf 8523341871) (lf 8523341871)) (node (lf 729121) (lf 9076563778673043652630) (lf 729121) (lf 729121)) (lf 3309863)) (node (node (lf 100067236446375) (lf 9371864816135868874792) (lf 100067236446375) (lf 100067236446375)) (node (lf 1646789) (lf 1125991177113255974) (lf 1646789) (lf 1646789)) (node (lf 62129856946257) (lf 1125990074984284196) (lf 62129856946257) (lf 62129856946257)) (lf 3408241))) (node (node (node (lf 42334217707533) (lf 7379535378184181071888) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719377) (lf 9372062982216054931510) (lf 3288719377) (lf 3288719377)) (node (lf 119311307530437) (lf 765686710825992200) (lf 119311307530437) (lf 119311307530437)) (lf 139105067163867)) (node (node (lf 151738242203672) (lf 7379409283991684235292) (lf 151738242203672) (lf 151738242203672)) (node (lf 12416622745) (lf 1107974028146950152) (lf 12416622745) (lf 12416622745)) (node (lf 14698569883) (lf 6272640660667535507470) (lf 14698569883) (lf 14698569883)) (lf 3178765)) (node (node (lf 1302559) (lf 6862963501421172195358) (lf 1302559) (lf 1302559)) (node (lf 96718788214909369626001440) (lf 1157560354231730198) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9445732885817342951584) (lf 9076536759274302636058) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3375425)) (node (node (lf 11342766217) (lf 7896017206044386557996) (lf 11342766217) (lf 11342766217)) (node (lf 14698537099) (lf 107762944933956) (lf 14698537099) (lf 14698537099)) (node (lf 68727597867061) (lf 945847188461338662) (lf 68727597867061) (lf 68727597867061)) (lf 3473785)))) (node (node (node (node (lf 1543577607) (lf 5756068777307456864272) (lf 1543577607) (lf 1543577607)) (node (lf 1053937981860438154) (lf 8855392013067104190508) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14027448463) (lf 137449758998636) (lf 14027448463) (lf 14027448463)) (node (lf 2023543) (lf 9002956957358282653738) (lf 2023543) (lf 2023543))) (node (node (lf 7526974222789667537028) (lf 7379400274593406222360) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12483739828) (lf 9298140910026889052236) (lf 12483739828) (lf 12483739828)) (node (lf 16577667287) (lf 6051225687487578062860) (lf 16577667287) (lf 16577667287)) (lf 139105067049149)) (node (node (lf 100066162573463) (lf 9297933718055750565916) (lf 100066162573463) (lf 100066162573463)) (node (lf 9224227824150619963546) (lf 88520082178060) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832738461) (lf 9224317870850037137422) (lf 14832738461) (lf 14832738461)) (lf 3408153)) (node (node (lf 270365) (lf 8855274911780210950174) (lf 270365) (lf 270365)) (node (lf 178125984563269) (lf 1125988427864424474) (lf 178125984563269) (lf 178125984563269)) (node (lf 16174882985) (lf 1107970178648227866) (lf 16174882985) (lf 16174882985)) (lf 3457359))) (node (node (node (lf 9740205152083657170950) (lf 7526974222785304559632) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 103915460010125) (lf 9371783754641110941742) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448525) (lf 7231763262812585050120) (lf 14027448525) (lf 14027448525)) (node (lf 140204310192311) (lf 115456103776338) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 113810124972175) (lf 7822194189957278826520) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416639143) (lf 9298239996915272777818) (lf 12416639143) (lf 12416639143)) (node (lf 8120901717) (lf 9076545758776975998988) (lf 8120901717) (lf 8120901717)) (lf 1153061708849987774)) (node (node (lf 50029859676187) (lf 7379535384781250838556) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685058205) (lf 882794047180668942) (lf 12685058205) (lf 12685058205)) (node (lf 14967070879) (lf 9076536757075279380502) (lf 14967070879) (lf 14967070879)) (lf 3440927)) (node (node (lf 125906229502117) (lf 9371927861033094037534) (lf 125906229502117) (lf 125906229502117)) (node (lf 14362984648) (lf 1157518573862993958) (lf 14362984648) (lf 14362984648)) (node (lf 1639371844329504812) (lf 882795694300626980) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3440993))) (node (node (node (lf 10403029131) (lf 7600833256674315042832) (lf 10403029131) (lf 10403029131)) (node (lf 97318524477583) (lf 9298113875234985246772) (lf 97318524477583) (lf 97318524477583)) (node (lf 133605361361107) (lf 738665113061720072) (lf 133605361361107) (lf 133605361361107)) (lf 2056315)) (node (node (lf 82209907429036952849072136) (lf 7822338305145354944536) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639543) (lf 725164211529007112) (lf 8120639543) (lf 8120639543)) (node (lf 67626206978131) (lf 9224047654872394416142) (lf 67626206978131) (lf 67626206978131)) (lf 3293443)) (node (node (lf 981886983952629915) (lf 9371900838335818137628) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325087) (lf 747686058896179222) (lf 12819325087) (lf 12819325087)) (node (lf 1827025) (lf 945838392502534166) (lf 1827025) (lf 1827025)) (lf 3244331)) (node (node (lf 1384489) (lf 7527055302971760164908) (lf 1384489) (lf 1384489)) (node (lf 14564270217) (lf 1157532867782803498) (lf 14564270217) (lf 14564270217)) (node (lf 16577896691) (lf 7748398214159633039398) (lf 16577896691) (lf 16577896691)) (lf 3506545))) (node (node (node (lf 1207006484530069517) (lf 7822320286348798918672) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 3288670225) (lf 9371864826031473524794) (lf 3288670225) (lf 3288670225)) (node (lf 134704738771141) (lf 945830695921139720) (lf 134704738771141) (lf 134704738771141)) (lf 140204578660539)) (node (node (lf 30238650343447) (lf 7895918118056491204636) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622809) (lf 725157614727577612) (lf 16711622809) (lf 16711622809)) (node (lf 6241869909) (lf 747675610851360782) (lf 6241869909) (lf 6241869909)) (lf 3162383)) (node (node (lf 52228882915343) (lf 9371720695450234617886) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564833) (lf 747686059164614682) (lf 1564833) (lf 1564833)) (node (lf 16242262244) (lf 7748380193164053757978) (lf 16242262244) (lf 16242262244)) (lf 3506497)) (node (node (lf 6789194545579406164104) (lf 9371756731943835041836) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128656686547082) (lf 1098986072023400516) (lf 128656686547082) (lf 128656686547082)) (node (lf 1675405039931916340) (lf 9224317884044176670758) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3219847)))) (node (node (node (node (lf 2617434119) (lf 6862873421732043227152) (lf 2617434119) (lf 2617434119)) (node (lf 24741897609229) (lf 8855419034664868462636) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972559) (lf 141303753916526) (lf 14966972559) (lf 14966972559)) (node (lf 8121147479) (lf 1098971775352291370) (lf 8121147479) (lf 8121147479))) (node (node (lf 7527046286980976582788) (lf 6420178589958019465240) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16241868982) (lf 9371927887421373104206) (lf 16241868982) (lf 16241868982)) (node (lf 16577650899) (lf 6125057699778824273932) (lf 16577650899) (lf 16577650899)) (lf 1153060609606779068)) (node (node (lf 117659959279767) (lf 7527055294175667142684) (lf 117659959279767) (lf 117659959279767)) (node (lf 4094124061) (lf 1107974028415385612) (lf 4094124061) (lf 4094124061)) (node (lf 6376087631) (lf 1098956382189502478) (lf 6376087631) (lf 6376087631)) (lf 3195163)) (node (node (lf 1319069) (lf 7822320294045380313118) (lf 1319069) (lf 1319069)) (node (lf 112713432342661) (lf 765702107411333156) (lf 112713432342661) (lf 112713432342661)) (node (lf 131956697792680) (lf 7748380198661611896868) (lf 131956697792680) (lf 131956697792680)) (lf 3277139))) (node (node (node (lf 92919001325701) (lf 9371648630159615164432) (lf 92919001325701) (lf 92919001325701)) (node (lf 846773498580123788) (lf 9298140893534214635566) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14027432137) (lf 9076437670186895654920) (lf 14027432137) (lf 14027432137)) (node (lf 1144050111280234678) (lf 1108000964973805650) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 783713206245908618) (lf 7527055291976643887128) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 135802102669479) (lf 9372063014101892137072) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901657) (lf 882782500161093644) (lf 8120901657) (lf 8120901657)) (lf 1056889)) (node (node (lf 1270064574955225115) (lf 8043618171436002656284) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 16980091037) (lf 141296774512654) (lf 16980091037) (lf 16980091037)) (node (lf 17114587343) (lf 7748380190965030502422) (lf 17114587343) (lf 17114587343)) (lf 3178789)) (node (node (lf 1026919682631049348) (lf 9372080983420424912926) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1646665) (lf 1157540564095877158) (lf 1646665) (lf 1646665)) (node (lf 69826572574799) (lf 945846089083928612) (lf 69826572574799) (lf 69826572574799)) (lf 3539297))) (node (node (node (lf 11476787339) (lf 9371720687753653223440) (lf 11476787339) (lf 11476787339)) (node (lf 7010555477762724118670) (lf 9298276004821570879540) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 133055538430163) (lf 7231871349203642138632) (lf 133055538430163) (lf 133055538430163)) (lf 69827243499579)) (node (node (lf 7674638256168252850316) (lf 9298113859841822457880) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825541145) (lf 882794046778015752) (lf 3825541145) (lf 3825541145)) (node (lf 12765696389844770185242) (lf 9076491716680959082510) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 3416479)) (node (node (lf 1946378253) (lf 9371927859933582409756) (lf 1946378253) (lf 1946378253)) (node (lf 17114325175) (lf 945844442500841494) (lf 17114325175) (lf 17114325175)) (node (lf 1810641) (lf 1107967979624955926) (lf 1810641) (lf 1810641)) (lf 3391789)) (node (node (lf 97318121824421) (lf 9297942734051098345516) (lf 97318121824421) (lf 97318121824421)) (node (lf 13490495625) (lf 141298653577258) (lf 13490495625) (lf 13490495625)) (node (lf 16846348531) (lf 9076563787469136674854) (lf 16846348531) (lf 16846348531)) (lf 3277173))) (node (node (node (lf 112710479093899) (lf 9298059812248247402512) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879702697) (lf 8855419042361449857082) (lf 11879702697) (lf 11879702697)) (node (lf 1098999269854716114) (lf 1098953083654619144) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 9372081034554964132026)) (node (node (lf 47832447000599) (lf 9297870667660967264284) (lf 47832447000599) (lf 47832447000599)) (node (lf 11585104751533025091626) (lf 725164211797442572) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 6241820701) (lf 7231889366900686536718) (lf 6241820701) (lf 6241820701)) (lf 3408145)) (node (node (lf 86441664369572614550798350) (lf 7379508364282998194206) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1548449) (lf 882794047985975322) (lf 1548449) (lf 1548449)) (node (lf 16443547845) (lf 9076545766473557393434) (lf 16443547845) (lf 16443547845)) (lf 3195205)) (node (node (lf 163830319906859) (lf 8043618180232095678508) (lf 163830319906859) (lf 163830319906859)) (node (lf 59928551661581) (lf 1126007669787672644) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104933028053) (lf 1125991174495895590) (lf 139104933028053) (lf 139104933028053)) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p27864 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x262279dcf3100421b0c3638a6f0ace0e341c384bf1e89262636286c314e20cac28286c914d610d413d819b0d8e29bc35c838d13113cde36286c314e20cac28286c914d610d413d819b0d8e29bc35c838d0bda12dc4c4c6490fd21fac36f86e10e521c043db816501aa1544099817701423bdc4c44f2d8d861b2453586c514e216bc4fc8f310042159c2b0838d070e0e041ce8a690262232c0738f2c9e6b1b0c3648a6b0d8a29c42d68b1500da39c449a4f318d861b1c53786c914d61b14538856b0ac23d0c2d785ad13f2299c7a08f3b1e6e103c02d80690116024c4368935033609ec282832b1e621bfc36f872902ca3cd425f88cb1d223ce27a0c6c30d8e29bc2b3838d070e0b8c7a08f458262232a79dc6c30d8e29bc53484b70d8a29c42f686c914d63d0c2d68a670b5e27e435c838b070219243f586e10e023cec7918aed10da15e413d86151e623c4c1214f3b8d861b1c5378a69096e1b1453885ed0d7219243f586e10e021b245358f430b5a299c2d789f90ad6158479d8f3107be103a798c069011621b40cd8f309e870f645734f4185c20b8c4e3804911953cfe3248f3d8bd6121279dc27904f6271c023886c9e73159c1c6838702613cde36186c914d61b14538839d14ce16b41ef8ae69e6b04cc36186c714de1b2453586c514e21ae42b585670ac20e341c0848502d217ac49a86491e52057c3f585af0b5a1b844fc8a670e02103c045886d1e6709ec798c43501b13cbe13d84350ba50c9619286929e5b24d4049816c9e571b0c3638a6f0d8a29c42b385610bd617b423f8a689e530cac28286490d263c9e3f48f2590021ffa791c56b071a0e2c04580e29e433c741cd4f1f8d8e1b242ce4395872a3c763c38f1b8e9206b278cc7471e2f1ec43c24f158a0a0cac0b24f13835e1672787cbdb162a087c5d34e718ac20e341c0816c946328c45c88b1d0d8615841c0838d02d6057c49a4a318d8615841c68387070205b449a8a31000a39c41568f0f1e230c4414b4e718d86159c1c683871ce20024534813101ce232a787cbe1163a1b0c1c583811e222eaa518cb1d0d8615ac1c6838b070228c4031805d01be3c3c0e9886d03c601ac11c89f89e2308e410f89f894632f1c361838b06f2018c02e8be11692097c1248a309e1f2d24361856b071a0e2c57680e1019221b2733c5810bba399a786c05d02b53c2e229879f80021e7c3e586d49e1339643ce4f07800200dc37586ca9e0b1d2c375c7f50dd53c0e25083bc9e0301740024eff83c6074277ec2a303593bee361853f0add05361ab814d031d3be635f84b10a3a154277bc3790ab2063a77ac19f02d105260a480049de715f40dd4eed8aa23bb43db4eef8aa23bbc3564ef18aa23a94777c8090f653bb637087eb0c8d3bae1ad81cd1db93ba62be81bc9dcf09f411f4ee580ae001276fc5331dbe141c28483b29dc71dc41b74ee1853a17a42ee847e9dbf10e41e6856e9dbb0b4c76dc5e305393b662ef86388f7712c43dd4ed78dce1efa76ac6e10fd51eee2a8872910021ed23cac8010ebd1b9637287bb0aa11d8e28085b30456100c3b187bd0f293b4e1b78ea50ede202640588089da31c7c388c7f70e213b3e0ea81f69d9b050c765c79d0e431f943904ec980b20012763c57b07613b1618785e705820a62761c30f0582179c14f4ec1850a0cd40d78b03960a2c0c1c74ebf850a0cd40d7823897632ec45d9838e9d7b06847598567071d3aee2ef85769d730cd4142838e825306840944189833a062275bcbb5176e0e3a75ac3e30aed1e6e3cd8710825f0684268812e9d6706840974eb1833a0d5c0c44eaf8b5215da756c5ab0aed3aae3f286fa9d5316ac1fd4ea78b523a9a3b4c80b0ed13a9e189821a8d631aec29586b09d4b1aec3584ea390021ca23bac6c10ba20dbc3e987d50ee916d635e86c10b693a8640087ce9d3f1e743fcc7e50ff13a761e783b69d37016411980949d3316042bb4e978bc615da3d2c80b0f491f063fa87c09d2b07fc3aa86cd0f8216e2389c7cb0e253a4e36486c50d862a942e08aa0966b092c1278b349d2315ac2b0800500163a3e003840e9d1b0e2c1c08011001e090a745ce6d04051b4636880009d0b09241014e839cde1c8273ac0551ce91b7636e875a9cdb1d6436bc0010db21b5a37cc7f70df1394e00580048f371fdc3cd4e4f8d8a1b0c2d38e4f1ca619e2727c5a70d8a1b0c26a8e6d1d0a3a0c2b9867b05f20c4c2c38c0717be2fd46088e4f0eaf15e460d46d38eae06a436987429c9f119c228879d0da61d5c2be8e4e9d1306ac3a4c6dd0e913a0e2d38e829d0f179c2bb4e858b4e15ec741ce530aed3a0639f87549cff39ac3cc4e638002398c0d647098fea1c2273ec15f02811e863d887a09cf71f2c3cf4e538bbe394a73cc3cf0b3539de612846717f939b62f28e6c9ceb003c0024e7382be03c2738c5670ac20044242473f8fea1cfa377c7f50ddd39be3f286d09ccf1b1c36282ab0c1d277e36486c51cce277a736ce691ca539ae3fa877c9cd31b1c361849f0c71399e36486c50b6216cc52149df93be16b44ee4e6583560004731c73f0fea1b2a730c0071cb9393e72782011cbf08845d44e5d80aa001272dc59b0b3a0f7c0fb4e598fca1d5a72bc5751cab12842304e538b12161c60f4e518b6216cc55b474d8fee1d32727c24b0405393621882790ba1) (q (ReplayFast.packedGroup 6 0x10d40178a8f0b2208ac507808d129e0cac10480e514a508261c0838b011208ec36186c715361ae41c382ad0bd6177432485770fd6082410686e1147229dc3b9834306dd08ae35c85af0456174c5f887d1072e1b843c287eb0db219243a385ef03551d7e010838707160224361875d139e07dc00186c5153a1b2454c856b0ac20e341c0824301c6283c44185af1e1e2c5403580c9129e2cfc0b5825b042a051405f475d80421b0c2b58567071a0e2c1c3875d01c6220c0168a668ebb1b1c3618a9b05c2075c01080890d8a2a743648a990d72159c1c68387070204c446c859d097e00b42bc8883055a02140418a53141e253c2f785af1e510226525800d01123bcc3ae80890d8e1b24518475d8112292c0068ee88113292c03481a50d861b1c3628a9d0d922a6435c8089151e10c41158a0f0362166a308c6c70d8a159c2b0860f0c22176c23e422b84ea16bc194822b0ba63a843af4089949601a40d286c30d8a2a743648a99011200840238883033609ec21a80d90dfe1b7c3af875d14a606bc50785af065208aa3aec6c30112012453788d88113292c00686c30d8e2a6c3628a9d0ac20e341c080890bde294c0d78a6b02f715ac1c6838b013e027402a80e08113292c00686c30ad6159c1c6838b070e3c8c44180e100aa02244a7809d035e294c0728a66811315ac1c5838d01c202845258069034a1b0c3628a9d0d922a6435c85670ac20e1c1c08089141e09d42d7832915922b9c115875d0ec21ba43718733100604c40b4869311b20484099854516c605ec0c189aa9e47292c0068561071a0e040638f23035e027c04c805702d13c8e3618567071a0e1c5298a6714df1b0c525800d0ac20e341c080e5129e29ae772816894d315ac1c6838b008e038a525c6c30afa1b1c3648561071a0e040b6894f14961672533c13111b1292e3618a4b14a61b1454e86c9153215ac1c6838b035e06cc0fa8a0f01c61fbc4414a658afa1b2436381e50b39292e73386c30d8a2a743638a9b0bde15f436486c70b3a07945e38587183528c60db859c93f30e5c78c81a8938f1b1c3618a9b0d8a2a741c383810bd617bc4c4c2ad14a51f4e37187d2926b0034156407b87160e0403d81b51197001c121407b8ad60e341c58381000a21b40d7804f00f6037c02f823e90db0e2c1c0824300b208ea3f7c15d043a16bc035809f16291e2e36486c70b3a01242cd46158faa1e2a308c6150ae618423c9c5e30c750dae00680048417001c002409380120012045c6c90d8e1b1436186b90ace15845388a6b14de0dac53284310976024c3c9808b13f209d42d785d30fa21b843c4820b0fde0f22105c93500d21b0c10588cb06d629942b5838d0716008401780e310d924d636186c914d60dac53284310d8e29bc3628a71011627e42d786b904ea174c3e786df0ebe1e4c60985ef14960ca41c38381045616960d282ac81171b0c3c986c714de0dac3628a71070e0e0404585ef14960ab436486c7036e06bc2d247ef872212123a9c6e70ea5022e36186c714de082c46582e30f261b24535836b14ca12ec21886c514e21ae42b58561182619242d687ef14ce1b8c3c589350792022c1c8840e926b1b0c10588cb06d62994010802f1e4621b2105c6c30d9229ac3628a710f26082c60985ad14ce24d404985670ac212147468005010228c2105c9350f26024c1b586c30d8e29bc3628a710ace15841c58387070217bc52584851e560ab474685e90b06001414f83af0102082c11f49358f26024c36186c914d61b1c53786c514e2159c2b0838d070e0e044fc85af182617bc5258485055a04c42bd800b03ea06ea3c9c6c90d8e0dac796408b80d21b0c3648a6b0d8e29bc1b58a65097610c435c82e30c921fac370808b03321c0449a808910da09ec06c408b80d21b0c3648a6b0d8e29bc1b58a6509761b1453886b91e5226242d6886d0116299a049c6c30d8e29bc1b586c514e229a42f680931d8e003c7988a3081271b143618a710d8e29bc53485ed0d9229ac1b58a650ad615841c383810f26299c20780691e62304c2d789f90116024c43689351e6e0b8416e8f35138d3cc636486c71e5b15e42cd47938b5a0e4c5f8436b8d861b1c53786c914d61b145388f2d14ce16b41b58a690bda304c2018bf10af218342ed84691809100e36386c50afe3d0a1b5cf4507221b0c3648a6b1e5a299c21686c514e216b428086c714de1ae41c383811e6201a420187910f261b7c37187cf1006174c1b5827504f21a4c4fc89c70bd617bc79aca4b035e0ab2798c6c31e5a299c79880210ad60e341c580e31e6a21b27a2cf310042159c36186c914d61b145388f2d14ce16b42b0838d070e04c423e88cb02422d8c79ec4a102353cb636486c70ace15847968f3d073a16742bc84849e7b1b0c3648a6b1e5a271c79880210d8a29c42b3838d070e3cf42d789f91e4621b40168f449e8302440024f3d8d8a1b0c53886c714de29a42f68c130af23d1a796cf2d1e7a304c2c88f411e8f1b1c3628f438bba18327a0cf2d0b223cf46098f3100421b0c2b38561071a0e1c1ce813108fa232c2ed81210aee2d8c1f18f029e7b1b0c3638a6f0d8a29c42b385610bd617b4534839d09093cee02d80049e5b3cc401086c30d9229ac3628a710ad6159c2b085af1e8227e4791886d1e5a103c0348093126a3cdc5348f3b1e7a) (ReplayFast.packedGroup 6 0x2436186c9010a15ac2b0838b07020b74207839d0b062aac07388e100923a4446c81ba85bb033c004808905ba033c0448009010a0e2c1c08b15041208fc1a4c06700090b7604286c90d8615ac1c6838b070201b4038888d144e037c3ae823e85af160c1d84207819e07d43c240cf8d921b0c0a68aab019e1b0c364838d070e159c09888e101ca29742b5838b010a038c4468a910f0a053c0d7806b144d053636486c30ace0e341c380e70299053e36186c90ad60e2c1c6808501c622342b3838715a200bc0a6c13111c1033e36186c90ad60e2c1c6808501c6223405d86df0f221b145608505019e0e441ce808900da10bc20040cf8ace1584733848481771b1436186c915820cac0cb80850d8e2afc35c856b0ace15841c6838b0e2e1fa40678a5d0176238425f82e3024e008407380e315562234016802f13a22a440a681a5035e289c0358f3f04e60e441ce8089085e1d8a0a6c6b9070e0e040a640bb8ace0e341c3812d010a1b0c36386c90ad60e341c580bb111a038c02180450b4502ee36186c70d922afc16b8ab1019e297410380bb05c2053c4e840bb8d861b240678a5d05ae2ac43b881970d8a1b0c3648ac106561ae43f486c7157e12c4103836f0f6a159c1c68387070204c405d8009029b0ab42f586488177001436186c70d922afc25886c5158214140cb80850d7202ec4dd85290aa210bc518875e81771b243618559071a043c045834106922a2452280bb0299053e1c683870ace04c401086c30d8e1b2455f84b10f6a1bfc3628ac10a0a065c35c8049007e2a4421985511df2035c2948ab9014226ec0a78ef6840f021436486c30ace0e341c3827704e609bc4e88a27148a3afc1038131007e001216bc6c30d921dc43628ac10656065c3638abf0d72044408989bb01160b5c1a5836f0d861b240678a5d0d8e159c1c6838702620b74370888d0086168a370c0850d921b0c13b827304de27445138a45007e3afc103800485bb1b2436180450092223413b89d0819f1dc439a86c50d861b24560832b032e02143638abf0d7215ac1c6838b05ba039447086e10a8e12c425d8ab1152228e408881131376022c1a5836f0302028406f888d019e1b243618567070e0da413b80cb13a2060402489bb02223aca067c6c30d921b1c55f86e109762a442588ab10a8e039447082dd0ee21cd43628ac10656065c04286b915fa044408989bb01160d2c1b7818104ee033c4e8804915a11b8636186c90d8e2afc16e86c5158217bc3f486b90c910ace36386c305921e4a042c0851e7509ae36386c508ea176c30641458fda1c62042c6c30d8e1b2455f8a6f11c20034007826b0bd60b8c25f86b90ec219243f586e10ee61f9c37487670af218440a289bb158a0704042808b01ee0d2c159426b8d861b242b38561070e0e045514145929e1b0c3648005001e003453788e10ace15841c38381154626242ee85eb0d861b1c3648abf14de238417184bf0d8a1ae42b385610ab20e341bc800f0ec215e4324860d0fd21fac23e86df0dc21ca43b98085053e051479e818c828b1b0c3648a6f11c2066403486c5158204cc0a28f1512c1021656286c30d8e1b2455f8a6f11c20b8c0cc86c515821ae414781cd15122914190834306de09bc135888d010a289a4c4c5dd0d8e1b144c44b2b8ee60dba4a7c38d00aa253a562cac51e752b261c3838105592b1636186c914de238436385670ac20e2c1c38381001a001c00781f70b3a15e4551c485055a2aac0748a5c953715ec2cd4a9987160de41304a8f8e321fb43804a778afa166a537ca4b1e75299e1268bc494a7202c3b34a4b8ace0e341c38007026128e61c683870ace04b2518c6c90d8615ac2b0838d07160e041f4806100ca0f9455c80df02d63bdc551888d12c226ec05381371655273e0308004864b17bc19249c785ba19224d5c55101aa1b8c3dc47038e661eca371c6e30e051cce4058732829f053c00249898af2183a2d8c6c70d8616c24a7c0571ded16c6253863884131b2436286c3041216c456048d980ce08fa0d3c1a710db3c641cc47ef8b0206f2310c6c70d8a1b0c5618621156916c62d88a2c84131b2436182088f0b1b2436385a2841316b42d98a2682f721b4002408981121b0c3648a990d8a2a740bd85af141e21b4104800482f702245d382090d8e1b140bd89c7182615e42ee860f0c1a0a84231878503ae1fbc5f8888387be0eba3f7c39b0fa33c640d547858112271c60987618af23c7a0bdc75f041202242b0838d07020014436805702d205ea3afc20901121b0c3628a9d0d922a641c583810486283c3af88830fde39c44a7475f81121b243618a990d8a2a741c0838b0486283c2d78f0f041215ac1c680df0ebb017c00246d984b60742104c0890d861b1454e86c915321b1c2b0838d07160e0410486d90486283c2d78b1515ce05b44a7806b110600ec01e85a28db3082404486c70d862a6c3628a9d0d922a6435c8567071a0e1c0348007138e2b9c56281310b5e236450784bf05c6021432488830fe609ec21a80d904571b9c383420981121b1c3618a9b0d8a2a743648a990d72159c1c68387070200843af813111b212fc1718209110602140418a0f129e16bc79480e50bd62622104c6c70d862a6c1c683870042159c3af813111b20b8c25f8199001e01a43ae89cf0d8a2a743648a9904f6))) (q (q (ReplayFast.packedGroup 6 0xb1c306811b029b128423e40ff8d861b14472838d0ace15841c08ee502d225940738aaf08fa1284002894f023101fe36286c30d8e2b0c1c683870ace04c447284bf05c617ac35c86490fe21ef438d8199011a03cc0938f310fd220043c8856b0ac20e2c1c0839101fe01fc1ce8a9d041205b40718965111e0394016806d14c2274c0a682dc8413021421686c50d860e342b0838100d23b940b489650a06100203fc6c50d863cc407f838d070e159c09888e50af215841c08aaf0766039c4b2816d00fe082207fc3a1080502361d28f310d8a1b0c3638ac30bd60e341c385670262239417186b9097e19243f587ed0ee61edc0cc8579010a0e2c04583cf1e3e003430881f70bba0acc30686350c8a03fc538828f039a2a34524827106860dbc18f831d12ca02345164645810a1b1436186b9076a11545528abb084e147c2a884fd09f225940478a9c874b3cec045414f8bae02ee2bc8576811702ec0a786450d8615ac2b0838d07160e040b6808b074a022416e852901be038c0c180050d8614a400580390d261886250811885bb0b74044408b8ac202ec1c0838d02da1a340458645074b1884104c57f0d8e1b142ee860d074a0012045c38d070e159c09683810ac205b4361856b071602241048b63162a022c349857f0dbe038c573812110511b7e00588828d27082460286c30ace158423e8bf108d2255c0388a1c8d1b053c3228559071a0de427781550e320642310c56b0ba7158420740ff8d8a1b0c31080ff156914063de872e844b175c2bb40ff81fe2dba0b5c5dd0aed053e1c08379029e1a3418b8e670bba15841c0838d02d617ac04286c50d861ae43748729011210b410486df162a2e9c4b28919044a140413a85d30d251a362ec868d0b4e15ac2b086e10aed1a3632b85eb01760214044842d0ac20e041c6816b0d8a1b0c35c82090dbe259448c85010d1a09d42e947298ad6158420785ab0afe15da374c75d041a15da135c6e912be251c09d8900829f19140a7873d0e5209ac2ba821b04320e2c1c0837904861c6453282668dd31ba44ce8137150909ae0a785ab029e1914135475d87160e042c082428e7b1b1436185d90b5219ea394c14f0c8a15842ac84f30b56176c135c26b04311b862bf840e84d73a64370414f8e52191436286c30bba053c2d3867a829f0e041c58e67047215841c6816b0d861564279800504d602240a782090dbe2462135c56b0ac2103c1d3826a8e530e0404286c50d860e2c3948e6704721cf43ae8a8d0ebe28123aec3810716399c11c8561071a05ac04286c50d861d7455d8a230ebf16bc787475d87020e2c11c86c50d860e1c1bc813912ca246432e8be9164a087c5d8473d87020e2c11c86c50d862c045be8b9916ea087c5168a230cba2812394c6c50d86176433e47198d8e1b142b58561083a0fd41fd85710aea0ee43068717873a103a373c6e70e791916030856107020e34032816b0ad60e2c1bc80df0176019c32283e907ca099438b856107020e340b580850d8a1b0c38c89650b5e246238cc38d1dee15ac1c580df010a1b1436187190b5e223c5248aa500d602a457c4719810a1b0c50a89e112ee288c2e1813717191c5e1c5837904ca15ac1c680df0d862f6c58a8b3f18220934432892300d62782322c0890412191236fcb8902be2c522e9c7ff0dbe1f3c2e940bb87160e0405d46e9827204d44db46e187160e0412146cd85fa0802322c6c307160e0458a823f0a53022c41f807110bd022e036806f1231021636486c30ac20e341c08085011605b44b043d187a2013216ec209162905361c58381035e090a05dce670485022e05d80f30d861b242b3838d070e022c55580e70c89022e0a6808b0d921b0c2948ab909de01942b385611ca611f20a6c6c90d860534555808b00ca001423186c30d920e2c1bc8381070e02ec0798ebd11c215ac1c6808501c622340458529157213bc31a8a91005e2b44572806d08a21d7c3cc82dd0d9a2b843be839a8c6b159c2b083a108f914a626a808b00ca02ec079815d010a1b2436185670ab20e341c3837902aa064409688e101ce2aac2b58561083a0fd41dc80050742103a045c0bb01e61b2436286c30ab20e341bc818d137614a455c81370dc2238407b808b01ca297431a8b990b4e0a3c33f46358d8a1b0c3648ac10cba0a3c5444529817603cc36186c90ace0e341c386450d861b241bc8559017603cc1c6818d13761b142b3856101f203dc558808b0a52039c555845509e612a42d386350cf514a636186c90a52039c55546e1817603cc51c4645825a2382294c6c30d920de42ac80bb01e60e340c689bb0d8a2b043638abf0d72159c2b084bf05c603e407b8ab10116115425484f30c2e195c29485ef051e2972294c32b0a0a1a3c7938644864b115423e42dd8d921b0c00583a5029a2aaa0a7c381071608e404482091e1d033e1c083790b56169c18b40bb85ba033c04286c90d8615ac2b0838b070e0e041bc8243081e289c05d83251606088458580671d2205340a78aab073a2a42192c0bb0d861b2404283810716033c1218a270ad60b741c6806b0446089c4468ba101c6019c74840bb8d861b2406780bb0dbe1ffc3628ac1065614143638abf0d720c943498a5d0bd62b2216ec0cf010a1b24361838b070202241218a27041201c458a420787a21212067c207019e) (ReplayFast.packedGroup 6 0x100a3bdc2ed1d71192635f86488c8f1afc32346438d7e190a0b2c19702c91ab635d86ac8d5f1aec35740d183360342069c19b01a503660cd80d8824f0664093468f8d7a1a3a3b5c77b0ed51cc63bd87308f1b1ef43d6476d8f7a1e3239dc7bd0e751b6e3b686da8e2b1db438a470f8eda1c3a37ac76d0de91c963d887248e1b1ec438646f38f621bca3cbc7d50f2d1e9e3f687a68f131fb43c447ab90021eaa3d4c80b0f511efe3e587de8e471f2c391470b8f961c2a3dcc7e50f851bc63f286f08ddb1fdc37647b78fea1f6a2a8c7bf0aa11ed63dc85508f671edc2a847778f6a1542365c7b30aa10dbe3bb836e80031b2c00046db8db60002367c6cf000105f60ca817c82ff06540bf40d78336035a0c0c19503011a3629e868c8e071b0c38146938d8a1a4a1d2c00f0749022e0d0808a85af004416b45d3865e174a03dc19b00f5248e3608f2e9203003474d48e18b863a4a071c1a301c503760d180dc81c3068c07040df8346037a0c8c19d032106360ce818c8bab1b242ea48d98d823932098c1a1026104ae0d0812a825b068409646a18d8a1a8235bc6c30d6d19563638654831706740c5418f833a063a35ac6c30d691ace36186b28d3f1b1434f469d8d8a1a7234dc6c50d351a663628698911b019c754477383b60dbc3b987518fda1d423bcc36f0aa23b5c3bc476f8ede0dba441c36f0ef61de2440c18301811d760c18f0c84d301743ae426384c60dd413448658d8a308c5d48c1117ea306c343846d0546295a3b2c80b0ec9184602f86108f0b16a43c246d58daa0002430c25b03a9217e06480b08dfb1ec437e47858d8a1b0c2f38784907f397c5ef4829871a15ac1c580e1000e037a3ffc4ef07f51fae2b585610fd308cc20747e78d8a1b0c27686788f2713c433c47918f2209241278bde8f23299c5db478b8d0e00ea3c2c3130cf51df636486c5010a2adc32d8a7e8ee31b2436280850cb22a823b3cb8d1cfa2c623b1c6651d3e114a3b0c183023d1d7e2e186c90d8629e42e08a7a8eb71d6c332876d0ff91d760c180c48e7b197c32e803a8e5f27742df89d88e531964501471b9632088c60845cb93fe196c51045c38b96170c0424719971a0bf4611470790c22204056884a8e0b2a5c54a85af14111bee0b8801b0166000473786fa8bf717ec30285768e0714d435b46e182b6118429e81908d270cfc34f4691887e14242b745d18d821742346c1a102220642322c6c505e2180432a416d833e05b22e9c2051dcd100e195869085bb002c2bd888282d3130c29c84390add03562a887030301024e0008e830279022e263812c80770e041c385610ace0e3436186c50076022c10480d500be05a424282dd155e05b44b280eb14c2024c1564169841200ec36286c3071a159c2b0838105ba3ce4472848502da05a206ac0d505bb0b7472e808a85bb0824003800d08050356104803b0d8a1b0c1c5838105ba174c004823901aa28b45d58b1d043e2f822e9c9cf01150b7636286c3071a15ac1c5838101c6223c2e9823f0d861b1454e8a2d00de0b722e9c56b0412174a31ac0110009184612d821a82d305a4557408b8116082636486c7079e2a6a045c03b01162d2410480d48117082404583d9079e100e01d86c50d860e342b38561070e0e041568131090a298447280e9155d022e04580850d8a1b0c54984310d8e2b0c25d83c70f1a1ef43f8820900761b2435c83870702166c2bd82ad01aa271c530408b8d8a1b0c549838d0ad60e2c01080e1111e0324045440185c20772104c6c50d861b1c364838d0ad60e2c104888f01c20f6453b420984120f641048009018e07d402742098802003410443a18bc239a2104c6c50d8601a40458a93071a0e1c2b3813111ca00ec2b0820912ca039c55783cf0909022e36186c5071a0e1c2b3813111ca00ec3638ac3010a00bc1d0808b15d9100636186c5071a0e1c2b3813111ca069401d8561070205b44b280e701ca2abc53084850b0610040358a2d035e3c7a200c3910d8a1b0c3638ac3010a0e1c1bc8ad1074200b454989d3073a3b0416e43a58816016c04b43a1897e10d413d819b005e03641e487070ef61e3a104c38d0ac20e04535416981ce259207fc5670ac21212045c03b0d8a1b0c2b38561072211b404540d580761b1436186c71586159c2b0838707020ab42428a610be22aba046cc1305462e9a045c485155d01fe3de870480f709ec21a80d4807715e42f586c50d861b1c56186c90d720e342b0838100fe00ec798807b02da259404688e505c612fc32487eb0fda1c040458a690b39022e0cb8021010a1b14361838b0702223c025827b086a07d4045408d80fe15e43c5407b80fe15e436286c300f61e2c472407b80d201fc01085eb0d8a1b0c3638ac3010a1ae40cc82e3097e19243f587ed0e0201ec799888e80f71b1c03f8f310af21b24023859c807701fc01085790bd61b1436186c71586021436486b9071a15841c0800b000e18440b68965032e023454985a3086212ec01f803b11ca223c171827b0c921fac3f6870101b201ac03d8a2c811b1b1436183810ac20e34003816d12ca065c00480210bd61b1c56180850d720e2c020803d11ca223c17184bf04f610d432487eb0fda1c04045c0d900d6090c516407f8af21b14363838d0ace15841c583870262023403f808b1e3e03fc00681f70bba)) (q (ReplayFast.packedGroup 6 0x198c1228687042e1ba460d41b78ae215cc1c583811402090c0db829c8def0e9c370c41d16890f962b8838d074603fc3f3838b07020de41fc806100b6019c11f83170ab20de40c68b67171a2d140b88a328747019427783f8871b0e9c37b841d029315ac2b08573074e0f8422f83a3081e0f9407f838d0ab20de40c886e102aa023c0a446f781fe15641bc818d074e0f941f083fd082215c43f38573070210745b38b8d168a006c0b8875f14660c5c10b824508be02cc23183a30dee2fd4735839a9467308c36286c314022f7c38c89951336246632c899c8ebf15c41d3841d168a2e343f380ff16ce10441c583810cca1d7c3f5c57d04751d7e2b88b01140919961c5838106f2199418b43a781fe15c43f3838b07020de43d6875f05f20c5c033888d07ee0e9c332c6650b061faa332c243012205ea1d3c3fd09aa0e842ac8379031a15cc2b58561070e0e041de80050772121c22a83a7077e103c0038087001a023c2bc80c1055a0a6c43282af147228cc042803b0cca24643fd85af1e2e0e5c5f84a338d4a28ca51ccb5118022bd400a8aaa94672dbc5a68af1002a048451c49198d8627dc48c80eb14391d7e2b9838707021d7c2c1857f055a0a72500c06704311d7e2b887e70ebe2804033821907ee1fac5194a0187422f6c2bc878a8ebf1d7c2b98a0105392c1604380e2940315c43f387ad03f21c641bc85710ad615841c583811402103c11f83f700c20994397857d160928061c3838100b600140068f0e8ebf03fc2ac83790ae21eb40c6856b0ac20e2c500875f17d207e4132806101820fdc207808700092fa62be8c188f172fa4793878b17c1306650083a11e6628ce2b8838b070228ca500c57108960e2c1c08c190afa28045ef8a3380ce08641fb8f41048528066088ba904422802502c0670435280636386c307160e040fc823b140a1864500475f8ebe28ca07fc0ff1e050ea602d840b07ed03fe250857308c211741f78005075215e42b980ff08b93d4620783f89e1f15e41564c19983e0e846034bb1846600340dd47918f222d12585c38b070e0e041bc8c19176208845f44b059e1e2c2c5d0822316092c2e110822716153d360048f4c9e9f05f437385509e9b078c0dd4bed854606aa51aca3517f211b42358bec9e4f3c9c5ef4f4b9cd60e627a4ca6504c11f9e2f287e69e3b3c741cb4f478b0e2f1a3adc75b04053d1620e8264977f0acc5df4b898f423c5c5c44f3f88ce11325c4c46707322e242264bd38b0e29945e94f3d800a3ce60da829c9e6f00f40714f359e4a1dda75bc5871d6d3cce2c28be49e6316fc5214f2f8b8e16f40424ac395861e72796c585184928de2c38bd2946b11b42348c08946728cc36486c3146a28da795c58518193ca660686a5181d2cd61c5838707020de459a8a151d6d3c9e5f486a517c93c8e2c28c2a9e3f0c4410d4a358b7e28d250ac24d04962cc2397c6c90d861cba4f0c7d310211cbe508872f13c128462e186c90d8628442e08a149e2b0a0c2ea4f0d84c6099413f81d29df30d840c7404980923bde17981309de7132426083b696732cdc59c856e988b006400f8c449dd703140608ee98502038a76bc7a108a53b1e1df83ba9d83045c263813099b7326402a8cda9d7f1a3c7928ee29cdb005c7364ebd9cda080275cc1e503a53ace37886d0974f15f40fa83d9174e06ec1dc828715453aa62be85769d43078415b81d2827f1b54391813e9d3706340624b13866a09f41c74b1196262c441c74b85970a2e0c1c74e999cda07fa749c4670bf128b62f382a914593a46266812c9d070a1c2ea4e719daa1922737c68b09f61de2734c2af0531397e21d83b89cbb006436d4e4d85560a6a609c48712ad2ede0068e5c9757088c03b4ba78afa07d41ec859e9733113c5c4c3bf16fb121c1dd4b7583ca0742544c3df15112d8e2cf8b2585062a8a58ec01b0db5027e04f800301352c0612286fa95fb29146a94af986b60992576c53b0d6d1c0e340867b06be1c0a573c6830cf20ccc3504ae5839a168a028c1ef000e0142570c59103a12b46175865495930f4c1dc4ac58e862b0e72c8200957f15ec1e783ae957329a41cd4ab58d021a841b886b6956317942304aaf83da0742555ca69072d0af60f682bd03a52a9600b86d4954710ec2ea416782aa067c0b3856e953b11ac2274a9b8bb202ea54bc59103a52a563cf844e8deb1bd43c34a9387960ee233fc3cf077119f633f85750cf92a460ec81a8951b09340ff4a8980163b1a53dc5851b4529e639d836e94ef179c53547978f2e1ed2538c3cf077529be262865494d715ec2bb4a699cd60002533c2f9055e0a7a530c24903fd29760eb81d29493005436d4a458242005c51cc10b0e261b52518c0150dad28b6183829c944f1ed430a83c693bb160c3ed41df83be07424ecc35d0321274e064807693a3121c20883bc938f1b440008e590e7e26ee10087bd835a0be43de4989802e1b5a4b0c7a10e8d257e0ea81d3048a075c369c6d303fd255e23487d4929f005406486d10de201da3fbc7470eb21fda4a3c2c703a9202e2f382c7053d20063c087b90b711ffe36e87f7835207fc0eb824503a11fd6197823e8fdb1b9440947e58b0600441d947df8bce0c5414e47db802206fa3eac44f0f9739fc1cd47c38bb23a623dec2a105391ec61738eea8f5b01943ff44038d7a) (ReplayFast.packedGroup 6 0x1b2436280851486196451e46fd950604d44ae466580c6056a311c0150b6308844e343e58d921b1438243a7858e045a0d8c3a7182105ee1598c1481ff1b24362803b0b7e2892062c3bf0731026e062857d0b62188c6118c1101fe1b1c36285670ac2026c60f857b0af22fd423d8c1b08ce1a1c01d86191559026e2b883e50ae61b0c36386390362188c03380ff0d9215842ac809b09e60fec1da85a281370e041c5809b048615c41f280670dfa10740bd809107ed06c639084d5018a026c0d88ba903ae16c410e81a90e8e1e8422984870cc91c8639083810716026c0d882430ae20f9403383f901223b92390c57107ca031404d81b117520e041c5824303ae16c43118c2300ce087407f85610ab213cc5c683f909b20ff42058bf5035227e43a383bf0f422df422946238f0a0f9604d838b07021faa04dc623018a03fc2b885610ab230445ef8067043215ec5fa83e50e4a1c841fe83ff07ee0fe458c841d09e620a40a5809a8e4b0314311834917bd1c862d880c50af62fd407f85730d8e1b0c3928957090e18e430f8c1e87cb03142bd8bf50ae2188c5ef806704320be410b85b10ae61b143618561070219e472783e509aa2f1412d87291dea11a4228879d0f321c84735876707360ff404e47298ac20e044148ef508d211443ce87990e4239ac3b3839b07fa027a392cbf518221b1c2b3856108fa11a43948a188c47188c39285b1018a03fc36385670ac215ec2bc8bf508f6306c2338a188c4716c406286230e4a03fc36285670ac215ec2bc857d17ea11ec60d8ba908ce113c50d87990bde06da392c0c50e4a3042394c6c90d8e1b1455685af154d188e0628c110c461c96110857d1751188e06284870ae61b0c3638639183e187c24380c50ae61b0c3638639183e188c51546f7982a08845d745b1818a03fc60340c581fe0e9c06285b10e5203142d880ff0cae00ec37b8f288e3f019c10c83f905f2135433145b1818a16c41d385730d8e1b0c2bd85790e3e16bc34385b3010a2fe43528c25182618e238fc5610af2159c07f857b08f603142b986c90d8e1b14361803b0d4a161c79785bb0b8a290c5548aa11cee18e431d871f0e4a0ed4572471f88ce0acc5dd46e980761b243628f31147516c606280ff074e1ba401d86870e3e1b842b986c30d8e16c431c84870af615e44ab8bf88e3f15e460446e98b621ba438f47298af21a1c604471f81fe1bde2c38bbe8dd316c406283a70d921b141c583790dd21bdc38f86591e5e16ec2e287711e8a290a38fc2b30b0e1b1c36185730c72121c38f85b90d0e1c9237bc6e90d8e1b0c2b985b10c72121c1d386f70e3e16ec2db47258af22f1a38fced70f8d1bde2d882b300ce03142b884d509b2223420e86fd0b0e2de2374c0c50b62195c07f85710ac215641fe86e909e601941fb86f7083a1bf61c583790566099c78f46f787160e043f5857107fa1584062865701fe156437484f300ca0fdc2d883a705662a6420e8b3513bd1ba632b86c507160e041bc83f900ca016c0338317047e172c39e87288b6303141d380ff0cae16c43708f290d4a1b2436285670ac215e461286870af62ff423d84670b762aa2370c0850b5a00ea2d8c585181a16c42bc8c248b631a1c2dc87c71e2e15ec5fe84670735031606285b107160e04370857b04761b0c36285730ae2031433c85b101fe1b8458585791802303c36486c30ace1584613847b08ce28742dd8a168dc31b0c36285730ae219e45e945b18afa03142b8806707f20ff407f86c30d8a15cc33c8c0f0d8e0e2c1c085b10c72121c37082430816255c60046e18d8615cc2b880c50d8e18ec4468639076a107403386c907160de410b8ae504cd16c606285710d861b142b986791e45031606285b1018a13541d380ff0ae615c436286c30ac21564279867b0f0a3cac17c858517ca15e4612857b0afa2ff45d7846704422b0c22846658b220eea2d8c3e51e45031606282b3146d031636386c30ae618ec1578639090e13542b886c50ab20de433d8e4f07ca0be42d8818d0f0a0acc54c8b7916b21994598841d00c20312332c1710036050c768810c8b6315cc2d843e58ae615c436286c30f250e9e0a482b30b0e2f021d0c6a50ec50e360fc81330d8615842ac838106f2195c26c82fd09e60c5c54285bb0ef906de39f81ac81ff06dc2b887e707423c8c0db83a101fe05262c28c1481ff0e9c20e81490ae21f9c0db83a1071a03fc2ac837903221b0c1f286a5010a00ec2d685af0d0e15e40448b6b17220f840b889b712ee1cf4332899c87cb0e9c20e81490ae21f9c0db83a1071a03fc2ac837903221b243628b6f172a05c42bc8c250d0e00ec2dd89b8829315c40a483a2871b2cfc5a88b4d0d4a00ec3438579169106de1d386e1036e0f9426a8571071a0e8c07f87e718222d9c6118b8d02e2050c39287fb0cc61a1c3ab41b7814206dc2b8838d07460e9c20880ff0ae60be43748a01140a08741198b67171a2ea400d8171053a0a840d6824501661bf43a346e9836e0e9c1f283ef0ae20e341d180050ac20e2c1c0800d10523bd411d809e836f15c41c683a301fe1f9c37b81b707160e0411f8379062e15640c68b67171a2f7c38d81710e3225ba0dbc6f7074e0f941f784d50ae20e341d1841101fe1f9c2b98c1116ce308c5c6801b02e206dc17c81430e3e1c9437c87fb0166)))) (q (q (ReplayFast.packedGroup 6 0xec04480cf0d0e178c0a4408983623042042c0cf0bc606dc60f8619036e033c04285dd1835021604281b7183e30444bb80cf0d8e1b143438a8b052a0822042c977036e307c35386a9010a3c9c36386c50cb60bec17e8619011208263128a6c811302242258085019e1b1c362838b06f20a4452f8209156624545b382c7077a098420e8757148d082656586c70d8a1ae42b3855907160de42548115022603cc16389bd11c609845e2817d05b6291c1238a78836f25dc06786a5036e177461241b792ee1a9460a80851e4e022422586c90d8a1a1c1c68b9500ca06dc17c85bb041208a451286f706d61ca2114c08501361b243638394841330544bb86870ace15847708228836f033c4bb86a5182a1a1c36486c504120a4c0db8a86841302244bb86a5182a1a1c10481b704531b2436386c5157a296c2f88aa8841317ac22585670ac2082423d4089819e17a404480cf0bc608a2044c0cf12ee00ec04485d70bc230243438c04811302247958c0683631a1c60d408580ce033c2ba838b06f202141388267042e15842f485591e3e13cc1fc81b1000909c606785e900ce15d42b08559083a22341fb84f3000a0c440d88a00810b02140ea80cf00ce15d414a821a810b019c067857507160e0404280050bd217742f18329070e09c45004387810a019c06780050bd217742f183290aea15ac2b08559062213cc1048f50865325dc36285670ac20e1c1c0800f001a11ec51a82ad10ca3cb4343803b14ae1a941518bae84eb0ffc4ab42299e52301a0bdc6fd136903fe52b88c701ce24b2046c137128902262f480ce810b019c0028c1112ee0214352817a810b096c414808d040a02141048b1500ce033c2ba86c30ad615842ac840f07f2022407f84f3029614a2042c03b010a07e436185670ac201a40078bf101fe301423e8469143a221c13a832904521e543e78922811b033c2ba86c30ace15841c3838114023a345f880ff180a0f94006847d0bba11a4156808d14b10f961c5838104e3299412141b19d1a15ac2b08091081d03fe60880cf0bc20522067c09b1d5a06c44bb809b0d8e1b1407f857717be170c06786871836183c73382a1107e2ea40d3cac50359033e2e180ff013615dc5ef838b070209c411d883f019e0ff41f181a6819f1b1450180cf00ca25dc1f283f509aa198c3fe86dd04010f9636286c9144a283421681330d8e28a401d8acb0d72159c2b083e50a4213e41a78427001e292c5fa88bb097e1b2c3d484db089611a423e8a1a884f1b142b5838b16320ffc5fa87910016245c071806d10b90d3e032800484e3170c07f809b0aee2f7c1c5838104e21b8411f42719cce306c04d86e907fa0f8c0d3871b001a102c0df8bf5054211b42fc839b1e2e1f820d3c03b0d921b1c3628a29144a16e450987c9084e1b740fe8619069e09c40d386b08dd3399c60d809b0d8a1b8458c871b141a08041ff875517ea1edc00883b3037e118c15085f88dc3016c1b545c381fe026c2bb8bdf12ee1b24363838b07020be414e85c305660be404d85770e3201944bb873d0dc220fc1b5871a8dc300ec14e89770d8a159c2b085cb09de301c3708e67183611fc2358a1a8dc30a841c3838117520ab404d86c70d8a183423181ad0b8b258422845c38e7a1b0c1c583810d0e196c60d80850ec6399c4ce439587160e04159cf130475069e4f085d081ff026c2bb897701fe170c3438659010a16bc3b183e30dc20e542e2809b0d8e1b141598f2d0c1a183c23182a1034d17161c5838106f20984397823b1cce3d1a1cac09b0d921b1c3628be10c1a183c2cd846305420efc1ce8bd7072a399c5d045c39e5e25dc01d80ff09aa0e2c1bc81b70e0a099420e85c50ee106de2dd803a81ff026c36486c507160de42bb85c301fe0acc13081b71cce1e2c37483ed147e170455b46e991c21ba23c5c9770d0e3d1a0dbc38b06f203fc1598261013615dc3c5838104760f9439782210b0e2e7207fc977013615dc2e186a50f161b1c362838b070226e45d7823b0dee0f9450880ff0d0e196c61281fd0c1e1d5415081b681ff1b1407f8a12937325dc2e186a50d921b141c583791cce309434389b9156e0fb44708f490dd126e6362838b06f217042df8a6504c228ec1f68a3e8b871b0c1c5838106f2021401d87630b5e0f8c1f38a9f1446170c11d8f4914811e2e04d85770d860e2c1c089b90f163c9c733808500761d8c4cec23b0b5e26724dcc38b070e0e041bc82b31d6d26a61f38576933b0f9c51141a781361b2436385870b0a2f2c2ce859b041229940eb83bf17fa2ebc37b81a6907f16ac41f43e587c60fb41f247d18fa20e624bbc09b0d921b1c2ce809b0d921b1c2cd83d918462f4c1c5838703ae07dc4bb809b0d921b1c362859b041229941df8c0117662c2c0d487471e2e0e644ce84631e86309a4cec20908da30024bbc5ab1846026c2bb85850bc630aa4bac5e908c125be11181fe929b14bc1a88eee922b301c2468c1e91af119c3ea48818bca3aba3f5c5df1d5d1f9e4a689a9026a29d23c9c8e712ea04e44b747918ac20e04007816c8f0b16b448a477d81ca235a3b3c16500f61b8c39647638dc202221f2c6c90d8a0f945048a210b5a287a1f2c21d0d921b1472883e48ebf1fe472c82010b66198a3abc1f9142a1e42394cc1504462c82392cf1707311c8602e88808e0b) (q (ReplayFast.packedGroup 6 0xe3e009838f01ea2bec0cf81a30e4a28fc41a472583420674009838f01ea2bec08b80030346028c0118af7159e02fc02981cd160e161c58b438f80261ae458683850346067c1bf838906ee1d2c1c788350e4a27345678009145600023a5c0130346067c3a5883510de1dfc072886b051e219a3a5c0130d722c341c2837f07120ddc4e289cd14522c1c4938a370e4a0abc56781cb00121d2c515ca3d160528a600989cd0d722c341c281a306fe0e241bb81a114522b3c3488053160628ec51581cd146d28a60e08a29002528fe1d38926947b39ac39f839901d206aa4e6c1a30342075c0168053159d004e0cf81a10026225a1c7c003033a067c17c813502a62bfa009c9270efe06844648a410ab60e9c16483bb071e068c0d089270efe2324410819d1146271445e81cd00a61ae458688d108da03ac52180128eff249c0ce81a1055e045c57d80fb14ba1dfa07dc19d0342040407d88a28eff06840ce82af022e2bec4e689270d722c3451e81e303662b3c090803711821bb4075877e947b06840ce82af022e2bec35c8b0d070a0dfc1c48377160628ec4518a41020a234c19288d101d6399251dc0e701ca1f424e6c19d034225a407b88aa938b000c0d1819d1479249e0d181a1124e014c5678b070d722c342b483850ac60ddc0098a3f138a27342be8a4705a616843258a3a948f273452089270346068402986b900262c340ce8119064a234423680eb14872c6c15588c0864b15a42b18324948306840ce88a30006067c0aa88d5026e2bfa4e6c927034606840298acf0d72004c2b4819d0ac6039c072812115f60464520802d029b05344e64a418ad2068c2b1887710ce0aac24249c5834606844e288c9005a21aa51fc6b9161a15a40ce856303420abc08b8afb0562048458f85e305360aac51dc485163611b44684927960e156c1c2819d06fe0ddc0d08927055e045c57d82b1163e178c14d829f03660ab40a7864b0c7619d633a86b4924f075c00181a3033a06844938821114628ec51ec245014a02fc57b4a3b8d722c341c2837f07120ddc51d8acf00122c0c51e81cb003e162457d83bb094e2c7a51ec74f0e963c5c39f839901d606aa51dc019006e3c140e5492783ae1ae45868569070a06741bf856307120ddc0d080e701ca1f44581800903662b3c527812108fa188457d472580421ae458683850346067c1c481a1106a225c011802d120a28ac1228a37055e07340fb8b070366072c493874f01d21c9251bc1a1033e225c0ce88ef022e24c407b8afa9457067c0ce88ef034620d400180bf1476247235cc6b903ae28aa35cc00b001e2b3c51b81210d7128ee0528af68d7306840ce800f15f6045c35c82cb1473162458f4a378016003c5678011070a0e240d088ab03ee0e9c57d8a35802e3c1a519c6ed0d9d28ae1c4856d0af617542cf4a2982421ae205cc43d0171289617682e503a5288e3868f170dae03bc014839888a71364229475d80ba060c3ae816d82a614340b6424187b20ee211ec23d06fa0902510c27b086a174250fc2e3097e049c54780d6943b150c0c84a1b8bd2287414f8eb106ae063c24e8a1a943b17a41ae86dd031e286e29b8460943313642284a17899213041dd4a1589360ef211ac235046e026a509c44f142339fc1cc4a0380c210741fb4a018b4e3aea166c2cd03a9277e387878693a3074c1ad82e5007526f62c181bc93730ba40e9499d8d361a842a9850b0d6e1a0a4bbc35f0d6925860d981d0925b079417581d28ffb08cc10b821904521ff205cc2810172037a491c4670add245626784cb05ad238e2d5835b06a62812382c3630e09238633e86830bb21a82463c5ab0ee22234394c3b9077a14c439448878a7a3be23fec00d04662ec43c887fd037d219679a868e907f091410b482980122e9a3fec32d04fe026a3e7c51702d91dfe3bf83988f2b06fc17681ba8f2308cc0068bb105da06fa3bdc00903c61dea3c5c50f019d1dee0dd833503791dc603383f68ec714fc35a4757893e18fa382c53f0d6d184638286108e7b13b4558472f84360cbc10b467783de07421c5c67707151ca626181b682970cc40a58ef48e3710241e680ce8e33019c2d58a050e0b074410b83530def0b9c36346e984361b1c10b46dd86ba045429e81908d9316ac50046c7850a0cbc04d46c583ca1682361cb5515aa1a460d181a10d211ae658383a715f51aa60af8b768d23002434843a7833a06841d346a7833a067c18881528d23078c0254625834606742c8456f8ade0e6a2e1c31309e5164612d80be8adf39fc228456b8346067405f45678bd211722b0c539019d156627683f88a9f179c14e44db85560a62213c5e705350f9603085a707f10e563188ad0871f130422a84a8871b15242a6854f0cb60d1c75f410f821e04b21c5c53b06be18dc359438789a60bdc098438189a604b21bcc5910aed0dae54d86a0865304b409882dd0902121425185e10a0e118217dc4a707790a4e2be81b884e313b42f2845e8453016410b835504310826284850f08bd02ce00d86f90e2202cc4e8810c83db07b415f81d2807700ec58941678076059a0dbc03b0d2105a601d8168836300ec76f414980761dea067c03b0add026e01d838e811329a41cc403b8076169c04d8e86810b08844af403b819e17744bb80850076022406781490bc63cb20a4c977010a) (ReplayFast.packedGroup 6 0x1acc135819d033e23e429786bd034620f40c9890712b209ec21a88830ef21fcc3448648920f15b41c485d48fcf1af40cf81a3107a064c2b686170c8e1fcc441827384e609ec4898e8312b10ad63428619056a19f40bd8c17033e068c41e819d126625642d685af0fce244c1ef8af3005e00b44a48599120d0f7e0d1856d0ac60684465859907be3a3c02548cb83460dfc1c481a100a601340fa88ca9267067c0d1883d034216542c9890700a600b457942b58ab60ddc35b83210d7a06740cf88f9068a068c41e8619032615b41c486170c5e24cc07b82d50baa256413d876f14a60ad20bdc55b06ee195c35a817a9287068c0ce884704f6265a450c19d033e266409b8942811b06740cf808c912b06740cf81a1112a04dc450407b82be01ea44cc1350a0a26d230cc19d033e068445381351131172e35f82e3097e3bb20bdc56306fe195c34f81a3033a067c2b6826b02f62614438899f0c3209cc13d85cb1d0629fa30cc19f127e158c1bf86570d3e2a0c282832b033a265429783510342233c0d188710d76064c4d08883102a3a944d28a7f0c322a042c98a73086612f43bc49a58326220c3ec81a3144221c24d0c19d132a14bc0d088cf034621c435d819305be0b8c4e58a810b2a29fc21a85990ba229cc3eb84bd0dc9267e0ce819f04d6158c1bf86570d3e05ec4c2856d071217542dd8a7e82f706740cf865f0cb605ea4c2c19d033e1964046c08d133525fe17282d292d3285c067493181d60e6a493c27d048524761dc83bd120b0efc2438a1291ab11ac2348db8860b0c1414e48d3843e06a2468c197033601ca466c2ef099a04c208ac1150a7a06323b8c4af0a4a154223cc5ab0ee111de23b8479019d23261dd84390779230622984d91d9922f61fc843707f522ae34e833305520a721d6c00b0759228e34684c702220dcc096489788d221fe1cc87831cf621ea3d6c3110d9109763d684ef0aea118212ac25d04aa026a43ec29d05ca0a7a3f7c5a715cd1bde1a981bf0dee1fba43dc46908a121e6385874490ef114474f866290d70aec153829890cf0f3c2bd859e909307942cf4821813e1d5c11d477f84c202fa3abc1a3033e003404b43a1891a0e823a5c2c90e051c9615587ee8d73119c5088f3e82d715e40b54621890e046222bc56d0ac629ac207438f83460674060432783460674192c41d01810ac659d84ef165106ce343846d054617e20a6cb930b0a2e2a081c5e905921d5a080c587171503f60ce81a10c4103ee325860e804b15a42ad856d0ac62ce42348b3a802715a40d1819d033e158c0d086b90026003401288351042212407380e510ee219c24286030c12182c2f5887d10fe0b8c25f832b0a0a03ec192887b026e0594738872a81f7068c0ce8849034220840cf8835023221e407c8b5516ba28ec0eb85a081eb14bc1a8817e81a30cac347402580261ae406881a1033a228c0cf8897000e003400181a301ea03ec0a988cd026a2b5c5b980fd004a006400b80a311562ddc5a98b290e4a045a07dc003001a001c07a81a1033a228c0cf889701f6055446a813715ae2dcc07e8019002e2ddc1d38b5281fb053400080eb1e9503ee07a81a1033a228c0cf88970ad2158c07e80fb054203ac468847d064a115c469810111560224081802515a904060d0819d11460e140d1838903ae07dc14d81cd017e22f40528ad3146a2c9a07dc2f9070a0dfc1c481a111820ab42ee828f01f62d5456a810103ae3b3c0d58579048a1d0c2bb8e590422080c5ad4101834222ac0ec81d316ad03ee0d088c9033a228c08080010dd61cfc07d81d7029a074c5cd82b110d62eb20a6c0010e7e068c0cf8aab035a0ff410e809e81f700dc0d58ad881eb2b7c5d180f501f603f45ae801700021bac01b81d703b22ee40e982af16fa291207ec1a1033e225c0ce8119022e0c9446880eb051e230207dc1a1033a228c0cf889702a6233409a8b7e81eb06840ce88a3033e225c0aa88d5026e2dfa068c013000e003435c819d0342034456f8121005a2d7408c83a715be04845ae8569070a067c2b1838903ee2414073814c81a3000c009800d000e06cc1c780f50efe00b4009800715aa034400e83a715b50346016827705be03443808751038a076a07ac0130006003400381b30e96039407383990f0e1d240d68327071e09dc01686b90ad206742b1877f01ea03ec00d80fd133e25fc4c280d113421214304828f0dfe0c942f589a513163c944d185050cba1a3a435c38506fe178c14d82ad0af2192c2d0474b8006004c0068007071e00b40d9819d033e23bc435874b074e0b2c56d886f8b122bba435cad501ea1dfe0d1819f0db6000455587870e7e0ff41cc809f01d208740d6474b833e067447781a1022e24c407b8ad4871f06cc1c2819d033e0e240d08a3b147a23bc48281f7071e073408b893101ee2b540118000871f067c0ce88ef034602fc48e80a515a604841d38b2683670e140d1819d033e0e240d08ad9024200b45aa8117036623bc48281f7039a02fc1c7891c836706840ce8ad902422d5408b802d070a068c1c480e50366270c4bf81f7039a02fc517838f814a2cb20d9c1a1033a045c1c2819f07120e9c14781f702a627244b4813516e5004e35c8385034606740cf837f07120ddc5868013071e212447789cd12d2039451d897f03662c0a392c1cd017d))) (q (q (ReplayFast.packedGroup 6 0x18cc2d386810aee1a843038172811b053c350868080ff04740ce80f700f6067c068807f011a14742908993063a09aa08ec19d01ee05ec0cf837f0ac61aec35e8acd04d61fcc4cd407f833a03dc0cf807b112a12e425984bd1322264c4c5831d04d604742c98943033a265c06881a3108e16644b3802d01b201fc3eb85d10b7e0ed44c7411d833a068c423819f11da15b42b1806900da1c5c4c640d1833a068c42384350866265c2c9898a811b01ec0ce819f01ee23b427e81a3108e22540c986e50aa22014115808d132e16542c98967131609dc3f3408d80f606740cf80f711da13f40d18847112a05ec1bf85630b9a09ec06885eb0d42023420185ad0b5e26343c9811d1322058c0b9c0e512f9058e0ce81a3108e0e141bf816300d2036401682ad035e259a0b1c37f0ada158c1c48243081e15f40d7839d0b3d04760ce819f01ce23b2068c19d033e23b41bf856301a2266c35085ff01ce264207bc0f70ac60dfc08e869f02c3169c470411d8346067c03d81371066241c4a0843504f6067407b826b0d760584291889502f6064c046867d09f6305c2d785ad121a24e408e88a105c612fc3bc86e50d161fc4324411d8346067c41983df15e600bc01689370b32240a07bc19f00f604dc2b6838901ee17544a040f782c201ec09b855b033e0ddc35b86b50c2e03dc450811d09f625143348162823b01ec44a81a3033e04dc41984350a46064c2e540f78ab60ddc35b81a3033e04dc419843504f61b042918895033a064c1bf8563034218bc18e892f023a24f407b82d516c212cc32586a116d239bc0464163833e0dfc2b184fb09ee251449d85fb0d4105860d1819f00f604dc4198895033a0da41a8817502e60d341a5826b123624bc483862f1282228421a8a1f005a1da4481407b84e615b41c4807b0baa29fa03dc1a104e6233c0ee8a81097e0b8c159819f127e068c438819d132a064c1bf856302ee1bf434f86a102c6058403d4163833a26540cf8351056a09aa03dc07b086a09ec0b1877880f709ec03d417784f60b8c19582ff00f705e40bb836f00fe01ea17fc32b0a0a10d413d84bf05c61de42a88175045601ea0eec2b304e60684467819f127e068c438819d132a05ec2b4838503260dfc2b1832303ba0b7c16a82db1396298c52685950c5e29fc13584350a5e0bfc35086550b321bf430b8a730a0a12f44a642ff8342233c0cf893f033a26540c985eb0c06180453e86fd09fe12e443242b384e606744ca817b033e0dfc2b186bb0d7a2b3413586fd0cd20daa0eec27308020c8c15981a1119e067c49f81a310e206744ca817b03260dfc2b1838906de3b8c595807f06823c943a88a7306ce272c01680e714fa0bfc35086fd0b26141420181dd14fe069421a85af01b227fc034824286cf09cc200832305660d9a200c19d132a067c1a8834b04d618bc5314323833e09cc49f819d132a0dfc2b183230656293435586fc86cf0684467819f127e068c438819306de0d042cc8a72868301fc3f342ff8bd617fc37e85050d1d0ace0d1887104ee09ec4e5859514fd09ce0bd81a3033a064c0cf861904e604d418f884f0566151c2a68549097212cc25e84bf135a26bc4d189b305fe0c74135834106ce220c13b827b12d6165c4d84367833a0b7c2cc896a868315a41c2819d102a201c35686170caa17ac2ff8608863b156c1bb862d0d6d0bfe0ce819f06820d1c4c3862f04d50ace0ce8273026a068c427831f0c320e140c9819f06fe0bfc4b5802d04ee0b7c159826b120e26c43608435063a0d044c3862f1366057c06c80e50e02260c76a87510c9210042f585a4863b0b7c13b802d06de01fc34442b38c320b7c0d1819d026a213c13b802d063e064c2b683890d760d1c1b7815f00fe036421a82b285ff067413981350346213c30c817b0326067c1bf8563063a0bfc1b382d505c60b6c4c389b3130616544d884350c5e09ac32286170c6226bc29386ad10261b9444c86ab8c021a82322c19d033e04d4317826b0346213c21a831f0ad2064c3228ad1113226d433e85eb18521a3c40188050fa61b943558a208c5f156c1bb862f0d6d0bfe1398135033a067c17f834306820d1c4bd898704d61da60e689490ab60e241bb876892930dfc2b1869f0fe70ad435047698d6e1ad413085df0b521a0217fc273026a068c0ce884f0ada0e2417f827b05650bfe1398135063a068c0ce884f063e18640c9836f00fe1f9c4d182ff0b3226ca304c68f13690bfe1398135033a1fcc4c186190346213c0c9831d063e0dbc03f87e71346165c4d8876f0ed2220c403837f0ac60bfc35086091267039c4d647f384e6039430c42ff84e60c7c09a817b033a067c1bf8389113226d4201868f0bde16bc4c18793035e08ec0fc82fe8fcf00bc219868982be036218ec19d0d821afc4d8859513650ace2ea89b084e718640cf837f0ac609cc4ae86a1056618042ff892901d22542159c19f04e6257430c895b05c612fc0cf895b0d7e158c1bf869f0d4217642f5819d11f20d140d1883d032615b41c485790c9217543f9895904f6220c18e831b122624a415a86830b520aca15ac55b06ee19a40a786b684e706740cf88f9068a068c41e86190ada0c8415a895b05c612fc34482730d0a19f425f82e30d7a156c0c9837711061fcc32386170d6d1a260cf819d02f6156c1bb8c170fce) (ReplayFast.packedGroup 6 0x17362e68d008b9f103406745cd8442343a2e5c46d1a250cc61be832f066209ae02d857107ee09ac04f45af87ee0fec1fe84d50add165e26a85968b5b0fdc2d2c72907f5165e1fe83f88b231e7c228456b8b561c7a194c4cd0651059e02b81668ab306642e5454d884a1dc228cc5e9115514162c086f689f70f2c38d44f780b615aa26dc71903a9077e12981de864b018419244658bba21aa087c2e9021d100e2d385588803017c31243e580be16421efc57d0d890e561888664871b018c78f43218b560c8208ac35d02290e06030832686cb0d9450e436b80c61a9a1b4c4c507290d9e17b8380869b16ac502404989a201221a5c5e9053d0d062f4829c8657146434943238bba3932190c06707f10c7619e83018a221a7a16dc2c705b60bfe512829a85b70b1c14d829f05ab0cb415642b58afe11fa159c5e305960a6a139c5dd0c2509ae21e80e10416037a0eec4a7077505e67398709000105de09a892882e706740d0811882c3016c1fc415781d22dda07bc66714d503a62c48b92811b161c5bb407f8bc2127c230407b833e07740d1807f043a06740ab807b170e05845bd822102ee2dca03fc16106fe0e2407b823b00fe01ec0ce819f02ae068c2b1808d0d3e2e5c074817302f2197432c887482f321cc32f888e81d301ec0ce819f02ae2e5c2b1837f0d3e01fc5c381a310e2222432d868711162e3c2ee85810556136c317860e811b023407440f783ba01a403f807b033a067c0ab80f70346215442d882f0a4605e427e831f02ca195c39387a909bd07760ce819f02ae01ec03f816107120dfc11f8b8716f62bfc11181a310aa216c0bc8657105e0c7c27e80f70a460d140c9c4df0f5e05ee3b5830082f3068c1bf85630d3e2e5c32e885c80ff01ec0ce819f02ae05845c3807f07fa05ec02d817915fe2b5c1ff82dd16fd05ee1fe81a3033e0dfc2b1838906ee0fe41fa85a70d3e2e5c3b1882116f62e1c0d1819f06fe0e2457f823f00da088c29489130cb2245a0bcc05b00c22bfc0648b2880ff06740cf815700f62e1c0b08b7b034601fc10e822104462dcc57f8177801a016c04a407f80f606740cf815702c20e241bf807f047e05dc0408b7b01ee05ec1938b2880ff05dc0ce819f02ae01ec0b08b7b01ee15b42b181dd081e01fc0bc819304021d640d0826b1165064e0d088b300160e7c56b802f13f501fe5bd81a11172064c03f81ff0eb209cc005839f15ae00bc5034273834222e4135c26b15ae008c36b426b834606841e8419383262dea0eec1a3033a016c1928193965205ee05280a31d3105e607b8523068a06740cf815700f62e1c0b08b7b02f22ca40bf87350f5605ec74a807f80c2068c0ce807e82f713ec32e84de82f301ec0ce819f02ae05845bd8aff01ee148c5c380a5019a07fc3ac87550f421f042dc865d02f2169c5cb4179833a067c0ab8b97158e0e140c9837f07120ddc34284fb0d02137c2ec85e50bbe1ea45c78b8517261b2c2328489089d05de03d819d033e055c0b080f7158e064c1bf8389034205d457f823f121e22d450489fd09fa148c1a2831f02ee195c1f284df16521ebc3d580cb019a220c092877682ef0dfc2b1869f172e197450641758346067c1bf8389013e08ec02d875682e7156c1bb86b482c715e4325859a82c303dc0ce819f02ae01ec5c3837f0ada158c1c48377111a019c2d586c907f208741fe85d5171605843508b8f02c605cc30b85df172e1d8c34385b90f8a1efc0ba85bb150e197c55b41758d0e064c0cf81a112ca2b0455d88e509fa173c29185cb01ce17d20b9c19d033e055c03d814c82c706740cf815700f62e1c3408b970d0e16e43e487490aee15f477e8b7282c32e2c2d580bb0bae04762c28b9281ef047407b808d8ab60ddc35b85a70bbe0dfc2b1808c823b03a407bc07b033a067c0ab855b06ee2e5c07b86b5023a197432d89b6823b24644ca40f7833a067c0ab807b172e158c1bf869f0ab60ddc4da899b0cbe1ad44df40e986fe158c0b040d180aa0e3a03fc245017d01ee068819f00f601fc09d81a3033a04e4415890711f610d413d86c1034222440bd8569070a0dfc2b180e90d4223fc27d832101ee09ac33e8347182e30842d685bf11e223cc08e84b3097a12fc47b88ef11fa19542c6862b1d6904760ce81a1033e22442b481930d961de440482d505c61ab447588fd0c2e2b4207bc56306fe1a842ad83770d6e1ad42ef85a70d0103a6068819f00f601fc09d81a3033a04e4415890711f610d413d86c1034222440bd81930bd603a447f84fb06421a3c40286e5097212cc25f88f511ee23f4301831d11d209ac16d838c81d3158c1bf869f01a2067c03d807f0276067409c890711f605840cf819d0ac60dfc34f85d9034620ac21a81a11122156c0c983770d6e19a430b85770bf617f447a88fd09ee172a068c07b00fe04ec0cf819d02720684448855b06fe158c1bb851d0a4223dc13586b70d6a18cc2d385770d021a84302860711ea03a4474407f834606742b6838901ee211c03f84350baa265a03fc56d0712175403d889500fe228425f8193033a067c07b88ed09fa0474068826b0a421b943eb81a3108e265c2dd8a2081a301ec44a807f114206740cf80f711da13f42ad819306ee034435b86170b95034603d819d01ee225428e8993033a067c476855b06fe158c1bb86b70d6a)) (q (ReplayFast.packedGroup 6 0x88444a43f78f9213a427183f6912b006c448c24d1d31050e39181428f930fec3e483f88b4b0e042d2488f883a0e04463488b8db622263d187870ee11e5e2c28d6e88271e5c2094763890e3c2a1afc63d06be1d8a403c3ff100d220e1ea84970775201e113894e8b4b280c20e85a48e3311b455c43658ae615c41b246838af6201a1b2c7191d620d9434148758afa21d243fc5791bf521e62bc8e1c90eb15e46e348738af23572438c22304011bd637a807890d7087c7314865854621920c6c541031921961138e6290bb15e46c8485b8af238e242ac3ff044e01e23b9c26d0ee5213e10f8efc908f0ffc55c433b867608623ecc8d903b61d4c3ec483f9bb2089c65545978f0e165c43d48338df202ba417c24508221bea3fbc2210fed20863ac8a60900f15e471648058d0e3a4a308c57104b61844430480388ce21fa3f9c2a308d603bc43c8bec8ed711a41cc42f185fa3af2168c24b03fd09ae1b0818c8133130423e4095812a026428b8ef480a3014417882d107221dac19a833706fe0df40bb85730c66126c203826a8f973c5c3d0877197320e62168c2d1144a172c156837106fa1dc43f9826515c20eea168cb2d144a339c2c28ceb055a0b44164837106fa09940ea466589420eea178c2f100a119163e28cfa8c070dfc1c282ac87ef016c20380cf082a0fda178c66500b60bc22e6c4870c11168e2c485871a410bc62e6857305e2168c1b9837b070a0bbc172829f0c060eec1de88c902360f5420d819102ce139406746038ae20c5c1dd83bd11920f5420d87c90c8a033a2d1c609055a0df41bf8337066a0eec1de88c907aa03843e4809e85e30a842b887cb0fce0ab41c182ed05e2172c2b8865d04ce180c2d1471b862e0a7a2e6c65d0e36121c15085cb0fe60ab41c182ed05e217342d1c57107360e641fe83bf0b460fda3f9c48705420df419b833504d60ff41cd85cd8f0e1e0c3a48e7b035a113c2e647e78ae615c4185829f06b6086a3e5c303066a086238dc7710ae615c4156838305da0bc4172829f06260c4438d83fb07ee14c428484f28f93106c20347c58b0a33da3e0c33504751ede0cf81a301290b4602d85730ae20b44364829f04360b0401d4793862608623b8c335065a1b22168c30b05a11dae51282ac8cc71a1c33145cf86b600ea028c5cf00a10d8e1b1863a8b9f172c317857100b60cc43b4840702c20fdc2708415019d101e20385ce8ed3106c50a475183de074a2e5c4690b951d161a9874482ef15cc3a8413b8ed204ec4748139130504ee09d81768ed32494526813712f91d4624a8a1708b915861fd88bd0ac11d161aa81d48e53157c2b284848e3f1e1c1cc47198a6e062a37ec2e9025918ce22e871908c10b4602c82d085b70d840c840518c6601441c886fd05b51c6e1da85a39546168a38cc50709090cc624a83d507750b6e02d83910ae60d0416d829b056e00141a982af000e0cc420382090e32159c50b84848e33121c24d8495019e100e5938a4515a50cc602d857107ee0e8c201833108360c5c38c856905a11c660b0841509c2033c5a5858516811c0668f85851a491bf62b9849f07760ef42c683d50c7a18e4167876300b6100c20684ed090a116237bcceb0d8b1614673461f855e073a301c2170f0e087478d46018a161a62168c30305a2094c04d42d18606085c117809a80a318cc30080511a260e4424082a31a22161468a82d103da1aac6688c390252048446146018c062d1c68f85851a4a07b42b982c9053207540e9835504fe1804786460380a2180c15186c50f0e1e0c3a48e7b0f7e06ac2fb81d703a615cc16d82c919aa187c22746c580b615c41cd839907fa0efc0b083f709aa10545c487470fc206ac2fb81d70c82074478a85a28c07016c2b886030f0e1e0c3878e7b08a2113c26a848707f20fec45e83bb0c12103420d83d5019e2b4c35ec121054603ba301c57107360ff40b084d508a21aac3cc8709054603bc301812118751aae30486a787b209040f7841503a2074c78a83690b450146673858519d60b440288ce485a307741688a9680a315c402d8ce70b0a33ac0f68ccd0d4e121c0458957152a0ff400b83f718620ed402846a78ae60eec2c682c90c79165e2cb839a8d27163431e468f85920a6a319c63308da1a2e33e8cf88d131624690467d8b0e347a319c6330ccb19f42c38b410b121994690467d99ee2cbc2c28cfb0ccb127c3328407081a159c4ba84e707c23bcc0674665893e016c2b9857102c20fdc20184e109ce1054067864d0c7225dc31e465d8cba3382322c4e302c112661ea8499077518ce32286650c66161c688463380b615cc2b885890b0e34845a08d1f1a3218cc1fc83fb117a0ff4206841b0736033c3c384970c9a1d2430486390c7a30f41af8a910d6a3b6c11083131a0918ce68c84d50c661142332c6450cbb161c673464599c233dc322865b8b0a33ea322c6450566333a322ccf300b633e41c885710c8a196450b847a8cb3141c28783f88c8b33d43228609186603cc2b982a30242230c1c3812905d218f2322c487089e18ce3cc8e6b0c060e6a317c46d168d11363e5844c8c4b087441f46198a0e033a303c7870c0d18261ec83ba8c0f3b1c1cc46058f3e2862241c31105391206241855d0901180e151873f0f6e3bf42d98e928c030c0c04d45fd8d0e16e22ecc7bf0e89) (ReplayFast.packedGroup 6 0x6740d0862107120ddc1d3825f0ad20e140d1819f06fe158c0d08831134e0f44004800708fa08e4561844d17b22cec5888ba50492087c4ed88af01ce2422226c5630ad211f426a844d003a2ada226c38906fe08e40d1819f16662bdc5968b37004a087c560844c95870e241bf82390ac615a423e81a3033e2ef45da8b0717722e6c234821f12ae2b06488806d10b1269e1d389a71582007400c8ad295830e9c4d38857156e162460549a789aa2ef45978a971e1520c642b8f3b07120dfc11f838906ee0e9c12f8831165e2c1c4d383ef0009269e38383e9000920c62c48ac08e0f068c0ce819f10621c1c4d389d700d6247a4d3c0a50152269a560c3a71792161c60e4abd8346067c3db8081012d2aee0ec8e64956f13547854ab389aa0552495c3cf05ad245e0328152918b24ac07388c491e70f3c0ee47858f0a245a42bc19d03422482418c1a3033a215c479883100e2210c05688509063068c0ce819f106202b441548f3833a067c03780a700da239a42bc85700da23ca42bc1a3033e215c038883895630b2475c41cf83ca073a490c2cb022d23ce0ce819f124202944794aad8dae262400a8b269543007400d8b5695333bf42368f1907351fa654c83910ada158c3f48aa115530dfc1c48242954f0e045964aa19532019c7a04a9f86262bca54cc37f0712020411f4a97802a007456d4a8f84022cca545ce9712fd01360d181a1009902060408f40950f135417c807a950b178c14d4a838a1e11fa540c57b0b4129fe29c84a884e70aac2c08272947f17a41ab8a3e94fb29cc0964a79859229d60e9827f03a929ce26384cd08b929b62608511019d0d761ad835506e60dc415685dd053d062e1ae811b0315299629586bb04f616fc7694307860e153a27cc4f90eee1eac26f49e18b7e17444f086ae94c71ba40e8428d88920a32530c05904660852282c5dd0556141252fc01d0dad2976289847e83eb15f40fa447388e628da2e7c2e50f26173c7534a5b8bba0a7252bc5d316e9294e2d580670616096410d49bd802226f2527c5e908bd158632c8560949b019c2d5821694970aac2c081b8948f128c165811e92ff0d2c4bf83408677018c19d81529487290c6f1846b1bd1290e23684691be5290625484c3077128fe1ae829e831b08c415482190aea0a7205fc0bf031a030a51ec5e9053528ee2f1829e8dd70c440318214851b0a3406f45058a0a0a7201bc6eb03b228f401b4a378bb6117a51ac35b0506026a2b0c4c10ac128be28384c10a62033a515c3bf0b4128a617282eb0c1d1e2e1d883af09821e2a50fc3d31cbe166a50ec40b075d285e707824f1ba9285626c814290bf3aac42f4a118542085c14d8245055e072a3e7c21f1041165e233859681df048438680ee8bfb0ffc2fe408f811e1f3a48dc057123525362bc894c935b00344d647c980b61f2207dc57901f51a3e2f0868e8f2716a43c943d180160f42459c065116528362c38c3c941305bc0a949518af22542503c16f02b528161258d1e940711a42cb49ff8db61e8c4e84929848a24a24fec4d5028527ee1ec85a08c2311147414401880218424e6c6a7139923fe2be88fe93a311a422749cd848218241ec81ef0a72168426284a8939709040f781d10ea2107457c49c98b4e2a6a4e2c58518c9270e2c38c808ffb01643fe49bf8b0e392a0fac1f5001206f24a6c24107b22532308c05f0c21165e3d18596936f161c6f049b58b0e36a24d9c3bf142526c620e83b88b4b01842d240fb8bae03ea459c5a7116526be36b87f6935b06f40df81e1046926962d089a3851617524d0c4f306411d6e352875a933f370c2c28dbe933716244ccc5871b99265e2c28e04932b093474549939d9639f24c7c589131d264620d83bc931f161c72240b382e202ca085c0170242042a4c6cbb51317161c5ee46138bae184a4c3c8e91b3d261623388888ee3119c3b849838b0e39024bec01518d5200e26c880292f7192c156497793121fda4b5c53b0d69259e4b385870b1238824b3cddb128316146ef490788d211444a0839a91fb23f44838d968c27192c309860f0a2211f24b2c5871c29257620e83bc821b006c0b8810d0da919461ea86510b35256e2c38e1e92b3161c7104143803605c40a186d492a315d43258ed90cd2183a1afc35f0c71253632581630b420a2c55149498b0a369a086c713021925162c28cea9287178c756494189aa23ba49fc5851b6124f600b86da83c71a440f1493b8bae184a48ec41d08d2247249cc469108d184e3258612926f286458e87a2925f08cc0df49298b52086a492c5851be90c7632581bf0c260c74307491b880e033c48cc4e507e9244e2c28dc2921f161c6cf490d8b4e3a1a3bdc5e71d5d078e3bd8eff03c63d340e981bd04fa0d6c512809a920f16246bd4903883a090247fcb7503ca06f44e881ba91fb161c2c28d7e91f7289401d48f786b21ada1fbc5a707ed116632c845891eb00744234821803a2082477c3fd064123b600e86da91d7161c6d748e98b0e36fa472c3bf08c60e6246cc12111b22a92470c22103fd0f5e09080ee809f0734027804b07ae1bf246cc70b01dd233e17c80929173129420fc41f077922d62348888916713c41fc46a78c1215e435348ab8af2346a37ac2270de9228600b8c308deb0ffc0af86f50735226600d84691115208636b882089d3))))) (q (q (q (ReplayFast.packedGroup 6 0x6bc009804d03460a5412f815f10b22d4c1b58b5b04462d8214ac04d0346067c41d825f802611ac2368b5f16ba159c1da82d6835f20e441180e71109013600980c915aa17ac2b481a30ac6068402683d1090905e60098178814706740cf825e809b004c0648ad5034606841e8801301922b542f5838500460dfc15686911542067c5ae846d009a1b6c3c3839b00da01bc488404d802611b42f5838500460dfc15686911542068c0d081af00a60efc04440238026008c5ae804d01462bec0abc3ff16c1028e011804d07fa004c14a8b5d0346067c02d809f01d2025c10e8b5515aa0a8c77e8a230e8d013614a801300462d742f585690ac60684242815706a20e6c3f487870e92013457d805b0f6e03a40038b5515aa0a8c5f6802d1185013600982950bd615a42b18023090a055c1c08b27033a032436d8aa1014601343614351833e0684528877d12950a56009802308da2d7209bc7e90f6d03a60068abc8047004c07e8013026e2d7c07f802305462d541a08a3d137a160c00881bf01d20be415781d7043a2bec14a8b53064f057c00986d70002024c3a786ef00e6032405286c303962d5a011c0ff0046118c00980e915f60a540bcc17916a50a560098afb026e2d7c1a082f906fe0e241b58b5b03022d542c18011047e06fa0c0c84f043e2b12074c19f03460e92011c013026e2d7c074802281ff004c0d181a1002a0f4456a40e98bd6067c1a08a3d0ace293c1b480e901fe17c407585f312c503fe0cf81a101fe17b446240e986fe158c339869c8047004c14a81a1118606744c080e902ae04dc5af85eb0bd20d0451e8567149e0e2c1b48a5914aa14bc1a882e3097e060439b8145024e008c01680010e7e2fb45aa858313521f9214ac013026e2d7c2f5819f0ac606841518b55068228f42b38a4f06d20a5419380e511ba0de62f788de864f254c2f78954852b19cc28c40e9802603a212fc4ef02e701940aa4137802617ac2b48563089611ac23f813701d3055c07480130346067c06483a515f5055e0d1819f034221a441d80e5104904de00980fd87022c9a074ca8915a900a675383130bce00a41c085a906fe158c1bc816b0d4203a43a581d281d30e241bb8266805300a41dd404d8546260201bca9702861b5c5bb8ad716e61d1c548403380262dfc59b814316b900a62d48a9b0ac60dfc01485730d42004c2b4855b062601ec33d84ed095218dc14f4029802615a42ad87eb110212a2013c5e706260a7a009c027005200cc00e801301fa00dc0744013805200cc00e802700260efc12f800300be013456940fd84be0dac2ad856301fa13cc03d819d0342045c14a813700260efc026800704be16ac22b83f8826f00cc014801d004e03a61938ad2806706740d089210052009c019886f006f097c00983bf009a000c4658792806705cc243825f06d600cc5c98c290db61e8c22980fd181500ce2c48029874e215c3bf8bc8804f004c0d181a1004200cc014802b004e0e3c40d4033874e097c1b5803716ee03a407e803281d3004c1c483a7070a008407481f70b8600dc5cd813701ca399209bc0130b860e9c12f836b16ee156c0ce85630342226c09b8135115a22a418980fd09e503a61d3825f06d600dc01080130346067c4808b070d520e3c2e14037806e097c1b58013077e077407440378042004c1df819d034203f40ee8119090e00cc1c785c3006e00bc0ab889a8b87068c0cf81a1105a00bc449438f833a068408b80fd074e097c1b5855b070a158c1c481f70afa1dec279807b052a3ab201bc0fd006606740d081170232121c00983bf03ba00841d3825f06d6156c1c281a30ac60e2401b8157108207dc2be877b09e601ec14780e51089055e09b85891e16302a01bca33006900ce009825f06d6156c0d1819d033e158c0d080310066205c40c8137026a209c2e1881e80271fbc1d3825f06d606740d080fd0232121c009838116762ca45978e5d00321e8c785845309aa2d3c189807a8027215c1d3825f06d6055c0098857074e18843f78015033a068408c825f0346067c064815f106a00041da86ef00ea0ff423c401384be01640d1819f12021fbc1d38857000a003c0098bc917f62eb400c80368027097c02c81a1033a0464034800500260ed41c7800f090e03f40d1819f12021fbc1d3879f0b122ee23cfc831174a2e6c234844f00321e7a418c831004a11a400a8bbd006f00dc000483187321e1c3c18e7b089e39745de47ef90621fbc0b98007001e121c56f80fd14722b8a418c25f034606741bf8389034203f408c848710620e044d389db07a2002441e824384861b2241ec3a704be0dac2ad856305f20c4c279883d177a2fac00e88ef155520f612f836b107a28e45bf483d84be0dac1d381a3033e2a7c26c88c11e16028c00e883d0d522c1a54fcbff147311a450949db874e097c1b58ad715c62a5c78584d509b22a7c03d49a78342067408c848701fa068c59d8ad307a22cdc0128a1290630d2412f47ef9d92097a3bfc58517851896058862500e5025e0d1819f000e025a310ca39160d097e12f807b0ab606741bf856306ee068442b8117052a1dfc03283170b4e18823bfc25f00f60ddc1bf819d033e055418b85a70342045c14a88570ab6158c310c6b702d61fba12fc1a3033a0e241bb83a704be01843bf444d8daa1c8c73e425f81fa) (q (ReplayFast.packedGroup 6 0x158c1bb81ae811b05342ad856306ee080c5bd832109e61ad45c5808d0207040c08e4203829a02b4011837f06ee080c18b8b3313fa01ea101c0ad0ab6158c19084d509e6008c0a1855b06ee1ad45a08203165e007c2264203820607362c28b4a836b05345ea836b015a0c8426a83810065055e0d1819d033e25c4473806d10850536011814d015a0e0459b801b1d1609345f9414d815a008c0ab81b5029a0e040ab81f907120ddc132806903f20dfc1c4823f167a088c1ff89d6836b006c7454157848a0e040a6855b06ee1ad40ab824d04962d3c59781d505922d2c3528b7500d207e40d1819f06fe0e2411c8b2d0a52087c5074157848a07e41c48b4104922f0c0e881d702ae272c57441578046006c0648157006b048401a41578046006c519414d815a05340ab817987022bda0abc1f90046068c0cf809f00b6087409b838115a639b4547414d8046006c05681a3033e03f404f8141843a3af207ec02300361b5c3ac8203049a2c5a056c2f9012e028c17c807b01fa000c1a4805b09aa008c07f806107de02b45bd8b0902022cca056c2f9012e0d0403d84d5004602b417e8b23169e04060af813e815b0a840118aff1652006c0568b7305562e3c38c83ff170d02b61bf8389034a087c11c81ad0e0e1d0c12280ac81ff2dfc5ff82fd17a903f617c8097068217a4009838506fe0ddc07e85ab08f21b2407f897f000a3ce40a782ac81ff1b2410e834d033a067c0a9801306960abc1a082a10bd201ec0118569034606841f281cd000a3ce40ab8487076a014c201801b021a398c5b940fd85f2067c04b834103460e2407f82f9012e0d2c0ce819f02a603f408082c9028205320abc5e90ace18cc1de860b07da15da0a0c2f900f61354011814105fa2c8c0af813f07022d3a0a0c0231612057c1c08b33027f006c0b8813e82032ed45bb82fd179d03f617c809701fa0d040d1819f071203fe04f80e90f8103f6011801f05f206740cf809702a6004c000870906ee07044bf8341054203f45cb8b231ce6118c24f856681fb262c17e8100812f01ec2ad819d033e158c48b84f280eb1b6c2cb404d90be1b42011c013028201d40088023139e2c9a011c013012e0504026817916be01d4008802316d215fc15581bf043a0a6c157829d05f21c940eb81a502ae118c57d819d033e03fc36a83271cf62d4c2288065156501d60a0801300462da42bf8b55121a025c0a0804d02f201d41fe80130ab60dfc2b1837716e203f40d7c4f300f60c8418b40fd8026025c0a0804d02f22d7c0ab846315f606740cf806502aa0dac26a8b5b08a2087c78480fc82af004c0118b690afe2bec03a83fd03460dfc1c481a10fca24340ab806d00e2057c5a9836b04722074073885882f3004c0118b690afe2bec03a83fd08ea028c13887e516a6057c0abc01316aa2bec03a819f06fe15b42b183891d5a2d6c11c85d5043e2d8434f8784828301d4009809715f6055c5ae404d80262d940118b690bae013204bc07507fa004c0118b690346067c02d8097013e2b5410e8381155a1d642bc89c90bba2dc47568b5b01fb004c0ce819f04021b3417c815316a502063ac87c712de16f42db407580ea03f41bf801301020e242d5823f15f60ddc03083f107d62c9c132870681fb004c03a8b6101022bec2d58b5b04460dfc1c4823f0b4e2d941bb855b0d6a15b42ea819d033e03f41f3807b02aa0c5a07eca0b0b76283a03ac01316ca004c1c08b2701022bec03a8245049a093c5ad8b5700ce085c10e8aa9034a253c3614079843e07fa03ac01301022bec5b080790eb225bc5ad8075069101e60098381164e008c5b485790dae00545508ad50aee08942ed89cc80eb004c07e801300ea2b540058b5d00122d541b58b53028201e42348b5e80f3004c03a8ad500122d540058b5d06d62d4c0a0846301020dfc1c4807905f2090a0a0c01301022bec37a8b6080f3004c03a8ad501022bec1b58b5302be008c5b485dd00122d5422f84d502821c743778079044e2d8203ac0150026020457d80c90b56019c0ce819f02f22d7c4a780010d9e087437786f9042e01d4122815f01622d4c2088155077a13543b141798026020457d802316d2068c0cf856d0ac6028c2ed8b531d5a057c2bf840f106d0206009802316d2068c0cf83a500b62d74040813715aa0e045938015157211a42bc8b5f0bb63ab209bc007026e025a040c01316b6067c0d183a500b62af41c08b27000e2b545ae838906ee06845b28265049a06bc10e808103fe22fc0bc891e835f004c0cf81a3074a016c55e8381164e2d6c5b2824d07120ddc132800715aa2d740748b5503422d8411081ff115e24240bcc75901ca039c511404d8b0a2db2011c013009a2bec2f5802302f2016c55e4179870a0dfc49a404d8026013407e40ad9cb207fa055c3bf0fa1013602680230bd6004c1c2837f055a02ac231846b08da2d7c5ae80a301fe1f945a983fd02be3acc03a40ab8bd6008c0d7804d01420a842b481a3033a158c1c4837701560dac051847f109a02b413288628157004c0d1819d033e2d4c0bc815f015620aa0d7c023054206bc23181b50bd6158c2b4848501fe00441a78178836b008c2f58602835f008c2f5838506fe0ab401181af036a087402680130346067c1a78b5302be20ec039846d0de22d7407f86d0835f01340d1819f0342) (ReplayFast.packedGroup 6 0x3f6009840681db004c23b40e9802608d2068c01304a9033e00986e88163004c36340af802613ea056c013118d02a600984da8077004c01d40a3802606da04dc01302d1025e00981b08123004c77d408d8026052203dc013019d01c6009809a80df004c1de8533119211740bb861880670b2c51d402980ba061c7754025800e3b92011c1830ec2046417481308027004c032802509aa008a012c11d0025008e01184870051008e03d8013014600940d1802303420f441c08033011a01c4090806e811b004c0518025033e068c1d2838506fe0e241bb8f0b162101be00980a30702068401281a307a200cc03780c9004a068c1c081a107a200cc009882709e23c2c00980a3012e0be40d081a3004a0e041e8803317b2050440e8223180501ee1b5801280e33c2c571406f9e162cea016c00b139d004e2ad80130ad200b403784a9005101be012837f06ee01c4037808d062e01ec1f6867e811b16ac03740718bd200942768a4f08ea29ac1c28569005a1954012856d071215c42ea8e7880df17a45358024806f178c535402d805a178c01285a714d500b62f1837f06ee00b401b80971d5a0c5a01bc02d06fe0ddc01b807b062e01ec0128a4f08ea01bc4ba856d07123a5c10682130baa01c414786310fb600941c283891cb501c62f18025070a0dfc14d8635055901be1c2837f05921a3c74b82ad0422073a01bc02d0bc60dfc1bb803705923ab438d4037805a178c7568377005a0dfc18b802500260ddc545849f07da3a72016c57b004900a65388025804a0194014802d07fa06740cf815507c200dc09b80d1006602b45554025870200a401683fd0ada158c207805b026e00cc55c8463004a1c642348b8f170615e42ed89a9146d009601685630ada00a4207805b026e0e0401983fd15561b3c3888ab900de0efc1c0802d004604840388171004a18ba038c3bf00462df4084402588c60e040148025146e0f841dc406f80520ff4016856d0ac6103c02d8137070200cc55c84630d9e1c440118ad30e3211a40b8806f15d62b8c07385db0212121c22e406b82422a9438580ec809716ac0b540378ac615b4207802880670234011402d805a008c00d80b0805b00cc26a819d033e05cc5bf802d082200cc26a807b06fe0ddc44683170b4e0fec02d806100e22c32016c037070200b201bc03309aa06740cf8172805b2cdc01680e9161900b602d803309aa06740cf8381005a05545bf402d8d9e1c443688e591d56000439f80290066135403d82f90046068c0cf81a1166e1bec0b88245015e00dc10e809104022f544808ba30352075c016804b15bd00b60eb8023152200b45dc861f020d00de0148bef00b6008c0ce81a10f6e00340038ba315be0484452889d07c6088410b8bd4806702c40358beb0142028c07e80a9161a068c0cf8901174602a4586805b006e1edc10e806b17d6028c011801b014200cc73182f905420d0201bc06b17d6028c5bf802302e202a4586802900b6006c050819d03420244006800715be048445386d100660f9c1f08e5905f2086401b40a980d602a45f540fd80660be407f84ed00f502a60518b7f070201c2035c0290896008c035806500c20fa45bf8b3702e203f2035c38101522cdc074802900d604760ce819f02a901c60388b368207087c4a740a981522c3207ec19f033a23e40d088a70ad2158c23e893281530e0405485690ab606742b6816700f60be401940a980520f8405480d1166d02a6014806b87c2008c00d8f0b090e0ef201bcba317de068c0ce837f07122f5411d822103fe25cc05488428053008c01b802900d608741c08b37003603f4586805b0eae2e8c36b87471dfa27245fb40fd80520e0459b8037116603a60388b7e80d700a401b88b316fe008c035817101630e0459b407182be01ba035c0290346067c04f806b161901be011801b0daa1c8c0384029805203f41c4837f01d201a4011806f02e208fc035406f81fa03a401b88b300de09c423180230036211c5c3406f805200dc4598b7b004603f400d80e9070a0dfc1c48377170a1b6c3d189d10046006c36786f9090e0eec1de8b8b077e10441268895155601bc05840fd80520e241bb838104ca2d042c38b2f03aa0b240e64029806e019c01440e9806e22cc011810315fe03f4190806708f20e0426a841101d22bda07ec1791612008c1c2837f07120ddc58e87a301fa1354276887b162103f603d82f901f9040e01b817500b600a2074c1430df60be4494406b80d6055a056c3bf077101c60b8813d150e04fa035c1a3033a067c03888f100d6212a038c1a3033a067c038806f1055023600b801b15a500de081814d036a023401b8133004603a419084d5015a050c0bc4103829a06d404680370266008c074832109aa019c08e85e9015a068c0cf809f120204dc0a18aa70206005c1c08ad282070874731800105421cfc14e81a9040a075c27b8ad31522074459740e9823a008c0d1819f06fe0ddc5848317013e016c0748137068208745cf8add0542005c7314037829a02b40ce819f035e02340da814d015a008c2ad81a3033e0ddc08e8aff16f6112c04f8059120204dc190821d09aa0e0415886b51716040c01b408d829a02b40ce819f011a06be1b580a300ca055426a8be717b2008c1bb8bdd07422f8c4c682c907023c340ea408d8702023208ec55b06fe))) (q (q (ReplayFast.packedGroup 6 0xcfc19e890b032e0df42f585ff08ea27d420786bf097e27a432487f10dca10b41584055808a11f41ce82dc804b011403d8339067a0954458806900aa008402380db13820b7c012833d06720c6419f890b01ce27b419989e506e2010c0b287270e561ccc3d48145010e25b429e818913de03cc2598126810f146c19e8333067227941a2817d01f209844f74055808a0ce419e833f06660dec18c837d01c20154050807b1216001473a8087083e27a429e853109360bdc09d847d0e6a3a8c13642f78a36279429e853112da04ec174c34502fd09561bd84d104a9011619f833d0672242c19989e506f60c642ae85150a22142c4f489f1027209b439686e300890b8e35a89f6808b03940988049004201144e0885300da10bc13b80d884db059403680e510a609560228130807301f419e833901aa02e44f5833313ca0d1419f890b026a065c18c87350e763a8c409816504da09544f382e100f6145428889e913da01b401c885285c3132426880e484ab01f419e8339067e242c37380d50d7e065c1be84bb0247154421882b080fb0cf419c80d5017227ac19989e5068a0cfc485813506fa13d42a484ff0a0613f44f689e913e214cc0b3807b13de133426488b113ce03e4171817d0e6e051412a8021005e214c071808700fa001206ac33d06660ce44f28345067e242c09a83710aae035428184fd13d227c42218441086e214c4f989eb014e05fc39c87d3144216fc4fb80eb8cd61ad206ac421067a0ccc19c89e5067e242c09a86bf032e0dec34280d502461ccc36584bb096212fc4f389ef116210fc04580eb13d1048e4f28345026a05fc0be801b0842035423186bf032a1b5c45887e1097e048c0cc87f10bf2192206ac6bf032e27b425b85510dce065407240b981720352130c33d06660ce44f2833f121604d40b3817913e214ec082c9f70cbe137a05cc339067a02e44f7833f121613fc08284c113d9035619c833d017227bc19989e5068a0cfc48581350d7e065c1bd826113da039425b808b032a03cc01c80d510a5098619c833d017227bc19989e5068a0cfc48581350d7e0dec18c851102ce13040bc89f10a7627dc17084bf1162022c079849d04c10b8619e83330672279432f8345067e242c09a831906fa0ba417086ae81730cf4199833913ca0d1419f890b026a1afc0cb837b06320df425882f70e6a1ccc3738ea3064205942a686cb00d2279c214842310a627a407180b90a2a1c5a190c37d06f60ce419e833f12160ccc4f28135068a0bdc39b87a709620dc427f84fd13da27c40828555099a22c407c84930c2e186c4fb866b0d65041619e8339067e242c27e89f109ea041403d42f789621afc0cb817f02fa028405380f301f2214c45880e1004201144f38425078e18543da84ff1d2227b2174c197101a204c751873b0dca05940bf842900d2028417b4105867a0ccc19c89e5068a0cfc48581350a6214d44f789f70c360ba435888130e7605f4079810501f2278c37e88b085d30cf419c837d05c316fc158c5d513e509b628d853f0a6614e44fb89f113de197c30d86ac84c305f439a8ea30e661afc0cb816508fa098436584bb097e279c458839d026227a4022806d10a50986212842313ce0e744f4418f8bfe1952075c0f3067a0ccc19c89e5068a05f439a8ea30dce1ccc2b284210abe0cfc48581970632140c0b2806d10a61124223843d13e6279c4f586c10a9a1b2c4f784bb097a27d445885ff0562128c23f4043826a04e44b689f10a6e063a01cc3190e6a3a8c0b280690e6e1e243738733067a0ce4075846301ca0dec1be80430262011401c89e7096a09b42a886c113e611241468f0105d21454130840e84db0cf419c8421085627a405cc5151512103a021c56509a6134426380e313ea279c4f780430d7e27042a682e113d61dbc05c826d13a906564f28345026a06541bd831906fa05f40bf80f3014204b409483670116159425584d113ea27bc4f386bf020a278c19088530086037c4e0806905c2059439585010e623b541b7854d0c8e09b44f586170c36275438289f686431afc4f28345026a065418c80a5086627543bb8ea302ca032c3bc82e10f622702184c42b0eee3a8c0b2806900da0bde06f885285d3039407589e90e6a1ccc751816500d2038c02283ad13ce10ac1c984b517021b2a072c0e51162039c4f640e581d6039445b40d5832a10a4053852d01a904be1ab81908083010409742d78a1e10fc03d42b189a60bdc32a42ad8c4e1ab20ccc199097e1b9214ac62d15d9073e21a81ce84c312d4010825f87220f1212ac0f9024d093e45e84a10836116c32c814c8487133c21c807a847f161c6b1423b843e3a6211cc86d0359062e0c5818e846b23546d9846d1b810896236846b1c19084e2348e10842309f4130420587b20772101c21f196107ae28f842309f1079e2c38cbe839f09ec06b4151948e128c019815112e90736188829e836f0c2419d41b583ce07ac03841b1886e0f6c1d7419d8a720ebc21b819c835f169c2d241a3853e0a6c3a2832d00e106862b98e55094201ba009c0130a09067e00988fa833b004c3c54179802629b20bac013146905ce009856082d3004c2e74167802628ba0abc01314c5053600989688293004c4d64141802623fa09fc013123504f600987fc826f004c2d6411d80260fda07fc0130f91) (ReplayFast.packedGroup 6 0x279c036827b02ca1d9c39680a10dc61a3406c802f1161010619e833913d20ccc4f2833f121600e44f8813909fa1b040128421032e0c6402a89f501aa25b4020885300da01f40b287bb13dd01061b88339067a0ccc4f2833f121600942ab86c1007227c402089f70272065c223843d13ce27ac25d81eb0cae1ad203ec6c1032e01b40b287671d4602843bb88a3097e22c202ac33d067201044fb8039004a15941bd83710bfe063c14a86290aca157c230847e80830cf4199833913ca0cfc485803913e204e427e80250aca157c1bd83470cbe148402089f50bfe063c30b86ad101a1eac023c4dd089611fa020c521067a0ccc19c89e50cbe0d1c19f890b09fa1b040128421032e0dec06a896d0082204c3728199096222c404589ee80831ab4357861b0c3a16fc2e089ef13c627ac4ea80bd0db900e601285650abe0cfc19e833912160ccc4f2803913ea010432b86950cd627dc1a3805513d2140c02389ef08aa11fa02ac421088610dc42989eb04f614ac4f04041804a157c34c804107ce17ea020c33d067200e44fa80250aae157c19f890b06f60dc44f4850300aa115427980650d6a27dc03e8547097612fc06a89e7116225b40888041000901f619f833d0672242c4f485030d8200942108197082a27ac29585bf0825015619e833913ea00942ab837113de0b8c023c4b10d820094210855f067e0cf419c890b032e0ccc4f28347017100e6012855f0bfe1a641bd80250aca063c30b85ff0abe0cf419c833313ca195c335866f0cda3aec4fb8a6b0b1a0d1c23d89e7089611544f784af0a4e1ab440787a7091d009619c833d067e242c19989e506f60df401284f50a8a152c27f84fd13da27c401c89f7068e011c4fa84cb0bfe01ec0c785330c2e27ac2ea89f30b7e3a9440887d30ba209e430089c10cde163c75d4047867a0ce419f890b004a13f44f884ff13da059c2a284f500fa25b429b807b09920eea01cc33d06720cfc485802509fa27c41b8853501d5009619e833900720cfc485808713ea02444fb802500f6134c02a40258072011c19e8339004a279c19f890b0666279418c837d0a2a144428589e913da27c425a809a81230dc435a86b70d2e193403d4087867a0ce401c8371010e27dc35a869700f60dc444186b6810f0cf419c802513ce12ec01c8047067e242c19989e506320df4043807b0a2a142c4f4809b13e1021e19e8339016e0ccc4f28347004a279c25d808713e610c401c8047067e242c0cb855d017202444f740b98a4e186c37288130fe21ab432186570bd61a6205bc33d067200944f3808713e610c401c851102f201ec4f784cd0a4e186c2ac88b08117044404540a78af60eaa04dc42b032e04e432f81eb0a420c244f5855101421cc437382e902ca25b403680b710a5024626380e4810f0df42ea405589960392023c339067a0dc436086bb0d7e27cc4fb89f5008e162c32686b30cce19a42bb404786e201ec34b86b480730ce419e833313ca0cfc48580470a3600944f3819706320df401c885300aa25b41a28087102a026c0918339067a15542a986bb13ee024429d83b68137155428d833d06660ce44f2837b096a12ec25789ed13ea27bc0c785310a76185c4f889f70cbe1ab2043c31906fa1cc4373816505d201a405080de80ab011c0cb85370a86150429e89f113ee27ac4f7865f0d760d1c0bd854c80730ce419e833313ca0cfc48580470a3600944f3819706f610cc02a8039116212f4043896d0a8627dc35d8a26810f155428d8553068a021c05389eb012214e44fb89ef0d7603e47a7408782fe1ce439986e30d960db406b4039867e0cf419c890b0666279401289e706f60154219851b032e026c4b68195010e1ce401c86e313ea073c06b89f304ee16544e0409b8aaa146c29b85430a7a043c4f889f713de278c32f86bb068e12bc3f682ac810f10cc2aa851b0aa6065c053819513d61ccc048853913ee27bc35d84af0d9501562aa8045804200bc09888b0804b0cfc19e833912160ccc4f2837b06320114012885300aa01ec023808702ca01a403689e901360084098871701c9026e18c8339067a0ccc4f2833f1216065c022802510a6015403d8047010e059404d851b06fa02e44fb854312da0d140bf87390dc6033205cc31906720cf419989e5067e242c0cb8045004a214c02a807b008e021c0b2809b0a36036c29b853312da27ac07a80b90e7227d437181cf0b2627ca06dc31906720cf419989e5067e242c0cb8045004a214c02a807b008e021c0b2809b0a3627c432f84df067a0ce41be87af045603360e782b0813701ec28d80cd013625b429b854313e227dc1a3865f0325026e03d851b068a029c4f5809b012214cc4f789f713e21aec32f84df0f5e1ea43c686e70d96204c0be848b0d59021e4f2890b00f6011c28d872710121ccc3d4808701b625b41a280a702fa27ac04d80910a6627bc4fb89f10cbe1ab424684dc81b7146c29b8543020a27c2043c7270f521ccc404873113ca242c023851b032e0bdc4f782e912da14dc2a1854113e227dc4f586bb068e197c356842909ba12242a8405586720cf419f82e11215010e0998042804b0cfc19e833912160b8419c833d04aa0cfc485802501c9011e09a813912da14dc4f84025867a0ce41be802501c6011c4e0804504aa22c402a820706720b7c022807b0a36)) (q (ReplayFast.packedGroup 6 0xcde16381a2865b15c400a83298b4a22aa193c5730ae2018c3f380868643123446b42cf859e0a6a177c2ef026102fe1ba80be836b06d40e8431999b6017402b8c8485ff0b240d1ca750ae60bfc0d14307860e109c184c2b700e104960b88121024a2a92010c0210d3502fe14480be85ef0c2400f82f686130c246678019185d0c2600e801b06110b7e16f8bec85e70bcc4dc4309802a310a17bc01b002e30ca17ace2b0b0a38ba174c5871c4d0b965188746827338a42c28e2681e311ac15182211dfa073c3a387430e1a3964078813904010b8e2c28e1285c3161468642df8e8e1e8454e42dd8b0e383a16dc5871b6d09b616d826d19e10b6e50b8249049a379a16bc4e100f50b3e0a2829e823f3b0408f42bf83e201c20a5c50d02950ad613e8281012902c614e80b115090ac62bc861280db133c03640298aae00a20e7c46b039d01162bd8044832710fc0c940df8af2037a156c00f14390636181818c83c700240f142958af224ea082c5e102090a4626482d6851f192c2eb85790c1a0ce449d428b8c7a14ec31d416380120d2209ac3af026a058c325855713462a02114c263050208a4133427b86c20d6c08b4277934a166a136cd0b049633fa135c68919ed098621b825f892e01ea12acd1919160ffc68542438a7623da10cc22313a505e634782c902f1021e0318311071a021c10c40eb8596178c01980eb0aed08ae16782bf00e103de33480f6844b019c2d585e1093e1cf41af821309c21162109c49f0836090c1dd42079e2e1e843b841f789b2264c50c41cf8b8a3bf20dfc5e30622035a0d8c4ef00ca0e8c1fa85750836105422f8461018e1304289807a833b0f3c2bd859b0ca21934017412d879e04b20ccc0c104d6030a0cbcc7308da31fa0cac2250426385a0c9c03d1609023e19b808e831f17a4163817905350626202807a82ff007461a417d8c9615c40b185a1051607da0bdca3d02f305141a54173882a2a4a0a6c41b082a05320b3c63d0c760d644b54145865a1d1453a814482cb0ffc11388010735054624d847100f505165128070827710e422380c0826b0ec40b1844101d904be157810c825b15ec1dd819d0771049e1dd8a7f077102f62a080bd05b5049638981088247107433f411d8db62612088c7870ee100ee152803a821f005406488330d9d036e2f380da820b127c07cc46101eb11741de88c90a66141c0a640eb8aea0ef431f853f06b219d2073c05b02390396267865481c315ec005860915121b7c12084c10a1e14e40d8807a81bf192c2eb893b0a22183a058c353037e06f417380b081b70c4c06bc29d01ae0a7a06cc53d0a82097206bc2e5069a1b24471803a81ab0a3c148870281a70b0c1858296819b3be408f40c782aa04bc0ac40b987fe089c78e40b78ae613bc23085730ae213bc032817308bd01be2b9806f08c1028615a847c813725d40b98a4e8123054450d8a4681170a7c14b8575011a0862043c29d10fa00ea03ec03f1ded01b626283ba80ab0dc41be8264808f3b9c13e837104c901161e7867f14e2126429c841501da01ec20483aa808711c402083b508b501061d5857308bd00e61f983f50ae2000c1d9402f8af639e443382f5004b29bc538401380260c8a010c33d06720ccc19f837b06320dc44f2890b032e00942108565005e27b427f80410072214c2248447087a110c4f989e713d627a4360839301ca04b4098804500421ed430a83c8807300bc0128339067a0cfc19980c706e20c641bd89e5121601044f684ff0aca10840cb80e5025a04c4010804313e6111421d844113ce0eb44f589e9013e0e4c022806d161e00e42a8404381ca0dec2b28131004204b407983710632279402089ed09fe10840cb86c1008601b44f4843f086e279c4f580450d961ed439987a50c2a06544b6811113de0f142348490808b149429689ef022225b2021c27b0d8227b427f8421032e00e406c85510dfe3a8c0b28135008625b408889ef0a4a105c4f5404193da13fc2b284b5096e12e425689e713ea22c44f7843f0872111c222829513d227ac42989f313ee16fc020826d026a022c4b640418e5a1f4c510402f804a159419e833906f600bc4f984450882279c02084bb097a27d445885ff0652063a020c33f067a0ce44858025005e27cc22089e90a061124429806d088a279c2b28421066627941bd831906e2011401c80410f1e097a020c37106320ce419e833313ca0cfc4858025084200bc4f9844910a611044f4806d0a060dec2b2844513ce011401c843b13d6157c0cb872908fa17fc4fa86bf0aa2153428f89ef08aa27c201cc7310456059406980a1008500be012856508420cfc19e83391216065c1bd86c1007227c427e802f088610fc21b885313ce27ac28f804113de12bc3d98789008a0f1a020c33d067200e44f88025005e10dc4f5851f087e279c22188530666279419f890b027213f436085650aae10842af819706e201044fa84bb0dca1b2c3eb87a9144216fc4fb86b50cae1a540234041867a0ccc19c89e5067e242c01c89f1004a00bc21b89eb0a3e110c42984fd0d821594210855f032e0dec18c83710bfe063c14a847f0c2e18ac4fb84a3068e16fc53e8a651de20494458402f867a0ccc19c89e5067e242c01c89f1027213f4012842106320dc44f480410a3a147c29189ef13d625b421e843910a6) (ReplayFast.packedGroup 6 0x1ba18ec57d063904d62bc8134876b31942c28c68876700bc0cc8aa3070619521d8c58519a50ebe2c28d52875b089c54c4087839a021c1ad838c85c30b8468543ab9aa616146aa42e385c6383a1d4ccd30b0a33521d3c2db1a850e962c28de6874737f42c28df8873b291461f439395fa31ca1b6c01b11410d2e2c28d368677312400a8cd485b716146a342d188322a4a138ca4103060d2a0e1c6d70e8e070a11dc5b11c6d02ae0be82a10155070e11d81c311a508d60ec8bec82d3157409341118bce05a2037c0ff00dd00160328004812f169c53b408f8b9a255a002c08f000901be0d7806f03821974088806f0b4e025c474805b00de0b6c47685a70b0e3a1c2bc85971b95044606d806f0b4e0444138801d046909c653b8ce2846b01bc0e085a70dae1d6453b8dab04da0cec6da411180de0b44138811100320074618411180de1b5473d86db05a20e442d38a9b046a169c54d811119d2329c47a8dc685a333946518dad0492297c3ac896f1b7909c603781c104e2007432e427180de0e442d38a9b046a18242438a94845332241ff8d0e80df036c037417f8452085a0b0c019003a30da073c5870b1238ca037c16102fe039c02d82710382169c24c81af012e001c17b806f04da1b5c3ac88e1072501be36b86db0b4e2a6c2cb806f0cf905860bf85a7012e0b74138817f035e169c0038a9b00b6058436d859712b505fe0d7836d02fe006400e8a0c82ff09c40d7817f0b4e0b4453b86d70eb207041ce42d18b4e2a6c36b87590db61e8c0d7811105a10db60d782710b4e03841b6801d1536182424383a30b0e342a1d1c01d0746235c2c382548747007433e436d84e206bc36b875902fe1b6c3c387a303820db41cec26d06760e4e2c38e2a86db169c54d8759035e1dc4168c06f1a3e0b44646406f8eb20924470806f121905fe2d3817f14ee0b720bfc271035e05fc0b086d51cf61b6c2d381111536256a0bfc271035e169c0bf801d190e2a6c30480e11a0e121c67f88d707fe340a0bfc6d51cf6169c54d860901c2121c2c3844f1c1e119c70f4161803205fa04bc00f08160ea40b0857b012e0eba168c21f05a109c62c3836c848709c439e85e509da169c03f849b04850db607f836d01b638521b6c1af06a334441b68e3681ff169c54d84ed0bca29ac39e827101fe01fc121c2430a221a041a88678871f0ae414d438b843e271a1c4c2a311b10e1610f81ac87030dcc6c4437f83de19dc35583d9048215e45b1437b891a005c78543778592009a0a2c5e7058e0514405437583de27ea1b9c5851b0d05a60b4802686df006455d436381c20f3c07b41678bc6059c14f42ff8c96175c17f42cb8bc60bfa075c5e30596129c0ee869301d50bfe01982cb02cd0bb61508eda83d3088412481e911c10a3e7908685054203ea0f4ce81152105a618981690539068e2c38d968237068c7434117822e221c08d40ed8c96175c2bd8a7105da287c0f684a503d208ac076828e85db19fc0e88b2510cd0b9e17f8e96845708ac038836303a90a2e2f182c9059d03de2eb864b029e05f4540837305ce0bb4145863b01f603dc35a436d844220821b5c88305610d060f282ab0026292c1a0800d14ad0da62f480f5894203d472a412d802204b20a2c14505350d7e250845a8603087c75e42918c9a0d7a0c5c291077104660c58118825729cc095417786660c02021c177008506c603284ef07460fd472b81b086b317a407c417788de0f340bb83aa80870da40b9835905ae106c0214369807215d422e846f08e20eec1e5899100f50d9e284850f08b5084e2f480d682a31a1c68940418bc2084c1af40398072126c24a8189082a0ed40a882d7008100e6549849b092a06240a882d700710d660b982d707e50a1614287f4867f003c79d420980c20b5c03d820907e903fe2a985570aaa14c429c80ff067d06c620e81b086af294c038424395ce090c55a425f894a097a0ccc3cf0af609da071c19901c63ba41ba8e9a831310240c44351893e090a021c04300f50d2e780805d04d203041408f3681ab0ce406a434782161e6c54e42d789ce0b5a1a2c01504750cfe03d840f0a620fca19dc1ff044608846504337843e1d243ff432d86d20bac07283ba80631d643aa86f31e2e1cfc03b8397006206a2194c3b115060eba0fdc1fb062b16242c38cc883f732dc2c28cb282b3094c1818070814b006c233848d1529026e033809a811f000c18a87df116613c4047815880df1a0c0fd887900de0cdc194406f83f621e403383370d0615c442e806f0b4a082c45580ad067e10440af833b00021b3c37786f90c4a029437d832c86770cdc3418357065b21cc0d0835084370be406b40a5848a0294467821a80df0d14196887f03f621e4200806e865b0d14196887503b207ec43c806710ea15cc2b880010d9e1cfc3a681a903560874508432980ce0d2a0fdc57103f621fc19d833f06521f3c43a433b868e001c1a241fb868e0d140fd833f000f001c79d41fb83f60cec1abc57100360ca21a5c0b70696216a0fdc875043e15cc00086d110d61cfc72c82a111a6075c0e8824503f60be414e4347868e01be45583370d0601bc1a8c8b510b501be19680b7034201bc42e8873090e04921a5c57114050d1e2b885a4866f15c419486db00360074439833710fd0d162bc8c7c867f15e4662433b90e6)))) (q (q (ReplayFast.packedGroup 6 0x374c0a38d6f142a33aa063cd39199a34a469b82fd049a13643ad409b802a265203dc03d051624fc041828b00f62734145834b06da161462c80c71b7633ac58e899511b21e8c3c382f905421dc452d8dd081070b1c4a38f0d0e8a0d7414b403d807a0a2c4e785a512ba1074030857507720b3c26182c7022a12a404d83250a62064c1fa403d8516017478085a512ba10742ba83b9015e0b3c261803d058e12a427581870052020c0aa408d84b602342ba838c809b00542d58067015204dc19f82450822013464b4201802a01320d8c5851336369a0c4cced18b6005419f80a9015a32a41228411009903b62348d9c818f11a46dd40a780ca394a022c173008a19fa03dc06502e60f3c538867f0332106c0d8806d095201ec0c480ed09ca029c52e80c6836305cc022c04511e612641d941a39a6228e469941a18b0e366a097c12f04d1023612d81cd09061bac160808d0db106460078ec882af0af42d58067059a055a0c7c2c710c1062e1c689270f5906062d5806706e20df4133872e82ff088c75e417b87d635ba0bcc2cb056600cc327864b05a9053636b82230eb21b320a5c2fd03ed051e6e982fd1add027e15d809e82871b5c3ac896e825f3ba4390412b987a006c6234119849a0d12082c5871c7903fe01c88e881eb161468840d985420ac2060c21f040102de645801b1925010e30487510c62010a057c05d00721c841de80c1030e2902051ce1f0b0a389204fc2a70535026e12b80bf03a1024611182271b350126006892e80871a9c1ba4039866200e420e85a512ba0fec2ba849b041101060a3809e807301240518091020a23f40248105008200e4051826a807300e408280a30082010c2d5821300ce026c0b182f90296135417b80b702861134649404380860414051804101b20bdc0578d431aca0f446a640af80860414051804101b20bdc36b8759015e259c17e81431d0a135463283cb12e9036641480388083028c11280a30082084c04d82f909aa050c2c382da816f08cc0bf8900808300e402180a301b2098c41482f7008202dc07a8966816f02dc0c5896681eb062c1f640b782e226dc1268587113e048463540a380720ebc1ac810502f63a842be81e516ea0d0402a817514de1672024c0a30342128401c8829093203d446486650ed20b5c08c835f119a01240de40af876e3812051c4ef00ca395c127409189de06c4048825d06ce053422d409180ca06c427784950936031c28b807b082a10fc1dc407f80120d3a021c2430b4e1f0c01c40418bd204aa01cc0410072010c1dd83bd083602ba020c07f00820fba03fc1050082024467d8359031e05ec2438cd5055e01fa048c0410d8a185c02085a3008203fc05184050121028e1d787c48123024430b858519ee33746828359031e0bf40bd8487092a126c66982af07f601ec16b8473060e347c00381811915024630b85e919fa0d64167818f090e0abc66b807f86fe0c1a020c1a3008202dc04884ef00fe2662048c12f016e01040d180a302f237340488d3482f3161c02040a3803a028c2c38d6d07a236ba051c2130146026c17c89fd1add04be020806f03460f9206cc5e9143628fc06c84ef1caa064205bc5890083068c07f80b71b3a36a40978da70122028c03f8d2f09de0102097c1a314f602de0d185e9016e08fc2c2818f02f234dc0978d6e847f063c6b6812f1a69068e1b48105080a068c109809b075e0be426a837311fa050c11f437387c216141f441a3880a03fc0828373003a16244ac8249137e0fac0d14373880a0dcc1f88405020a0da407f85e906b20cc41fd849b00f60b5c23983f31ac635a46968d4f1ace093417e8e8b03020cec0038c9487e70e741f985851a56358417e81811926001c62386231ab50fce2c28d6487e3041407f840108060fc41f98e0a86e70da407f840507ee0dcc69e44058bd202da201c01b0bd205e41ac82cf066204bc1fd848709360abc6c2807b05ae11cc6cc82a3148a21ac6298007193910062f486170802259c00d85850b6237e2200c01b0bd20d641678331025e121c24d82af07f601ec16b84730b0a360c6ca82a3148a21ac628800719350fee20a8ac887ef006c1b9826d1bda35d41f58dd487c335fc0a18d468083006c1f883f3093e01fc270804114d20f821f9c01b1afe062c70143f19bbe127c03f8b1d09c21e1c02083e087d3350c0a18d7a875f17a416782b70426056405443738bd202dc0c7817906e636240978d5486e7063c1d785e9016e04bc1b943e38bb206ca1e8c24907d5062e12683ea81f30fa405640f58006128407a88c90cca3c0c2ba841b049e13bc1e882d6816f02dc0d884ef01f215dc22f849b07c6062a1f7c1050b450ede2c48e4a844b161c32d40a3893e178403f822508ba139c23c83b71de6028a1f6c5871a910396072859c87d70bf474543e9905e02a21f3c587188d0f962c38dce847f162411f439d8b0a3532183c39d148a161461e40d5856e0b0418380d500e105b61888063072a06340b643e18ace23941db43db99fa006c6a443d189a204621e6c00d00250f2e2438124825f0d640bd8487025d0c762eb831c806b005c01a40bf84fe02fa15ac37d0569098629c82608163178c058427984f21f62127c24f1e050d8e076836282b309640ac4125802a0492183cec3060d026e2d5809a879315f442443c5834a) (q (ReplayFast.packedGroup 6 0x355a042c07d007e16146ab80631c2901f601f807d010a0a2c71f84e91c7502161458e1900ca03e46c6407d80fa161470a806501f2362a03ec585003626bc71b404f8b560e341ca80bd111900fe145803f010a013c045807d1a12028c0418cd4814734740218977187d01f66938065014a018c0568cdf0bba106c26c8d25124601f4401408b810a022c0fc80a30b0a020c66940a3891a16140518d1f0bba0b3c1578043020e30f2051c46711121c3c02186bd1879022e042804f01161614682806319a5022e079848d0b0a348c6828065014a02b466e85dd0836136468f89230d7201f61fe83bf02d202ca027c5a701b624340278d09153634940288467191e0cdc444404f828a0ec448685a70b0a2a6c1c88d1f00a20954190403f810a226401f804f00fa177416782c71abe1fdc0218a31189101f602781f90106359c233888901461b6a027c07d009e177416780a5058e353a03ec0c7128e0b1c0e98a7500c609946c2849904f601f41a74063858e074c4a3806714a6018c04580a9022d031e69680651a9d013e099804f023a081c3a380a3128e0b1c08b81d305e6075c0d582a1052e1d140ac8f0c8147010c19d404f9ace0394712403f810a226401f804f0bba0b3c16385851ab61fdc0218a31188d013e0fc8585009e020c051404f83f2020c6b0403f810a226401f85dd059e0294163839c807f02140278899007e161406380651a9a251c16384991e1a1d44084c74504f60bbc14b40c79b06031c69540a985e6056201fc0850266042408e80150b0a00fc0218c6e807f04cc05480ad0692106c01f84d91006248c1df83fd016615740728126807f359464182c7022e00fc0e941098b0a35840638e1e820f11a40858715111102ce03289a0814b0b3c15b80a902b2035a027c085009e02940a2804313920cec08e8d66814b169c54d81450b0a3584051c11d002a010c095404f8b4e00142f3801b014616c40278d9300361b3c08d82af01660934722404f891a161402782af021a363a051c01b01b6169c051811d15363892051c0db0b4e029454d80a282030a8417c8221034d0216042806d00aa0b82076c21b142903960338a53058e03b40ab408580da0154042813880ab178c17382c903da29e42d581d51e1a01543a2822b12f60a62042c06d00860404171808501ca257c16383aa81cb08840418d50810b02140728e32810b1234079858505ea021415783928203294c0338065015202b4122841107021bec1d582c701db0af4076406d87f615ec1e7828b008a049c036827681db074c0ac808a80ef0b1c03b402786ee16a40b5802681cb13a471740278bce0c4c2d480270e060b044ce83390a9d03360ba805c80630ffc018407783aa045c17981310aaa131c0664053844e0ffc03b40438072010c30486a703de1d441ec89cd0226014c2cf80070519038e24382de81ab00b467340cf805a36ba05fc02d1b6d028650c8f090d9902360c7808d00be096c43086d9155e0b0405f80cf00e215d4181829d066a085204bc4d905fa1d6a03dc22100d70f8c77e405d81ca167a026c5650c9a0f7413b402d807200b4487805d005b00b406d85870099013e2f382ce805b00b42f385a7000a01bc0d7806b009e33846cd8d9f1ad6098c076824d129203ac5008d2f06ca1bec0b8801b12f2104474584810bf63bcc05082f909c61a02027c02d035e169c08d8145055e01ec0278dad19ca34cc12680b300361b3a027c5a705ce046c06a837d0582051404b81b5048a0a040278003026e104408440978b4e046c157814505ce0d2c1b686cf128a0434059848d049a36c203dc02d0b4e0b9c002879680d7025c016404d80f601ac016804d01c60404083811519c234bc0768936822b019c2d580a9026e091420882e702130d2c37d8944820f35ac1458796820335c46768da901f234e2071c0eb1292031e1a480670b5602a409b82c7022e106c0e9803f01c50136016807b018e01ac022804d09b20cfc080828b0b56019c08381368203338464f81011a5d041e0b985ab01523c540b5819d076501360338e530099038e05482c7022e3be4179811e809b35ac66c804d1895031e6d4818900ce394a03dc88f005901ae2c3802d00ca06fc4a4406580c602a42d58a530f5a02b4129819f017a3c440db830880c7018c18882c7128e074c12c808a805b00b4487802d00bb0a2c489402d80f6068402e807b005a26d42c38d6b19c20bf450a806b1a5d017603d81a100f600b402e858701da3674670806500d6252469785e3163a006c3d189951572114417c83fd09aa0a7c0ad83f508362762035c0eb1291017603d802d0b0e338403280a718aa00544ca86d505f21c4c0228d2f024201742f18edb053e0a84157806b020e0574504405d8daa1c4c6d38147091a13545038108805b017403d81a101c600b44da858701da36746b58a1909b20bf42b78da10ebe1e72016c0f302aa031c45c82d10059031e063824b0b12007c0bd40c79b4e35ac26c80c681c7038c0d880eb0229038e0d888b905a223cc016c41d00c200b419f80e282ab36a4016833f0496316c6548dc90032050a0a3cda706f6315202ec07b03623c0402e841d12ba0ee424383bf028e161c0768a131b39051e0b9839f1232097a08ac41d12ba0ee424383bf0345031e17e83a080f70a2c49f803d01060a2c03d80c70b0a) (ReplayFast.packedGroup 6 0xfa037c01300dd02ce01e8d9a805f004c4754025805e06642ea83830049027e17b889080af038402b8d3b0246333c17b833f1a86324412681431a81015e03183a6808322e402b895d083a125c1dc813f01fa111c09d83f501860102028c05119e1018e0b985ab14d6018c0cc40778b0a381a021ccfb002a31a201ac97d19f9006606880b501de027c01a85a30492076400c8a3106de3a2c3a782a105f2010c0e540358bc6076400c8035049228c4072836e806b161c2f180b3016e03ac0ec8019078a348c5a18cd31a32088454887410e8e1d0c37687110e9a3c5c3d08e5901ce091c0e3833f1a1621ec3b580350216135c28e83c1078601da05bcc8b03d2330a04fc0b5016e027c0e080b3000e07ea05bc0d10b0e02d405b85e301ea00742d8800718f503d60038c3c816f03ac2f18587016602dc2d88cc281df03442c380b500720d42073c1cb14ce07f2072ce8b05421d3c17c8e690395034605a80d1003210744ae83b9090e0efc07280e7147202d406880190b4a15d42c380390475039e19f895d083a0ee42618587078a039c71a8e2b11720f4c11082f1027e361a072c3b9077e00e40728587016628e466040e58b0e02cc33f8cbe81a3161c20e895d0772121c1df80d114721074120867f18e503462c38039048231da05ece3d046a31da05ac01300ca161c20e80b5077209041e783bf18ae36dc2348e5d0e3d02d600980fe8167070c0e281c9015b087c36940a58eb21d1c10f87bd0181028e2ef8ea8813309fc1334095854a0e3a045c8f51a09004e00980838bce028a026c04d079e0ca202cc2ab01f60a5406f80590d2a17ec338895108ca026403881f11379017e2be81f103760a1c02e40598bce0c3c16282988027016400980ef055616042ee832314b60c2c18180711452194c0bb827280b320a400985ab0afa04f402c89430b0e162401c81c1111e022c47e8e491c9638fc235860480b300ec02f818d03820c440b6875d030a01641c68055017a02d405740598622017c0c68575039a21f402c82d28077019c0c685ab02da1eb41c6822d06c201c401d8f1105722764275804e80b3020c06886ea809300341198059031a02542b883270fce085c02482b501c9025602c818d0466003409e8791176215d40598095051201c41858a6106b60a7a04bc07106160b0c14f40838bc608b410680f900e1004e01c81c10026020c15580ad00220dac4b340839052004c01c8097032a1204052800d0382161c4b38e1f1c46386c637857d021a03ac34380b1025235341548121010502964148013012e00e40ca85871c3632ec6378e0f0032211a04bc039002600442c181c112ce24ac55f804d1505020e34d88de80271b8407a80a5020a025c00980090106042204bc10501ea029415580390026002404b811500320dac04f411588d20aac01c836b022a211c4c7411586d60c5204bc009022a31140b080eb012d04561558a5b05f2079c2c38ebd044638aa07ac0a50556177407a829c814b20a405240838032020a084c587199638d449c8e46814b02940848019013d025e20e8019000631146398c750496025c627812f030604ec1dc4109825a029408286db0b12161c07389851c91029608280eb014a042400c801f07cd04262c381091c62331c23488471c8504262c386db0f46070454e848712ba047465f8e2b04da050a052c0eb020a07040088173139e0bdc08a82a10b0e1b6c3f18109198e390c0528142821311ac08441158022160c05841098bee19040cc41058072041415581090b12161c1b58e3e820b045408281170072260a08bc007001a00e41c884810b12161c71f8e3d18ee15f408680eb08da04a46ab8e3702421a1c05888df05521a6a082c829022a00e40828587198231dc00c8e3707fe1c6208ac03905d200e4008817312562afc0cc89151505044e00e8604821b15f415281f3037904260088012820f03ac63c40f9858a0a7a07ac9dd050a26f2079c2a9060903be11681f11495039615280708167015c0068327062206343c881cd14c202cc1ad807081bb0c3414f40d581de1f82061c41d064a030c1b08210818f0f3c09a4023894e07741ea8022817f007400c8c40816708b40dd827f042901262be8048815b070418e89668153007400c8c3c814b092450240a38b4e3aa204fc5891385022e00e8019187d021e2d5818a810b054468740838b0e320a040c5d7013d01f66cf803d807a00fa03bc19b135501b6111808080cb03540328039007e261a032c03f00ca00b60168da280cb019401f801d0bba01b405f86db08d21e1c4cd816b0732027c4a683bf02f901b61b1899a80cb01bc032806d0b0e00746d7899b1b9e372c6db82491b8a1a1c36d8e8b0fc60be41768e9280db01942c3803f02e636bc1318dc504920f3c070857b18ae0ab4652823d01ba088c064885080cb01942c3801d1336373c6e58db7037e119c3028d6c80cb16ac01b899a80c718ac53840558bc6021a021c2af052d00fe02a8039007e1bdc021806300da00fc032807d00ee267a03ec2c7128e3c3424c810880ef00b462b8d351b9a36dc00a848d13fd018e03b803f00c635b462b8d351b9a36fc246812480c700b401fc03900c600fc03e828b1a2901f601f80f500c701f4042803f00c607e414580831ab1018e1458d5900c63862042c07d007e02140fc85850106))) (q (q (ReplayFast.packedGroup 6 0x11a400b800280b7079402f40518afa014201ac03501a202fa013c039004d00466fb800b801626146a4893d18d6090420e83db0db5002e4cb8e0b05f6129c20e8609006a0472001c039111637da000c001006e0384635857b00aa0f3c55f8de107fa040c1568cb8800300dc001800f0016004465c8c6b006a36a400086ef0192015433f8de10822087c180810f00e60be40b7815d02be054c6c04059877e225a02ac5ab02e6018c0b58024809b04b41b140179a920f6c00b8e6118d500ee234803b108e1b8465c4043802a378201dc03b05f620a420e80348077352400b882918d50056020888f00ca00ec118822d002a010c0268ea880871774011816305ee047200ac03701d601542ee802302c6047400a89c50085015604a8096809b15d4107820d1e7900ee032804d006e00ec00a85ab00ce29343648099149601d4011403b949a1b2404c82f902c630b401c80db0076292c6358c4d148607da026c04900c901061d28deb0072378c2f180eb1a7a01046ea81bf111e036c6ba803701da37b2020c3a51bd603ac69e804d1b3a01046568de5044e178c6f38895006e10741208c5f002e0e2a020cde5009a367401c8de3000e317c0208ded000a036c4e480231aea03c46ea4041809a00e41d28deb01d634f46f28d9d1bce005c02a85791286375411084e905e200dc0208d7480ab008c5218687054603542fc404d80720e946f5857d1052280462f8ded01d6379469e8121009a32b4006805b021a016409480231486120434388df0d360cac34c8237081a0272026c82918be0e946f5857d01d634f40908017128637546f285e3140237b46f3817f029a050c17c8d7504da171c2e4887d009a22e420e81290d6a236a014c039015e00a41dc83bd088e09c2018c92d0b39008601880551baa00841e780e11bb603dc4a04055889600c40598dd907fe01540118061006e201c0478c5c80c30ffc20e895d0772121c1df87d50172118c150829512cd01566ec83ff089600c40598069018a119c46b839b090e1e04304895d0de231744e98036804300840114031825a37544148c5d1bb224e400b8d3b1bb6008401189c905fe2502010c0391bae11ac0188487153a1e6473d89670e12129c69d80211ce62a9415082a318ba07d46cd40318c12257462e8037002a00e46eb8a71023a3752010cd730bd600c46ea8173014e317409080250af605cc03485eb007228046f08dd9006606643438011070e02cc11e80910546008445d40318072375c02a801b0061015601c8dd712ba121c13a8dd8806311ac4238dd8804738040118da500ee319c02a8ddd006200dc00a8891044237ea018c0391be600c465a833f1bd210744ae83b9090e290c4d9403180ee319c03080551bba008c6d2821f023200dc20e81af0cfe38246fd8de900621b3203bc0231b4a01546ee8007196a087c4818037112a16146a282051c0d018603b80611a8a008c6d280a31afa01546ee8dfb09d2010401b40a3996a01dc02a8ddd0046369410f80611a8a225401b80551bba32d410f85e3138e005c4818c6680c303ac03b40238046169c05180768047031c06680370046351403089cf0896290c6f48009001a319c65a8017108e37ea011c077019a00dc704844b00aa37740308a43176e273c65a80090046052c6be406180c218d2066ce09019a20a463340cd80aa377400a8891132a0bf46be8dfb0afa087402a8ddd0446161465a8e07001a178c0268795037603cc15f40c7807237ca02ac06700aa044470440559c0201dc01c8df30b56178c02a85a501d635f401b80ed1a89031641f82210405030e4488036811311a4044408588d60e22026c5e3058a0372019c0c70099007e15981010065006e00d801f006d017e2be805f00ba0a0c4b0403f8aca19541ef402781ca00fc5588ea1014a009c154805183ca3ae40668b74804f00fc0968051043a00fc05280e71562009c75080c305820cb416380e905c202141d480df040e323c68e87c70bf9021601f8d0f010a08a42dc87c707be3c5c2e580c481bf0c842c2825481873ae401f4051807e06e40f2803e804f009c68b8d27007e014407380a5855607945ba8293079a174c52d4051807e03940f18c411d720abc16380c319ad009e013805101cd009e013803f0b020aac762814903ca2dd41498a2d1dcd014601f8ea10bd62ac40f2857d1d722dd402e8a2d02e900de01b8cf10f8a33ec0528050806f03bc0078c850022019400580df01ea33bc3e2803719f615d40bc82f7071503d62d580378f8a00dc67d40ef8af603bc01c87c5009a33ea077c7c5018e33ea06fc6450bce169c53585a719e2053c028405980b20aac18e40d98bae03ec06f83050fbe1a7a028c0e7007233cc1038050814b02942bc803901020e442ee80eb0176250c4a68cf519de0bdc4238c85079a01940be8221077e0f5406c8238814b00e42348cf280a3191401c8cf301ce119c3f08cf500a2169c2d58cfd19de1a1c2fa8641100a0a840758ccf0d0e178c01c8cf30ff61d6414d829d055e0be433188710cc2136464286a30632082c31c8c33090e0d1a028c03919e6039c67a85e308ce0e4474b8ea900a2019464280a502ca33bc34380db19f9039e345828b0e0103962be803e81a3004c1e28064818712341a3409986aa026205bc1df00ce06347508356816b13540e7408d811a) (ReplayFast.packedGroup 6 0xfc0f28b75001e11a402183bf07321e0c73d844f090e0ef4592859d0c8210443df8047004e0a4c15085f70036029465e401b802e004c006803f16ea09140048201003a31c200bc005019d003e01c80051b5a004c6eb80a50072003c6a58007072200146d680131bae0a2c7508e17032a120441481e500a23ae4636812905520cb409082931186237419e8378801f00e40028dad0026012c6eb4007800e005c2c2800f1baa0a2c70940178072001400380b3025a383a007c039000a04b40594007805e001601c8007003600140d2803d0006161c65d8469123a022c70d40078072001c0d2803d05ba000a003c03901c2069401e80030b0e006c4b38c6f009a387c53881d901c5001619f8039034a00f4001800f000a161c0758d4c800b00e40d2803d00060b7401c81a5007a000c2c3800f003611a41e285e3000e24746378e231a0a005c0ec812102261fcc6c1895b000a02ea00dc039034a00f44b28002801f00e40d2803d12cd001605580d88007007c0028cb1000e000c00780051bf2318c1d1833f01d637946a0891d08d2006c01b899505f20bb446c402181d60ed2001c0050006376200fc00f003e000c010401f843e00146fc801f006e16146fe80eb112a350200fc01f000a379448e800e803f087c07080051bf20f3c02289b105ee030a007c0391bde00160028041003e048c0b9800f04420114070802505ee178c4e3401f8bba01140078221079e015c4d8801b138d003e01c80031bae00ec00180051baa003c01c800312ce15ec0194005800a000c4b38003000a007c0758d3a803f00e400180051bae00ac655801f0046001c0428c5c803f00e400180051bae00ac655801f1ae611a404081a5000e31740b580d902fa0a841df83d713be1daa00fc039003e0004040802b000600146558dd7034a1364003816b00b205f200fc5a7029d00160188001000a007c110802b08d2028464c88fd123a001c0758037013e35ea018c01f0442179c2348030800b007c1108469000a000403d80230bba00c63e58030803f007c2ee85e7004601ec000401f807200ac6578221000e31846f880310b0a37d400f89891a7d00c63a38759137500ae1ff81a5000602440348031007e00d43a18781035a00ac3e386f312622152015c743035a06a416c83ff0f020e5c2db827900561b4201ac3ff0de239643dc8bab11a221540ff80c10b6e16d421a826f063e0d0c01a80b913f20b643ba403587fe2eac137843514421f343eb87650eda094410c8035078e3c5c25a839a806301a41ff8003018a00fc03686f31e2e014c1cb803107360efc21984b513620f1c01b878f049a2a340658753015a1d540ed873f05b206b2025c2c71d7101264d8890512b9010e01c803d03ca07441dc8b25079100fe01c80031bae00ee0108caa806b1d643a388d3070a030403c82d906360d0c3b94031872e274c1df89b1006d00a602d8070803b00e4052803c802b000c00981c1111e0604032888f0b56000c00981c1009600543d6838d0052021a00ac015111e00e40018031006a001c01d801d04aa322c0738d19075a342a01dc6db0f461e1c01d89071c7a38dc4328cc0807738c47158865197d00d60188039002a019c2d58003006a36546c58d8718a20a8c2cb81d91d1100d601c8015111e000c01a8d11017a0b9463b40358006005444780a9006201bc01a800303b21b5c36d87470f461e1c5f689071c6100d661e8c83032e044a018c173006100a6014822f11c6099a018c063004900a600181c1030216ac00987ad071a021c788822f06ba099a00bc2bb0c9e059a00ac5870005002e005857d03ca0174308803f1d05002e2be8015125a18441ef4003807216ac0b58003001600a46f18017195e012403e8def00ce04440008023148601ac0d98687043a1f843ee8f170ff20e6c1fe856a8053000c0058017032232ba00bc003001616ac6f880171aee057c2c28df50bc603ac2d280d71a7e00dc17c81710036024a00bc003001606fc492400b816e0232001c00b000500560f080308017112c05b803c8007000c0058067111e00dc2d5816b0046165c1d1801181d62c746a040038016019c08880010022000c016831105f216ac0b5802308ce1a1c2d7816510ee106c26a84d907f223f464c840d04c203f42f1829080231b2410e8003005a002c03385ab0222035c00085730bba178c0118011002a165c3a481a9035a075c150829711c63b7417588fd1456200a00ac00b01ae177401184670bc615cc03386c9069a0874001802d0b56165c2d78749035206b40eb82a1052e0ae4592805c80231b241a6827d043a000c016888f002200540d682a101a6099a00ac0d70bba008c00580670b561d242cb401181ae177401186c9043a000c01680b5009d002e02a80408007019c0d286350029000601c8df7000237b42348002800300040968da88003048c0004003802e32e41c880391bee2f445e68e05002236a402180031b0201fc635800b006e00d41268ab90112164410083c303d5002e01c8df7001600ec6ff40118022008c00b8cb9132e382c6ff83ff044e0a3c0b2401180720042005c41d007237dc0018d8100fe005c01440038016008c1c88133034a20a42c0804303f20aac19185dd053a0d4c18b8469065e0ccc525860f0b32000c1dc841d0069005e00b899701d6382a00bc0391bee)) (q (ReplayFast.packedGroup 3 0x26240364015800a00e4009834f1aee0bf400280390026273c6f880370b0a2654414809b020e0bda008c00f08d21b840028013009200dc00a84d905fa2864050814b0ade21dc3d181fb0b66004200ac013009220a400a844f090e181c01b86db1492008417b4015802600dc3cc87a31cd629241cd801707fe005200bc013193201fc61640158026318c03f8d78801f001c01c803d0059001e00c8005802a005c0028007139e0192003c007002e006c009800f08d2259c0758d3b0afa20a40588c5d0542236200dc141002f005c0098007001a00fc02183bf001e11a41cc87831cf6113c243895d002e15f40098007001a) (ReplayFast.packedGroup 2 0x7000a000c0004005800a00e401e4005834a0006000812d001d00060078001014a0a2c005828b1d4207942be8eb903720b0415480288003000400780130081000600780050026020c0004005801e004401c800500260054004800d18c232bc6f885851bea03ac6f78d3f07fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27864 : (runProg 6 (evenMask 217) (s27864,get4 s27864 0) p27864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 60] [63] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h10 h50 h51 h57 h67 h73 h74 h89 h99 h101 h116 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s27864 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z3875,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5461,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z1946 u37 37),Z6568,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2985,(R Z7627 u119 119),Z2985,Z2985⟩⟩,⟨⟨Z283,Z4868,Z283,Z283⟩,⟨(R u96 Z1235 96),Z5744,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2186 u74 74),(R Z6879 u119 119),(R Z2186 u74 74),(R Z2186 u74 74)⟩,Z3156⟩,⟨⟨Z529,Z5072,Z529,Z529⟩,⟨(R Z1489 u25 25),Z6044,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2362 48),Z7111,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3394⟩,⟨⟨Z749,Z5240,Z749,Z749⟩,⟨(R u96 Z1651 96),Z6311,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2557 113),Z7422,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3635⟩⟩,⟨⟨⟨Z141,Z4741,Z141,Z141⟩,⟨Z1102,Z5501,Z1102,Z1102⟩,⟨Z2030,(R Z6698 u119 119),Z2030,Z2030⟩,⟨Z3009,(R Z7683 u119 119),Z3009,Z3009⟩⟩,⟨⟨Z300,Z4926,Z300,Z300⟩,⟨Z1307,Z5833,Z1307,Z1307⟩,⟨(R u99 Z2230 99),Z6949,(R u99 Z2230 99),(R u99 Z2230 99)⟩,(R Z3210 u118 118)⟩,⟨⟨(R u10 Z567 10),Z5107,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u32 Z1523 32),Z6096,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2404 48),(R Z7168 u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3445⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5271,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1753,Z6356,Z1753,Z1753⟩,⟨(R u116 (R Z2678 u115 115) 116),(R Z7496 u118 118),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,Z3704⟩⟩,⟨⟨⟨Z182,Z4768,Z182,Z182⟩,⟨(R Z1146 u118 118),Z5580,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R u112 Z2070 112),Z6747,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3052,(R Z7829 u119 119),Z3052,Z3052⟩⟩,⟨⟨(R Z348 u67 67),Z4981,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u89 Z1397 89),Z5871,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2269 112),(R Z7018 u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5144,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1573 32),(R Z6154 u119 119),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2436 112),(R Z7327 u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3489⟩,⟨⟨Z936,Z5314,Z936,Z936⟩,⟨Z1831,(R Z6432 u118 118),Z1831,Z1831⟩,⟨Z2796,Z7549,Z2796,Z2796⟩,Z3810⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4817,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1196 u119 119),Z5652,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R (R Z2135 u73 73) u97 97),Z6811,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,(R (R Z3127 u53 53) u57 57)⟩,⟨⟨Z404,Z5053,Z404,Z404⟩,⟨(R u32 Z1431 32),Z5992,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u101 Z2326 101),Z7082,(R u101 Z2326 101),(R u101 Z2326 101)⟩,Z3333⟩,⟨⟨(R u10 Z677 10),Z5189,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u96 Z1606 96),(R Z6274 u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2479 112),(R Z7392 u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3531⟩,⟨⟨Z1017,Z5430,Z1017,Z1017⟩,⟨(R u101 Z1899 101),Z6484,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u113 Z2933 113),Z7577,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1072,Z5476,Z1072,Z1072⟩,⟨(R u101 Z1955 101),Z6644,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨Z2991,Z7631,Z2991,Z2991⟩⟩,⟨⟨Z287,Z4896,Z287,Z287⟩,⟨(R u96 Z1244 96),Z5749,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2192,Z6894,Z2192,Z2192⟩,Z3175⟩,⟨⟨(R Z534 u9 9),Z5088,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1500,Z6054,Z1500,Z1500⟩,⟨(R u112 Z2376 112),Z7116,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3412⟩,⟨⟨Z771,Z5257,Z771,Z771⟩,⟨(R u96 Z1655 96),(R Z6332 u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7451,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3654⟩⟩,⟨⟨⟨Z150,Z4750,Z150,Z150⟩,⟨Z1119,Z5506,Z1119,Z1119⟩,⟨(R u48 Z2039 48),Z6710,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3026,Z7752,Z3026,Z3026⟩⟩,⟨⟨Z310,Z4941,Z310,Z310⟩,⟨(R u89 Z1338 89),Z5848,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2238,Z6958,Z2238,Z2238⟩,Z3224⟩,⟨⟨(R Z612 u74 74),Z5122,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1534 32),Z6110,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2408 48),Z7293,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3452⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5280,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1758,(R Z6388 u119 119),Z1758,Z1758⟩,⟨(R u113 Z2725 113),Z7500,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3733⟩⟩,⟨⟨⟨Z187,Z4774,Z187,Z187⟩,⟨Z1160,Z5586,Z1160,Z1160⟩,⟨(R u112 Z2076 112),Z6777,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3078 u52 52),(R Z7849 u119 119),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z354,Z4992,Z354,Z354⟩,⟨(R u89 Z1401 89),(R Z5934 u118 118),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u112 Z2279 112),(R Z7032 u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z652,Z5152,Z652,Z652⟩,⟨(R u32 Z1577 32),Z6160,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2461 48),Z7331,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3496⟩,⟨⟨(R u51 Z955 51),Z5363,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R Z1844 u52 52),Z6442,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u51 Z2806 51),(R Z7560 u118 118),(R u51 Z2806 51),(R u51 Z2806 51)⟩,Z3817⟩⟩,⟨⟨⟨Z247,Z4831,Z247,Z247⟩,⟨(R Z1200 u119 119),Z5692,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R u10 Z2145 10),Z6816,(R u10 Z2145 10),(R u10 Z2145 10)⟩,Z3133⟩,⟨⟨(R u10 Z475 10),Z5060,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u96 Z1445 96),(R Z6014 u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u101 Z2335 101),Z7092,(R u101 Z2335 101),(R u101 Z2335 101)⟩,Z3341⟩,⟨⟨(R Z720 u74 74),Z5198,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1629 32),Z6282,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2483 112),Z7397,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3589⟩,⟨⟨(R u116 Z1022 116),Z5434,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 Z1906 101),Z6492,(R u101 Z1906 101),(R u101 Z1906 101)⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7594,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3884,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1083,Z5484,Z1083,Z1083⟩,⟨Z1977,(R (R Z6676 u118 118) u119 119),Z1977,Z1977⟩,⟨Z2995,Z7649,Z2995,Z2995⟩⟩,⟨⟨Z292,Z4904,Z292,Z292⟩,⟨(R u89 Z1284 89),Z5785,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R Z2211 u35 35),Z6919,(R Z2211 u35 35),(R Z2211 u35 35)⟩,Z3182⟩,⟨⟨Z545,Z5095,Z545,Z545⟩,⟨(R u89 Z1509 89),Z6074,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2386 112),(R Z7154 u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3424⟩,⟨⟨Z775,Z5261,Z775,Z775⟩,⟨Z1712,Z6340,Z1712,Z1712⟩,⟨(R u116 Z2670 116),(R Z7480 u118 118),(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3672⟩⟩,⟨⟨⟨Z160,Z4754,Z160,Z160⟩,⟨Z1126,Z5531,Z1126,Z1126⟩,⟨(R u48 Z2047 48),Z6734,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3035,(R Z7763 u119 119),Z3035,Z3035⟩⟩,⟨⟨(R Z323 u5 5),Z4953,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨Z1380,Z5859,Z1380,Z1380⟩,⟨(R u48 Z2248 48),(R Z6966 u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3236⟩,⟨⟨(R Z617 u74 74),Z5128,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1548 96),Z6120,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2428 112),Z7310,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3458⟩,⟨⟨Z922,Z5303,Z922,Z922⟩,⟨(R Z1762 u97 97),Z6398,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2750,Z7510,Z2750,Z2750⟩,Z3756⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4799,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1173,Z5618,Z1173,Z1173⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6789 u119 119),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R u116 Z3092 116)⟩,⟨⟨Z374,Z5014,Z374,Z374⟩,⟨Z1406,Z5956,Z1406,Z1406⟩,⟨(R u112 Z2286 112),Z7061,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3321⟩,⟨⟨Z660,Z5173,Z660,Z660⟩,⟨(R u32 Z1582 32),Z6168,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2471 48),(R Z7357 u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3510⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5414,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u99 Z1848 99),Z6447,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2865 u52 52),Z7564,(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z3828⟩⟩,⟨⟨⟨Z267,Z4854,Z267,Z267⟩,⟨(R u32 Z1210 32),Z5707,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2167,Z6826,Z2167,Z2167⟩,Z3140⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z5064,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u96 Z1452 96),Z6024,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u101 Z2341 101),Z7097,(R u101 Z2341 101),(R u101 Z2341 101)⟩,Z3375⟩,⟨⟨Z735,Z5213,Z735,Z735⟩,⟨(R u96 Z1643 96),Z6290,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2507 113),Z7410,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3615⟩,⟨⟨(R u116 Z1028 116),Z5438,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1913 101),(R Z6552 u118 118),(R u101 Z1913 101),(R u101 Z1913 101)⟩,⟨Z2962,(R Z7614 u119 119),Z2962,Z2962⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4734,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1093 u81 81),Z5491,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u99 Z2010 99),(R Z6688 u118 118),(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨(R u51 Z3004 51),Z7671,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z296,Z4916,Z296,Z296⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5813,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u99 Z2224 99),Z6933,(R u99 Z2224 99),(R u99 Z2224 99)⟩,(R Z3205 u118 118)⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5101,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1519,(R Z6088 u119 119),Z1519,Z1519⟩,⟨(R u112 Z2390 112),(R (R Z7163 u118 118) u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3434⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5265,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6348,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u116 Z2674 116),Z7486,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3697⟩⟩,⟨⟨⟨Z178,Z4760,Z178,Z178⟩,⟨Z1142,Z5558,Z1142,Z1142⟩,⟨(R u112 Z2061 112),Z6741,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3046 u115 115),(R Z7824 u118 118),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z336,Z4961,Z336,Z336⟩,⟨(R u89 Z1389 89),Z5865,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u48 Z2255 48),Z6970,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3264⟩,⟨⟨Z628,Z5139,Z628,Z628⟩,⟨(R u96 Z1558 96),Z6132,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2432 112),Z7319,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3464⟩,⟨⟨(R Z931 u81 81),Z5308,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z6410,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7528,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4806,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1185,Z5637,Z1185,Z1185⟩,⟨(R Z2130 u97 97),Z6804,(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3108⟩,⟨⟨Z379,Z5028,Z379,Z379⟩,⟨(R u32 Z1424 32),Z5974,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2314,Z7068,Z2314,Z2314⟩,Z3326⟩,⟨⟨(R Z669 u73 73),Z5183,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1602 96),Z6244,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2475 112),Z7381,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3524⟩,⟨⟨Z992,Z5423,Z992,Z992⟩,⟨(R u116 (R u99 Z1854 99) 116),Z6466,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨(R u113 Z2924 113),(R Z7573 u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3832⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4862,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1219 32),Z5728,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2179,Z6867,Z2179,Z2179⟩,Z3152⟩,⟨⟨Z519,Z5068,Z519,Z519⟩,⟨Z1466,Z6032,Z1466,Z1466⟩,⟨(R u48 Z2350 48),Z7104,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3384⟩,⟨⟨Z740,Z5228,Z740,Z740⟩,⟨(R u96 Z1647 96),Z6300,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z7418 u118 118),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3619⟩,⟨⟨Z1042,Z5453,Z1042,Z1042⟩,⟨(R u101 (R Z1922 u97 97) 101),Z6560,(R u101 (R Z1922 u97 97) 101),(R u101 (R Z1922 u97 97) 101)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7623 u118 118) u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3869⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3877,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5462,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1950,(R Z6634 u118 118),Z1950,Z1950⟩,⟨Z2988,(R Z7628 u119 119),Z2988,Z2988⟩⟩,⟨⟨Z284,Z4875,Z284,Z284⟩,⟨(R u96 Z1236 96),Z5745,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2187 u74 74),(R Z6880 u119 119),(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3157⟩,⟨⟨Z530,Z5077,Z530,Z530⟩,⟨(R u89 Z1497 89),Z6046,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2363 48),(R Z7113 u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3395⟩,⟨⟨Z761,Z5242,Z761,Z761⟩,⟨(R u96 Z1652 96),Z6322,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2558 113),(R Z7430 u119 119),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3637⟩⟩,⟨⟨⟨Z146,Z4743,Z146,Z146⟩,⟨Z1105,Z5502,Z1105,Z1105⟩,⟨(R u48 Z2032 48),(R Z6700 u119 119),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u51 Z3016 51),(R Z7684 u119 119),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z305,Z4927,Z305,Z305⟩,⟨(R u10 Z1327 10),Z5834,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2231,Z6952,Z2231,Z2231⟩,Z3211⟩,⟨⟨(R u10 Z568 10),Z5114,(R u10 Z568 10),(R u10 Z568 10)⟩,⟨(R u32 Z1531 32),Z6098,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2405 48),(R Z7169 u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3446⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5272,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1755,Z6362,Z1755,Z1755⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z7497 u119 119),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3706⟩⟩,⟨⟨⟨Z184,Z4769,Z184,Z184⟩,⟨(R Z1147 u118 118),Z5582,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u112 Z2071 112),Z6766,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3073 u52 52),(R (R Z7843 u118 118) u119 119),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨(R Z349 u67 67),Z4984,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u89 Z1398 89),Z5872,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u112 Z2273 112),(R (R Z7027 u118 118) u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5145,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1574 32),(R Z6155 u119 119),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2437 112),(R Z7328 u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3491⟩,⟨⟨(R u51 Z943 51),Z5342,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1833,(R Z6434 u119 119),Z1833,Z1833⟩,⟨Z2797,Z7550,Z2797,Z2797⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4819,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1197 u119 119),Z5658,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z2136,(R Z6813 u118 118),Z2136,Z2136⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z405,Z5054,Z405,Z405⟩,⟨(R u32 Z1432 32),Z6002,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u101 Z2329 101),Z7085,(R u101 Z2329 101),(R u101 Z2329 101)⟩,Z3335⟩,⟨⟨(R u10 Z678 10),Z5190,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u96 Z1607 96),(R Z6276 u118 118),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2480 112),(R Z7393 u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3533⟩,⟨⟨Z1018,Z5431,Z1018,Z1018⟩,⟨(R u101 Z1900 101),Z6486,(R u101 Z1900 101),(R u101 Z1900 101)⟩,⟨(R u113 (R u89 Z2934 89) 113),Z7590,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,Z5477,Z1076,Z1076⟩,⟨(R u101 Z1957 101),Z6646,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨Z2992,Z7632,Z2992,Z2992⟩⟩,⟨⟨Z289,Z4897,Z289,Z289⟩,⟨(R u96 Z1245 96),Z5750,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2199,(R Z6897 u119 119),Z2199,Z2199⟩,Z3176⟩,⟨⟨(R Z536 u9 9),Z5089,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u89 Z1503 89),Z6056,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2377 112),(R Z7133 u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3417⟩,⟨⟨Z772,Z5258,Z772,Z772⟩,⟨(R u96 Z1656 96),(R Z6334 u119 119),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u116 Z2665 116),(R Z7470 u119 119),(R u116 Z2665 116),(R u116 Z2665 116)⟩,Z3656⟩⟩,⟨⟨⟨Z151,Z4751,Z151,Z151⟩,⟨Z1121,Z5507,Z1121,Z1121⟩,⟨(R u48 Z2041 48),Z6712,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3028,(R (R Z7759 u118 118) u119 119),Z3028,Z3028⟩⟩,⟨⟨Z318,Z4942,Z318,Z318⟩,⟨(R u89 Z1342 89),Z5849,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2242,Z6959,Z2242,Z2242⟩,Z3228⟩,⟨⟨(R Z613 u74 74),Z5124,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1535 32),Z6112,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2409 48),(R Z7303 u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3454⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5284,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1759 u97 97),Z6392,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 (R u101 Z2726 101) 113),Z7502,(R u113 (R u101 Z2726 101) 113),(R u113 (R u101 Z2726 101) 113)⟩,Z3735⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4775,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1161,Z5597,Z1161,Z1161⟩,⟨Z2083,Z6779,Z2083,Z2083⟩,⟨(R u116 Z3080 116),(R Z7851 u119 119),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z356,Z5001,Z356,Z356⟩,⟨(R u89 Z1402 89),(R Z5938 u119 119),(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u112 Z2280 112),(R Z7033 u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3317⟩,⟨⟨Z654,Z5158,Z654,Z654⟩,⟨(R u32 Z1578 32),Z6162,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2462 48),Z7336,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3498⟩,⟨⟨(R Z957 u17 17),Z5368,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u99 Z1845 99),Z6444,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2807,(R Z7561 u119 119),Z2807,Z2807⟩,Z3823⟩⟩,⟨⟨⟨Z261,Z4839,Z261,Z261⟩,⟨(R u32 Z1203 32),Z5704,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u10 Z2146 10),Z6817,(R u10 Z2146 10),(R u10 Z2146 10)⟩,Z3134⟩,⟨⟨(R u10 Z478 10),Z5061,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u96 Z1446 96),Z6018,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u101 Z2336 101),Z7093,(R u101 Z2336 101),(R u101 Z2336 101)⟩,Z3351⟩,⟨⟨Z721,Z5203,Z721,Z721⟩,⟨(R u32 Z1633 32),Z6284,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2484 112),Z7398,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3596⟩,⟨⟨Z1023,Z5435,Z1023,Z1023⟩,⟨(R u101 Z1907 101),Z6542,(R u101 Z1907 101),(R u101 Z1907 101)⟩,⟨Z2946,Z7595,Z2946,Z2946⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3885,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1088,Z5486,Z1088,Z1088⟩,⟨(R (R Z1998 u35 35) u37 37),(R Z6680 u118 118),(R (R Z1998 u35 35) u37 37),(R (R Z1998 u35 35) u37 37)⟩,⟨Z2996,Z7650,Z2996,Z2996⟩⟩,⟨⟨Z293,Z4905,Z293,Z293⟩,⟨(R u89 Z1287 89),Z5788,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R Z2214 u35 35),(R Z6928 u119 119),(R Z2214 u35 35),(R Z2214 u35 35)⟩,Z3184⟩,⟨⟨Z548,Z5097,Z548,Z548⟩,⟨(R u89 Z1510 89),Z6076,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2387 112),Z7155,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3427⟩,⟨⟨Z777,Z5262,Z777,Z777⟩,⟨Z1723,Z6342,Z1723,Z1723⟩,⟨(R u116 Z2671 116),(R Z7481 u118 118),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3675⟩⟩,⟨⟨⟨Z161,Z4757,Z161,Z161⟩,⟨Z1127,Z5534,Z1127,Z1127⟩,⟨(R u48 Z2048 48),Z6735,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3037,(R Z7764 u119 119),Z3037,Z3037⟩⟩,⟨⟨(R Z326 u5 5),Z4955,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1381 u25 25),Z5860,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u48 Z2249 48),(R Z6967 u119 119),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3260⟩,⟨⟨Z618,Z5133,Z618,Z618⟩,⟨(R u96 Z1549 96),Z6122,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2429 112),Z7313,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3460⟩,⟨⟨Z923,Z5304,Z923,Z923⟩,⟨(R Z1763 u97 97),Z6400,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2754,Z7524,Z2754,Z2754⟩,Z3758⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4800,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1175,Z5624,Z1175,Z1175⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6791,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R u116 Z3093 116)⟩,⟨⟨Z375,Z5015,Z375,Z375⟩,⟨Z1411,Z5958,Z1411,Z1411⟩,⟨(R u112 Z2287 112),(R Z7064 u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3322⟩,⟨⟨(R Z665 u73 73),Z5175,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1599 96),Z6234,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2472 112),(R Z7358 u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3515⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5417,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u116 (R u99 Z1850 99) 116),Z6448,(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨(R Z2866 u52 52),Z7566,(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4857,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1215 32),Z5712,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2168,(R Z6844 u119 119),Z2168,Z2168⟩,Z3141⟩,⟨⟨Z512,Z5065,Z512,Z512⟩,⟨(R u96 Z1456 96),Z6026,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2344,Z7100,Z2344,Z2344⟩,Z3378⟩,⟨⟨Z736,Z5214,Z736,Z736⟩,⟨(R u96 Z1644 96),Z6294,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2508 113),Z7411,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3616⟩,⟨⟨(R u116 Z1030 116),Z5439,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 (R Z1918 u97 97) 101),(R Z6554 u119 119),(R u101 (R Z1918 u97 97) 101),(R u101 (R Z1918 u97 97) 101)⟩,⟨Z2965,Z7615,Z2965,Z2965⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4735,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1094 u81 81),Z5492,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u101 (R u99 Z2014 99) 101),(R Z6692 u119 119),(R u101 (R u99 Z2014 99) 101),(R u101 (R u99 Z2014 99) 101)⟩,⟨Z3005,(R (R Z7678 u118 118) u119 119),Z3005,Z3005⟩⟩,⟨⟨Z297,Z4921,Z297,Z297⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5815,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R u99 Z2226 99),(R Z6942 u119 119),(R u99 Z2226 99),(R u99 Z2226 99)⟩,(R Z3206 u118 118)⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5104,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1520 32),Z6090,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2401,(R Z7164 u118 118),Z2401,Z2401⟩,Z3437⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5266,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6350,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u116 (R Z2675 u115 115) 116),Z7489,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z3699⟩⟩,⟨⟨⟨Z179,Z4761,Z179,Z179⟩,⟨(R Z1143 u118 118),Z5564,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R u112 Z2064 112),(R Z6743 u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3047 u115 115),(R Z7825 u118 118),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z340,Z4964,Z340,Z340⟩,⟨(R u89 Z1390 89),Z5868,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u48 Z2259 48),(R Z6978 u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z634,Z5141,Z634,Z634⟩,⟨(R u96 Z1559 96),Z6142,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2433 112),Z7320,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3465⟩,⟨⟨(R Z932 u81 81),Z5309,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z6412,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R u51 Z2792 51),Z7529,(R u51 Z2792 51),(R u51 Z2792 51)⟩,Z3762⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4808,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1186,Z5648,Z1186,Z1186⟩,⟨(R (R Z2131 u73 73) u97 97),Z6805,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3109⟩,⟨⟨Z380,Z5035,Z380,Z380⟩,⟨(R u32 Z1425 32),Z5978,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2317 u37 37),Z7069,(R Z2317 u37 37),(R Z2317 u37 37)⟩,Z3327⟩,⟨⟨(R Z670 u73 73),Z5184,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1603 96),Z6246,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2476 112),(R (R Z7388 u118 118) u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3525⟩,⟨⟨(R Z1014 u52 52),Z5424,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1856 116),(R Z6476 u118 118),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u113 Z2927 113),(R Z7574 u119 119),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3842⟩⟩,⟨⟨⟨Z276,Z4863,Z276,Z276⟩,⟨(R u32 Z1221 32),Z5731,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2183,(R (R Z6874 u118 118) u119 119),Z2183,Z2183⟩,Z3153⟩,⟨⟨Z520,Z5069,Z520,Z520⟩,⟨Z1475,Z6038,Z1475,Z1475⟩,⟨(R u48 Z2351 48),Z7105,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3385⟩,⟨⟨Z746,Z5230,Z746,Z746⟩,⟨(R u96 Z1648 96),Z6302,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z7419 u119 119),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3620⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5454,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u101 (R Z1923 u97 97) 101),Z6562,(R u101 (R Z1923 u97 97) 101),(R u101 (R Z1923 u97 97) 101)⟩,⟨Z2978,(R Z7624 u118 118),Z2978,Z2978⟩,Z3871⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),Z3878,(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,⟨Z1070,Z5463,Z1070,Z1070⟩,⟨(R u101 Z1951 101),(R Z6636 u118 118),(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨Z2989,(R Z7629 u119 119),Z2989,Z2989⟩⟩,⟨⟨Z285,Z4876,Z285,Z285⟩,⟨(R u96 Z1238 96),Z5746,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2188 u74 74),Z6888,(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3158⟩,⟨⟨Z531,Z5078,Z531,Z531⟩,⟨(R u89 Z1498 89),Z6048,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2364 48),(R Z7114 u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3397⟩,⟨⟨Z764,Z5248,Z764,Z764⟩,⟨(R u96 Z1653 96),Z6324,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u51 (R u49 Z2586 49) 51),Z7432,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,Z3639⟩⟩,⟨⟨⟨Z147,Z4744,Z147,Z147⟩,⟨Z1112,Z5504,Z1112,Z1112⟩,⟨(R u48 Z2035 48),Z6704,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u51 Z3017 51),Z7685,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z308,Z4929,Z308,Z308⟩,⟨(R u89 Z1335 89),Z5837,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u99 Z2232 99),(R Z6955 u119 119),(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3222⟩,⟨⟨(R u10 Z581 10),Z5116,(R u10 Z581 10),(R u10 Z581 10)⟩,⟨(R u32 Z1532 32),Z6100,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2406 48),Z7170,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3447⟩,⟨⟨Z883,Z5275,Z883,Z883⟩,⟨Z1756,Z6374,Z1756,Z1756⟩,⟨(R u116 Z2680 116),Z7498,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3716⟩⟩,⟨⟨⟨Z185,Z4771,Z185,Z185⟩,⟨Z1148,Z5583,Z1148,Z1148⟩,⟨(R u112 Z2073 112),Z6769,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3075,(R (R Z7844 u118 118) u119 119),Z3075,Z3075⟩⟩,⟨⟨(R Z352 u67 67),Z4988,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u89 Z1399 89),Z5874,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u112 Z2274 112),(R Z7028 u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z647,Z5146,Z647,Z647⟩,⟨(R u32 Z1575 32),(R Z6156 u119 119),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2456 48),Z7329,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3493⟩,⟨⟨(R u51 Z946 51),Z5353,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R Z1840 u35 35),(R Z6436 u119 119),(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u51 Z2804 51),(R (R Z7557 u118 118) u119 119),(R u51 Z2804 51),(R u51 Z2804 51)⟩,Z3814⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4825,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1198 u119 119),Z5671,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z2139,(R Z6814 u119 119),Z2139,Z2139⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨(R u10 Z471 10),Z5056,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u96 Z1440 96),Z6004,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u101 Z2330 101),Z7088,(R u101 Z2330 101),(R u101 Z2330 101)⟩,Z3337⟩,⟨⟨Z695,Z5192,Z695,Z695⟩,⟨(R u96 Z1608 96),(R Z6278 u119 119),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2481 112),(R Z7394 u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3536⟩,⟨⟨(R u116 Z1019 116),Z5432,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1901 101),Z6488,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u113 Z2936 113),(R Z7592 u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3882,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,Z5479,Z1077,Z1077⟩,⟨(R u101 Z1959 101),Z6648,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z2993,Z7645,Z2993,Z2993⟩⟩,⟨⟨Z290,Z4900,Z290,Z290⟩,⟨(R u96 Z1247 96),Z5752,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2205,Z6898,Z2205,Z2205⟩,Z3179⟩,⟨⟨(R Z538 u9 9),Z5091,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u89 Z1504 89),Z6062,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2378 112),Z7135,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3418⟩,⟨⟨Z773,Z5259,Z773,Z773⟩,⟨(R u96 Z1657 96),(R Z6336 u119 119),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u116 Z2668 116),Z7472,(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3658⟩⟩,⟨⟨⟨Z158,Z4752,Z158,Z158⟩,⟨Z1122,Z5508,Z1122,Z1122⟩,⟨(R u48 Z2044 48),Z6718,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3031,(R Z7760 u118 118),Z3031,Z3031⟩⟩,⟨⟨Z320,Z4947,Z320,Z320⟩,⟨(R Z1359 u74 74),Z5850,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2243 48),Z6961,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3234⟩,⟨⟨(R Z614 u74 74),Z5125,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1546 96),Z6114,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2410 48),Z7305,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3455⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5293,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1760 u97 97),Z6394,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2748,Z7505,Z2748,Z2748⟩,Z3739⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4777,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1164,Z5603,Z1164,Z1164⟩,⟨(R (R Z2105 u9 9) u33 33),Z6780,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R u116 Z3086 116)⟩,⟨⟨Z357,Z5002,Z357,Z357⟩,⟨Z1403,Z5951,Z1403,Z1403⟩,⟨(R u112 Z2281 112),Z7054,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3318⟩,⟨⟨Z658,Z5160,Z658,Z658⟩,⟨(R u32 Z1580 32),Z6164,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2466 48),(R Z7339 u119 119),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3500⟩,⟨⟨Z967,Z5375,Z967,Z967⟩,⟨(R u99 Z1846 99),Z6445,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2840,(R Z7562 u119 119),Z2840,Z2840⟩,Z3826⟩⟩,⟨⟨⟨Z262,Z4848,Z262,Z262⟩,⟨(R u32 Z1206 32),Z5705,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u10 Z2156 10),Z6822,(R u10 Z2156 10),(R u10 Z2156 10)⟩,Z3137⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z5062,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u96 Z1450 96),Z6020,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u101 Z2338 101),Z7094,(R u101 Z2338 101),(R u101 Z2338 101)⟩,Z3352⟩,⟨⟨(R Z723 u74 74),Z5209,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1640 32),Z6286,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2485 112),(R Z7407 u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3613⟩,⟨⟨(R u116 Z1024 116),Z5436,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u101 Z1911 101),Z6544,(R u101 Z1911 101),(R u101 Z1911 101)⟩,⟨Z2958,Z7596,Z2958,Z2958⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3886,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1089 u81 81),Z5487,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u101 (R u99 Z2004 99) 101),(R Z6684 u118 118),(R u101 (R u99 Z2004 99) 101),(R u101 (R u99 Z2004 99) 101)⟩,⟨Z2998,(R Z7669 u119 119),Z2998,Z2998⟩⟩,⟨⟨Z294,Z4910,Z294,Z294⟩,⟨(R u89 Z1293 89),Z5807,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u99 Z2217 99),Z6930,(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3191⟩,⟨⟨Z557,Z5098,Z557,Z557⟩,⟨(R u89 Z1511 89),(R Z6084 u118 118),(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2388 112),Z7156,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3430⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5263,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6344,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u116 Z2672 116),(R Z7483 u119 119),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3677⟩⟩,⟨⟨⟨(R Z162 u2 2),Z4758,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨Z1133,Z5538,Z1133,Z1133⟩,⟨(R u48 Z2050 48),Z6736,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3041,(R Z7765 u119 119),Z3041,Z3041⟩⟩,⟨⟨Z334,Z4957,Z334,Z334⟩,⟨(R Z1383 u25 25),Z5862,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u48 Z2253 48),Z6968,(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R Z3261 u119 119)⟩,⟨⟨Z621,Z5137,Z621,Z621⟩,⟨(R u96 Z1556 96),Z6124,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2430 112),(R Z7316 u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3462⟩,⟨⟨Z926,Z5305,Z926,Z926⟩,⟨(R u99 Z1796 99),Z6402,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7526 u118 118),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4802,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1177,Z5635,Z1177,Z1177⟩,⟨Z2110,Z6793,Z2110,Z2110⟩,Z3101⟩,⟨⟨Z377,Z5016,Z377,Z377⟩,⟨(R u32 Z1419 32),Z5966,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2295,Z7066,Z2295,Z2295⟩,Z3323⟩,⟨⟨(R Z666 u73 73),Z5176,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1600 96),Z6238,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2473 112),Z7360,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3517⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5418,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u116 (R u99 Z1852 99) 116),Z6454,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨(R (R Z2890 u118 118) u119 119),Z7568,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4858,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1216 32),Z5720,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2170,Z6846,Z2170,Z2170⟩,Z3146⟩,⟨⟨Z517,Z5066,Z517,Z517⟩,⟨(R u96 Z1457 96),Z6028,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2348,(R Z7102 u118 118),Z2348,Z2348⟩,Z3380⟩,⟨⟨Z738,Z5217,Z738,Z738⟩,⟨(R u96 Z1645 96),Z6296,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2515 113),Z7413,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3617⟩,⟨⟨(R u116 Z1031 116),Z5440,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 (R Z1919 u97 97) 101),(R Z6556 u119 119),(R u101 (R Z1919 u97 97) 101),(R u101 (R Z1919 u97 97) 101)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7616,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4736,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1095,Z5493,Z1095,Z1095⟩,⟨(R u101 (R u99 Z2016 99) 101),(R Z6694 u119 119),(R u101 (R u99 Z2016 99) 101),(R u101 (R u99 Z2016 99) 101)⟩,⟨Z3006,(R Z7679 u118 118),Z3006,Z3006⟩⟩,⟨⟨Z298,Z4922,Z298,Z298⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5816,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨Z2228,Z6944,Z2228,Z2228⟩,Z3207⟩,⟨⟨(R Z563 u67 67),Z5105,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1521 32),Z6092,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2402 48),(R Z7165 u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3441⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5267,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1749,Z6352,Z1749,Z1749⟩,⟨(R u116 (R Z2676 u115 115) 116),Z7491,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z3701⟩⟩,⟨⟨⟨Z180,Z4763,Z180,Z180⟩,⟨(R Z1144 u118 118),Z5577,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R u112 Z2065 112),(R Z6744 u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3049 u115 115),(R Z7827 u119 119),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z346,Z4969,Z346,Z346⟩,⟨Z1394,Z5869,Z1394,Z1394⟩,⟨(R u48 Z2260 48),Z6979,(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5142,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1560 96),(R Z6150 u118 118),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2434 112),Z7322,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3467⟩,⟨⟨(R Z933 u81 81),Z5310,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z6422,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R u51 Z2794 51),(R Z7547 u118 118),(R u51 Z2794 51),(R u51 Z2794 51)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4811,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1188,Z5649,Z1188,Z1188⟩,⟨(R (R Z2133 u73 73) u97 97),Z6806,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3115⟩,⟨⟨Z401,Z5039,Z401,Z401⟩,⟨(R u32 Z1426 32),Z5982,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2318,(R Z7078 u119 119),Z2318,Z2318⟩,Z3328⟩,⟨⟨Z671,Z5185,Z671,Z671⟩,⟨(R u96 Z1604 96),Z6254,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2477 112),(R Z7389 u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3527⟩,⟨⟨(R Z1015 u52 52),Z5427,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 Z1858 116),(R Z6478 u119 119),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z7575,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩,Z3845⟩⟩,⟨⟨⟨Z277,Z4865,Z277,Z277⟩,⟨(R u96 Z1229 96),Z5733,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2184 u74 74),(R Z6875 u118 118),(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3154⟩,⟨⟨Z521,Z5070,Z521,Z521⟩,⟨Z1486,Z6040,Z1486,Z1486⟩,⟨(R u48 Z2352 48),Z7106,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3388⟩,⟨⟨Z747,Z5236,Z747,Z747⟩,⟨(R u96 Z1649 96),Z6304,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7420,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3632⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5455,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1924,Z6564,Z1924,Z1924⟩,⟨Z2983,(R Z7625 u118 118),Z2983,Z2983⟩,Z3872⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z3879,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1071,Z5468,Z1071,Z1071⟩,⟨(R u101 Z1954 101),(R Z6640 u119 119),(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z2990,Z7630,Z2990,Z2990⟩⟩,⟨⟨Z286,Z4888,Z286,Z286⟩,⟨(R u96 Z1242 96),Z5748,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2189,Z6889,Z2189,Z2189⟩,Z3163⟩,⟨⟨(R Z533 u9 9),Z5083,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u89 Z1499 89),Z6050,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2375 112),Z7115,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3399⟩,⟨⟨Z765,Z5253,Z765,Z765⟩,⟨(R u96 Z1654 96),(R Z6330 u118 118),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u51 (R u49 Z2588 49) 51),(R Z7449 u119 119),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,Z3641⟩⟩,⟨⟨⟨Z148,Z4746,Z148,Z148⟩,⟨Z1114,Z5505,Z1114,Z1114⟩,⟨(R u48 Z2038 48),Z6708,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3018,(R Z7750 u119 119),Z3018,Z3018⟩⟩,⟨⟨Z309,Z4932,Z309,Z309⟩,⟨(R u89 Z1337 89),Z5847,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u99 Z2235 99),Z6956,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3223⟩,⟨⟨Z590,Z5117,Z590,Z590⟩,⟨(R u32 Z1533 32),Z6106,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2407 48),Z7172,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3451⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5277,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1757,(R Z6384 u118 118),Z1757,Z1757⟩,⟨(R u113 (R u101 Z2724 101) 113),Z7499,(R u113 (R u101 Z2724 101) 113),(R u113 (R u101 Z2724 101) 113)⟩,Z3719⟩⟩,⟨⟨⟨Z186,Z4773,Z186,Z186⟩,⟨Z1149,Z5584,Z1149,Z1149⟩,⟨(R u112 Z2074 112),(R Z6775 u119 119),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3077 u52 52),(R (R Z7845 u118 118) u119 119),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z353,Z4989,Z353,Z353⟩,⟨(R u89 Z1400 89),Z5895,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u112 Z2275 112),(R Z7031 u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z648,Z5147,Z648,Z648⟩,⟨(R u32 Z1576 32),Z6158,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2457 48),Z7330,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3495⟩,⟨⟨(R u51 Z954 51),Z5362,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R (R Z1843 u35 35) u52 52),Z6440,(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R u51 Z2805 51),(R Z7558 u118 118),(R u51 Z2805 51),(R u51 Z2805 51)⟩,Z3816⟩⟩,⟨⟨⟨(R u101 (R u65 Z239 65) 101),Z4828,(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,⟨(R Z1199 u119 119),Z5679,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2144,Z6815,Z2144,Z2144⟩,Z3132⟩,⟨⟨(R u10 Z472 10),Z5058,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u96 Z1444 96),(R Z6012 u118 118),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u101 Z2332 101),(R Z7091 u119 119),(R u101 Z2332 101),(R u101 Z2332 101)⟩,Z3339⟩,⟨⟨Z706,Z5197,Z706,Z706⟩,⟨(R u32 Z1628 32),(R Z6280 u119 119),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2482 112),Z7395,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3572⟩,⟨⟨Z1021,Z5433,Z1021,Z1021⟩,⟨(R u101 Z1905 101),Z6490,(R u101 Z1905 101),(R u101 Z1905 101)⟩,⟨(R u113 (R u89 Z2937 89) 113),(R Z7593 u119 119),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3883,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1078,Z5480,Z1078,Z1078⟩,⟨(R Z1976 u118 118),Z6652,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2994,(R Z7648 u119 119),Z2994,Z2994⟩⟩,⟨⟨Z291,Z4903,Z291,Z291⟩,⟨(R u89 Z1281 89),Z5760,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R Z2210 u35 35),Z6899,(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3181⟩,⟨⟨Z544,Z5093,Z544,Z544⟩,⟨(R u89 Z1505 89),Z6063,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2385 112),(R Z7153 u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3420⟩,⟨⟨Z774,Z5260,Z774,Z774⟩,⟨(R u96 Z1658 96),Z6338,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u116 Z2669 116),(R (R Z7479 u118 118) u119 119),(R u116 Z2669 116),(R u116 Z2669 116)⟩,Z3660⟩⟩,⟨⟨⟨Z159,Z4753,Z159,Z159⟩,⟨Z1124,Z5511,Z1124,Z1124⟩,⟨(R u48 Z2045 48),Z6732,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3032,(R Z7761 u118 118),Z3032,Z3032⟩⟩,⟨⟨(R Z322 u5 5),Z4952,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨Z1360,Z5852,Z1360,Z1360⟩,⟨(R u48 Z2247 48),Z6964,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3235⟩,⟨⟨Z616,Z5127,Z616,Z616⟩,⟨(R u96 Z1547 96),Z6118,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2411 48),Z7307,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3456⟩,⟨⟨Z920,Z5298,Z920,Z920⟩,⟨(R Z1761 u97 97),Z6396,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2749,(R Z7508 u119 119),Z2749,Z2749⟩,Z3741⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4779,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1167,Z5610,Z1167,Z1167⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6783,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R u116 Z3087 116)⟩,⟨⟨Z359,Z5007,Z359,Z359⟩,⟨Z1404,Z5954,Z1404,Z1404⟩,⟨(R u112 Z2285 112),Z7055,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3319⟩,⟨⟨Z659,Z5164,Z659,Z659⟩,⟨(R u32 Z1581 32),Z6166,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2467 48),Z7341,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3505⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5389,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u116 (R u99 Z1847 99) 116),Z6446,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨Z2843,(R Z7563 u119 119),Z2843,Z2843⟩,Z3827⟩⟩,⟨⟨⟨Z263,Z4849,Z263,Z263⟩,⟨(R u32 Z1209 32),Z5706,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2164,(R Z6825 u119 119),Z2164,Z2164⟩,Z3139⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z5063,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u96 Z1451 96),Z6022,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u101 Z2339 101),Z7095,(R u101 Z2339 101),(R u101 Z2339 101)⟩,Z3372⟩,⟨⟨Z724,Z5211,Z724,Z724⟩,⟨(R u32 Z1642 32),Z6288,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2487 112),Z7409,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3614⟩,⟨⟨(R u116 Z1025 116),Z5437,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1912 101),(R Z6550 u118 118),(R u101 Z1912 101),(R u101 Z1912 101)⟩,⟨Z2959,(R Z7613 u118 118),Z2959,Z2959⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4733,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1091 u81 81),Z5490,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u101 Z2007 101),(R Z6686 u118 118),(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z2999,Z7670,Z2999,Z2999⟩⟩,⟨⟨Z295,Z4911,Z295,Z295⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5809,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u99 Z2223 99),Z6932,(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3194⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5100,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1516,(R Z6086 u119 119),Z1516,Z1516⟩,⟨(R u112 Z2389 112),Z7157,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3433⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5264,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6346,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u116 Z2673 116),(R Z7484 u119 119),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3684⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4759,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨Z1138,Z5541,Z1138,Z1138⟩,⟨(R u112 Z2058 112),Z6738,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3044,(R (R Z7823 u118 118) u119 119),Z3044,Z3044⟩⟩,⟨⟨Z335,Z4959,Z335,Z335⟩,⟨(R u89 Z1388 89),Z5864,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u48 Z2254 48),Z6969,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R Z3262 u119 119)⟩,⟨⟨Z622,Z5138,Z622,Z622⟩,⟨(R u96 Z1557 96),Z6130,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2431 112),Z7318,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3463⟩,⟨⟨Z927,Z5306,Z927,Z927⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z6404,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7527 u119 119),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4805,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1180,Z5636,Z1180,Z1180⟩,⟨Z2115,(R Z6802 u119 119),Z2115,Z2115⟩,Z3105⟩,⟨⟨Z378,Z5022,Z378,Z378⟩,⟨(R u32 Z1420 32),Z5970,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2301,Z7067,Z2301,Z2301⟩,Z3325⟩,⟨⟨(R Z667 u73 73),Z5177,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1601 96),Z6242,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2474 112),(R Z7379 u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3521⟩,⟨⟨Z989,Z5422,Z989,Z989⟩,⟨(R u99 Z1853 99),Z6456,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u113 Z2921 113),Z7571,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3831⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4861,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1218 32),Z5724,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2176,(R Z6865 u119 119),Z2176,Z2176⟩,Z3147⟩,⟨⟨Z518,Z5067,Z518,Z518⟩,⟨(R u96 Z1458 96),Z6030,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2349 48),(R Z7103 u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3382⟩,⟨⟨Z739,Z5221,Z739,Z739⟩,⟨(R u96 Z1646 96),Z6298,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z7416,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3618⟩,⟨⟨Z1036,Z5442,Z1036,Z1036⟩,⟨(R u101 (R Z1920 u97 97) 101),Z6558,(R u101 (R Z1920 u97 97) 101),(R u101 (R Z1920 u97 97) 101)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7617,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4740,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1101,Z5499,Z1101,Z1101⟩,⟨(R u99 Z2021 99),(R Z6696 u119 119),(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨(R u51 Z3007 51),(R Z7682 u119 119),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z299,Z4923,Z299,Z299⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5831,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R u99 Z2229 99),Z6946,(R u99 Z2229 99),(R u99 Z2229 99)⟩,(R Z3208 u118 118)⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5106,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1522 32),Z6094,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2403 48),(R Z7167 u119 119),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3443⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5270,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1751,Z6354,Z1751,Z1751⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7494,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,Z3703⟩⟩,⟨⟨⟨Z181,Z4767,Z181,Z181⟩,⟨(R Z1145 u118 118),Z5579,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R u112 Z2067 112),Z6746,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3051 u115 115),(R Z7828 u119 119),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R Z347 u67 67),Z4970,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1395,Z5870,Z1395,Z1395⟩,⟨(R u48 Z2261 48),(R Z6997 u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5143,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1561 96),(R Z6152 u118 118),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2435 112),Z7325,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3488⟩,⟨⟨(R Z934 u81 81),Z5312,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1818,Z6424,Z1818,Z1818⟩,⟨Z2795,(R Z7548 u119 119),Z2795,Z2795⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4812,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1195,Z5650,Z1195,Z1195⟩,⟨(R (R Z2134 u73 73) u97 97),Z6808,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3121⟩,⟨⟨Z403,Z5040,Z403,Z403⟩,⟨(R u32 Z1430 32),Z5990,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2319 u37 37),Z7080,(R Z2319 u37 37),(R Z2319 u37 37)⟩,Z3331⟩,⟨⟨(R u10 Z676 10),Z5186,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u96 Z1605 96),Z6266,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2478 112),(R Z7390 u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3528⟩,⟨⟨Z1016,Z5429,Z1016,Z1016⟩,⟨(R u116 Z1860 116),(R Z6480 u119 119),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2930 113),Z7576,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3847⟩⟩,⟨⟨⟨Z282,Z4866,Z282,Z282⟩,⟨(R u96 Z1232 96),Z5743,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2185 u74 74),(R Z6878 u119 119),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3155⟩,⟨⟨Z522,Z5071,Z522,Z522⟩,⟨(R Z1488 u25 25),Z6042,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u48 Z2361 48),Z7108,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3393⟩,⟨⟨Z748,Z5237,Z748,Z748⟩,⟨(R u96 Z1650 96),Z6310,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2556 113),Z7421,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3633⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5459,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1943,Z6566,Z1943,Z1943⟩,⟨Z2984,(R Z7626 u118 118),Z2984,Z2984⟩,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27864 ok27864)
