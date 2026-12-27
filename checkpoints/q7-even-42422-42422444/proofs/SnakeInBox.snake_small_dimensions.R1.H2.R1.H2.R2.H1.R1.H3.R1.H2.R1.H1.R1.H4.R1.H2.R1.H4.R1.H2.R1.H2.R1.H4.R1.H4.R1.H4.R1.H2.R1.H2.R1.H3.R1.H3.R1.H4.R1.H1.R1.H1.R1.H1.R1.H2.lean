import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s10742 : Store4 := (node (node (node (node (node (lf 22541666230281) (lf 5436416017) (lf 7822320286348798918672) (lf 22541666230281)) (node (lf 10671595675) (lf 106390194915959185433296928) (lf 1157536164438687758) (lf 10671595675)) (node (lf 11879686313) (lf 1144052860663316666) (lf 11006165028) (lf 11879686313)) (node (lf 1056817) (lf 3293509) (lf 1056817) (lf 1056817))) (node (node (lf 1663131) (lf 65426915254343) (lf 8855401009271242670104) (lf 1663131)) (node (lf 1319071) (lf 1621357445551554600) (lf 78074452492296) (lf 1319071)) (node (lf 1098981675520925860) (lf 2105593) (lf 16375513126) (lf 1098981675520925860)) (node (lf 14228717765) (lf 3408225) (lf 14228717765) (lf 14228717765))) (node (node (lf 1215997190170869775) (lf 1794139) (lf 9298239962830412316700) (lf 1215997190170869775)) (node (lf 1384489) (lf 1974481) (lf 909804095509250060) (lf 1384489)) (node (lf 1531963) (lf 3457297) (lf 1126010965704917042) (lf 1531963)) (node (lf 118761216090248) (lf 3457393) (lf 118761216090248) (lf 118761216090248))) (node (node (lf 14228357272) (lf 14832853205) (lf 7600959373956556062766) (lf 14228357272)) (node (lf 1342130966965354539) (lf 138554908508340) (lf 9530310670) (lf 1342130966965354539)) (node (lf 12685058221) (lf 3309863) (lf 966726) (lf 12685058221)) (node (lf 13758980237) (lf 3359103) (lf 13758980237) (lf 13758980237)))) (node (node (node (lf 1188989886728896521) (lf 14027432081) (lf 9298239956233342550032) (lf 1188989886728896521)) (node (lf 1302559) (lf 2105567) (lf 10335821850) (lf 1302559)) (node (lf 3691421747) (lf 14020102025499227422780) (lf 11006427172) (lf 3691421747)) (node (lf 1564849) (lf 3260743) (lf 1564849) (lf 1564849))) (node (node (lf 1207006484530069517) (lf 1777753) (lf 7822176177757792567324) (lf 1207006484530069517)) (node (lf 1351717) (lf 7181262891) (lf 9127215112) (lf 1351717)) (node (lf 3825655849) (lf 3350935) (lf 137447141163050) (lf 3825655849)) (node (lf 179226167328839) (lf 3539297) (lf 179226167328839) (lf 179226167328839))) (node (node (lf 11745239183) (lf 138003676356811) (lf 8855337962174994251806) (lf 11745239183)) (node (lf 57727649128487) (lf 7852679219) (lf 9396092940) (lf 57727649128487)) (node (lf 67623924883483) (lf 3473693) (lf 16778215474) (lf 67623924883483)) (node (lf 1486246157188956235) (lf 3342709) (lf 1486246157188956235) (lf 1486246157188956235))) (node (node (lf 117659959279768) (lf 14832803997) (lf 7822347338732888768584) (lf 117659959279768)) (node (lf 33538124898341) (lf 13798705064518622036022) (lf 90170288537626) (lf 33538124898341)) (node (lf 16980091053) (lf 3244331) (lf 13556957258) (lf 16980091053)) (node (lf 8117504253868195217548) (lf 7600743184681767469072) (lf 8117504253868195217548) (lf 8117504253868195217548)))) (node (node (node (lf 109961364504713) (lf 64327403610181) (lf 7896107267041817853976) (lf 109961364504713)) (node (lf 12819095707) (lf 1777873) (lf 344097) (lf 12819095707)) (node (lf 11289920815357227335731) (lf 2089087) (lf 11006820388) (lf 11289920815357227335731)) (node (lf 1515697) (lf 3244363) (lf 1515697) (lf 1515697))) (node (node (lf 13758603405) (lf 5973385241) (lf 7600959364060951412764) (lf 13758603405)) (node (lf 160532187676709) (lf 16913399980) (lf 639588116256112652) (lf 160532187676709)) (node (lf 12416639157) (lf 3178761) (lf 852010) (lf 12416639157)) (node (lf 57729259987013) (lf 3260771) (lf 57729259987013) (lf 57729259987013))) (node (node (lf 82209907429036952849072136) (lf 1126020867820175514) (lf 9150485872852442087464) (lf 82209907429036952849072136)) (node (lf 97318121808009) (lf 2007157) (lf 90169483231246) (lf 97318121808009)) (node (lf 137451571470490) (lf 3178789) (lf 13153910852) (lf 137451571470490)) (node (lf 1679437) (lf 3449251) (lf 1679437) (lf 1679437))) (node (node (lf 10330573028833030774792) (lf 6376054863) (lf 9298239987019668127816) (lf 10330573028833030774792)) (node (lf 846773498580074636) (lf 140754200461496) (lf 84669375070234) (lf 846773498580074636)) (node (lf 4228243487) (lf 3326259) (lf 16778215528) (lf 4228243487)) (node (lf 14027448523) (lf 7379400270195359711248) (lf 14027448523) (lf 14027448523)))) (node (node (node (lf 1269901) (lf 16443449557) (lf 8855364980474223640600) (lf 1269901)) (node (lf 270367) (lf 942187) (lf 2105394) (lf 270367)) (node (lf 11363716799950966136882) (lf 1056893) (lf 13153894438) (lf 11363716799950966136882)) (node (lf 178126521434181) (lf 3424599) (lf 178126521434181) (lf 178126521434181))) (node (node (lf 25840603766799) (lf 14564368585) (lf 9298059818845317169180) (lf 25840603766799)) (node (lf 12081004709) (lf 2089167) (lf 9224065668171392303116) (lf 12081004709)) (node (lf 16711622837) (lf 3211535) (lf 13153894450) (lf 16711622837)) (node (lf 114912455598217) (lf 3211625) (lf 114912455598217) (lf 114912455598217))) (node (node (lf 7674638256168252850312) (lf 6241869853) (lf 9298113868637915480104) (lf 7674638256168252850312)) (node (lf 101166412497032) (lf 139104664330421) (lf 9529868302) (lf 101166412497032)) (node (lf 4094074909) (lf 3162407) (lf 137452107808836) (lf 4094074909)) (node (lf 51132458639373) (lf 3391869) (lf 51132458639373) (lf 51132458639373))) (node (node (lf 3959660571) (lf 17114587355) (lf 9298239993616737894484) (lf 3959660571)) (node (lf 7583703087) (lf 69827377979451) (lf 10335617050) (lf 7583703087)) (node (lf 17114325167) (lf 3522881) (lf 17114325167) (lf 17114325167)) (node (lf 5436465225) (lf 7895963147455695224848) (lf 5436465225) (lf 5436465225))))) (node (node (node (node (lf 40134926016521) (lf 7583965201) (lf 7896107262643771342864) (lf 40134926016521)) (node (lf 120409073885339) (lf 1827037) (lf 141297579278362) (lf 120409073885339)) (node (lf 11879686289) (lf 138555311210682) (lf 11006197796) (lf 11879686289)) (node (lf 96718788214909369626001440) (lf 3162439) (lf 96718788214909369626001440) (lf 96718788214909369626001440))) (node (node (lf 111061010333836) (lf 65427317907527) (lf 9298239960631389061144) (lf 111061010333836)) (node (lf 1319069) (lf 1621361843598065704) (lf 84671522357256) (lf 1319069)) (node (lf 1499191) (lf 2105585) (lf 966694) (lf 1499191)) (node (lf 14228750533) (lf 3440993) (lf 14228750533) (lf 14228750533))) (node (node (lf 1216014783430656015) (lf 67626072629275) (lf 7379481342685233922078) (lf 1216014783430656015)) (node (lf 26940786663461) (lf 1974449) (lf 9395650572) (lf 26940786663461)) (node (lf 32439015923739) (lf 3424537) (lf 852018) (lf 32439015923739)) (node (lf 1663051) (lf 3506545) (lf 1663051) (lf 1663051))) (node (node (lf 14228553880) (lf 14832853197) (lf 7822320302841473335342) (lf 14228553880)) (node (lf 1342130966965370923) (lf 1135043461982617780) (lf 134149948997646) (lf 1342130966965370923)) (node (lf 12685058205) (lf 3326247) (lf 16778215494) (lf 12685058205)) (node (lf 14027432133) (lf 3383707) (lf 14027432133) (lf 14027432133)))) (node (node (node (lf 1188989886728962057) (lf 16174948553) (lf 7822122132363240767512) (lf 1188989886728962057)) (node (lf 10551960982613844549658) (lf 1826977) (lf 17248239642) (lf 10551960982613844549658)) (node (lf 7717953587) (lf 14020102025498824769596) (lf 111061680865316) (lf 7717953587)) (node (lf 2105535) (lf 3293511) (lf 2105535) (lf 2105535))) (node (node (lf 1207006484530167821) (lf 5973401685) (lf 7895963154052764991516) (lf 1207006484530167821)) (node (lf 29140078370853) (lf 16980517069) (lf 9127378952) (lf 29140078370853)) (node (lf 8120639543) (lf 3482023) (lf 13153894442) (lf 8120639543)) (node (lf 1646665) (lf 3162467) (lf 1646665) (lf 1646665))) (node (node (lf 927837191354318991) (lf 138003676356763) (lf 7600959370658021179432) (lf 927837191354318991)) (node (lf 57728185999399) (lf 8255365235) (lf 9396207628) (lf 57728185999399)) (node (lf 138001394393243) (lf 3522845) (lf 134148338384946) (lf 138001394393243)) (node (lf 1486246157188972619) (lf 3211639) (lf 1486246157188972619) (lf 1486246157188972619))) (node (node (lf 14362787992) (lf 16980353229) (lf 8855365006862502707272) (lf 14362787992)) (node (lf 24741897609229) (lf 2039929) (lf 10335076378) (lf 24741897609229)) (node (lf 4228341815) (lf 3309867) (lf 137452510462026) (lf 4228341815)) (node (lf 1695823) (lf 7895891089861657165840) (lf 1695823) (lf 1695823)))) (node (node (node (lf 109962438312073) (lf 64327672045637) (lf 8855337958876459368472) (lf 109962438312073)) (node (lf 14966579343) (lf 1777825) (lf 1056810) (lf 14966579343)) (node (lf 1482805) (lf 14093889002893577273406) (lf 137449960325156) (lf 1482805)) (node (lf 2105521) (lf 3293515) (lf 2105521) (lf 2105521))) (node (node (lf 112711552966797) (lf 14564384981) (lf 7822320292945868685340) (lf 112711552966797)) (node (lf 99517413531813) (lf 16107798700) (lf 78074720927756) (lf 99517413531813)) (node (lf 12416639145) (lf 3211529) (lf 16375513130) (lf 12416639145)) (node (lf 40136939708425) (lf 3309923) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 114908697059465) (lf 1126021967331803290) (lf 9298059825442386935848) (lf 114908697059465)) (node (lf 101716168319113) (lf 66528305913909) (lf 9529769998) (lf 101716168319113)) (node (lf 137451705688218) (lf 3195173) (lf 111063828348996) (lf 137451705688218)) (node (lf 44535388921925) (lf 3187075) (lf 44535388921925) (lf 44535388921925))) (node (node (lf 10330573028833030774792) (lf 8523604047) (lf 8855392031758801862734) (lf 10330573028833030774792)) (node (lf 1433647) (lf 140754200232120) (lf 107762474844186) (lf 1433647)) (node (lf 12819325111) (lf 3473717) (lf 16375529588) (lf 12819325111)) (node (lf 14966972619) (lf 7379409277394614468624) (lf 14966972619) (lf 14966972619)))) (node (node (node (lf 1663117) (lf 14832804037) (lf 7896161310237346398232) (lf 1663117)) (node (lf 270365) (lf 23757471850) (lf 141304022384690) (lf 270365)) (node (lf 12416622757) (lf 1056881) (lf 573478) (lf 12416622757)) (node (lf 178126521466949) (lf 3539291) (lf 178126521466949) (lf 178126521466949))) (node (node (lf 43432789811215) (lf 16711885013) (lf 8855364982673246896156) (lf 43432789811215)) (node (lf 161631296618535) (lf 139654084542638) (lf 90169349013516) (lf 161631296618535)) (node (lf 12416524441) (lf 3244303) (lf 573490) (lf 12416524441)) (node (lf 119310502109321) (lf 3309929) (lf 119310502109321) (lf 119310502109321))) (node (node (lf 417819) (lf 8389369941) (lf 8855401018067335692328) (lf 417819)) (node (lf 101166882300040) (lf 138555110105300) (lf 107761669537806) (lf 101166882300040)) (node (lf 8389107741) (lf 3211559) (lf 13556596806) (lf 8389107741)) (node (lf 114912724082885) (lf 3416479) (lf 114912724082885) (lf 114912724082885))) (node (node (lf 3959676955) (lf 14967070879) (lf 9298239994716249522262) (lf 3959676955)) (node (lf 7583703081) (lf 114248065300118170422165562) (lf 134150754304026) (lf 7583703081)) (node (lf 17114325151) (lf 3547567) (lf 17114325151) (lf 17114325151)) (node (lf 7583965263) (lf 9297915697060171284496) (lf 7583965263) (lf 7583965263))))) (node (node (node (node (lf 40134926082057) (lf 14027432137) (lf 8855337954478412857360) (lf 40134926082057)) (node (lf 10478164998020239958042) (lf 1827033) (lf 141297579343898) (lf 10478164998020239958042)) (node (lf 16174686381) (lf 2072701) (lf 11006263332) (lf 16174686381)) (node (lf 1564861) (lf 3211591) (lf 1564861) (lf 1564861))) (node (node (lf 42334217707533) (lf 1540295950055702615) (lf 7379454319987958022172) (lf 42334217707533)) (node (lf 1319065) (lf 8255266891) (lf 90169080578056) (lf 1319065)) (node (lf 65424633258023) (lf 3219847) (lf 111055640870954) (lf 65424633258023)) (node (lf 179225630408775) (lf 3473761) (lf 179225630408775) (lf 179225630408775))) (node (node (lf 1216014783430770703) (lf 12765696389844770185242) (lf 7600959365160463040542) (lf 1216014783430770703)) (node (lf 22542605918217) (lf 7986913395) (lf 1125976880844259340) (lf 22542605918217)) (node (lf 67623924949035) (lf 3473689) (lf 16375513138) (lf 67623924949035)) (node (lf 58829174317131) (lf 3178869) (lf 58829174317131) (lf 58829174317131))) (node (node (lf 12215107736) (lf 14832804045) (lf 8855337970971087274030) (lf 12215107736)) (node (lf 1417261) (lf 66528440148023) (lf 9530425358) (lf 1417261)) (node (lf 16980091061) (lf 3162411) (lf 13556842570) (lf 16980091061)) (node (lf 14832738501) (lf 5756068777307456864272) (lf 14832738501) (lf 14832738501)))) (node (node (node (lf 110512261177481) (lf 14027399313) (lf 7600959361861928157208) (lf 110512261177481)) (node (lf 10551960982613844549646) (lf 1810649) (lf 1157562553523453978) (lf 10551960982613844549646)) (node (lf 3959873587) (lf 16980599029) (lf 11006705700) (lf 3959873587)) (node (lf 1548473) (lf 3342663) (lf 1548473) (lf 1548473))) (node (node (lf 13758505101) (lf 8120901719) (lf 9297915703657241051164) (lf 13758505101)) (node (lf 160531650773029) (lf 16980222125) (lf 111059801817096) (lf 160531650773029)) (node (lf 3825541145) (lf 3514795) (lf 573482) (lf 3825541145)) (node (lf 44535120453701) (lf 3195235) (lf 44535120453701) (lf 44535120453701))) (node (node (lf 1187857) (lf 138003407790235) (lf 7896107275837910876200) (lf 1187857)) (node (lf 57727112241161) (lf 7986896947) (lf 137448349712396) (lf 57727112241161)) (node (lf 138001528610971) (lf 3359007) (lf 1126034055449444402) (lf 138001528610971)) (node (lf 13893214411) (lf 3252619) (lf 13893214411) (lf 13893214411))) (node (node (lf 1253401) (lf 14832738461) (lf 8855392028460266979400) (lf 1253401)) (node (lf 11879686285) (lf 66528440393833) (lf 10335109146) (lf 11879686285)) (node (lf 4228341791) (lf 3326251) (lf 16375513192) (lf 4228341791)) (node (lf 44535523139655) (lf 9297843639466133225488) (lf 44535523139655) (lf 44535523139655)))) (node (node (node (lf 900812294652559497) (lf 1531287651155116117) (lf 9298059816646293913624) (lf 900812294652559497)) (node (lf 14966841503) (lf 2105553) (lf 2105386) (lf 14966841503)) (node (lf 33538661834789) (lf 17114816703) (lf 344102) (lf 33538661834789)) (node (lf 9445588753034933305504) (lf 3424597) (lf 9445588753034933305504) (lf 9445588753034933305504))) (node (node (lf 918828892453732493) (lf 14564384969) (lf 7896107269240841109532) (lf 918828892453732493)) (node (lf 11544101029) (lf 16913105068) (lf 693631311784656908) (lf 11544101029)) (node (lf 16711622839) (lf 3293449) (lf 966698) (lf 16711622839)) (node (lf 57729259986953) (lf 3342691) (lf 57729259986953) (lf 57729259986953))) (node (node (lf 7674566190327676371080) (lf 6241869909) (lf 8855364989270316662824) (lf 7674566190327676371080)) (node (lf 101166882300068) (lf 13724936103172250681396) (lf 9529802766) (lf 101166882300068)) (node (lf 8389107771) (lf 3309861) (lf 9224281871739832057924) (lf 8389107771)) (node (lf 51132458688581) (lf 3219847) (lf 51132458688581) (lf 51132458688581))) (node (node (lf 1253513) (lf 6375989279) (lf 9298239990318203011150) (lf 1253513)) (node (lf 25841409253391) (lf 1153058410180837560) (lf 10335338522) (lf 25841409253391)) (node (lf 12819325087) (lf 3350935) (lf 137455329034356) (lf 12819325087)) (node (lf 999913480378728590) (lf 7379454313390888255504) (lf 999913480378728590) (lf 999913480378728590)))) (node (node (node (lf 1269903) (lf 16443416773) (lf 8855392002071987912728) (lf 1269903)) (node (lf 270361) (lf 62129453998121) (lf 966689) (lf 270361)) (node (lf 12685058213) (lf 2105599) (lf 13556596774) (lf 12685058213)) (node (lf 117111747322053) (lf 3318163) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 43433863553039) (lf 16711885001) (lf 8855392004271011168284) (lf 43433863553039)) (node (lf 161631833489447) (lf 1974385) (lf 9395552268) (lf 161631833489447)) (node (lf 16711622825) (lf 3293455) (lf 13556596786) (lf 16711622825)) (node (lf 114362699776136) (lf 3342697) (lf 114362699776136) (lf 114362699776136))) (node (node (lf 14295670941) (lf 6241820701) (lf 9298122875837170237480) (lf 14295670941)) (node (lf 1342104577880981547) (lf 138555110105268) (lf 9530032142) (lf 1342104577880981547)) (node (lf 12685107381) (lf 3227943) (lf 852038) (lf 12685107381)) (node (lf 121509793849541) (lf 3473789) (lf 121509793849541) (lf 121509793849541))) (node (node (lf 6107160603) (lf 14967038111) (lf 76969169657868) (lf 6107160603)) (node (lf 7583703057) (lf 139654890217690) (lf 10335731738) (lf 7583703057)) (node (lf 466993) (lf 3178821) (lf 466993) (lf 466993)) (node (lf 5436465169) (lf 7379481334988652527632) (lf 5436465169) (lf 5436465169))))) (node (node (node (node (lf 1188989885655154697) (lf 16174948557) (lf 8855391997673941401616) (lf 1188989885655154697)) (node (lf 8117414157133615939724) (lf 1827025) (lf 10335035418) (lf 8117414157133615939724)) (node (lf 11879653521) (lf 14020102025499227619420) (lf 107763145932836) (lf 11879653521)) (node (lf 1564857) (lf 3227975) (lf 1564857) (lf 1564857))) (node (node (lf 42334217805837) (lf 14899937495) (lf 7600815248872875294748) (lf 42334217805837)) (node (lf 1319057) (lf 8255266859) (lf 9127149576) (lf 1319057)) (node (lf 12752191671) (lf 3318163) (lf 409642) (lf 12752191671)) (node (lf 179226167279687) (lf 3490145) (lf 179226167279687) (lf 179226167279687))) (node (node (lf 10671497359) (lf 138003542139083) (lf 7822320294045380313118) (lf 10671497359)) (node (lf 57727112241189) (lf 8255348851) (lf 111060070252556) (lf 57727112241189)) (node (lf 67623924949019) (lf 3522841) (lf 966706) (lf 67623924949019)) (node (lf 1486246156383649867) (lf 3195253) (lf 1486246156383649867) (lf 1486246156383649867))) (node (node (lf 14362591384) (lf 16980353237) (lf 9298239972726016966702) (lf 14362591384)) (node (lf 26941055131685) (lf 13798732086666477846582) (lf 137448483930126) (lf 26941055131685)) (node (lf 12684992669) (lf 3195179) (lf 134153975529546) (lf 12684992669)) (node (lf 13758931085) (lf 7379382255796850196496) (lf 13758931085) (lf 13758931085)))) (node (node (node (lf 92369178460297) (lf 1744981) (lf 7822320290746845429784) (lf 92369178460297)) (node (lf 10671579279) (lf 2105565) (lf 17247387690) (lf 10671579279)) (node (lf 7717969971) (lf 9445872513900345000124) (lf 134151425392676) (lf 7717969971)) (node (lf 1548465) (lf 3195211) (lf 1548465) (lf 1548465))) (node (node (lf 11611119757) (lf 5973385289) (lf 8043618171436002656284) (lf 11611119757)) (node (lf 160532187643941) (lf 16913400012) (lf 9127657480) (lf 160532187643941)) (node (lf 8120639513) (lf 3547567) (lf 13556596778) (lf 8120639513)) (node (lf 48933166964805) (lf 3228003) (lf 48933166964805) (lf 48933166964805))) (node (node (lf 9346855575561) (lf 999920078253801626) (lf 8855337967672552390696) (lf 9346855575561)) (node (lf 57727112224777) (lf 8255332403) (lf 84671925010446) (lf 57727112224777)) (node (lf 104466222637210) (lf 3522847) (lf 137447141720114) (lf 104466222637210)) (node (lf 119860593524939) (lf 3277175) (lf 119860593524939) (lf 119860593524939))) (node (node (lf 1261056277933719577) (lf 6376087583) (lf 9298113886230101524552) (lf 1261056277933719577)) (node (lf 11611185293) (lf 140754200461528) (lf 10335174682) (lf 11611185293)) (node (lf 8523341883) (lf 3195187) (lf 966760) (lf 8523341883)) (node (lf 43435743043599) (lf 6198808649475800924176) (lf 43435743043599) (lf 43435743043599)))) (node (node (node (lf 1171597) (lf 14564368581) (lf 7822347312344609701912) (lf 1171597)) (node (lf 8191210140627843104910) (lf 9445732885817342951584) (lf 141304022384682) (lf 8191210140627843104910)) (node (lf 64324987412517) (lf 1056895) (lf 409638) (lf 64324987412517)) (node (lf 178125984563269) (lf 3539285) (lf 178125984563269) (lf 178125984563269))) (node (node (lf 1171471) (lf 16711885015) (lf 8855337961075482624028) (lf 1171471)) (node (lf 12080971941) (lf 2089201) (lf 84671790792716) (lf 12080971941)) (node (lf 12416622761) (lf 3293453) (lf 16778215466) (lf 12416622761)) (node (lf 57729259970569) (lf 3178857) (lf 57729259970569) (lf 57729259970569))) (node (node (lf 7674638256168252850316) (lf 6241869901) (lf 9298086847040151207976) (lf 7674638256168252850316)) (node (lf 96768365985928) (lf 13724918087124272185396) (lf 909805195020877838) (lf 96768365985928)) (node (lf 4094074925) (lf 3326245) (lf 13154189380) (lf 4094074925)) (node (lf 42336231399437) (lf 3244411) (lf 42336231399437) (lf 42336231399437))) (node (node (lf 1777817) (lf 14967070935) (lf 8855401042256591503444) (lf 1777817)) (node (lf 104465417232526) (lf 2056315) (lf 111061009776666) (lf 104465417232526)) (node (lf 12819292319) (lf 3375425) (lf 16778215542) (lf 12819292319)) (node (lf 5436465229) (lf 7600815242275805528080) (lf 5436465229) (lf 5436465229)))) (node (node (node (lf 1663119) (lf 1761367) (lf 9298113859841822457880) (lf 1663119)) (node (lf 270353) (lf 1621361844068098120) (lf 1056886) (lf 270353)) (node (lf 16443154597) (lf 2105597) (lf 852006) (lf 16443154597)) (node (lf 13691846853) (lf 3375457) (lf 13691846853) (lf 13691846853))) (node (node (lf 43433863667727) (lf 16711884953) (lf 8855401011470265925660) (lf 43433863667727)) (node (lf 161631833538599) (lf 1657395039200477232) (lf 9395585036) (lf 161631833538599)) (node (lf 16711622809) (lf 3440913) (lf 111057654333490) (lf 16711622809)) (node (lf 118760746287240) (lf 3285391) (lf 118760746287240) (lf 118760746287240))) (node (node (lf 12080873624) (lf 8389369885) (lf 9298239969427482083368) (lf 12080873624)) (node (lf 1342130966160048171) (lf 136355885252788) (lf 111060204470286) (lf 1342130966160048171)) (node (lf 12685107373) (lf 3260711) (lf 16375513158) (lf 12685107373)) (node (lf 13758980293) (lf 3539325) (lf 13758980293) (lf 13758980293))) (node (node (lf 6107389979) (lf 14966972575) (lf 76974471397388) (lf 6107389979)) (node (lf 11879702701) (lf 139654890217658) (lf 137449289236506) (lf 11879702701)) (node (lf 1056825) (lf 3195205) (lf 1056825) (lf 1056825)) (node (lf 7583965261) (lf 7600959357463881646096) (lf 7583965261) (lf 7583965261))))))
set_option maxRecDepth 524288 in
private def p10742 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x15f2051c585073d003e00780a300250d1e1a383de8b13168c0d245858b0e07d22c0c2c9059e15d2175c2eb05450d5606780af00160cd41aa417382e6054a2bfc0c70721072e15481ca86bf0d7c19742e5828a038216ac2a9063908c604f8230829b0b1416a40d9858a053206bc0d90322035a0e3c2a9038d091612f8244832b04fc0ca425385ca0a8a128c253050609421ccc0ef016903f610180fc8617097c18540fd81fa0afa118c0fd040608c2112c2d9073208922bec0eb01590ed60d883b486070c3418143c587420d4a19fc0ef067e079c0b2c2b302ca0ad20e2c197038a069219fc0ef0171029e0078013041a029a038c071067e0142171c1d303aa0b62147c28f05c50d6613b8185046a08cc0d042ab83ae065a069c0d3016d09961328184837f0f141ac416582ca0aac0df81a284d70ac4159816504d60c3a25ec1b1054206941c583ba85cb15e41c281a705ca02f224dc23705e50a5e06682a3077a02f20cac23f05e903fe0f3819e81ef03dc07f414b81ee052a0c2c0f7052d054e07b819482a305440c2815286930d5c057432b86560d2224bc1d70af9125619e8354877307bc1dc448f843a0682246c0c70175122e06380ad0b3a02ea1dec59b077907360d881cc865f0b14197437586ea0382242c3d905590df61be819889070b9c19182888903051c1d082a2877316240e3434f83a215f2180c0eb06010d0e1dc80ba850306c41a781a482fb027c14082d906560d0c028817d00e1015602b8055020e004a221c08702c6018a1f1c4bd002e134a18ec0f506390ea609280bc81ff058407f819487230bb415142d585da0b5218ec31d016a03941d44227844e019a18bc3af05360e441c5831686bf0c8c1af43db80b613621eac1ef038d0f4e03a80108627016c27940f181e20c4a1e8c13701b50c5e0f7831703490f3e0d78221034d0f3612081d10641022e137808a878b16441df4295853607bc14a43bf818a02b21dcc57b01bd0ede07a80be876b16940d343b3822e02c21d3c07500250e961d780f506d2037a1d1c1b1034d0e7607a80de85af06ac150414d85da0b5a0a5c14b029a06521bdc23f00c50dd62cb80ac85d30bb40a383cb05d10c5e0e381ab03a2067a118c2bf07820a02045c099011501ce118807281f30c6c07c424586320912042c09b01090c4e18b831280df0274037430b86320c2a183c319060d0afe18d82be86970dec1a5437186ea0dc219bc39d066d0cd61ce833487330f441cc439587a20e521d0c3d507710cce1ea833286f30f4c1e2431f87a60eda14dc3b305350a061d2828085b30e8c14042ad87420a02028c09f00a106fe18f82ac814f029c0df40a3814e0b6202ac0a700a90166053805880af029c02b40878146021a190c2a903910bd619082f485e70c8417942f186420bc2177c32105dd025e0508096861f0c7c187437782ce0dda0c1c18305020e9c1bc43b1818e02f21d6c3ad0aee0b3c2a343ad859a0b2c2a443ab870a0d4a180c30101590e7e1d5829a87370f6c0d343938afe06921a8c1b103310d3e1ed819686830f3405f433d873a0cf2197c2ed05d106a60d482e907120c8e1df83ce863b03041ad43098b021682180c29b08860d4214ac38b03510a261d8829a8327165405e418b876a0a6a0a3c3ad053503de0a3803706460c7c0c9818b01ed051e1448295028e0c8c18f818b0901051e0f581c303260074191831f0562125415481c306460c7c07282af03a2071c1c9839d06d603840a08146852b03dc144c01d091507d60d88196839b0a6c2c281a483270a5414481f501ed062e0e682ae81ef0c8c18e8193031603dc15d4073813604b403941bf8206015a0dec1bd052206fa16cc20d00ad03e607c82be855b0b64133830e848b056c184408d85020d04046408b81160914197834e851f0ab40d14147828e0a3c1804071813a01c20a3c39b073e051c0a4848e873f125c0a1849a86030c7c18e83008737120c246814509090d360a480e086870f441a1433f86860f4419f4341869a0e7a195c32b06810cbe197839a869b0f8c1a643cb87aa0f2a2d4c07500d5169e10e81a28b4b161414d458f823e02e22bec29b0afa071a1e0c32b078115fe0cc83db8b0e0e0a1ecc3db07b111862c080e0888b167405e4381873a0e021a3c32f068d0df614d837d08870f4c1d543e181760cc6004835907a60cc21b1c3630b1e069a1d4c29b0afe037a01cc039007a00ec2214039888a00e423040f181e2060a1d3c32f07510dde051826d0066021a196c32d074e0a02078c37707c60f82059c10102c202cc078435b85360d6c05d45a3808a0cec1c343cd808a0d7419dc3cd06750f5e1e683d687170e741c545a181ea038a2cfc0af0b3b16441ac436d80ea0182194c32906d9163615481cb0b1a038a2c4c5890349166e19483628b1f0ca41c6433987aa0ce2147c28f0512093a24cc58f05350e461e683908917122c02d849886af0ca41ab45998162165e2c883648b2b0a6c1adc35b07aa0eb22c9c0c7015d0dbe2bc836e8b230f4c1a84327864e07222bec57d0721163e1d9858b039516361b5858b873a0e4a193c39305360c9c1d94589870a0e3a2c3c3d306f90c961b3832506b602ea2c2c3ad070b0f541c24583853615fc0714369879a0da21d7c3af0535160614d857f86d215f61e683ae8af70d9c2bcc3d506b5) (ReplayFast.packedGroup 6 0x1202016c0eb01bd009616682c90ae50046004848d0216167a004c0c7028e0e7c2bc8591030202f2003c05b004a13cc00381a303ce001c095805b004a13cc00381a303ca016c01284f3000e06840d1820502b601d40e04007800e016c01284f3094613d40da821d09f613f409784ea800f016c27a805b004a13cc10e84fb0592086c0218007033a06e40ab8009099e00440f581ef09ee073c161827b05a500460d58589034a02241c482d306460372004c093003e0b4c27b84ed017e0372003c05b001200942798075033e00440688209005a015c00f804909ee001c27640098086016c01284f309d213d4032806d091e068427d81170012128c03a805305a6004c00884cf0112030402680af092a0102036c06500b613a427a8043004a13cc0d5806d019e0a0c143828503820b4c044827f01260254267858903de13dc00d8097033a056a067c05b004a13cc274806d01e613f4084820f043a055c27d81b901b2128c1e480cf069104260d1806104da079c22140f380b60422036c1ab00b60094279806d00ee01d40e084a3040a0d540d1811701e50426089811700c603ce10e84fa80cb016c27484f50086087c03281ab034e0e342cd848d09d5037611a821f05060a1c0e084fd00ea0c84091832f09f608740d18061014300c42214065843e016c27a802509e6067c24781a109f6083c08b81e3014209f427e80d9078e0e141e581a7065e06d409184a3009701d4032404380b613d402d84ed00b6010c267804b003e13da025c0f300b6010c26781fd000f0aa406e805b004a13cc0a3839f070a0ccc1e58379034a069c0f5821f0096001c03a81b903760b4c0498157030a068c1368060800f012c02d84a3000e024c02d802509e6005c0848157038204ae146807702b5042602d802509e6081410581a30576083c10e831109f613f417680d902120b9a025c05b004a13cc0cf81a100a6128c003809303c6055a003c04b00ce0134036800680a701d416980110126014c0ab40dd80b6009427981ab036a123c0d084a309f601d4164801109da014c0ab809300ca0b4c091821f09fa007c19784f7017f0c8c15482888087016c275805b01ea13b2012c05b09ea06c40e980bf03d606941408387071a0cec1b4859b09d6006c00f84ed096e133c07a83b70086043401280dc817f016c0e980bf003e133a05fc05b09ea02fc0fa837f0af213ac276805b0b5e13f205fc1d500b6074c0e881cf09da091c124801f099e064414c84fd017e13ec275805b099e13d40d880f5024a04bc14584a3043e01d409540bf80b613f418682af05820adc275818505fe03d410c82650282044c05f419180b606440fec2cd09f9064602d81d3003612dc0ec801f099e13b427a8489090e051c1cf85790b0e06442d784ea83ab016c0e984ff059e13d427f81d503d613b411982a708c2028c1d780e503a20f5c0e78241060a0bea0eac1b1034a0e140a382a709d9074e02d84f709ea016c2448487036213f416681fd01460e7c1da81d503a6161c18f822104460664171832d072a0f0c10a82ed05460a7c07d82be83fb0aa42764191836206640a383b5070a08ac0c841b7824616aa095c12b05a506460d381a5032e09c40fb822483030424057417f836e04ba0bec0eb05c904be092821682431114057406f831e0644090400b836206dc2554009819e06d40578353070a0ccc1d081a70016002415082a3045a04bc03780fd07820d120b7c1b1073607d20adc44300c1025e0e78021012d04060be817f030201c204dc15b0615026604d825f090a091204bc27b012d00ee04c81fd007609d404640f1863605bc17c827301e1036e17a80d701b604042c74135826a08dc035432184fa0192187c157034104ae095809685b303841b285910765050e16c84c5028612e216cc149028a12d20b3c57d05b100be03a805f005e059c134408f811e019a169c07500cd02fe09280bf06de04420c6c18d026e09a2119c4ff028a13ba050c0a10465055e05081568263028409842c381420d6207bc0a101ed052e050814a830b02840c241538142054a14bc1d706410a4e06280ae85170d8c05f40a5814a1682113c1df033d02ee05d804f0661037e15480de842f0bb414b40a58af60eda050c29305160284052822683ff03d4245417781ea02ea0b9c077043201820abc2170436061208cc10101b503460688119002904ae0bb806a8103020404b4119820602d207cc0c703620a0425e81a5072607fc1c1838d0b220c7c2cd80af054602f405d815702560b4c084811906e60f0407c4131826205ca13cc2c304d50986186830305fe09e4130824e85c30cd41c0800b033201b416fc20f00c5029e03a80a684d3017c0318269010d0ace17082db047a099e09c82f282d30acc157816904ce0c3a132c37b05bd07260eb81c8846706840cf823304c907160d881c4869b047c05b4231863608c20afc2a70699053e0af814e85fb0c3417e42b5861a0ad22d7c125076d0166083805884770b74069823a8b5b0c34170423b84760bca2d5c0c10179169628582a50a2514de2d1852f054a14da2d1c2a7055215aa175c11305d60b7a182c3050569167616685228687047c2c780b701ca03041a14597859a14422cac537059e149a24dc1390935161628882cb0a250e5e2a382c50a890d2e1a583968afb0e5410a43df818e)) (q (ReplayFast.packedGroup 6 0x4360da812e82170b7c0cc41098a4e0aa429e410781d61302082c2a702fa03ac2cc409d854e0272081c1e50436068a080c2a90ab503f602d84f481f7008400340df83ce169a06ac0d501be149207cc56f059615c207bc543014614e2079c1d7014503c600b84ba80ef007403b40ed859e0022071c0eb01c101fe16a852680df167428b400f80de01fc054800e81bf0aa4153854081bb016c27b40db816e046405c40bf8b0202fa06ac2a9054a14a205fc0bf058e0b142a740bf8a960b2c2a640a982760632001c0a9000502be09e82f2813b051407582d88073000c28285090006140c00182f70a22049402d809d003a02bc2684003800600e4052c05b003a0272003c05b000d00e600185270072020600b84c2807302cc29e82a90a86031c00180eb06020dd40a08397003a00e203ec0c70601009601283968023087c0d580da800702fc059800301aa1352001c0bf016601f404e82f701ba000c040801080a704941af85ae8007037400180bf00a6049429a4053816614bc29883b100a60d8408b838b0086029429940dd817e01f404e852d016603742b780ab0032132a06ec2cd00220aa4023855c8023006406e4003802202cc05f800301ab137c06a82cd09c90356154800909c1004626a8003800601f400c809c800702fc059807d0006037406a82a901ea1324063801081ab03d4055802d06d60d9419b83810b16164406a855681bb131c0558564810307bc04082a901ea043c0868582800702cc297852b0a5a000c29840db874e06dc2d440d581d6075c14b80b10056066c0cb8255022e0454042822f0696085205fc4d9017e150c29380f5055207fc023848d01ca0d841ae858b06d2038c0a0839706060f3415a40bf816601f404e84d70a7e14940558019098102be0f780808007031c0f781b101f2000c021407f81aa003a037c18f00de09a203ec3db00b602bc05980bf03de149c03dc0f500fe0ce4022807b00fa163203fc2a906ce0e3c2d0807f039502fe02d853c816702cc05f802109d102ce00f801b016503660ef80608167008405940d3893e0892059c0d3016612dc26780ab09f1034e05984ec81a3087c04740cf81d603140df8176817f016c28280b38036007c05940bd89c20f7c25940b380b6150c26184d90156149a057c05b0a7502ae07581fe8143001c2784077891e087401881a3040a07041468077014205ca003c00709f102960d5848e813f044c170408d811a044204ec4f9000e13ba04dc11f0b1e0874147406383160e7c1be8357063e083c17580ae806301d410e81a306da018c0b1803081330f4c1d381070266035204bc391078a02ba04ac20f02260362049c11b01a5020e0dd8082806309b4018808680d70514167806a811b02ac0c94061839e07c4030408b8416089a041c1b90309020615480f5076e02941a0836102da162c0e581c704ae022a039c51700b613aa038c05b09d9017e16582a50315011e06380f506b5004e03a83d30026041c02380d5030e04dc040805e80d70a9c1844069854e04940a280a480cb0bb4162848280c307cc0c240598a92090c29e4049854e0aa42aa403f836a03341d08252807b12cc07584d080770554078403984c20002019c2c505d1005609e80da801b059405c4005841a003402c4003875602b2000c0010b5a020c082830d05b604e40b08153000a01240ba8002800b0c3404940038b5a0c3416d8065093601a2000c30d055e16b404182db02720b4417b82f300ca126c15982910452025c05e80d100660784010837700720004059809480030ddc06080150002000c04e8005007600fc035806104e207e405f803d0811018621d806108e900f604e8271017e1104233825d007a0402035c43f08f601860398347048900fe203843d08f211dc2398201063200fa01dc0050075000e060801500c20804001840b083a107c20d8417063600fe13880988007080404f80030846108404d84188007000c01dc29d095d00061bb800100c2103c20a84110826103404f80ce8073040c00f8056800302741bb80dd000205ec093806a80030004236840108d211bc23184470636097c01c400184ba0004202847108d611942248319007305c401d4001863600041fe83ff07e607ec0b8803f08060274138808c800303ec09680010072080c03840dd87e210dc2188435087210cc067c203013709c406e409581da02541fa8453089a113c225825f019d025604a80df04020c6404d809907ba0f0407e845b04e2115204ac3f907ee02541fd40ed884e10941f78429085610b413881f9013e02fa06fc45908ba115c22f825d019f09c4118406187d60f941f483e7012a0fb2019c083091e033c019806081a30ae404bc5ad061a0b6c09c8083055e126c17982ff0566037c032816101a2025a06fc2fd061a0bfc2d6808305b604e4126814b091e03b406740dd845602fe18c825b017d03460c4814e819f0a3414881e8817f0ab41ec8306817b05e407b4093862a0bfa041c083061a0b6c13385ac81070c3416d82b501260bf417f82b1040e08fc14282630106093c0f0815a8107092c0418185047e018204bc153009205d4034409584e207e418c809881270c3415b82b08113077c1138239034501b607a83250739019611f813f05e5014e0638120809b07bc1a781a280930574098404383de0692020c2c505da) (ReplayFast.packedGroup 6 0xc2b8856f058a157400d8565054a005c00884e0801f000428680030ae2150c08b81050a61001e153853b002a003c01280070026006c1d7836909861364075839c8027007c003c0270a7a001c26c804700260282003c019000e0e940118106800f135c00384b0804f005c01b801d00520e7c2c880ad004e031c278402981d6130a013c3af06d2000c230815f0286001c2a04025801e000c1d64023828e15e41d783690536162c19e838b01ea0e940f7810f00860f542d083b702ee00b407480e7008a095c13781af035a05ac094847f08fa060a009c1ef00f5003e0008504801303140d9809f0525001e1cf8591075e0da414d858b066e03ac180849703ae00a401581c901c60efc05880c303da014403c825902b20cac042400180020eb4003801f0012149c0008549054e003a004c0fb000f001c009802300120b5400b84d8800f002400c80068047004c01182a70012005c0134023801200042a4805b003213fa009c0090a4e016c00c84ec80130024009853a8013004c004800101aa001429e84c303ae03da009c0230a5a00c40094023804a00240008537063a016c0178023096e0074259402380b60c740eb80a3004500be000853700b6009c00e84f6804b00240008537097e14bc0eb80a30a6100260048015800a14e2004c0050012005426d805b003a13ca00ac0050002012418e40018002009400a853b0066007c00a80330a4e006c26c80f50a8e001429c84c3007612a42a180010362151401a80c1005e05da01dc0050a7206cc02783e1019a150a019c0150a7a149c084853b000a005429c854303620b5414d84d907020aac04040278a5e0c7426f4011828e15e414d838b052a00440214015800a005400085510a5a15842ae855f024a05fc255807501f6156c15480a900b600cc06884f4802b00540008027055200f401f80fb03620aa42b48567007615a408684ad0362016c27b801d09be00d42d780c1005d00fe2b2805b004213e201ec0050aa600140108312804f000400285350a5614c429981b1021a129c03a802700770e6406083a9005f0ef41c840278a5612fc01380fb0a5d009e29881d7000e0a040b781ef043e023c26a4015802a051c18e805b0af2009c017803f075203040038399016a007405384a0805f139400e84fc804f016c18e802389f2007427040158002001424880230a5500061a6811f061a000416e821904760052011c14703160e7c2bc83a106e214c41bc81cd0362009c08980230196032429a8533024a0bb4032814d022200ec14f4027816e0304011c3a90a69002629580058012000c0028509004600f40178026807b00bc004800301b601aa017c02f000a14ea017c005005e008407e402f800a00bc018c05b003a13d2017c0050a5a004e08080a8800b002400180050026165c2824013804600160028013004f00240018504800b001400b8005003e040c04d80130a8a151c0848543028e0e7c01f8379095200740178075012a056a009c0a5000b0024001806b0136009400280190012000c035809b0026136400280210012000c035809b002601fc004800300d6026c29e80138012000c035802709aa138401884df0552004c27281250326030401ac0a7016900c60108004804f0014004800300d6008401382d50aca00d404985690ace00c402940358aca15a42b3810d0959009e00280210012000c03585310a5e07bc01380930a6a14cc09282ed035200c610f807500ce16a40488126804f14d4299810d094d0016004800300d60014011c09b0049001600384d9000e008c293801b02120024001806b0036048408d804d03ce03bc07f839900ba001401a40238012008c01380070a4e13642a180f50952130c06681b50175009e0418249050a0a0c06c40138942139408684e2801f0c7426c400d802602640254009801a003c0138595024614dc29880090a4d009e013800f83be022400d82270346169c0b4808b001e0702013c1230a6e009c00b8077017e00c401e80ed0ada0274264403d898601f42a140318ae201f426640278062009c24785a7035607441d68057007a03b427080690add00f62b585630772139a013c0bf004d00c606f80bf007a015c07684e10062157202bc4d9008e150a01ec0bf0ac600c42734027804e03ac01e8047099100c602383170ac9003e00780210061003e00f802100ea003a013c05700b2031c036802680b315b4163857080af0e7c1d285910179009e27182c709cd00360138537004e003404d852f0a5a02fc293831709aa007403840278136040c0ef8089044e068c0b4808b00c207040c2827b023100362d1800d003a054401380dd0a79009e19f801d020600bc08e80870136001c12880bf0a92130c2778059075e0524193842f06d2009c0af400d813602fc057831d013602fc19f84d909c205141d78369028e03841d080e5016a003405c827904d603041e881e300ae0af416b83d282430c7426b40a9863a1372017c0b9003a00bc05440af8ad60484273409b891e0d34057809a824701ac28280db803a016c27440a9816e02a406d40838246067c0d1821b0105048e0ee81db01060c3a090c0f5068602fc16a411b817202dc07280c100d903b615380ec815f08f4057406b80d6134208cc27705a501ae0358501022b02cc01c850a80d71414280851300d6140a087c1ef0931))) (q (q (ReplayFast.packedGroup 4 0x542b14017818e000c0d88063002e133400884be802f006c00185368003004c000806b0032161400b80f08033000408a401780260004286806b0a12007c28585a501e50056008852c8027145428d8519001a1474154851f0a2e01cc2ce801d039a07bc269400f83ee07640b3400980121464290800f0a3a148c162851f0a36145415480a3039a075c0f783e2801f0024006c02100e50026004800b8002141c2ab80030ab200442954009800200242b6850f000615d4008853280130004004800f0016003406b81bd00261444252810d0a09004e00180c7002615dc0088534802706c4176845105de0bc40ca8134802303b4003400d8362000400685690a160bb406382a3012e0eec03a81130702042a006c0010165002e00085090ac2156c063800b0022025a005c0010356002c00f801b001a0f4c03a828700a9003e0008039017e003c28485610ac6017c1ab85930023045c29d400f800200e40d8800f04260844008838b07020aac00980f100d5004e0d881a503da0e8c13880c7038a010424e80d28023070c00083bb05360a942d2857f0aed003e0e18351070214dc14d4009800214342b7855d00060b142b8800f095e00442b2805f054a0d5c004829a8023006c000850d095e132400f84e1019e14c2007c011001e1322008c0010a1a) (ReplayFast.packedGroup 2 0x62c092814506520dc404682e48013004c0008003075a000400980c70006002400b800f0a6e018c03e81b10a59003e00480130002005c0018015001e0044055801f09cd003e29a84930922031c168800f06c20ea4293400f83620e2c1c083a3079e06940fa819904e2003a00ac0030029005e0018017002b)) (q (ReplayFast.packedGroup 1 0x1428a851b0a3a001c269801d00e5001e154806f062d00160068003800a0006000800b0025000600980010006002407c856f000615c429882a7000e) (ReplayFast.packedGroup 0 0x30002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10742 : (runProg 5 (evenMask 217) (s10742,get4 s10742 0) p10742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h9 h41 h50 h51 h66 h67 h74 h75 h85 h89 h105 h114 h115 h118 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u119 (R u115 (R u113 Z2602 113) 115) 119)
  have u123 := (R u119 (R u115 (R u113 Z2612 113) 115) 119)
  have u99 := (R u119 (R u115 (R u113 Z2613 113) 115) 119)
  have u83 := (R u119 (R u115 (R u113 Z2614 113) 115) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have good : Claims4 f s10742 := ⟨⟨⟨⟨⟨Z158,(R u48 Z2048 48),Z4861,Z158⟩,⟨(R u69 Z646 69),(R u48 Z2471 48),Z6140,(R u69 Z646 69)⟩,⟨(R u96 Z1238 96),(R Z3155 u117 117),(R (R (R Z7494 u41 41) u83 83) u105 105),(R u96 Z1238 96)⟩,⟨(R u32 Z1640 32),Z3639,(R u32 Z1640 32),(R u32 Z1640 32)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),Z2197,Z5043,(R u69 (R u65 Z238 65) 69)⟩,⟨(R u112 (R u96 Z813 96) 112),(R (R Z2651 u50 50) u51 51),(R (R Z6741 u41 41) u105 105),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1355 u89 89),(R u112 (R u96 Z3309 96) 112),(R (R (R Z7615 u41 41) u83 83) u105 105),(R Z1355 u89 89)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z3759,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z2295,Z5188,(R (R Z321 u3 3) u5 5)⟩,⟨Z989,(R u119 (R u118 Z2869 118) 119),(R Z6984 u89 89),Z989⟩,⟨Z1466,Z3395,(R Z7711 u89 89),Z1466⟩,⟨(R (R Z1869 u99 99) u116 116),Z3829,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R u112 Z2375 112),Z5543,(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R (R Z1067 u5 5) u17 17),(R (R Z2997 u114 114) u121 121),(R (R (R Z7152 u41 41) u105 105) u116 116),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u96 Z1556 96),Z3505,(R (R (R (R Z7780 u41 41) u99 99) u105 105) u123 123),(R u96 Z1556 96)⟩,⟨(R u118 Z1960 118),Z3880,(R u118 Z1960 118),(R u118 Z1960 118)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R u112 Z2071 112),Z4899,(R (R Z164 u2 2) u3 3)⟩,⟨Z724,(R u112 Z2475 112),(R (R Z6323 u41 41) u105 105),Z724⟩,⟨(R u9 Z1257 9),(R Z3182 u54 54),(R (R (R Z7532 u41 41) u99 99) u105 105),(R u9 Z1257 9)⟩,⟨(R u96 Z1645 96),Z3647,(R u96 Z1645 96),(R u96 Z1645 96)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z2242,Z5081,(R (R Z270 u2 2) u5 5)⟩,⟨Z883,(R u49 Z2700 49),(R (R (R Z6832 u41 41) u89 89) u105 105),Z883⟩,⟨(R u32 Z1418 32),Z3328,(R (R Z7642 u85 85) u89 89),(R u32 Z1418 32)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z3764,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩⟩,⟨⟨(R u69 Z329 69),Z2335,Z5273,(R u69 Z329 69)⟩,⟨Z996,(R u49 Z2902 49),(R (R (R Z7016 u41 41) u105 105) u116 116),Z996⟩,⟨Z1486,Z3455,(R (R (R Z7717 u41 41) u89 89) u105 105),Z1486⟩,⟨(R (R Z1896 u5 5) u33 33),Z3849,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),(R u112 Z2387 112),Z5761,(R u75 (R Z561 u73 73) 75)⟩,⟨Z1100,(R Z3023 u51 51),(R (R Z7404 u41 41) u105 105),Z1100⟩,⟨(R u96 Z1560 96),Z3521,(R (R (R Z7801 u41 41) u105 105) u123 123),(R u96 Z1560 96)⟩,⟨Z1972,Z4743,Z1972,Z1972⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z2150,Z5015,(R (R Z189 u66 66) u67 67)⟩,⟨(R u75 Z762 75),(R u112 Z2481 112),(R (R (R Z6465 u41 41) u85 85) u105 105),(R u75 Z762 75)⟩,⟨(R Z1276 u17 17),Z3211,(R (R (R Z7550 u41 41) u105 105) u123 123),(R Z1276 u17 17)⟩,⟨(R u96 Z1652 96),Z3665,(R u96 Z1652 96),(R u96 Z1652 96)⟩⟩,⟨⟨(R u69 Z282 69),(R u48 Z2255 48),Z5149,(R u69 Z282 69)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R Z6890 u89 89),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1440 96),Z3351,(R (R (R (R Z7667 u41 41) u85 85) u105 105) u116 116),(R u96 Z1440 96)⟩,⟨Z1821,Z3771,Z1821,Z1821⟩⟩,⟨⟨Z378,(R Z2346 u105 105),Z5379,Z378⟩,⟨Z1027,Z2946,(R (R Z7088 u41 41) u105 105),Z1027⟩,⟨(R (R Z1517 u85 85) u89 89),Z3488,(R (R (R Z7734 u41 41) u99 99) u105 105),(R (R Z1517 u85 85) u89 89)⟩,⟨Z1924,Z3861,Z1924,Z1924⟩⟩,⟨⟨(R Z590 u11 11),(R u48 Z2406 48),Z5784,(R Z590 u11 11)⟩,⟨(R Z1142 u85 85),(R (R Z3100 u116 116) u123 123),(R (R Z7438 u89 89) u116 116),(R Z1142 u85 85)⟩,⟨(R u32 Z1580 32),Z3561,(R (R (R Z7822 u41 41) u105 105) u116 116),(R u32 Z1580 32)⟩,⟨(R u119 Z2006 119),Z4758,(R u119 Z2006 119),(R u119 Z2006 119)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R u74 Z2178 74),Z5032,(R u69 (R u65 Z225 65) 69)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u49 Z2499 49),(R (R (R Z6508 u41 41) u89 89) u105 105),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1330 u10 10),(R u48 (R u32 Z3280 32) 48),(R (R (R Z7590 u41 41) u83 83) u105 105),(R Z1330 u10 10)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z3719,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩⟩,⟨⟨Z308,(R u112 Z2279 112),Z5155,Z308⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R u119 (R u115 Z2830 115) 119),Z6945,(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1452 96),Z3384,(R (R (R Z7690 u41 41) u89 89) u105 105),(R u96 Z1452 96)⟩,⟨Z1857,Z3794,Z1857,Z1857⟩⟩,⟨⟨Z404,(R u48 Z2352 48),Z5401,Z404⟩,⟨(R (R Z1039 u83 83) u116 116),Z2991,(R (R (R Z7121 u41 41) u89 89) u105 105),(R (R Z1039 u83 83) u116 116)⟩,⟨(R u32 Z1531 32),Z3498,(R (R Z7753 u41 41) u105 105),(R u32 Z1531 32)⟩,⟨Z1942,Z3874,Z1942,Z1942⟩⟩,⟨⟨(R u9 Z624 9),(R u112 Z2430 112),Z5848,(R u9 Z624 9)⟩,⟨(R u32 Z1210 32),Z3109,(R (R (R Z7468 u41 41) u105 105) u116 116),(R u32 Z1210 32)⟩,⟨(R u96 Z1607 96),Z3619,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2035 48),Z4793,(R u48 Z2035 48),(R u48 Z2035 48)⟩⟩⟩⟩,⟨⟨⟨⟨Z160,(R u48 Z2050 48),Z4862,Z160⟩,⟨Z654,(R u112 Z2472 112),(R Z6304 u85 85),Z654⟩,⟨(R u96 Z1241 96),(R (R Z3156 u117 117) u121 121),(R (R (R Z7505 u41 41) u85 85) u105 105),(R u96 Z1241 96)⟩,⟨(R u32 Z1642 32),Z3642,(R u32 Z1642 32),(R u32 Z1642 32)⟩⟩,⟨⟨(R (R u69 Z244 69) u85 85),Z2206,Z5052,(R (R u69 Z244 69) u85 85)⟩,⟨(R u112 (R u96 Z819 96) 112),(R (R Z2652 u50 50) u51 51),(R (R Z6786 u41 41) u105 105),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1360,(R u112 (R u96 Z3310 96) 112),(R (R (R (R Z7616 u41 41) u83 83) u105 105) u123 123),Z1360⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z3760,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z2315,Z5225,(R (R Z323 u3 3) u5 5)⟩,⟨Z990,(R u119 (R u118 Z2870 118) 119),(R (R (R Z6985 u41 41) u89 89) u105 105),Z990⟩,⟨Z1483,Z3434,(R (R (R (R Z7712 u41 41) u89 89) u105 105) u116 116),Z1483⟩,⟨Z1871,Z3831,Z1871,Z1871⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R u112 Z2376 112),Z5544,(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R (R Z1068 u5 5) u17 17),(R Z2998 u114 114),(R (R Z7155 u41 41) u105 105),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u96 Z1557 96),Z3506,(R (R (R Z7781 u41 41) u99 99) u105 105),(R u96 Z1557 96)⟩,⟨(R u118 Z1962 118),Z3881,(R u118 Z1962 118),(R u118 Z1962 118)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R u112 Z2073 112),Z4914,(R (R Z165 u2 2) u3 3)⟩,⟨(R Z747 u11 11),(R u112 Z2476 112),(R (R Z6324 u41 41) u105 105),(R Z747 u11 11)⟩,⟨(R u9 Z1264 9),(R Z3184 u54 54),(R (R Z7539 u41 41) u105 105),(R u9 Z1264 9)⟩,⟨(R u96 Z1647 96),Z3649,(R u96 Z1647 96),(R u96 Z1647 96)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),(R u48 Z2243 48),Z5082,(R (R Z272 u2 2) u5 5)⟩,⟨Z894,(R u118 Z2774 118),(R (R (R Z6849 u41 41) u99 99) u105 105),Z894⟩,⟨(R u32 Z1420 32),Z3335,(R (R (R Z7645 u41 41) u85 85) u105 105),(R u32 Z1420 32)⟩,⟨Z1818,Z3765,Z1818,Z1818⟩⟩,⟨⟨(R Z351 u67 67),Z2337,Z5374,(R Z351 u67 67)⟩,⟨Z998,(R u49 Z2904 49),(R (R (R Z7020 u41 41) u105 105) u123 123),Z998⟩,⟨Z1502,Z3458,(R (R Z7730 u89 89) u123 123),Z1502⟩,⟨(R (R Z1897 u5 5) u33 33),Z3852,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R u112 Z2388 112),Z5764,(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1101,Z3052,(R (R (R Z7416 u41 41) u83 83) u105 105),Z1101⟩,⟨(R u32 Z1573 32),Z3524,(R (R Z7802 u41 41) u105 105),(R u32 Z1573 32)⟩,⟨Z1977,Z4745,Z1977,Z1977⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z2153,Z5017,(R (R Z191 u66 66) u67 67)⟩,⟨(R u75 Z768 75),(R u112 Z2483 112),(R (R (R Z6467 u41 41) u85 85) u105 105),(R u75 Z768 75)⟩,⟨Z1307,(R Z3235 u55 55),(R (R Z7551 u41 41) u105 105),Z1307⟩,⟨(R u96 Z1656 96),Z3668,(R u96 Z1656 96),(R u96 Z1656 96)⟩⟩,⟨⟨Z293,(R u112 Z2269 112),Z5150,Z293⟩,⟨Z920,(R u118 (R (R Z2783 u114 114) u117 117) 118),(R (R Z6894 u41 41) u105 105),Z920⟩,⟨(R u96 Z1444 96),Z3352,(R (R (R Z7670 u41 41) u85 85) u105 105),(R u96 Z1444 96)⟩,⟨Z1822,Z3773,Z1822,Z1822⟩⟩,⟨⟨Z386,(R Z2347 u105 105),Z5380,Z386⟩,⟨Z1029,Z2962,(R (R (R Z7100 u41 41) u83 83) u105 105),Z1029⟩,⟨(R (R Z1518 u85 85) u89 89),Z3489,(R (R Z7741 u41 41) u105 105),(R (R Z1518 u85 85) u89 89)⟩,⟨Z1925,Z3866,Z1925,Z1925⟩⟩,⟨⟨(R Z591 u10 10),(R u48 Z2409 48),Z5819,(R Z591 u10 10)⟩,⟨Z1148,(R (R Z3103 u116 116) u123 123),(R (R Z7446 u41 41) u105 105),Z1148⟩,⟨(R u96 Z1599 96),Z3568,(R (R (R Z7830 u41 41) u105 105) u123 123),(R u96 Z1599 96)⟩,⟨(R u119 Z2017 119),Z4774,(R u119 Z2017 119),(R u119 Z2017 119)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R u74 Z2180 74),Z5036,(R u69 (R u65 Z227 65) 69)⟩,⟨(R u48 (R u32 Z793 32) 48),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R Z6532 u89 89),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u74 Z1347 74),(R u48 (R u32 Z3284 32) 48),(R (R (R (R Z7598 u41 41) u83 83) u99 99) u105 105),(R u74 Z1347 74)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z3741,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩⟩,⟨⟨Z309,(R u112 Z2280 112),Z5168,Z309⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u119 (R Z2837 u117 117) 119),(R (R Z6952 u41 41) u105 105),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1456 96),Z3385,(R (R (R (R Z7698 u41 41) u89 89) u99 99) u105 105),(R u96 Z1456 96)⟩,⟨Z1859,Z3799,Z1859,Z1859⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),(R u48 Z2360 48),Z5404,(R u9 (R u1 Z423 1) 9)⟩,⟨(R (R Z1040 u83 83) u116 116),(R (R Z2993 u114 114) u121 121),(R (R Z7130 u41 41) u105 105),(R (R Z1040 u83 83) u116 116)⟩,⟨(R u32 Z1535 32),Z3500,(R (R (R Z7769 u41 41) u99 99) u105 105),(R u32 Z1535 32)⟩,⟨Z1951,Z3875,Z1951,Z1951⟩⟩,⟨⟨(R u9 Z630 9),(R u112 Z2431 112),Z5858,(R u9 Z630 9)⟩,⟨(R u32 Z1219 32),Z3130,(R (R Z7471 u41 41) u105 105),(R u32 Z1219 32)⟩,⟨(R u96 Z1608 96),Z3620,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2038 48),Z4797,(R u48 Z2038 48),(R u48 Z2038 48)⟩⟩⟩⟩,⟨⟨⟨⟨Z161,(R u112 Z2067 112),Z4864,Z161⟩,⟨(R Z694 u10 10),(R u112 Z2473 112),(R Z6308 u89 89),(R Z694 u10 10)⟩,⟨(R u96 Z1242 96),Z3158,(R (R (R Z7515 u41 41) u89 89) u105 105),(R u96 Z1242 96)⟩,⟨(R u96 Z1643 96),Z3644,(R u96 Z1643 96),(R u96 Z1643 96)⟩⟩,⟨⟨Z263,(R (R Z2212 u11 11) u41 41),Z5078,Z263⟩,⟨(R u112 (R u96 Z822 96) 112),(R u49 Z2698 49),(R (R Z6799 u41 41) u105 105),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1375,Z3320,(R (R Z7635 u85 85) u89 89),Z1375⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z3761,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R Z2318 u41 41),Z5269,(R (R Z326 u3 3) u5 5)⟩,⟨Z992,(R u49 Z2895 49),(R Z6991 u89 89),Z992⟩,⟨Z1484,Z3436,(R (R (R Z7715 u41 41) u89 89) u105 105),Z1484⟩,⟨Z1874,Z3842,Z1874,Z1874⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R u112 Z2385 112),Z5547,(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1095,Z3009,(R (R (R Z7156 u41 41) u105 105) u123 123),Z1095⟩,⟨(R u96 Z1558 96),Z3517,(R (R (R Z7797 u41 41) u105 105) u116 116),(R u96 Z1558 96)⟩,⟨(R u118 Z1967 118),Z4733,(R u118 Z1967 118),(R u118 Z1967 118)⟩⟩⟩,⟨⟨⟨Z186,(R u112 Z2074 112),Z5013,Z186⟩,⟨(R Z749 u11 11),(R u112 Z2477 112),Z6348,(R Z749 u11 11)⟩,⟨(R u9 Z1266 9),(R u118 Z3189 118),(R (R (R Z7546 u41 41) u105 105) u116 116),(R u9 Z1266 9)⟩,⟨(R u96 Z1648 96),Z3651,(R u96 Z1648 96),(R u96 Z1648 96)⟩⟩,⟨⟨(R u69 Z277 69),(R u48 Z2248 48),Z5086,(R u69 Z277 69)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u118 Z2780 118),(R (R Z6856 u41 41) u105 105),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1430 32),Z3337,(R (R (R (R Z7653 u41 41) u85 85) u99 99) u105 105),(R u32 Z1430 32)⟩,⟨Z1819,Z3767,Z1819,Z1819⟩⟩,⟨⟨Z353,Z2341,Z5376,Z353⟩,⟨Z999,(R u49 Z2908 49),(R (R Z7021 u41 41) u105 105),Z999⟩,⟨Z1508,Z3460,(R Z7731 u89 89),Z1508⟩,⟨(R u69 Z1901 69),Z3854,(R u69 Z1901 69),(R u69 Z1901 69)⟩⟩,⟨⟨Z565,(R u112 Z2389 112),Z5770,Z565⟩,⟨(R u118 Z1137 118),Z3054,(R (R (R Z7427 u41 41) u85 85) u105 105),(R u118 Z1137 118)⟩,⟨(R u32 Z1575 32),Z3525,(R (R (R Z7820 u41 41) u105 105) u116 116),(R u32 Z1575 32)⟩,⟨Z1978,Z4749,Z1978,Z1978⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),(R (R Z2159 u10 10) u41 41),Z5019,(R Z193 u66 66)⟩,⟨(R u75 Z769 75),(R u112 Z2484 112),(R (R (R Z6468 u41 41) u85 85) u105 105),(R u75 Z769 75)⟩,⟨Z1312,(R u119 Z3252 119),(R (R (R (R Z7571 u41 41) u83 83) u85 85) u105 105),Z1312⟩,⟨(R u96 Z1658 96),Z3710,(R u96 Z1658 96),(R u96 Z1658 96)⟩⟩,⟨⟨(R Z299 u66 66),(R u112 Z2273 112),Z5151,(R Z299 u66 66)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R Z6935 u89 89),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1446 96),Z3357,(R (R (R (R Z7671 u41 41) u85 85) u105 105) u123 123),(R u96 Z1446 96)⟩,⟨Z1828,Z3774,Z1828,Z1828⟩⟩,⟨⟨Z401,(R u48 Z2349 48),Z5393,Z401⟩,⟨(R (R Z1037 u83 83) u116 116),(R Z2968 u50 50),(R (R (R Z7111 u41 41) u85 85) u105 105),(R (R Z1037 u83 83) u116 116)⟩,⟨(R u32 Z1523 32),Z3495,Z7747,(R u32 Z1523 32)⟩,⟨Z1929,Z3868,Z1929,Z1929⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),(R u48 Z2410 48),Z5833,(R u75 (R u74 Z593 74) 75)⟩,⟨Z1160,(R Z3104 u116 116),(R (R (R Z7454 u41 41) u99 99) u105 105),Z1160⟩,⟨(R u96 Z1601 96),Z3613,(R (R Z7831 u41 41) u105 105),(R u96 Z1601 96)⟩,⟨(R Z2025 u99 99),Z4789,(R Z2025 u99 99),(R Z2025 u99 99)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R u74 Z2182 74),Z5038,(R u69 (R u65 Z231 65) 69)⟩,⟨(R u48 (R u32 Z796 32) 48),Z2647,(R (R (R Z6645 u41 41) u105 105) u123 123),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u74 Z1350 74),(R u112 (R u96 Z3300 96) 112),(R (R (R Z7605 u41 41) u83 83) u105 105),(R u74 Z1350 74)⟩,⟨Z1749,Z3756,Z1749,Z1749⟩⟩,⟨⟨Z310,(R u112 Z2285 112),Z5174,Z310⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z2840,(R (R (R Z6964 u41 41) u83 83) u105 105),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1457 96),Z3388,(R (R (R Z7705 u41 41) u89 89) u105 105),(R u96 Z1457 96)⟩,⟨(R (R Z1867 u99 99) u116 116),Z3800,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩⟩,⟨⟨(R u74 Z504 74),(R u48 Z2361 48),Z5406,(R u74 Z504 74)⟩,⟨(R (R Z1063 u5 5) u17 17),(R (R Z2994 u114 114) u121 121),(R (R (R Z7138 u41 41) u99 99) u105 105),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u96 Z1546 96),Z3501,(R (R (R (R Z7776 u41 41) u99 99) u105 105) u116 116),(R u96 Z1546 96)⟩,⟨Z1955,Z3877,Z1955,Z1955⟩⟩,⟨⟨(R u9 Z631 9),(R u112 Z2434 112),(R Z6057 u89 89),(R u9 Z631 9)⟩,⟨(R u32 Z1221 32),(R (R Z3152 u117 117) u121 121),(R (R (R Z7472 u41 41) u105 105) u123 123),(R u32 Z1221 32)⟩,⟨(R u32 Z1636 32),Z3632,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2039 48),Z4816,(R u48 Z2039 48),(R u48 Z2039 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),(R u112 Z2070 112),Z4885,(R (R Z163 u2 2) u3 3)⟩,⟨Z721,(R u112 Z2474 112),(R (R Z6321 u41 41) u105 105),Z721⟩,⟨(R u96 Z1244 96),(R Z3179 u54 54),(R (R Z7524 u41 41) u105 105),(R u96 Z1244 96)⟩,⟨(R u96 Z1644 96),Z3645,(R u96 Z1644 96),(R u96 Z1644 96)⟩⟩,⟨⟨Z267,(R (R (R Z2236 u99 99) u105 105) u123 123),Z5080,Z267⟩,⟨(R u112 (R u96 Z823 96) 112),(R u49 Z2699 49),(R (R (R Z6822 u41 41) u85 85) u105 105),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1408 u83 83) u89 89) u123 123),Z3326,(R (R (R (R Z7636 u41 41) u85 85) u89 89) u105 105),(R (R (R Z1408 u83 83) u89 89) u123 123)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z3762,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩⟩,⟨⟨(R u69 Z328 69),Z2329,Z5270,(R u69 Z328 69)⟩,⟨Z993,(R u49 Z2898 49),(R (R Z7009 u41 41) u105 105),Z993⟩,⟨Z1485,Z3439,(R (R (R (R Z7716 u41 41) u89 89) u105 105) u123 123),Z1485⟩,⟨(R (R Z1894 u5 5) u33 33),Z3843,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R u112 Z2386 112),Z5582,(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨Z1096,(R Z3021 u51 51),(R (R Z7157 u41 41) u105 105),Z1096⟩,⟨(R u96 Z1559 96),Z3519,(R (R Z7800 u41 41) u105 105),(R u96 Z1559 96)⟩,⟨(R u118 Z1969 118),Z4741,(R u118 Z1969 118),(R u118 Z1969 118)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z2136,Z5014,(R (R Z188 u66 66) u67 67)⟩,⟨(R u75 Z761 75),(R u112 Z2479 112),(R (R Z6452 u85 85) u89 89),(R u75 Z761 75)⟩,⟨(R u9 Z1270 9),Z3207,(R (R Z7549 u41 41) u105 105),(R u9 Z1270 9)⟩,⟨(R u96 Z1649 96),Z3663,(R u96 Z1649 96),(R u96 Z1649 96)⟩⟩,⟨⟨(R u69 Z281 69),(R u48 Z2253 48),Z5143,(R u69 Z281 69)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R (R (R Z6863 u41 41) u105 105) u116 116),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1432 32),Z3339,(R (R (R Z7660 u41 41) u85 85) u105 105),(R u32 Z1432 32)⟩,⟨Z1820,Z3769,Z1820,Z1820⟩⟩,⟨⟨Z354,(R Z2343 u105 105),Z5378,Z354⟩,⟨Z1005,(R u49 Z2911 49),(R (R Z7075 u41 41) u105 105),Z1005⟩,⟨(R (R Z1513 u85 85) u89 89),Z3467,(R (R Z7732 u89 89) u123 123),(R (R Z1513 u85 85) u89 89)⟩,⟨(R (R Z1918 u97 97) u117 117),Z3855,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),(R u48 Z2405 48),Z5772,(R (R Z588 u10 10) u11 11)⟩,⟨(R u118 Z1140 118),(R (R Z3099 u116 116) u123 123),(R (R (R Z7437 u41 41) u89 89) u105 105),(R u118 Z1140 118)⟩,⟨(R u32 Z1576 32),Z3555,(R (R (R (R Z7821 u41 41) u105 105) u116 116) u123 123),(R u32 Z1576 32)⟩,⟨Z1990,Z4752,Z1990,Z1990⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R u74 Z2177 74),Z5029,(R u69 (R u65 Z221 65) 69)⟩,⟨Z774,(R u112 Z2487 112),(R Z6492 u85 85),Z774⟩,⟨Z1316,(R u48 (R u32 Z3274 32) 48),(R (R (R (R Z7581 u41 41) u83 83) u89 89) u105 105),Z1316⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z3715,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩⟩,⟨⟨Z300,(R u112 Z2274 112),Z5153,Z300⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R u119 (R u115 Z2818 115) 119),(R (R Z6939 u41 41) u105 105),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1450 96),Z3378,(R (R (R Z7672 u41 41) u85 85) u105 105),(R u96 Z1450 96)⟩,⟨Z1834,Z3793,Z1834,Z1834⟩⟩,⟨⟨Z403,(R u48 Z2350 48),Z5395,Z403⟩,⟨(R (R Z1038 u83 83) u116 116),(R Z2970 u50 50),(R Z7120 u89 89),(R (R Z1038 u83 83) u116 116)⟩,⟨(R u32 Z1530 32),Z3496,(R (R (R Z7748 u41 41) u105 105) u116 116),(R u32 Z1530 32)⟩,⟨Z1931,Z3869,Z1931,Z1931⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),(R u112 Z2428 112),Z5839,(R u75 (R u74 Z595 74) 75)⟩,⟨(R (R Z1195 u83 83) u85 85),Z3105,(R (R Z7461 u41 41) u105 105),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u96 Z1604 96),Z3614,(R (R (R Z7832 u41 41) u105 105) u123 123),(R u96 Z1604 96)⟩,⟨(R u48 Z2032 48),Z4791,(R u48 Z2032 48),(R u48 Z2032 48)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z2189,Z5040,(R u69 (R u65 Z233 65) 69)⟩,⟨(R u48 (R u32 Z797 32) 48),(R (R Z2649 u50 50) u51 51),(R (R (R Z6647 u41 41) u105 105) u123 123),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u74 Z1353 74),(R u112 (R u96 Z3306 96) 112),(R (R (R (R Z7612 u41 41) u83 83) u105 105) u116 116),(R u74 Z1353 74)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z3758,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩⟩,⟨⟨Z320,(R u112 Z2287 112),Z5179,Z320⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z2864 u54 54) u55 55),(R (R (R Z6975 u41 41) u85 85) u105 105),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1458 96),Z3394,(R (R Z7706 u89 89) u116 116),(R u96 Z1458 96)⟩,⟨(R (R Z1868 u99 99) u116 116),Z3823,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R u48 Z2364 48),Z5413,(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R (R Z1065 u5 5) u17 17),(R (R Z2996 u114 114) u121 121),(R (R Z7145 u41 41) u105 105),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u96 Z1547 96),Z3503,(R (R (R Z7779 u41 41) u99 99) u105 105),(R u96 Z1547 96)⟩,⟨(R u118 Z1956 118),Z3879,(R u118 Z1956 118),(R u118 Z1956 118)⟩⟩,⟨⟨(R u9 Z637 9),(R u112 Z2436 112),(R Z6059 u89 89),(R u9 Z637 9)⟩,⟨(R u96 Z1229 96),(R (R Z3153 u117 117) u121 121),(R (R Z7473 u41 41) u105 105),(R u96 Z1229 96)⟩,⟨(R u32 Z1638 32),Z3633,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2044 48),Z4860,(R u48 Z2044 48),(R u48 Z2044 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10742 ok10742)
