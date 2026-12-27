import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s22018 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 6862873421732043227152) (lf 1138821) (lf 1138821)) (node (lf 3288719401) (lf 1157555955245629448) (lf 3288719401) (lf 3288719401)) (node (lf 6107619411) (lf 1125991174495322132) (lf 6107619411) (lf 6107619411)) (lf 136905775554777)) (node (node (lf 43433863553039) (lf 6862900449926877265948) (lf 43433863553039) (lf 43433863553039)) (node (lf 104466222637210) (lf 1157536165243994138) (lf 104466222637210) (lf 104466222637210)) (node (lf 6241869909) (lf 1071967769371164714) (lf 6241869909) (lf 6241869909)) (lf 3449251)) (node (node (lf 6107144219) (lf 9371864816135868874792) (lf 6107144219) (lf 6107144219)) (node (lf 9445588753034933305504) (lf 141302814277714) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1917122) (lf 9003083092232709718120) (lf 1917122) (lf 1917122)) (lf 3490121)) (node (node (lf 12081004676) (lf 9371873833230728282170) (lf 12081004676) (lf 12081004676)) (node (lf 42336231399437) (lf 882782497342373900) (lf 42336231399437) (lf 42336231399437)) (lf 1144045712696787118) (lf 878285499884830736))) (node (node (node (lf 1188989886728896521) (lf 7600770206279531741200) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 16174686377) (lf 1157533965281181708) (lf 16174686377) (lf 16174686377)) (node (lf 1761367) (lf 1044946171204288532) (lf 1761367) (lf 1761367)) (lf 67627683373115)) (node (node (lf 927837191354310794) (lf 8043699236229295472668) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12685058205) (lf 3355787297) (lf 12685058205) (lf 12685058205)) (node (lf 16980353229) (lf 1044943972181000242) (lf 16980353229) (lf 16980353229)) (lf 3424537)) (node (node (lf 981871590655615114) (lf 9372026947921477763116) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 954875284410613892) (lf 1126035157578367094) (lf 954875284410613892) (lf 954875284410613892)) (lf 131957033337000) (lf 3318163)) (node (node (lf 10920940896786848227336) (lf 9298140907827865796680) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1695823) (lf 1098956382188765198) (lf 1695823) (lf 1695823)) (lf 7852679251) (lf 963877533110681628))) (node (node (node (lf 900812294652559497) (lf 5829873772398985314328) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12819292327) (lf 1071934784021995534) (lf 12819292327) (lf 12819292327)) (node (lf 8120901705) (lf 7453367395972985421850) (lf 8120901705) (lf 8120901705)) (lf 16980598973)) (node (node (lf 7674638256168252850316) (lf 7527046288075924013086) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 17114325179) (lf 141300800766002) (lf 17114325179) (lf 17114325179)) (node (lf 17114587351) (lf 1099009158747635762) (lf 17114587351) (lf 17114587351)) (lf 3506473)) (node (node (lf 8117414157133615939724) (lf 9298086850338686091310) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 57729259970569) (lf 74772293779464) (lf 57729259970569) (lf 57729259970569)) (lf 16980517099) (lf 3211631)) (node (node (lf 1342130966965354539) (lf 9298140911126400680014) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 131406606491791) (lf 1125977980355887118) (lf 131406606491791) (lf 131406606491791)) (lf 136905641074869) (lf 918841538447507508))) (node (node (node (lf 112710479093899) (lf 7526983234382605828120) (lf 112710479093899) (lf 112710479093899)) (node (lf 12416622761) (lf 111055640731668) (lf 12416622761) (lf 12416622761)) (node (lf 52232909840411) (lf 1071947978161668134) (lf 52232909840411) (lf 52232909840411)) (lf 9445881521099733975230)) (node (node (lf 14429708441) (lf 9298140884738121613342) (lf 14429708441) (lf 14429708441)) (node (lf 96718788214909369626001440) (lf 909835981346619425) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827025) (lf 1098987168514850886) (lf 1827025) (lf 1827025)) (lf 3506497)) (node (node (lf 270367) (lf 9371846809433940754486) (lf 270367) (lf 270367)) (node (lf 8560262142083443753096) (lf 1071931485487513608) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 69826438094895) (lf 3473785)) (node (node (lf 61026049810447) (lf 9372081016405773746266) (lf 61026049810447) (lf 61026049810447)) (node (lf 7583965201) (lf 1107963581578231822) (lf 7583965201) (lf 7583965201)) (lf 139654621749430) (lf 981897981551394894)))) (node (node (node (node (lf 9463472261) (lf 7895891089861657165840) (lf 9463472261) (lf 9463472261)) (node (lf 7583703085) (lf 1125988426656464904) (lf 7583703085) (lf 7583703085)) (node (lf 64327135158293) (lf 107756703334420) (lf 64327135158293) (lf 64327135158293)) (lf 9445854497302006923448)) (node (node (lf 87420906365067) (lf 8043492070646436053020) (lf 87420906365067) (lf 87420906365067)) (node (lf 137451571470490) (lf 1157559254988521498) (lf 137451571470490) (lf 137451571470490)) (node (lf 6241820749) (lf 137447141425194) (lf 6241820749) (lf 6241820749)) (lf 3178761)) (node (node (lf 50031738740763) (lf 8855401018067335692328) (lf 50031738740763) (lf 50031738740763)) (node (lf 1613893) (lf 141303753916498) (lf 1613893) (lf 1613893)) (lf 62129453998121) (lf 3244363)) (node (node (lf 161631833489447) (lf 9371927876426256826426) (lf 161631833489447) (lf 161631833489447)) (node (lf 12249052440094493458444) (lf 1098955282677383180) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 13577380161132323209296) (lf 878287699444989976))) (node (node (node (lf 110510650499205) (lf 9297870661063897497616) (lf 110510650499205) (lf 110510650499205)) (node (lf 7717969971) (lf 1157560353560641548) (lf 7717969971) (lf 7717969971)) (node (lf 135804250415303) (lf 135247849734164) (lf 135804250415303) (lf 135804250415303)) (lf 9372081034554964132026)) (node (node (lf 44531361898509) (lf 8043735265026314502172) (lf 44531361898509) (lf 44531361898509)) (node (lf 16980091037) (lf 141300532297770) (lf 16980091037) (lf 16980091037)) (node (lf 8523604059) (lf 1126008766681628722) (lf 8523604059) (lf 8523604059)) (lf 3391773)) (node (node (lf 15944730714125) (lf 8043618181331607306286) (lf 15944730714125) (lf 15944730714125)) (node (lf 179226167279687) (lf 639585917232857096) (lf 179226167279687) (lf 179226167279687)) (lf 8255299691) (lf 3490145)) (node (node (lf 15637749927) (lf 9372062992111659581512) (lf 15637749927) (lf 15637749927)) (node (lf 52232104534031) (lf 747675606287958030) (lf 52232104534031) (lf 52232104534031)) (lf 7986896947) (lf 878296495940796446))) (node (node (node (lf 10403045515) (lf 6862891440528599253016) (lf 10403045515) (lf 10403045515)) (node (lf 1107989974287311014) (lf 88521021014036) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564384969) (lf 891797394118197274) (lf 14564384969) (lf 14564384969)) (lf 69826975227999)) (node (node (lf 417813) (lf 8043564129339985739806) (lf 417813) (lf 417813)) (node (lf 12819226783) (lf 141303216980018) (lf 12819226783) (lf 12819226783)) (node (lf 17114587295) (lf 1126035154961088562) (lf 17114587295) (lf 17114587295)) (lf 3309867)) (node (node (lf 10551960966121102983182) (lf 9298239972726016966702) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 119310502125765) (lf 891787497708077064) (lf 119310502125765) (lf 119310502125765)) (lf 16980517037) (lf 3408241)) (node (node (lf 11068316686594672508940) (lf 9372026966613175435342) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 8781650092566125297806) (lf 8560172033800502018062) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1135043461982617780) (lf 1144021519950659638))) (node (node (node (lf 112710479126669) (lf 8855148807692109463576) (lf 112710479126669) (lf 112710479126669)) (node (lf 16711622825) (lf 141302814277652) (lf 16711622825) (lf 16711622825)) (node (lf 67626072629275) (lf 9224281855247157641254) (lf 67626072629275) (lf 67626072629275)) (lf 1056895)) (node (node (lf 14362591384) (lf 7379481348182792060968) (lf 14362591384) (lf 14362591384)) (node (lf 1564833) (lf 1157559257941311558) (lf 1564833) (lf 1564833)) (node (lf 1810641) (lf 1071967769371230282) (lf 1810641) (lf 1810641)) (lf 3195205)) (node (node (lf 1319071) (lf 9298140897932261146678) (lf 1319071) (lf 1319071)) (node (lf 1486246157188956235) (lf 639588118403596300) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 132507192090831) (lf 3375485)) (node (node (lf 131403519221927) (lf 9372081032898448162936) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027448465) (lf 9076870019049658892302) (lf 14027448465) (lf 14027448465)) (lf 2039929) (lf 1144030866671910996)))) (node (node (node (node (lf 13221601413) (lf 5829873768000938803216) (lf 13221601413) (lf 13221601413)) (node (lf 11879702701) (lf 693631310643806220) (lf 11879702701) (lf 11879702701)) (node (lf 102762974726248130400518164) (lf 127550328553492) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 69827377979483)) (node (node (lf 113810124972175) (lf 8043537106642709839900) (lf 113810124972175) (lf 113810124972175)) (node (lf 8389107771) (lf 141298384584742) (lf 8389107771) (lf 8389107771)) (node (lf 6241755165) (lf 891820483057057842) (lf 6241755165) (lf 6241755165)) (lf 3244303)) (node (node (lf 120407194837147) (lf 9298239969427482083368) (lf 120407194837147) (lf 120407194837147)) (node (lf 178126521434181) (lf 1157555961688080488) (lf 178126521434181) (lf 178126521434181)) (lf 1621357445551554600) (lf 3457357)) (node (node (lf 100067236446375) (lf 9372062984415078187066) (lf 100067236446375) (lf 100067236446375)) (node (lf 112713566560397) (lf 1125976880844521484) (lf 112713566560397) (lf 112713566560397)) (lf 16175194345) (lf 878304192119652376))) (node (node (node (lf 92919001391241) (lf 9371765723749927010320) (lf 92919001391241) (lf 92919001391241)) (node (lf 11363716799950966136852) (lf 1157516373229092878) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 16577650887) (lf 747682203894595610) (lf 16577650887) (lf 16577650887)) (lf 68727732084797)) (node (node (lf 82209907429036952849072136) (lf 9298140883638609985564) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8523341883) (lf 141303216980010) (lf 8523341883) (lf 8523341883)) (node (lf 6376054815) (lf 1098989367538040882) (lf 6376054815) (lf 6376054815)) (lf 3522847)) (node (node (lf 85837127663781805736230924) (lf 8855337970971087274030) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 113263121064130) (lf 639585919380340744) (lf 113263121064130) (lf 113263121064130)) (lf 8255266859) (lf 3195235)) (node (node (lf 11879653513) (lf 9371927886321861476428) (lf 11879653513) (lf 11879653513)) (node (lf 61029271330831) (lf 882783596854001678) (lf 61029271330831) (lf 61029271330831)) (lf 2007157) (lf 918841536971112478))) (node (node (node (lf 1155085) (lf 7895909108658213191704) (lf 1155085) (lf 1155085)) (node (lf 8120639541) (lf 2818842644) (lf 8120639541) (lf 8120639541)) (node (lf 16711885013) (lf 91262820892710) (lf 16711885013) (lf 16711885013)) (lf 115457138711701987074490430)) (node (node (lf 679987) (lf 9371783745845017919518) (lf 679987) (lf 679987)) (node (lf 516153) (lf 1157533969039278148) (lf 516153) (lf 516153)) (node (lf 761945) (lf 1044942872669470788) (lf 761945) (lf 761945)) (lf 3506477)) (node (node (lf 10671579279) (lf 9371765743541136310324) (lf 10671579279) (lf 10671579279)) (node (lf 128107668906183) (lf 1071931485487251464) (lf 128107668906183) (lf 128107668906183)) (lf 138554573144236) (lf 3506545)) (node (node (lf 12684992653) (lf 9372081013107238862932) (lf 12684992653) (lf 12684992653)) (node (lf 5436465225) (lf 8560181040999756775438) (lf 5436465225) (lf 5436465225)) (lf 69826975260759) (lf 927851487487967304))) (node (node (node (lf 7526974222789667537028) (lf 9371765728147973521432) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 67624193450027) (lf 1157516374034399258) (lf 67624193450027) (lf 67624193450027)) (node (lf 138003542139035) (lf 5503336490) (lf 138003542139035) (lf 138003542139035)) (lf 2105599)) (node (node (lf 10330573028833030774792) (lf 9371729708147047514152) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1548449) (lf 141300800831562) (lf 1548449) (lf 1548449)) (node (lf 2105561) (lf 9224444004624952574026) (lf 2105561) (lf 2105561)) (lf 3162439)) (node (node (lf 12148121769) (lf 8043681238323460374586) (lf 12148121769) (lf 12148121769)) (node (lf 120410282221707) (lf 909804095509004300) (lf 120410282221707) (lf 120410282221707)) (lf 132507191861423) (lf 3473789)) (node (node (lf 131403384938639) (lf 1157502079175065608) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948553) (lf 84665750994964) (lf 16174948553) (lf 16174948553)) (lf 66528306077785) (lf 1144034165206794330)))) (node (node (node (node (lf 40133852274697) (lf 6641539514444890226704) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879686313) (lf 141296639754252) (lf 11879686313) (lf 11879686313)) (node (lf 134155184308437) (lf 137447141163028) (lf 134155184308437) (lf 134155184308437)) (lf 68727731871803)) (node (node (lf 113811198697611) (lf 9371765730346996776988) (lf 113811198697611) (lf 113811198697611)) (node (lf 12685107381) (lf 1157552658723962918) (lf 12685107381) (lf 12685107381)) (node (lf 14832853149) (lf 1107993268392067122) (lf 14832853149) (lf 14832853149)) (lf 3457297)) (node (node (lf 120407194820747) (lf 9372080988917983051816) (lf 120407194820747) (lf 120407194820747)) (node (lf 117111478853765) (lf 1157559260625666158) (lf 117111478853765) (lf 117111478853765)) (lf 132506789159081) (lf 3424597)) (node (node (lf 1384489) (lf 9298086864632337252424) (lf 1384489) (lf 1384489)) (node (lf 14832738501) (lf 909805195020632078) (lf 14832738501) (lf 14832738501)) (lf 16175145137) (lf 900827138327379996))) (node (node (node (lf 756688309946753156) (lf 9371873810140984098832) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1499191) (lf 1157533965415399438) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 882790193923768346) (lf 8120901719) (lf 8120901719)) (lf 14020102025498824769596)) (node (node (lf 97316511015049) (lf 9372080982320913285148) (lf 97316511015049) (lf 97316511015049)) (node (lf 8523341855) (lf 107756703334433) (lf 8523341855) (lf 8523341855)) (node (lf 14967070927) (lf 134148203888690) (lf 14967070927) (lf 14967070927)) (lf 3326247)) (node (node (lf 121508719730829) (lf 9371864819434403758126) (lf 121508719730829) (lf 121508719730829)) (node (lf 57729259987013) (lf 9224011622776840503304) (lf 57729259987013) (lf 57729259987013)) (lf 1925323) (lf 3342691)) (node (node (lf 15637749897) (lf 8043744299713359953998) (lf 15637749897) (lf 15637749897)) (node (lf 122609439695047) (lf 1044913185855258638) (lf 122609439695047) (lf 122609439695047)) (lf 68727329169461) (lf 900827139132686376))) (node (node (node (lf 86321394720907) (lf 6420178589958019465240) (lf 86321394720907) (lf 86321394720907)) (node (lf 12416639157) (lf 107756703195156) (lf 12416639157) (lf 12416639157)) (node (lf 16711884953) (lf 882796790993535014) (lf 16711884953) (lf 16711884953)) (lf 140204578824415)) (node (node (lf 46731190542357) (lf 8043735266125826129950) (lf 46731190542357) (lf 46731190542357)) (node (lf 466993) (lf 1157552660737228868) (lf 466993) (lf 466993)) (node (lf 663585) (lf 909835981883523142) (lf 663585) (lf 663585)) (lf 3350935)) (node (node (lf 122606218076303) (lf 9372080995515052818484) (lf 122606218076303) (lf 122606218076303)) (node (lf 7969930299079227113608) (lf 891787498513547272) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1957999) (lf 3277175)) (node (node (lf 61026184060971) (lf 9298239996915272777818) (lf 61026184060971) (lf 61026184060971)) (node (lf 7583965261) (lf 9076707889463073259534) (lf 7583965261) (lf 7583965261)) (lf 140204444672215) (lf 954875284275494988))) (node (node (node (lf 7527046286980976582788) (lf 9372080980121890029592) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 67623924949019) (lf 882790193923629082) (lf 67623924949019) (lf 67623924949019)) (node (lf 999920078253801626) (lf 107757643005994) (lf 999920078253801626) (lf 999920078253801626)) (lf 3219847)) (node (node (lf 1269787) (lf 9371783751342576058408) (lf 1269787) (lf 1269787)) (node (lf 2105529) (lf 1098989367538040865) (lf 2105529) (lf 2105529)) (node (lf 9445732885817342951584) (lf 1126030756914511954) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3342663)) (node (node (lf 98967590600836) (lf 9371864826031473524794) (lf 98967590600836) (lf 98967590600836)) (node (lf 8634058123378647646346) (lf 747674506776330252) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1144046262788374734) (lf 3383707)) (node (node (lf 1071953480082833550) (lf 1157532865501102088) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 63227757764691) (lf 891803990382395412) (lf 63227757764691) (lf 63227757764691)) (lf 113643749955258445950812216) (lf 5829855753602429288464))))) (node (node (node (node (node (lf 1597573) (lf 7526956208386795044880) (lf 1597573) (lf 1597573)) (node (lf 3288719377) (lf 1157559253780561928) (lf 3288719377) (lf 3288719377)) (node (lf 1744981) (lf 3355787284) (lf 1744981) (lf 1744981)) (lf 136905641238745)) (node (node (lf 1216014782356914191) (lf 7379409283991684235292) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 137451705696443) (lf 141297579606042) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241869901) (lf 1098989367538040874) (lf 6241869901) (lf 6241869901)) (lf 3482023)) (node (node (lf 50031738724379) (lf 8855364989270316662824) (lf 50031738724379) (lf 50031738724379)) (node (lf 1614019) (lf 141303216980050) (lf 1614019) (lf 1614019)) (lf 1908841) (lf 3539273)) (node (node (lf 1368103) (lf 8855419042361449857082) (lf 1368103) (lf 1368103)) (node (lf 51132458688525) (lf 891789696731332620) (lf 51132458688525) (lf 51132458688525)) (lf 1974385) (lf 878288798419763216))) (node (node (node (lf 1188989886728962057) (lf 7822131135164449013776) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 16174686353) (lf 1157552656979132428) (lf 16174686353) (lf 16174686353)) (node (lf 65427317907539) (lf 127550328815636) (lf 65427317907539) (lf 65427317907539)) (lf 1144052860663447770)) (node (node (lf 1187857) (lf 9298077833243826683932) (lf 1187857) (lf 1187857)) (node (lf 16980091061) (lf 10804936746) (lf 16980091061) (lf 16980091061)) (node (lf 14832738461) (lf 1071965570347876402) (lf 14832738461) (lf 14832738461)) (lf 3473689)) (node (node (lf 981886983952629915) (lf 9372080991117006307372) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1630279) (lf 1157562559697469558) (lf 1630279) (lf 1630279)) (lf 136355079848104) (lf 3375457)) (node (node (lf 11879653543) (lf 9371927884122838220872) (lf 11879653543) (lf 11879653543)) (node (lf 61028197556295) (lf 1107963581577723918) (lf 61028197556295) (lf 61028197556295)) (lf 7852679219) (lf 981891931620196380))) (node (node (node (lf 9597722763) (lf 6198808653873847435288) (lf 9597722763) (lf 9597722763)) (node (lf 135802505322663) (lf 1157555955648282638) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973286937) (lf 882790194863439898) (lf 5973286937) (lf 5973286937)) (lf 16980549821)) (node (node (lf 7674638256168252850312) (lf 7600833264370896437278) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819292335) (lf 10805198898) (lf 12819292335) (lf 12819292335)) (node (lf 14967038111) (lf 1126030756914511922) (lf 14967038111) (lf 14967038111)) (lf 3522857)) (node (node (lf 990895282853224588) (lf 9371873826633658515502) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 99135754527527676485877768) (lf 74770146476040) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16175161517) (lf 3244399)) (node (node (lf 1342130966965370923) (lf 9371927887421373104206) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 8781650092566125297862) (lf 7305793436785970806798) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 139104664330421) (lf 1144021519816441908))) (node (node (node (lf 112711552835723) (lf 7600770210677578252312) (lf 112711552835723) (lf 112711552835723)) (node (lf 12416622745) (lf 5503197204) (lf 12416622745) (lf 12416622745)) (node (lf 67626072694859) (lf 1125991174495420454) (lf 67626072694859) (lf 67626072694859)) (lf 9445881521099197104318)) (node (node (lf 14429905049) (lf 9371927861033094037534) (lf 14429905049) (lf 14429905049)) (node (lf 1564861) (lf 1157536168196784198) (lf 1564861) (lf 1564861)) (node (lf 2105567) (lf 1126008766681727046) (lf 2105567) (lf 2105567)) (lf 3522881)) (node (node (lf 270365) (lf 9371864823832450269238) (lf 270365) (lf 270365)) (node (lf 1663051) (lf 1125974681821265928) (lf 1663051) (lf 1663051)) (lf 13503584177088541573166) (lf 3506553)) (node (node (lf 61026049777679) (lf 9298276037806919712880) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027448525) (lf 1125977980356149262) (lf 14027448525) (lf 14027448525)) (lf 1144050661371592886) (lf 1135020368882270286)))) (node (node (node (node (lf 1122437) (lf 8043465042451602014224) (lf 1122437) (lf 1122437)) (node (lf 3288670225) (lf 1157562552315494408) (lf 3288670225) (lf 3288670225)) (node (lf 64327672045637) (lf 108856349179924) (lf 64327672045637) (lf 64327672045637)) (lf 9445854496202495295672)) (node (node (lf 96216999387275) (lf 8855148809891132719132) (lf 96216999387275) (lf 96216999387275)) (node (lf 137451705688218) (lf 1157560354500165658) (lf 137451705688218) (lf 137451705688218)) (node (lf 8389369941) (lf 1126027458379579434) (lf 8389369941) (lf 8389369941)) (lf 3293449)) (node (node (lf 6107389979) (lf 9150548923247225389096) (lf 6107389979) (lf 6107389979)) (node (lf 46734412161093) (lf 137447141425185) (lf 46734412161093) (lf 46734412161093)) (lf 66527500509225) (lf 3293515)) (node (node (lf 161631833538599) (lf 9298239979323086733370) (lf 161631833538599) (lf 161631833538599)) (node (lf 12249052440094493409292) (lf 1107962482066341900) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 13577380161132323012656) (lf 878288798956634136))) (node (node (node (lf 92919001325701) (lf 9371702673355143708688) (lf 92919001325701) (lf 92919001325701)) (node (lf 7718002739) (lf 1157562552583929868) (lf 7718002739) (lf 7718002739)) (node (lf 14564384967) (lf 137447141425172) (lf 14564384967) (lf 14564384967)) (lf 1135045110511911098)) (node (node (lf 26939175854089) (lf 9298113862040845713436) (lf 26939175854089) (lf 26939175854089)) (node (lf 1564735) (lf 141300800765994) (lf 1564735) (lf 1564735)) (node (lf 6376087583) (lf 111056177938482) (lf 6376087583) (lf 6376087583)) (lf 3490077)) (node (node (lf 51129237069845) (lf 8855274920576303972398) (lf 51129237069845) (lf 51129237069845)) (node (lf 179226167328839) (lf 7231763262812585050120) (lf 179226167328839) (lf 179226167328839)) (lf 7449960523) (lf 3514795)) (node (node (lf 128104984289447) (lf 9372081006510169096264) (lf 128104984289447) (lf 128104984289447)) (node (lf 61028197556239) (lf 7453232281387094294542) (lf 61028197556239) (lf 61028197556239)) (lf 8255332435) (lf 878297595452440606))) (node (node (node (lf 13624270987) (lf 7379400274593406222360) (lf 13624270987) (lf 13624270987)) (node (lf 3825655833) (lf 141297579147284) (lf 3825655833) (lf 3825655833)) (node (lf 16711885015) (lf 9224263834251578359834) (lf 16711885015) (lf 16711885015)) (lf 115457138711704186634747966)) (node (node (lf 679957) (lf 8043591150937750011934) (lf 679957) (lf 679957)) (node (lf 17114325167) (lf 141303619682354) (lf 17114325167) (lf 17114325167)) (node (lf 778333) (lf 8781541999571487998020) (lf 778333) (lf 778333)) (lf 3326251)) (node (node (lf 10551960982613844549658) (lf 9372026949020989390894) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 128106595147973) (lf 909801896485994504) (lf 128106595147973) (lf 128106595147973)) (lf 16174915757) (lf 3441009)) (node (node (lf 1351112876781576204) (lf 9372062995410194464846) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 8781650092566125265038) (lf 8781532962685419290638) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 138554908508340) (lf 918841538850160698))) (node (node (node (lf 95118293049477) (lf 9150296712871999160344) (lf 95118293049477) (lf 95118293049477)) (node (lf 16711622809) (lf 141303216979988) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825608357357961290) (lf 1125991174495682598) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 1056893)) (node (node (lf 14362787992) (lf 7600842277067709333544) (lf 14362787992) (lf 14362787992)) (node (lf 2105535) (lf 1157560357452955718) (lf 2105535) (lf 2105535)) (node (lf 2105565) (lf 1126010965704982602) (lf 2105565) (lf 2105565)) (lf 3227973)) (node (node (lf 1319069) (lf 9372026953419035902006) (lf 1319069) (lf 1319069)) (node (lf 1486246157188972619) (lf 9076437672385918910476) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 132507192090799) (lf 3391869)) (node (node (lf 131403519221903) (lf 88520082333708) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432137) (lf 9076897040647423164430) (lf 14027432137) (lf 14027432137)) (lf 66528440393833) (lf 1135024766928781398)))) (node (node (node (node (lf 1613957) (lf 6198817656675055681552) (lf 1613957) (lf 1613957)) (node (lf 11879702697) (lf 1157509776025010188) (lf 11879702697) (lf 11879702697)) (node (lf 134704738771141) (lf 130849266090004) (lf 134704738771141) (lf 134704738771141)) (lf 69827377979451)) (node (node (lf 113811198713999) (lf 9371702679952213475356) (lf 113811198713999) (lf 113811198713999)) (node (lf 8389107765) (lf 1157532867514368038) (lf 8389107765) (lf 8389107765)) (node (lf 8389369885) (lf 107757643006002) (lf 8389369885) (lf 8389369885)) (lf 3293455)) (node (node (lf 102814874558603) (lf 9372026945722454507560) (lf 102814874558603) (lf 102814874558603)) (node (lf 178126521466949) (lf 1157559260223012968) (lf 178126521466949) (lf 178126521466949)) (lf 1621361843598065704) (lf 3490125)) (node (node (lf 11678318759) (lf 9372080998813587701818) (lf 11678318759) (lf 11678318759)) (node (lf 14832738507) (lf 78068681179150) (lf 14832738507) (lf 14832738507)) (lf 16175194321) (lf 1135014318682636312))) (node (node (node (lf 110511187435657) (lf 7600959357463881646096) (lf 110511187435657) (lf 110511187435657)) (node (lf 16443187381) (lf 141296773971982) (lf 16443187381) (lf 16443187381)) (node (lf 1108007568621101254) (lf 7453232287984164061210) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 14020102025499227619420)) (node (node (lf 82209907429036952849055752) (lf 9371927859933582409756) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4228309039) (lf 141303619682346) (lf 4228309039) (lf 4228309039)) (node (lf 8523604047) (lf 1126010965704917042) (lf 8523604047) (lf 8523604047)) (lf 3211559)) (node (node (lf 103914386186381) (lf 9150485876150976970798) (lf 103914386186381) (lf 103914386186381)) (node (lf 117661167575234) (lf 8559928836122088685576) (lf 117661167575234) (lf 117661167575234)) (lf 7181262891) (lf 3228003)) (node (node (lf 15637815465) (lf 9372026965513663807564) (lf 15637815465) (lf 15637815465)) (node (lf 100949364644900102929432590) (lf 891790796242960398) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 68727597867093) (lf 954870333990141982))) (node (node (node (lf 24740957921293) (lf 8043483061248158040088) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825541145) (lf 17247322132) (lf 3825541145) (lf 3825541145)) (node (lf 14564368537) (lf 882796790993469478) (lf 14564368537) (lf 14564368537)) (lf 140204578889967)) (node (node (lf 5704458261) (lf 8043681222930297585694) (lf 5704458261) (lf 5704458261)) (node (lf 516145) (lf 1157536168062566468) (lf 516145) (lf 516145)) (node (lf 761937) (lf 1071964470836346948) (lf 761937) (lf 761937)) (lf 3359023)) (node (node (lf 12819095707) (lf 9371864822732938641460) (lf 12819095707) (lf 12819095707)) (node (lf 128106595147913) (lf 1125974681821003784) (lf 128106595147913) (lf 128106595147913)) (lf 131957100478636) (lf 3539313)) (node (node (lf 1548461) (lf 9150666042126304673878) (lf 1548461) (lf 1548461)) (node (lf 7583965263) (lf 9076689875064563744782) (lf 7583965263) (lf 7583965263)) (lf 13798732086666477846614) (lf 954873085252239432))) (node (node (node (lf 7527046280383705464964) (lf 9371864807339775852568) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 67624193450011) (lf 141297579278362) (lf 67624193450011) (lf 67624193450011)) (node (lf 138003676356763) (lf 130849266090026) (lf 138003676356763) (lf 138003676356763)) (lf 2105597)) (node (node (lf 84628054252200188107194376) (lf 9371765736944066543656) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 2105533) (lf 1157552661139882058) (lf 2105533) (lf 2105533)) (node (lf 1777825) (lf 9224471026222716846154) (lf 1777825) (lf 1777825)) (lf 3211591)) (node (node (lf 11611218053) (lf 9298059835337991585850) (lf 11611218053) (lf 11611218053)) (node (lf 129206375243915) (lf 76971317035020) (lf 129206375243915) (lf 129206375243915)) (lf 140203773485263) (lf 3506557)) (node (node (lf 131404458745999) (lf 141296371138568) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027399313) (lf 84667898478612) (lf 14027399313) (lf 14027399313)) (lf 66528306077753) (lf 1144046259834699888)))) (node (node (node (node (lf 40134926016521) (lf 6862900443329807499280) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879686289) (lf 141296639819788) (lf 11879686289) (lf 11879686289)) (node (lf 134154915848388) (lf 107757643005972) (lf 134154915848388) (lf 134154915848388)) (lf 69827243696219)) (node (node (lf 783713206245908618) (lf 8043618171436002656284) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12685107373) (lf 1157555957258895398) (lf 12685107373) (lf 12685107373)) (node (lf 14832804045) (lf 1126007667169984562) (lf 14832804045) (lf 14832804045)) (lf 3490065)) (node (node (lf 120409073901723) (lf 9371765739143089799212) (lf 120409073901723) (lf 120409073901723)) (node (lf 7822338331541218279556) (lf 1157560360137310318) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 136904835670185) (lf 3424599)) (node (node (lf 57727112241161) (lf 9371873840927309676616) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758931085) (lf 78070828662798) (lf 13758931085) (lf 13758931085)) (lf 9445818464106941382832) (lf 918841536836894748))) (node (node (node (lf 900803498022609028) (lf 9372026932528314974224) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 65424633258023) (lf 1157536164438687758) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401625) (lf 891797393312727066) (lf 5973401625) (lf 5973401625)) (lf 16980599029)) (node (node (lf 114908697059465) (lf 8043537107742221467678) (lf 114908697059465) (lf 114908697059465)) (node (lf 12819325111) (lf 107760797122610) (lf 12819325111) (lf 12819325111)) (node (lf 17114587355) (lf 135247849734194) (lf 17114587355) (lf 17114587355)) (lf 3375401)) (node (node (lf 846764701413228684) (lf 8043708253324154880046) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 40136939708425) (lf 74769609424904) (lf 40136939708425) (lf 40136939708425)) (lf 16846282987) (lf 3178857)) (node (node (lf 8560118009301034123400) (lf 9298122896727891165262) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 113813078204559) (lf 1071934784022134798) (lf 113813078204559) (lf 113813078204559)) (lf 13724918087124272185396) (lf 954870334661230632))) (node (node (node (lf 95117487743115) (lf 6641539518842936737816) (lf 95117487743115) (lf 95117487743115)) (node (lf 12416639145) (lf 141300398063636) (lf 12416639145) (lf 12416639145)) (node (lf 1794139) (lf 891803990382493734) (lf 1794139) (lf 1794139)) (lf 140204578824383)) (node (node (lf 46732801155093) (lf 8043744273325080887326) (lf 46732801155093) (lf 46732801155093)) (node (lf 466977) (lf 1157555959272161348) (lf 466977) (lf 466977)) (node (lf 106390194915959185433296928) (lf 8560199086184591867974) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3408193)) (node (node (lf 14966579343) (lf 8043618185729653817398) (lf 14966579343) (lf 14966579343)) (node (lf 8560226109437932765320) (lf 909801897023062024) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 69826572574799) (lf 3408249)) (node (node (lf 25841409253391) (lf 9372026973210245202010) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436448785) (lf 1044913185855520782) (lf 5436448785) (lf 5436448785)) (lf 140204444672183) (lf 981896882039767116))) (node (node (node (lf 1171471) (lf 6198817663272125448220) (lf 1171471) (lf 1171471)) (node (lf 67623924883483) (lf 891797393312587802) (lf 67623924883483) (lf 67623924883483)) (node (lf 9224371956933029609626) (lf 1126007667169984554) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3318163)) (node (node (lf 2080612379) (lf 7600959370658021179432) (lf 2080612379) (lf 2080612379)) (node (lf 1450145) (lf 1157559258209747018) (lf 1450145) (lf 1450145)) (node (lf 942187) (lf 1108019656671526994) (lf 942187) (lf 942187)) (lf 3375433)) (node (node (lf 12081004712) (lf 8043708259921224646714) (lf 12081004712) (lf 12081004712)) (node (lf 8634058124478159274122) (lf 747674507313201164) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1144046262788374702) (lf 3408255)) (node (node (lf 1071961176731410574) (lf 1157533965012746248) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 63228026200147) (lf 909818389160312852) (lf 63228026200147) (lf 63228026200147)) (lf 113643749955258445145505848) (lf 6198790635077291409424))))) (node (node (node (node (node (lf 1597579) (lf 7600743184681767469072) (lf 1597579) (lf 1597579)) (node (lf 7583703087) (lf 1107974028146950152) (lf 7583703087) (lf 7583703087)) (node (lf 64327135158341) (lf 5503270932) (lf 64327135158341) (lf 64327135158341)) (lf 9445854497302812360888)) (node (node (lf 1216014783430656015) (lf 7600770212876601507868) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1126004373065261210) (lf 1157552657918656538) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8389369947) (lf 1126010965704917034) (lf 8389369947) (lf 8389369947)) (lf 3514795)) (node (node (lf 3959676955) (lf 9150512894450206359592) (lf 3959676955) (lf 3959676955)) (node (lf 1630403) (lf 134148203888673) (lf 1630403) (lf 1630403)) (lf 66528037642313) (lf 3162443)) (node (node (lf 30239724216359) (lf 9150566947541339553850) (lf 30239724216359) (lf 30239724216359)) (node (lf 12249052440094493458500) (lf 76971317280780) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 62129856913489) (lf 900827137522073616))) (node (node (node (lf 84122371432581) (lf 7895918111459421437968) (lf 84122371432581) (lf 84122371432581)) (node (lf 32439284441139) (lf 1157555955514064908) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426781003847) (lf 130849266352148) (lf 65426781003847) (lf 65426781003847)) (lf 1144052860663447738)) (node (node (lf 9346855575561) (lf 9371864809538799108124) (lf 9346855575561) (lf 9346855575561)) (node (lf 12684992669) (lf 17247387690) (lf 12684992669) (lf 12684992669)) (node (lf 16980353181) (lf 1098987168514752562) (lf 16980353181) (lf 16980353181)) (lf 3490073)) (node (node (lf 981886983818403978) (lf 9371765740242601426990) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 47834058006599) (lf 630578717978099720) (lf 47834058006599) (lf 47834058006599)) (lf 1117024664621220008) (lf 3408225)) (node (node (lf 12416524455) (lf 9298239987019668127816) (lf 12416524455) (lf 12416524455)) (node (lf 43435743043599) (lf 1125977980355641358) (lf 43435743043599) (lf 43435743043599)) (lf 8255365235) (lf 1135014318951071772))) (node (node (node (lf 10403029131) (lf 6346382606463792283672) (lf 10403029131) (lf 10403029131)) (node (lf 16577454263) (lf 1157559254183215118) (lf 16577454263) (lf 16577454263)) (node (lf 8120901657) (lf 9224254827052323602458) (lf 8120901657) (lf 8120901657)) (lf 9445872513900345000124)) (node (node (lf 7674638256168252833928) (lf 7895981169550786134046) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819292319) (lf 17247649842) (lf 12819292319) (lf 12819292319)) (node (lf 17114587343) (lf 1108019656671526962) (lf 17114587343) (lf 17114587343)) (lf 3195179)) (node (node (lf 1302559) (lf 9371927869829187059758) (lf 1302559) (lf 1302559)) (node (lf 99135754527527676485861384) (lf 1044909887320309768) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15772262573) (lf 3285391)) (node (node (lf 1417261) (lf 9150666037728258162766) (lf 1417261) (lf 1417261)) (node (lf 8191291231262545068174) (lf 7453367389375915655182) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 138555110105300) (lf 918841538581725238))) (node (node (node (lf 86321394720901) (lf 7822131139562495524888) (lf 86321394720901) (lf 86321394720901)) (node (lf 16711622837) (lf 10805198868) (lf 16711622837) (lf 16711622837)) (node (lf 50033349713947) (lf 882796791933206566) (lf 50033349713947) (lf 50033349713947)) (lf 9445881518900173848766)) (node (node (lf 14429905055) (lf 9372026940224896368670) (lf 14429905055) (lf 14429905055)) (node (lf 1564857) (lf 1157552660871446598) (lf 1564857) (lf 1564857)) (node (lf 1826977) (lf 8781695123058330501190) (lf 1826977) (lf 1826977)) (lf 3547567)) (node (node (lf 270361) (lf 9371873831031705026614) (lf 270361) (lf 270361)) (node (lf 50033081294923) (lf 8781695088973470040072) (lf 50033081294923) (lf 50033081294923)) (lf 13503521126143666798638) (lf 3187075)) (node (node (lf 91277957943850287122137102) (lf 9372063014101892137072) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027448521) (lf 8781695092272004923406) (lf 14027448521) (lf 14027448521)) (lf 136356019486902) (lf 981901280086278228)))) (node (node (node (node (lf 13221568645) (lf 8855121781696298680336) (lf 13221568645) (lf 13221568645)) (node (lf 7583703081) (lf 1157503178955145228) (lf 7583703081) (lf 7583703081)) (node (lf 64327135043605) (lf 111055640870932) (lf 64327135043605) (lf 64327135043605)) (lf 2056315)) (node (node (lf 113809185431691) (lf 9150296715071022415900) (lf 113809185431691) (lf 113809185431691)) (node (lf 1548349) (lf 1157562553523453978) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 1126030756914511914) (lf 6241820701) (lf 6241820701)) (lf 3326217)) (node (node (lf 87421711769739) (lf 9298140890235679752232) (lf 87421711769739) (lf 87421711769739)) (node (lf 1459212463857270853) (lf 141304022384722) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1621361844068098120) (lf 3342667)) (node (node (lf 100617059377319) (lf 9372026955618059157562) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027432139) (lf 1125976880844259340) (lf 14027432139) (lf 14027432139)) (lf 111225898279995991730552880) (lf 878296495538143256))) (node (node (node (lf 110511187370117) (lf 7600842263873569800208) (lf 110511187370117) (lf 110511187370117)) (node (lf 1482805) (lf 141296773791758) (lf 1482805) (lf 1482805)) (node (lf 16577667287) (lf 1071984262045827092) (lf 16577667287) (lf 16577667287)) (lf 1144052309766652090)) (node (node (lf 82209907356971112272592904) (lf 8855419025868775440412) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4228341815) (lf 17247649834) (lf 4228341815) (lf 4228341815)) (node (lf 6376054863) (lf 1044946171204288562) (lf 6376054863) (lf 6376054863)) (lf 3359007)) (node (node (lf 51129237069837) (lf 9371783754641110941742) (lf 51129237069837) (lf 51129237069837)) (node (lf 118211393167559) (lf 7305550239107557474312) (lf 118211393167559) (lf 118211393167559)) (lf 7449960491) (lf 3539297)) (node (node (lf 101716168335497) (lf 8043735291414593568844) (lf 101716168335497) (lf 101716168335497)) (node (lf 52232104501263) (lf 78070828843022) (lf 52232104501263) (lf 52232104501263)) (lf 8255332403) (lf 878304192522305566))) (node (node (node (lf 13624369291) (lf 7526974227183351070744) (lf 13624369291) (lf 13624369291)) (node (lf 8120639543) (lf 91270269943828) (lf 8120639543) (lf 8120639543)) (node (lf 14564384921) (lf 8560199061995336056858) (lf 14564384921) (lf 14564384921)) (lf 115457138711704186634616894)) (node (node (lf 417819) (lf 8043600158137004769310) (lf 417819) (lf 417819)) (node (lf 17114325151) (lf 141303753916466) (lf 17114325151) (lf 17114325151)) (node (lf 778329) (lf 909834882371895364) (lf 778329) (lf 778329)) (lf 3391789)) (node (node (lf 86441664369572614550798350) (lf 9372062977818008420398) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 110514274869385) (lf 74772294025224) (lf 110514274869385) (lf 110514274869385)) (lf 16980222125) (lf 3457393)) (node (node (lf 11879686285) (lf 9372081009808703979598) (lf 11879686285) (lf 11879686285)) (node (lf 8781650092016033906830) (lf 9076680867865308987406) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2023543) (lf 981891933633462330))) (node (node (node (lf 112710479093893) (lf 9297870665461944008728) (lf 112710479093893) (lf 112710479093893)) (node (lf 1531963) (lf 134148203487252) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961242) (lf 108856349179946) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1056889)) (node (node (lf 14362787998) (lf 8855220874082240544808) (lf 14362787998) (lf 14362787998)) (node (lf 1548473) (lf 1157562556476244038) (lf 1548473) (lf 1548473)) (node (lf 1810593) (lf 8781695125257353756746) (lf 1810593) (lf 1810593)) (lf 3293509)) (node (node (lf 1319065) (lf 9372062982216054931510) (lf 1319065) (lf 1319065)) (node (lf 120410416455883) (lf 693631310173995020) (lf 120410416455883) (lf 120410416455883)) (lf 140203907735759) (lf 3416479)) (node (node (lf 105015105872015) (lf 141302814277665) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948557) (lf 9224470993237368012814) (lf 16174948557) (lf 16174948557)) (lf 66528440393817) (lf 1144031966183538774)))) (node (node (node (node (lf 1122313) (lf 6346391609265000529936) (lf 1122313) (lf 1122313)) (node (lf 11879702673) (lf 1157516373094875148) (lf 11879702673) (lf 11879702673)) (node (lf 134705007206597) (lf 134148203626516) (lf 134705007206597) (lf 134705007206597)) (lf 68727732068443)) (node (node (lf 96217938911371) (lf 7600842270470639566876) (lf 96217938911371) (lf 96217938911371)) (node (lf 8389107757) (lf 1157533967026012198) (lf 8389107757) (lf 8389107757)) (node (lf 14832853205) (lf 1044942872669356082) (lf 14832853205) (lf 14832853205)) (lf 3408145)) (node (node (lf 120407060603019) (lf 9298275998224501112872) (lf 120407060603019) (lf 120407060603019)) (node (lf 117111747322053) (lf 1157560359734657128) (lf 117111747322053) (lf 117111747322053)) (lf 136905372803273) (lf 3440975)) (node (node (lf 12215189671) (lf 8855365006862502707272) (lf 12215189671) (lf 12215189671)) (node (lf 14027432133) (lf 882783596853755918) (lf 14027432133) (lf 14027432133)) (lf 16175194289) (lf 1144021517937393688))) (node (node (node (lf 110512261177481) (lf 8043681215233716191248) (lf 110512261177481) (lf 110512261177481)) (node (lf 16443220149) (lf 882794047180668942) (lf 16443220149) (lf 16443220149)) (node (lf 1777753) (lf 747682206042079258) (lf 1777753) (lf 1777753)) (lf 114852675792889672658288700)) (node (node (lf 79724190736521) (lf 9372026939125384740892) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228309023) (lf 141303753916458) (lf 4228309023) (lf 4228309023)) (node (lf 8523603999) (lf 127550328815666) (lf 8523603999) (lf 8523603999)) (lf 3227943)) (node (node (lf 121506572230797) (lf 9371846805035894243374) (lf 121506572230797) (lf 121506572230797)) (node (lf 117661570228418) (lf 8781289765007005958152) (lf 117661570228418) (lf 117661570228418)) (lf 1958123) (lf 3260771)) (node (node (lf 12416524425) (lf 9372062994310682837068) (lf 12416524425) (lf 12416524425)) (node (lf 114912858300615) (lf 909805195020877838) (lf 114912858300615) (lf 114912858300615)) (lf 68727597867061) (lf 981891931754414110))) (node (node (node (lf 42333143965709) (lf 8855139800492854706200) (lf 42333143965709) (lf 42333143965709)) (node (lf 8120639529) (lf 10804936724) (lf 8120639529) (lf 8120639529)) (node (lf 16711885001) (lf 91264968376358) (lf 16711885001) (lf 16711885001)) (lf 140204578889951)) (node (node (lf 5704491029) (lf 8043699237328807100446) (lf 5704491029) (lf 5704491029)) (node (lf 516129) (lf 107757643005985) (lf 516129) (lf 516129)) (node (lf 761889) (lf 1098986069003223108) (lf 761889) (lf 761889)) (lf 3522863)) (node (node (lf 14966579355) (lf 9371873829932193398836) (lf 14966579355) (lf 14966579355)) (node (lf 128106595131529) (lf 7453367386077380771848) (lf 128106595131529) (lf 128106595131529)) (lf 138554170245292) (lf 3178869)) (node (node (lf 1417357) (lf 9372026971011221946454) (lf 1417357) (lf 1417357)) (node (lf 5436465169) (lf 909805195557945358) (lf 5436465169) (lf 5436465169)) (lf 13798732086666477846582) (lf 1135017070347386952))) (node (node (node (lf 7527046286980976582794) (lf 9371873814539030609944) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 32439015923739) (lf 88521021210650) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003407790235) (lf 137447141163050) (lf 138003407790235) (lf 138003407790235)) (lf 2105593)) (node (node (lf 14563877001) (lf 8043618178033072422952) (lf 14563877001) (lf 14563877001)) (node (lf 1515697) (lf 1071967769371164705) (lf 1515697) (lf 1515697)) (node (lf 2105553) (lf 1126027458379579474) (lf 2105553) (lf 2105553)) (lf 3227975)) (node (node (lf 12148088965) (lf 9371846811632964010042) (lf 12148088965) (lf 12148088965)) (node (lf 8043708269824413548682) (lf 1125976880844013580) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 131407411798191) (lf 3539325)) (node (node (lf 855780697969049742) (lf 1157516372826439688) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948497) (lf 91262283989012) (lf 16174948497) (lf 16174948497)) (lf 113643749955258445950943320) (lf 1144052856904466556)))) (node (node (node (node (lf 40134926082057) (lf 7379409277394614468624) (lf 40134926082057) (lf 40134926082057)) (node (lf 16174686381) (lf 882794047046451212) (lf 16174686381) (lf 16174686381)) (node (lf 134155184283844) (lf 108857154650132) (lf 134155184283844) (lf 134155184283844)) (lf 69827243696187)) (node (node (lf 927828394321764490) (lf 9371783744745506291740) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12685107357) (lf 1157559255793827878) (lf 12685107357) (lf 12685107357)) (node (lf 16980353237) (lf 909835981346619442) (lf 16980353237) (lf 16980353237)) (lf 3522833)) (node (node (lf 120409073868939) (lf 8855364991469339918380) (lf 120409073868939) (lf 120409073868939)) (node (lf 918844288368394372) (lf 1157562559160598638) (lf 918844288368394372) (lf 918844288368394372)) (lf 136355549880520) (lf 3359067)) (node (node (lf 10920724719606218145800) (lf 8855401035659521736776) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14832738445) (lf 1044913185855012878) (lf 14832738445) (lf 14832738445)) (lf 7986913395) (lf 927848736091652124))) (node (node (node (lf 900812294115631236) (lf 9372062961325334003728) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12416639143) (lf 1044913185855119374) (lf 12416639143) (lf 12416639143)) (node (lf 5973385289) (lf 84667898675226) (lf 5973385289) (lf 5973385289)) (lf 139105067245789)) (node (node (lf 97316510998665) (lf 6862963501421172195358) (lf 97316510998665) (lf 97316510998665)) (node (lf 12819325103) (lf 108856349179937) (lf 12819325103) (lf 12819325103)) (node (lf 14967070879) (lf 137447141425202) (lf 14967070879) (lf 14967070879)) (lf 3408169)) (node (node (lf 990879889489084556) (lf 8855364992568851546158) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 57730333745223) (lf 74770146295816) (lf 57730333745223) (lf 57730333745223)) (lf 16040943819) (lf 3211625)) (node (node (lf 32438747504683) (lf 9371909873022863589454) (lf 32438747504683) (lf 32438747504683)) (node (lf 131406606491847) (lf 1098956382189010958) (lf 131406606491847) (lf 131406606491847)) (lf 139104933028053) (lf 954870335063883822))) (node (node (node (lf 112709673787531) (lf 6862900447727854010392) (lf 112709673787531) (lf 112709673787531)) (node (lf 12416639129) (lf 108856349040660) (lf 12416639129) (lf 12416639129)) (node (lf 52232909905995) (lf 909818389160411174) (lf 52232909905995) (lf 52232909905995)) (lf 140204578693311)) (node (node (lf 46732801187861) (lf 8855419026968287068190) (lf 46732801187861) (lf 46732801187861)) (node (lf 1056825) (lf 1098986069003108385) (lf 1056825) (lf 1056825)) (node (lf 1827037) (lf 9224281872839343685702) (lf 1827037) (lf 1827037)) (lf 3440961)) (node (node (lf 8191210140627843104910) (lf 9297996782744185028662) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8560262138234951729288) (lf 8560199052099731406856) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 69826572574767) (lf 3424633)) (node (node (lf 61026049810471) (lf 9298276025712291807322) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583965257) (lf 1071934784022396942) (lf 7583965257) (lf 7583965257)) (lf 136905775308983) (lf 1135019269370642508))) (node (node (node (lf 25840603766799) (lf 6346391615862070296604) (lf 25840603766799) (lf 25840603766799)) (node (lf 138001394393243) (lf 1157533966220705818) (lf 138001394393243) (lf 138001394393243)) (node (lf 1126020867820175514) (lf 111056177938474) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3350935)) (node (node (lf 32437673631771) (lf 7896107275837910876200) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105521) (lf 1157560357721391178) (lf 2105521) (lf 2105521)) (node (lf 23757471850) (lf 1126034055449444434) (lf 23757471850) (lf 23757471850)) (lf 3424585)) (node (node (lf 11544100996) (lf 8855364999165921312826) (lf 11544100996) (lf 11544100996)) (node (lf 1679437) (lf 76969169731596) (lf 1679437) (lf 1679437)) (lf 1080995317913600174) (lf 3473791)) (node (node (lf 8781505959783715618958) (lf 1157552656710696968) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107603027) (lf 91264968343572) (lf 6107603027) (lf 6107603027)) (lf 113643749955257345633878072) (lf 6346364587667236257808))))) (node (node (node (node (node (lf 13020250244) (lf 7822104113566684741648) (lf 13020250244) (lf 13020250244)) (node (lf 3288702993) (lf 1157560353292206088) (lf 3288702993) (lf 3288702993)) (node (lf 46734814781461) (lf 127550328487956) (lf 46734814781461) (lf 46734814781461)) (lf 9445854497302812229816)) (node (node (lf 1216014783430770703) (lf 7895918118056491204636) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1126004373065261210) (lf 1157555956453589018) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241869853) (lf 130849266352170) (lf 6241869853) (lf 6241869853)) (lf 3547567)) (node (node (lf 6107160603) (lf 9371873823335123632168) (lf 6107160603) (lf 6107160603)) (node (lf 1663171) (lf 141303619682386) (lf 1663171) (lf 1663171)) (lf 66528037642281) (lf 3195211)) (node (node (lf 161631296618535) (lf 9298140900131284402234) (lf 161631296618535) (lf 161631296618535)) (node (lf 100344237589254090412032012) (lf 1071933684510507020) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 62129856913457) (lf 981891930814890000))) (node (node (node (lf 92918464454789) (lf 8043492064049366286352) (lf 92918464454789) (lf 92918464454789)) (node (lf 3959873587) (lf 1157559254048997388) (lf 3959873587) (lf 3959873587)) (node (lf 12618104422856315822162) (lf 134148203888660) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 1144052860663316666)) (node (node (lf 26939175854093) (lf 9371873816738053865500) (lf 26939175854093) (lf 26939175854093)) (node (lf 16980091053) (lf 141300398063658) (lf 16980091053) (lf 16980091053)) (node (lf 6376087639) (lf 1107994367903711282) (lf 6376087639) (lf 6376087639)) (lf 3522841)) (node (node (lf 981886983952621706) (lf 7600896323561772761134) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 179225630408775) (lf 639585915219591176) (lf 179225630408775) (lf 179225630408775)) (lf 1925227) (lf 3440993)) (node (node (lf 11342766217) (lf 9372026963314640552008) (lf 11342766217) (lf 11342766217)) (node (lf 61029271330891) (lf 693632411296284686) (lf 61029271330891) (lf 61029271330891)) (lf 7986896979) (lf 1144021518205829148))) (node (node (node (lf 13624254603) (lf 6420169582758764707864) (lf 13624254603) (lf 13624254603)) (node (lf 16577388711) (lf 1157562552718147598) (lf 16577388711) (lf 16577388711)) (node (lf 14564384981) (lf 7453376403172240179226) (lf 14564384981) (lf 14564384981)) (lf 69827243729007)) (node (node (lf 221205) (lf 8043555122140730982430) (lf 221205) (lf 221205)) (node (lf 17114325175) (lf 141302814277682) (lf 17114325175) (lf 17114325175)) (node (lf 14966972575) (lf 1126034055449444402) (lf 14966972575) (lf 14966972575)) (lf 3244331)) (node (node (lf 10551816850933027127310) (lf 9150666020136072118318) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 114912455614661) (lf 882780298319118344) (lf 114912455614661) (lf 114912455614661)) (lf 16980517069) (lf 3309935)) (node (node (lf 11068316686594672508940) (lf 9298239990318203011150) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 8781587041621250719886) (lf 882783597793673230) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 138555110105268) (lf 954870335600754742))) (node (node (node (lf 95118293082253) (lf 8043492068447412797464) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416524441) (lf 17247649812) (lf 12416524441) (lf 12416524441)) (node (lf 67626072694811) (lf 909818389697478694) (lf 67626072694811) (lf 67626072694811)) (lf 2105473)) (node (node (lf 12215107736) (lf 9372080983420424912926) (lf 12215107736) (lf 12215107736)) (node (lf 1564849) (lf 1157555959406379078) (lf 1564849) (lf 1564849)) (node (lf 1810649) (lf 9224480031222948347974) (lf 1810649) (lf 1810649)) (lf 3178821)) (node (node (lf 270353) (lf 9371900852629469298742) (lf 270353) (lf 270353)) (node (lf 1486246156383649867) (lf 639588116256112652) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 13503584176538449985582) (lf 3219847)) (node (node (lf 97318524477583) (lf 9372081028500401651824) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174948559) (lf 9076842997451894620174) (lf 16174948559) (lf 16174948559)) (lf 139654554370230) (lf 1135023667417153620)))) (node (node (node (node (lf 1155205) (lf 9297843639466133225488) (lf 1155205) (lf 1155205)) (node (lf 7583703057) (lf 141296639574028) (lf 7583703057) (lf 7583703057)) (node (lf 102762974726248130400632852) (lf 5503336468) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 69827377979507)) (node (node (lf 96217938927759) (lf 9371657643955939688476) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094124061) (lf 91270269976614) (lf 4094124061) (lf 4094124061)) (node (lf 8389369933) (lf 1126034055449444394) (lf 8389369933) (lf 8389369933)) (lf 3211535)) (node (node (lf 102815008792731) (lf 9371927866530652176424) (lf 102815008792731) (lf 102815008792731)) (node (lf 178125984563269) (lf 1071984262045827105) (lf 178125984563269) (lf 178125984563269)) (lf 1621361844068098088) (lf 3391821)) (node (node (lf 100067236446375) (lf 9298276008120105762874) (lf 100067236446375) (lf 100067236446375)) (node (lf 13758980293) (lf 1107962482066604044) (lf 13758980293) (lf 13758980293)) (lf 13577380161131920359472) (lf 878297595049787416))) (node (node (node (lf 110512261111941) (lf 9371729694952907980816) (lf 110512261111941) (lf 110512261111941)) (node (lf 64324987412501) (lf 1157509776159227918) (lf 64324987412501) (lf 64324987412501)) (node (lf 14967038151) (lf 1099005860212703252) (lf 14967038151) (lf 14967038151)) (lf 68727732084829)) (node (node (lf 82209907429036952849072140) (lf 9150566931048665137180) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228341807) (lf 141302814277674) (lf 4228341807) (lf 4228341807)) (node (lf 8523604055) (lf 1071967769371164722) (lf 8523604055) (lf 8523604055)) (lf 3408159)) (node (node (lf 85837127663781805736280076) (lf 7600959373956556062766) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 963883583378350274) (lf 7453124191697502322696) (lf 963883583378350274) (lf 963883583378350274)) (lf 8255266891) (lf 3162467)) (node (node (lf 128104447402121) (lf 9298113888429124780108) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028197523471) (lf 1107963581577904142) (lf 61028197523471) (lf 61028197523471)) (lf 7718199347) (lf 900827138461597726))) (node (node (node (lf 909811796654784651) (lf 7600761203478323494936) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 3825639449) (lf 141298384551956) (lf 3825639449) (lf 3825639449)) (node (lf 14564368585) (lf 1125984577425915930) (lf 14564368585) (lf 14564368585)) (lf 115457138711704186097745982)) (node (node (lf 679963) (lf 8043618172535514284062) (lf 679963) (lf 679963)) (node (lf 9371806279240076607646) (lf 141304022384690) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 778273) (lf 9224281871739832057924) (lf 778273) (lf 778273)) (lf 3457325)) (node (node (lf 10551960982613844549646) (lf 9372080992216517935150) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 128107132035271) (lf 1044909887320375304) (lf 128107132035271) (lf 128107132035271)) (lf 138554573144268) (lf 3482023)) (node (node (lf 1450157) (lf 9372026969911710318676) (lf 1450157) (lf 1450157)) (node (lf 5436465229) (lf 891790797048430606) (lf 5436465229) (lf 5436465229)) (lf 66528440148023) (lf 918844288233209928))) (node (node (node (lf 6346382602072256233604) (lf 7600842268271616311320) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 34638576050203) (lf 141303619682324) (lf 34638576050203) (lf 34638576050203)) (node (lf 121510733373595) (lf 111055640870954) (lf 121510733373595) (lf 121510733373595)) (lf 1056881)) (node (node (lf 10330573028833030774804) (lf 9150368779262130241576) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1548465) (lf 111056177938465) (lf 1548465) (lf 1548465)) (node (lf 1777873) (lf 9224416983027188301898) (lf 1777873) (lf 1777873)) (lf 3342661)) (node (node (lf 1319057) (lf 9372080996614564446262) (lf 1319057) (lf 1319057)) (node (lf 113813212455051) (lf 76969169551372) (lf 113813212455051) (lf 113813212455051)) (lf 140203907735727) (lf 3441021)) (node (node (lf 131404458746023) (lf 141303753916449) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027432081) (lf 9224480000436622770190) (lf 14027432081) (lf 14027432081)) (lf 66528440393785) (lf 1135026965952036954)))) (node (node (node (node (lf 22541666230281) (lf 6420178585559972954128) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174686383) (lf 88520081621004) (lf 16174686383) (lf 16174686383)) (node (lf 120960776315076) (lf 135247849472020) (lf 120960776315076) (lf 120960776315076)) (lf 68727732068411)) (node (node (lf 113810124955787) (lf 9371729701549977747484) (lf 113810124955787) (lf 113810124955787)) (node (lf 8389107741) (lf 1157536166049300518) (lf 8389107741) (lf 8389107741)) (node (lf 14832853197) (lf 1098986069003108402) (lf 14832853197) (lf 14832853197)) (lf 3440913)) (node (node (lf 102815008776331) (lf 9372062974519473537064) (lf 102815008776331) (lf 102815008776331)) (node (lf 112713432342661) (lf 1157562558757945448) (lf 112713432342661) (lf 112713432342661)) (lf 136905372803241) (lf 3457359)) (node (node (lf 12215238823) (lf 9150512912042392404040) (lf 12215238823) (lf 12215238823)) (node (lf 14027432077) (lf 891790796242714638) (lf 14027432077) (lf 14027432077)) (lf 16175145169) (lf 878288799225069596))) (node (node (node (lf 110512261243017) (lf 9371864802941729341456) (lf 110512261243017) (lf 110512261243017)) (node (lf 134153036562613) (lf 1157532865903755278) (lf 134153036562613) (lf 134153036562613)) (node (lf 5973401685) (lf 9224119719063502241818) (lf 5973401685) (lf 5973401685)) (lf 14020102025499227422780)) (node (node (lf 97316511015053) (lf 9372062967922403770396) (lf 97316511015053) (lf 97316511015053)) (node (lf 4228243487) (lf 141304022384682) (lf 4228243487) (lf 4228243487)) (node (lf 14967070935) (lf 130849266352178) (lf 14967070935) (lf 14967070935)) (lf 3309863)) (node (node (lf 121508719730843) (lf 8855355985369596788782) (lf 121508719730843) (lf 121508719730843)) (node (lf 1646665) (lf 9076437670186895654920) (lf 1646665) (lf 1646665)) (lf 2056427) (lf 3309923)) (node (node (lf 15637881001) (lf 9372081008709192351820) (lf 15637881001) (lf 15637881001)) (node (lf 131405666967751) (lf 78070828908558) (lf 131405666967751) (lf 131405666967751)) (lf 66528305913909) (lf 1135014319085289502))) (node (node (node (lf 42334217707533) (lf 6346391613663047041048) (lf 42334217707533) (lf 42334217707533)) (node (lf 8120639513) (lf 17247387668) (lf 8120639513) (lf 8120639513)) (node (lf 14564270233) (lf 1044926379994726438) (lf 14564270233) (lf 14564270233)) (lf 140204578889919)) (node (node (lf 29139004497941) (lf 8043708244528061857822) (lf 29139004497941) (lf 29139004497941)) (node (lf 499745) (lf 141300398178372) (lf 499745) (lf 499745)) (node (lf 729121) (lf 1126007667170099268) (lf 729121) (lf 729121)) (lf 3391797)) (node (node (lf 105014032031887) (lf 9372026952319524274228) (lf 105014032031887) (lf 105014032031887)) (node (lf 8560262142083443769540) (lf 882780299258789896) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 138554572898476) (lf 3252619)) (node (node (lf 1433647) (lf 9372081014206750490710) (lf 1433647) (lf 1433647)) (node (lf 5436448841) (lf 8560199055398266290190) (lf 5436448841) (lf 5436448841)) (lf 13798732086116386258998) (lf 1144024269602144328))) (node (node (node (lf 7527046286980775231620) (lf 9372026936926361485336) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 67623924949035) (lf 141297579343898) (lf 67623924949035) (lf 67623924949035)) (node (lf 1126021967399051466) (lf 909834881834975274) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 2105585)) (node (node (lf 972878685320454280) (lf 9297996775047603634216) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1515681) (lf 1157555959674814538) (lf 1515681) (lf 1515681)) (node (lf 1712289) (lf 1099009158747635794) (lf 1712289) (lf 1712289)) (lf 3293511)) (node (node (lf 12148121733) (lf 8043699252721969889338) (lf 12148121733) (lf 12148121733)) (node (lf 8634004080183119200394) (lf 693631313932140556) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 140203773255855) (lf 3359103)) (node (node (lf 1071961176731410598) (lf 141296371318792) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 50033618231379) (lf 91262820859924) (lf 50033618231379) (lf 50033618231379)) (lf 113643749955258445950943288) (lf 5756068777307456864272)))) (node (node (node (node (lf 1188989885655154697) (lf 7526983229984559317008) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 11879653521) (lf 1157532865769537548) (lf 11879653521) (lf 11879653521)) (node (lf 1098999269854716100) (lf 111056177938452) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 69827243499579)) (node (node (lf 927837190414786698) (lf 7822338307344378200092) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12685058221) (lf 1157562554328760358) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 108857154650162) (lf 14832803997) (lf 14832803997)) (lf 3408153)) (node (node (lf 837756402579759242) (lf 9371873825534146887724) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 954873085387358340) (lf 1157562559563251828) (lf 954873085387358340) (lf 954873085387358340)) (lf 136355549880488) (lf 3490139)) (node (node (lf 89464347826477860678582280) (lf 9150548940839411433544) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8117504253868195217548) (lf 1071934784021889038) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8255348851) (lf 954870333855924252))) (node (node (node (lf 900812294652502148) (lf 9372080975723843518480) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 135802102669479) (lf 1157552657113350158) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385241) (lf 1125984577425653786) (lf 5973385241) (lf 5973385241)) (lf 139105067245757)) (node (node (lf 114908697043081) (lf 7379472335485979164702) (lf 114908697043081) (lf 114908697043081)) (node (lf 12819325087) (lf 111055640870945) (lf 12819325087) (lf 12819325087)) (node (lf 14967038159) (lf 1099005860212703282) (lf 14967038159) (lf 14967038159)) (lf 3424553)) (node (node (lf 990895282853224602) (lf 9150512897748741242926) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 57729259986953) (lf 891787497707831304) (lf 57729259986953) (lf 57729259986953)) (lf 16846250187) (lf 3309929)) (node (node (lf 1342130966160048171) (lf 8855419053356566134862) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 131405532684431) (lf 1107963581577969678) (lf 131405532684431) (lf 131405532684431)) (lf 139104933028021) (lf 900827139937992756))) (node (node (node (lf 95118293049483) (lf 7379409281792660979736) (lf 95118293049483) (lf 95118293049483)) (node (lf 16711622839) (lf 141300532297748) (lf 16711622839) (lf 16711622839)) (node (lf 67626341195851) (lf 91264968441894) (lf 67626341195851) (lf 67626341195851)) (lf 140204310388927)) (node (node (lf 12282224793) (lf 9150566932148176764958) (lf 12282224793) (lf 12282224793)) (node (lf 401441) (lf 1157562556342026308) (lf 401441) (lf 401441)) (node (lf 1827033) (lf 1071965570347974726) (lf 1827033) (lf 1827033)) (lf 3473729)) (node (node (lf 1318945) (lf 9371783759039157452854) (lf 1318945) (lf 1318945)) (node (lf 8560262142083443769480) (lf 1044909887320637448) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 62129856700463) (lf 3449251)) (node (node (lf 61027123585067) (lf 9372063002007264231514) (lf 61027123585067) (lf 61027123585067)) (node (lf 5436416017) (lf 1098956382189273102) (lf 5436416017) (lf 5436416017)) (lf 139654621749462) (lf 1144026468625399884))) (node (node (node (lf 43432789811215) (lf 6420178592157042720796) (lf 43432789811215) (lf 43432789811215)) (node (lf 138001528610971) (lf 909811792090505242) (lf 138001528610971) (lf 138001528610971)) (node (lf 1126021967331803290) (lf 1044946171204288554) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3416479)) (node (node (lf 50029859676187) (lf 9371846801737359360040) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105505) (lf 1157562556744679498) (lf 2105505) (lf 2105505)) (node (lf 1925315) (lf 1126035154961088594) (lf 1925315) (lf 1925315)) (lf 3457353)) (node (node (lf 12080971908) (lf 9298086856935755857978) (lf 12080971908) (lf 12080971908)) (node (lf 44535388921869) (lf 76971317215244) (lf 44535388921869) (lf 44535388921869)) (lf 1144046262788145326) (lf 3539327)) (node (node (lf 1071961176664227982) (lf 1071945231127920648) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 63228026216531) (lf 1071947978161569812) (lf 63228026216531) (lf 63228026216531)) (lf 136905775554793) (lf 6420151563962208682000))))))
set_option maxRecDepth 524288 in
private def p22018 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a7269cc047000d2c7e285891291ff141c47f401b803627f258cc6730ce219d44f4867713ce13d427883611356141400c89fc953b0cec5724a458cee19d4292867113ca21dc48989a70a1600744fe41af8cee19d40d7851e9407005c4fe49b58012001a4d9cd1709f925e627a82ff05fa01e403b80430185254e022813e927319dc33a81a90a3d2406124823b041121ce58080d1158d21c627e8d3906cd20de33a8671136a19dc4d9867305e60bac2ab88370a9e14dc0b8851f12020a0c2838da912f120de6da88710ce619dc33887df0cea26d44db84f505fe0bf44a98db70b6a289c2a78da102fe14dc29c8b1f10e624e40d380c5140620dc0528d9d148924e658c8ab30ce20bf417581f7153a077449c4db78cea19cc2e34db58ce619dc6d9c1d50aad26c6354876d0d3d2296341874c90e718343388673136e13ac27182f305d60a1c23d89790c3226c2438c6730cee155c00786750ce226d433989b70cee26cc33384f109d60bfc17c82f3001605dc0b98953120203dc0a185b504a2141c43988a5088a21c26d8c6770cea147c01b851c9b5f19dc33a8b1313f306e4292476193f627e419c89fc8dff17f41a287610e9e1bfa6d6c1d50aa136ae007800692db0bf417c8d51037525ae34386c292cf19d433985c492c7274c0614961809a001a340c0b30d2e1a0435080f092bf0c444a8cd250de1246e2348af091e7083c1f0858e91330a4c31c4871852e124c2fe86390eb61f263b6876a8ddb1c8437642098ce208243e4850090631d7c3b744d3862a1712104c2f905e6254410485b1046d082641885370a7219c433b896b0ce625bc33384f509e201440ea891b0aae257c104829503960e6c36686cf0cfe1a0c3a487710c72134c2c5858f10e2140c68e83609063254429b85390ce219d44b6867712d619cc4b7866709ea13ac17f82f30286226424982970c721dac33f8749106217144af8d8d0aae258c0b883d911e60834283858e92a319c433a896d0ce625bc4a885c70b6a259c418495f8ce20bac179828312be19d44b6867712d6258428e85051b532b1c5578277162d369e08186191519259e02886710cea25b433b896b0ce625bc33384f109d6075448d855704120a540e5839b0d9e107c34189670ee216cc24586389a770c3c4b2c4fd0dce1d9439749258cee19cc27a84eb002615442ab8539073d21c6338867712d613d427182fd05d615640fd83c9124a157c4b248318ce20bcc27582ff028622645138a6f02522a2433887c909d60bfc1798a6f0286226441880070ce213c417f82f91a76002c4b380f701b221c2418ca271b4e012441881a70329369e54e867105fa0bac0248ab3148a07d40ed89249063291433884f505fe0bf450180c3014a20c26d2caed07462c726d1c049024d368633b86730a6a153a6cfc045000d34ce1c08d328df313d4278801100120d82344c7650d111ae635c86f90651367602480069b3729ac0648ac89b330afc08b815c9b2f145c3054d958cda10e425384da866b0c1419a4d8587d636126becd7d0261360e1f280071b060c0c1ac4d9385d6138c0ae41138226001a6c8c04500e51c8e26d87230c99363e26d86510e471ddc3914d8b82d60a7415d83009b0b0c541ac4a1f889e10621b6c30307ca12e46c58d8509f20db42278320943b287450f83009b1b0c5424d839e9b17125424b83209b131b6c1704d0f89fa343c0df4d8587ca361427c4d8786060c7a6c2c3490789360e18280069b031a1c3964d7f8d021d726bec4db0d521db439247298eda1b32342c6850e52136a6bdc4df078935e624781cb07161b44389c72b0e251dde3bc87769aef11543044d758a6e15526b9c51b0c1535c643685b510d535be29b8552949f14dc2804a4d949a293c1804aa3954a2a8c1804a8f951e2a441804d6d85760a026b5c3671a5f34bc0e0468f8d1e1d9c38346b389fa1acc0c34087810e1a4437a4d69810e1ad4348c7570d21359e32985e69acb14ec28046518cd219426b1c76d0d513586337858d1abf0b843a6874f0dbd357669783689ab719dc3398671139a15744e34d5983ba078c5194d579a8a0c9a37bc7210ded35560eb81c29aa7076c0e149d38086295a365c6770cea274a33ec67d0d95354600580069a9f0dac69781c29a5334a41934d4d8cfa1ae26a5c6b906561be633e86f89a931d9c3474d478cee19d428e851f066e066419381871a8b1bdc39086b693a7142428589d29a8700340034d199a3213f2384c7570e1134fe33b86731a7d350633b86730722153a683c52d1a0d1ace35987670e6134fe1c7854e9a7b0ce41934a578022001a525ca4b14ee031c52b4d3b89e213ac009841e8cf719ec1b44d399a1a1c2269bc0b50086027a69ac52b0a5a2aaa68cc7370e160daa399c7331a3134ce1b48d318e0a0c3a697c6c90e171c84385467b8e1613f433d87369a5b0dac695c32b1a531bcc3834d2786d20c4c382c7051a4b1d943734d23847234862f08b1b04762b2268fc199030d19e636286790d66061a68ec00909fe346e02180069a33167427e4d178e621bce3b386f29a2b13f468781c28d8f1d5c3634d138e6613f2683cd071a2313f4687c6c71a1b1d5c3994d0b8d8a34263b386b2960f2c1c2d785a115952c1e58385a31589341e0ee81c29a0b2abc0ee8b10949703240668a4a9a070f7410685090b19) (ReplayFast.packedGroup 6 0x19dc33985568147028c33f876b0e1e19cc338867713ce0a5c2498dd50fe619d44f2866709ea13c427584e305fe0bf4053800b015218e431b85b10b6618344e780ab106e153c6d08539083e0c241a683c313920f3c1c2838b06ca01544ed883b015a11ea055c6770ce219cc4f3867513ca0a5c051867f0ed6124c33386390b66273c05480a7001637543f98315145e001a054c0a30cfe1dac33986710cee279c249867513ca199c0548147015622644ab4147814e002c6ea86770ce21fcc33a89e509ea0bfc17e88ff0a4a288c094803d150a02b66ce80c08157029c051867f0ed61b34338867702e2069c0dc8921015a19dc33887f3015625b2056c6730ce219dc4f382971baa13d417f82fd018220ec0298207142a071c6e78a0c815719cc338867713ce0a5c249866709d6138c17982eb0092012c2a886370a6e11ec1438dd08153028c33f86d70ce619c433b89e7052e19d44f280a912ae051c2d88dda815316d41288230814f028c33f86710cee051c2d880a9015a19c433b80a30cfe02ac05389ce815319dc33880ab139e13d417e82ff1baa031441d870f0ce6279c24984f109d602a420f8309062a20dc02a83db0715051e33b8671014619fc3b5867313ce0a5c24986670c7102a6338867705fe0be427880f710ee035c4ab84f505fa3754062883b134e2914054817100a62482056c9a70ce219dc27a82fd05fe3754062883b09e20be407b89f3003221da055c6710cee1dac33989e7052e124c33a89e50cce16cc31c40a98ce219dc27a82fd05fe3754062883b09e20be44f8801901ee21da053c6710cee13d417e82ff1baa031441d80a30cfe1aa433989e7052e124c0b180a7062a20dc02a812f01f2292a053c4f109d6105a051c6730ce219dc4f3829702c6375433a89e50cce13d427884eb05fe0bf434f875b014e255c0518877088a095c07880ef002a036406289cf1076005c00c8913134e05c4490805301560d84054841e8157081c1848315106e0f6c6bc40a98b62140c2fe40a38eb6375433886750cee279433384f505fe0bf405589d50872028c41d80c51bc600c401989130a4a09545118a690bf604a405440a38ce219d433b89e5015627540538957015a028c12a81471225028e3388677014e255c05589d50db6058c33986710cee279c14b8667015a0b8439284f105fe0be407b814700160bfc17c84f101ee028c33886770fe600f400386710cea19dc4f284390ce6279c24981631baa199c27a84e30292239425882b709b6252c1ed83d5106e2724517809906de0d341e241498cee19c427182ff01be082415682b3131a252c04a8d98828f0bfc17c84f101ee005433886750cee279421c87250d2a19cc4f3849302c61fcc33380370056269c1ef84db1b2a02c425889db00f623946c98119000d02ae33886770db619cc4f3829702c619d44f2866701c2038c4728209049a0ad417086710cee029c4ab86af02c6375433a89e509ea13c417f82fd05f203dc05580ad107600c40608de30a4a01ec5348a230252051a056c6770ce2082c103891302e22482055c6770ce200cc01b883b0416244a053c6db0d5e1a7c33986710cee279c14b81631baa19d44f2866709ea0bfc17e82511bba21dc05684cd0872275407080e311ca082415a82e1029e01ec060883b015619dc33882d3014e053c07088e4815719c433b867513ca02b422089a708722754266869f1bba21dc12886db0d5e19cc4f3829702c6375433380e101c6239410482b505c2053c10580ab122600dc4f840ad8ce219dc33a89e50d3e377443b82510ce6279c2da822d0eb61a540b187f30cce13c417f82f90bfa378406e80f7139e00546ef80070292378c41d8dbb015a02ca6ddcdd50cee19c41ed83df106e269c18a8a2e815b005433b867105fa0bac10582031226252c01b89a707be36ec056807b03e9378e018803311fd052617f86710cee19d44f2869f1bba21dc6f082510ce6279c2da86670eb617e436d86af052e058c6ea84f505fa04a405489d501c2038c4728209056a051c170807b014e378a054c7250d5e19cc338867713ce124c0b18dd50cea279433384f505fe0bf42e7820901be239425884db029201ec0548de3818220ea6f0c6710cea19dc4f2867313ce16d41168db714dd377e016802b11fd37761288163088a035c0774a8b950a17ac54549b182ca26c26edc2f905e608da6ecc6750ce2178236ec2e101e21b74350c75f0d41375e36e82e09bab19dc33887f31ba7003c0038045149537464c6861913b5373e33b867105fa0bac03d81db03ea252a6e6c1e11535254e27582ff05e6254a517c6770ce213d427582ff05fa0bcc1cf8371009601341b789db018205046c989c9107622d4472807f01fe28ba6e5c7631b931cac3524dc7840a163a6e2ca931b860ce4682cd051531370e54a8aa903ba2b9a549caa715b60774549401b8a12006a6e0c6770ce207c42bd4b1f95ca2bcc1d18b10953b16d4128889909a217f2098c29702610f3e33b867107b20f3c4e448998b6a22623b0ca9d0ec22b4419f8ad891ff19dc33888ff0a0a2c7a47fc6770ce223fc4d34a038a0e280a6dfc6a10ebe1c9a341c6830d3120c641887189b7b023400349b181e626c40984dbb834e05fa6dac6750ce236d26dcc6750ce20be417582491b6b10c42ef4da980b6001a54ec7610682)) (q (ReplayFast.packedGroup 6 0x256448c80a782e2029a1c3c0a307b219cc33887f50cce0bfc27584e305e601446cf813f1172124426d838706c611e44f0845d08c22a0a18cc6730ce21fd415b82d90cce16c4032850305fe0be427880f710f219d44f481c709d60bcc4e8832101b222e40a1806105690b6618c896685a719d433885de856f19d4032824d8cee14720a3c05d000d019633986710cea27a43fa80a305fe13c427582f905e6051c09f8143008a093407b8879056e26ac28289fd003220fc0328006856f19cc33882ff05e613ac0a38143027e01143fa82798df2001a126c2f309d60bfc0a38143027e011433986710fea26d20a3c6710ce609e44ac867513d21fd405182ff09ea13c417e82f9049a051c07b836110f226ac58c85050ec220fc4fe809701860074021891902ea001a0a3c24d0ce219cc45c81630cea27a405184f509e200540a38257088a0adc2828507135624641ab8035012e20fc028820f07c21a0215bc6730ce219d44f48147088a095c00a83d51171051e12686730ce219d44f480a310f20adc01b89190a0e051a15bc6710ce609e445c85b10cea27a4051866713560f742828441056e246410682550bfa1d743af874b0b1d0ade53486710ce621e44ac87f5005600c4003883f056e031c54242b78ce619c40228a2302e2014c49141478ce619c427884eb082e051c4e8424d8ce219cc45c81630b6219d44f480a30cce0c2416989ab07ba14142208a69160210e400a82b7068a0b4416c824d04aa095c37d87010dfa25bc48c88790ef21cac3af80310d5a1d8c34b883f01c6037c2fa80b313ae239c0948423029510e605186730ce219d44f485050fea0bfc27a84f105fa0be407b89fd10f2006441f896301890b4e338867304f2256445c867513d21fd405182ff09ea13c417c82d301ee0d7c43c809700220dbc4bc81711232280c6d4883e86df19d433984d285a719cc338867513d20b4c12a8257123200dc43c42d3869a00542d886730ce219d44f480a30cce0dbc43c84450872141c48c8035107e083c1f084ab0bf212c44db831513a2036453382d314bd12c60b180550d0112ae05183e1041e19cc338867513d211140b1875d0ec61d7c39586970d4a02cc079805501b226dc18a89d0887319cc338867513d20dbc43c8445002a0f560b185b1079f199c1b9c5fd0ec61cac35280f086df0d3400a81630b6219cc338867513d2028c3338033006e20fc48c820f07c2141c5808ae505a617dc3ae85c50ebe0c5434b89b700aa02ca169c6730ce213c427185cd084a10cc4eb42b787ba141422086fe84f319d4339822d0b8d051e5348ad9080e2c0200dc01b135504c62498131031e18e204bc147012e0c1433b86730aae09e415ac013000d09e627a84eb073e14e41594147812e0c140a34231880617120e3c16504ae11140778dcb0bf9063e3b9872b0d5505de0688b08829b19dc33a851e828f001c0bb8db681ff03fc459889d0212223a07fc1c711a203fc4c440ad94462a140948a6881570b4c055827904f62a92055cab704ea2b3a04bc5b10ce213ac17f82f305d602b40a0814700960a0415b80ab012e05340c78095046222cc44e888f02120b4a118c2f305d60a0415b80ab06de0ad20a6c2f305d60a0427582ff0282028c33b867103ae15fc0a683731302157c5128231150d0dce27582f305fe05041758281029a19dc33881d70afe028c16981031386157c5128231825229aa0a6c6770ce2075c2bf80a30ce622e445388b3113a157c118409785e60bac140804b056e02ac03d86730ce2025c04c818f029a22e444788b3113a18640848a8c815719cc33880aa856f19cc33884eb09c611ec29b8624829b0bcc17582810ce619c40a680ab06dd05360b186730ce2199c4c9898911a2124c14b863909560adc07f8775029a0dc634386b086df19c40e382d394e62a3413b8a76856b19c44c488d101fe2a04541846315190ace33b86730aa1051e05686770ce6051c02780a706e61542128cd5f0b1d08ee05186750ce2264428388f8838f040c07e88e2828f02b418286770ce613d427882fd05d6013c29c8d3f0a9e0dbc0a481fb028e24e41988193034e0d820a3c0ad09d60bcc17f814105d60bf4140804f0cee19cc29c854f06e219c4314836f029207ec0c78db90412051c0c28a911536078451841479b6e13d417e82ff018219c40b881471055063e33881c7112d051e17e82eb05e602b402785390cee19cc2a7836f029207ec3388371050218a40b88147032636e20a4c6770ce215e20a3c2090146083c1f0816709d60bcc17f814105fa0be417581fb031e05240a381c7047629c40948a4c847719cc33881851ab2243c48c88f90463186458e41c78ce619c44a789451b4e24b20a3c671141a285450c8a2b1426076c13d892c815b028c33b86750ce619c427a84eb09c60bfc17e82f305d6013402480c1028602b441b83d91b6e155c0b8854f1b4214dc1e481fb0506147c0c98db9041217840a38167041e052402a8a15143608ec5144149814619d43398671116e22e444e8893114e225c1268291055a141c2af8d60828f028c33a8671107a20ac4178507030a2a62056c04d09ea012433b867312ce36340a380ad0aa1051e18284f509c614d41e48330815b0c142a28500814719dc33884eb05fe0bcc6ea80a3028622d2055c5370c5102a63738312814f) (q (ReplayFast.packedGroup 6 0x2b42828507135624641af8035002a0f3c01b883f10f20f8412b844501621a643a786a3014e03ca056c6730ce213ac00d804305e60bfc05640dd803619cc338867513d21fd405182ff09d60bcc06e89ab0a0a004c4e98007015b01240a080ad117103761a682f90ce219cc33a89e90146037428389190036004c3fa82ff09e213ac17989d3000e01240a088b901ee03c443c80a781b2035c4e880a712b103760158b130ce619c417c82f314d208dc563822f12b101b633b86750696147200dc06d005619cc338867513d21fd405182ff09ea0bf400d883f0186030400580dd135614146d782d9028e0c7206ec02b0ce619c433a89e901460d341a9803505b224642838b12803701b401586730ce219d44f480a305fe13c427582f30036002c0fe8143117206bc1a68353083e0b644e88b1314de289c06e850700a6256448c8171124506be33986710036005405183e100da0c8c33a89e90cce26ac2828441068606bc38041fd802a028c1f0820f02ce01b419186730ce219d44f4805101661a74372870303fa26ac2828441068507f6036802b0ce619c433a89e9014613c4275834d06a6107c4e881fd05b22c4c2838919006e0c6216cc6730ce200ac27884eb083e27440fe840905b22b5a0feca6f14b61014533401b8ce619c43fa8dd3003503c60158a6f0ce619c433a89e909e213ac17c82f3046e25642db841913a1006e338867305fe0be427880f710f200ac05184eb05e6050c1b988b901b2035c4e88959083e03c40298055124626dc0b883151232053400d40f1861219cc338867513d2028c4f88391002e26ac48c80a7862a029a036c6730ce20bfc27a84f109d60bf417c82f301e2030c41f806d01ee050c43c88b906e603644e883ad1b0a0d7c49c8da103f90eb603686710ce613d417e82ff01e2030c41f867513d2028c4d58505049a28fc4fe80a514450dce50789f3014a28b2036c6730ce21fd417f84e305d601b4473815d00fb003c6cf406d8ce619c403688b900a213d417e82ff01e2030c41f867513d2028c27884e305f203dc43c800f06e60c241c889ab0816005c48c83d5145a297c03e807f075a253c4e68a6b078a15d46a0440b81e219c433984f505fa0bfc061883f00da22e41b984f1014619d44f4805105f203dc43c8309072226ac1af800f0cee27cc1ea851e872311141f0820f02ce141400c80b3068a1a74372870286e719c433982ff05f213c407b8879005613d42758359083e26ac4e8801901b227ca036c6730ce21fd44a9800700da01ac1b9892281e319cc338867513d2028c00a80f10a0a141c4d58919079e00dc01a8879107e059412b844507c20e4434043d58ce619c445c80d901ae27444ac831502e201e21c8c6710ce6028c33a89e901e214144d58507123200d441f803710f20f3c00a82ff09d60bcc02881a703fa15641c881431172014c06b892302e225621c8c0a307c219cc338867513d221e4222825702ca199c07986a50e561d442c540f181e219c43398391037224621c8c19902990dce3398677038a155a12ac0d9091a26c2078c373079e028c33986710cce0bfc27a84f109c60bf451f835715ca0eb4078858d07c20f4c1ec883f139a26dc0608391078903c61b983cf002a19cc338867513d21d343a9874f0dca1b0c0788879006e246412a81a081e31a8c4f686730ce219d44f48257088a03c21e7c0a30ce619c4106820f123200d441f4373802a00ac33986710cea27a4051866713560f74220837310f209345898a3f15ca29a416c83450e021cac3a883ad0b1a340c1078919006220fa1d6c6730ce213d42718559075e0f2c4e642d9805619cc33884f109d60c2420682d883fb13d427182fd05d607f21b9c6750cee27e41b9438792b216dc4e843738ce619c433a89e90cce095c4d58441002a059407886a50e56028c1ee86a70dca1c0c1a1872d0ea213d42718a3f06e6136c1d689cd079615642c44373814619cc33889ab07ba005433a89e90882059412b80f10d4e1b9438183450612199c352872b0ec617f401584f109d6102c16cc41f13a107f61e581fd0ce619c44e680a3129e157c3398671139a19dc4a7857f0102290a15bc72b0d35071e10783e1015d01960b280f08057019428185b10ce619c433a89e90cce0bfc27582f3038e005401581431172058c15b887904ae11141b942b780ca36c40e341af8e561d44479402b80ca071c15b802b035e005428186730ce219d44f487f50146199c17e82eb00a20b6443c8033006e20fc48c8167041e0f8412a80b30d36001c39580430d821d440fa819f0b1a35644a742d98ce619c433a89e9088a095c0e3801502ca16c40328503079d093633a824c8057071c03285030b6219cc338867513d2028c33b8667070e26ac29284410056009c43c883f04ae0b621c3c6730ce2019428185b10cea27a40518667005a00a443c883f04ae111416cc5fd0eba1d7c3a588f2838f019428185b10ce619c433a89e90cce0bfc27a84f105f203dc43c82b7038e0b641ac8097001e0c66338867310f21fd417f84f109d60bcc6cf813f1172036420b89d085b319cc338867513d20bfc17c84f101ee21e422282570b62019428186670bfa1d8c39586a502ca03c415b875d0ebe1c9c3ad876d0e1e13d427582fd05e60c2416c8319062a26dc1c38143018a22e441f8ddd002e) (ReplayFast.packedGroup 6 0x19bc4794899801e249244bc1691b31224e0408d5a818b05bc06240c382de030a09fc16b027d0c76181831c818305bc060413d82d604f209dc16b027505060b5814086ef0c1c1bb459b8cee166a18dc30306350c86181832090f314cc1b448778cde340a199c30506650cbe182832e86630c14198437b860e0dea07bc16d01ed0dd6183837486f30c1c1bc460b8cea182a332c6710cc9182633a86088c0f19d430346058cea18120aec16902b9198e33886628cc319c433046458ce6191217fc16f05fd1afe3af86be907f0e842be46e385c2136c6c086e2907b0b8437286e29077054404e482f808602d403945f7809217da1e6c3cd105e33242d78cfe905f16ac2d68cba8e8714bc21284631a590f362d385a90b4a32f21e3c4fd1a1a1d0a0ffc3cd09c20f1a0fcc1f905ce07fa142c4eb09c60bcc175847b050a1182415c52b06cd1b4e3bc86d28fe72bf42128af08e5f1cbc27e476b8cea19c405189cb0a0a266a3b1c6cb074628ea054c76501511d764af83268eb7254418747598a5214bc57b44d38ce619c4312446188c2158c269475781a22b023a6c0a30cee19cc3a644d38ce619c4269474d92fa184c4e344ab8ac612aa3a3c1511b451d1605280848e8300246cf473986721cd620283108b8708e421085c28e6335a40c546938e421a4a396c6f11a4a0c3237fcaa9155e0ce455346178cee185c37f850b0a0e265237fc6770cea271428489968313066c0c446fb8e8a1d62373c6770cea23ac49f850712791b6e05189cb0a0e241a34fc69f16351b5e27a84f1062e0d5a34dc6750d35185e33b86750c2d1b360cc86b28d971b2c3668ae68d3b34446a9469b8d361a74477850511d1078e36b81db03c62ac236bcdcd15211b0e5568425155116de33a85b70d851b2e1d583af15c51a7e5738425160516de33a869f0d9616da366c3a515ed1b0e34f899f0a0e23f235cc6b912362a0a35cc46708c62a022bac6750ce2028c4ef8507121d08262ba85630ce608242ba861312d11ac633b8673014627643098982872319dc33883908d5b19cc33889bb137a18444dc46ab9aae062a354c7570e851a9e68486e88d4b2594189469b8cee19d434d469f8cee1a7a351c43301d9163633b86750ce6163234fc9090d9626722fec6750ce2028c47f85fd0a1226a234ec5070a1224ca34dc94711da142c498469982a203b234bc0810cee19c44be855d13011a1e39a84fc8d032b3c33fc0d1161918e655a82fd05d60be41798a8f12022a8a314c5330ce619c44a189410c3b184c3088d4e8c2f240c482850511f517f633a867111fe245a2fcc6770cea24fc49e8505125d17de0a880a08beb1d9c3a045c39a96062a2dbc505121516d639c84fc8b671cc427e458d93c6244428589a48b1316942d68acc8aeb19cc104895b0c2225722b1c61f0c32006a292c61d0c2e006a269c4611386184c4e044b186fa0da2255c0810ce2356c30989c288c319cc338897b130218444bf445d8a6635aa21cc6710036251430c892c884713ac2718476883f0ce4187440b9aba070a040c5610abe028a03fc07f010223221eacaad079f032c52943ad89fa345c1934391925e266c2ae8994870f01245254373854a050a106c66f041a14242c7435d843603021adc70b0e8d0d4e25d86648697130421943198ac6141c2ea42ff87ea088c06142d986b613bc1ae422f801204f2112c3eb092e13e2101c66f0b1907f61f980c0838f170c24e8644835f19cc13285bf0c0d050e0b58142828f0a5c31b4109889212fc1f284f881df14d42c040dd821218641128c3e81af035c41782051075035e10782031295029e335848b0b7218e2015c257088a136c6df80ee803700ac007801b00860372015c0a7001613ac27a802b01ae0e7c00d804b01b9035e05186710ce626dc1ec80a70cea27a433b82fd05d6155c2a78da10a72035c41f8147006a06e40d389ab03ee1414682894e82932c440ee8a98828f00ac33986710cea27a405186771232147c283814881af029c00a801b00f619cc338867513d2028c33382ff09d60bcc0b3820f01621a6c34c872b0e9e1d4435188f30a0a141c4d58919006e05c443c895904ae111407980d7028622e2053c02b0ce619c433a89e9014619dc27a84f1014e26dc0a383610a9e26ac29c850502932bcc56c83811445051e28186710ce6029c4db84f505fa0bfc062883f02ce00ac00d807b014619dc33382eb11e6153c6d08751127214e439581f70d36253c0e38a9307022aac54b81dd15ed029e27a82fd05fe0314015801b0ce619c43fa84f109d60bac1cf804b0a72029c1dd809f029207dc19880f192720d82053c6710ce613d401586750cee13c41ac89ab0a3a1d82015c01b00f619cc33880a30cee19d433382ff09ea13c427582fd05f20bcc053850300da004c06e80430092050445c816301e2031441f820f07c223cc3a8872b0d3602c40e38055136e00ac07b8879003203644d58d8513a103c61aa851c8057006c00980dd0086283c0158a6f0ce619c4275804905e60bfc0a088b9014e01b433a89e909ea13c417e82f9018a03dc4f9883f10f2005c00c805500a624644d589b7124636140b8838681bb19cc33887f5000d02b635c8188814f19c433980a70fea0ad2053c0dd003601ec33986710cea27a405182ff09ea13c427582f3008601240a088b902c6)))) (q (q (ReplayFast.packedGroup 6 0xa4415886dc88832adc18182f305d609b414381c302261b2444a88b70e1628ac02a836687bb19cc4a0867112860bcc17586130c22249c49d811d850e0474003434589ea27542718931078614ac1a242958a5624c427a89d509c60f0c19b89d907460a542fc8345955e18a44a38b16852b27641d18615061213d44ea84e312620f0c4f48aaf0292064c14a89e113b50a5655781d903be27b444986750ce2199c27882f907ba157439089cb0ea21d4c3a4874b08821b643e48d7f068a1cac00a895502e203dc48f8875052a095c41e49db962e0bcc17589da93d313d44ea84e312620f0c44989d907460cdc29586150d360cfc3b589e113ca183e30786111a31279655b8a0b03ba069c54f49e18606293a4ecc3370c2a0c0c27a89d509c624c41e18ae513b217e43b5855d149e0bcc1758aed13b70a0c3a649d9955214ac33b86730102186c28280a31292251c57689d78c1e184c68a49c78d8e070a4a3c6770ce614dc2a7855106fa07144f281be8c37020433b86750ce2251c2ad894c8c2b13d44ea84e312620f0c27883570c2a0e4430d8af315c60ce4569461b8c2a19dc339861b06fa271c1d189d915b2275c58b85370a9d276627884f506ae27542718931078618541c887610d36276c2fc49c789e213d41ab89d509c624c41e1861507221d845728ad113c217e41c083ab13b234dc51c461b89e213d41ab89d509c624c41e1861507221bfc29687610ce619c430d89370a6e278c69b89c713ca279e0e1826d0c49279633986710d921c2c43c845b0c45271e27884f506ae27542718931078618541c886ff09d607844f089c7067228fa4f1c4f5126219dc33984eb073e153a49bcaed15be0ce458b461b89e213d41ab89d509c624c41e1861507221bfc3b0867709d6186c4eb89e10c520eac51c8d37073e20dc2ad893693c313c427a835713aa138c49883c30c2a2b9434d83910ec2276e0d38dc493af13c427a835713aa138c49883c30c2a0e4437f876107460ce43148149034e275a30dc4f109ea0d5c1c886ff0a5a2b4456c83a30bf21dac1b388930e12183c6894615926227545588adb15ee2b9c588833913b60c3c29986730ce21bac376870909fa21e422d8615163a14dc31146158c2a186c00d49db8cee19cc1be83810aae0754512423184620c424ecc2fd05f20bcc1758a2314420ce450e491d810219dc338891d0aba247a4ebc1931b8924c629c83070a011a6e34d80810c2d0e4633b867107220204498855b12691d6e19c875a92a32544193475b8eb60c9a4eac6770ce214d42bd49d38a6a15e24e8c53906ed09e60218278939f097c30449cd80260c720fcc1f903f6084c0ca49c9806e099c07b49c7946a28dc27c450f8bd6143a4e2c3370a41270e050809d1383085406249bd87460d9a4ddc15703da02824dcc70b06cd113622680f68d9b076c36649b785de0bd411b49b598b603245fc49b1854608da4d5c29f04220c024d4cc1d0192327a4d3c5eb0a25267e0df81c51a3e05f2366c6cd133d26961a681ba933f05f44cec1c51a1d265e06889958196302a4c9c0030a01263668984fd0e121bdc3aa498397620cec5944981838a07024bfc3a506cd25f60658b9492f71094194497981962e5a4b7c3e7066125a60d4819286d31c241b4496384c206ea4afc421066925760db895b846605fa4acc00f1a35246e48d870c80f30024060407580f2000403a49578c561894163835292a7097c303494f876e0d3c1984755874a1d524a5cb85128b03245b947558eaa0c9a3b1c3370ec524ce1f8844f06ad0046008831c87fb344c27e87090dda0ff2497c3370661249611e8194924704cc08f47798a761de2490c0cb1811246e33e81be92330d1c198491783c206fa489c3a306552446068890f81962fda485c1db031524260658b6e920f034462c47058e0a0d9a482c19b0d65240e19b84031b0d240619c832887fb0c4c1fe836891ff076c0df48fd867e0ca247dc0cb182516ee2f585ba91f30e94695836691e7054404d48eb84fa23aa31fc53b0c5a18ac32d863f060123be11981a502fd23b61f780c291d709fc18048e9894a0aa40a148e783d223960d1819291730cec19447638ec60cc245bc04514ad18f631e862a916b160c2be48b39a620d9a3bcc3030a011db60eb826d03851d9e00983208ecb0c1403e476387420d9a3afc01303011d561b3874f866e0df418e473d82c635f2015c165005504c60b18130850b1834142473b8ab21d8a12ac43f04a91cae3368a9c828f19ac0a347218cde371a38fc6751b2d1b9633a8d728bf719b42fd412f82c604ba326c6690c99193e334864e8c9719a432540b382ce02ca057c167015d163e337858e81e7059407946358cd618d2319c66b0c6518de33586368b1719bc2c546d58dca1b52380c72b0e3d1b6639587008d1b1b64346468b8e421a2a38bc74f0e2d1c463a787108d9f1d3c367471b8ebe1c6a38cc75f0e311bf63af86fc8e1f1db4387471d8ef21c7239bc7670e791c9e3b287548e4b1d9439d44fd8e6e13f226dc72709b51b8639284da85c31b8417046df8dbe0b822b3c6470a52159a1b9c30313a5052e0b0814a8163059c058414f82c2053a106c3dd041908be0b5822e80d701ac1b943538ce20d4a0e3c673038d0d7633a8d76863f05bc1ae41fd82de07f2149c013063d029e14980a6913b) (ReplayFast.packedGroup 6 0x183417982eb0506191c2d284eb09c6065c23b81d90871006e017830505f20bcc17585010a6e0a0c0bb85cd08be01b411c824903260f74323801b04e22acc0518aca84e300bc33b86750ce6171c04b81710736155a051c647005e0c14280852713aa19c427a84e304ee24b434b83c9014609c457d43dd93aa366a036c45f005e0c14280853705e60bac14189d509d6138c0cb806d052211dc104406d82ee117c2d2806d0b9a00bc18285010c8e18e41ee81d9810207740ec445f805e0c1428085370d01006e0bb85cd00350b4e169845e82ef0f640bb8acc87b336d4017406d805e01b443943738102117a138c373012d076629b852705fa0be417982eb153e2a5c22f8a8e8147191c2d2802f08be1a1c1d086fb12be175a00dc02f060a140429b852700da076400d8afd07b22bfa00dc02f060a140429b85270cee19cc00d8ab7164616742f585b50d0e1cbc30d867d0df61c9443885d506fa155c0e281bf0aba143419b89cc803719dc339859f07b227bc55a85b50cfa117c040861b074e070c2f985f104e2006c309855b1291006e33380a30036161c2c2862f0c621b8a22fc4fd0e1616d433e86770ce621c41b5837d0ac626042ab43d98b3e17ac32385d503bf1bec34341d98cce27b45798aaf162a2c5c2d286470d0e028c00d86fb0c5e18c42ea85d70bde17b421081d907420cd20ecc5a51a261aa427e870b10e20dac2b383d908be077c0ec86e2888314ac3ac8afe87bb01b433a8671129a028c17e82f90a0e141447889a512690e46218833485a719dc33882d3125903c60d380f087172adc3238ab4870f05cc005814d06c10b4e2ad892a85232a6c11c86750ce23482056c53310e1015e2d987370a2500be14886750cee00bc28f851d00ae275454d8199066e19c46918ae7015a1084169869e852324e40174057805e24e402b4285874614ac0a4cd2906cd015e01786770cea14744988291070e0d540a4852b0a3e066419b84f513aa138c1e1867307220f741c5844100ae077419386f50e120d9c1be854f0a6e17dc1428ab680af14ac33b867305fa0be417982eb151e28544fa83270de21bd434486c70e1200841b3836b06fa015c22d854f038214dc2558a9e88830e2c4ea802f0cee19d428e83370a3e06640a4829112620e1c1aa83dd09ea138c1e182fd05f20bcc1758d47151e18a44f08a9e8717275401786770cea147419b851f033205241488931070e0d541ee84f509c60f0c4f0838a87bb14ac33b867301020e8c5548a9513f628840c386b70d6a1a2c38586c7004206fc0e181c500ae154443c85370ac636921c8c14907220eac1d18a38872324c401783870606052427a89d509c60f0c52782fd05f20bcc175838b072228cc54781e31a8d0e461c886291a8e2a7a1c8c1e103ba28c21c5caa91b8618a457643878cea19dc28f851d09ea13c41a2c1b906b10a4633a8677005e147c28e81b90cee19cc27a84f106b20e6c6d94149805e24c45558ae30cea19dc28f81990a3a0cdc49c8a9703ba061c35b86f70652108416987f2816307140df402f8c2a0c0c0178500813f0774687402f816224c44ea8af7155613d427183c305e60bac29b82910a8a00bc48e81bd05061a5a017c931016214dc57f8aab13aa2bdc2968af309ea138c1e186770ce600bc1c885f90c36141405189d7129100be49884f513aa138c1e1861501622bdc1488545068a14dc57f8aab0a5a0c0c278835f005e0c5401a814912ce027c57d80490b3e2a04689827b138d0d16579869b0dae05f2148c9310c2a02c429b8aff1556275457b852d15e62b8c27a84e3078619dc33a86730ce213c42ab81c5139a0cdc1af829103262a5c0ee86e7037e186c36286f31a120ca40c584210b9e177c57e42918cee19cc2ab8aab0a5a06640b881a71b6e2a5c57d81dd0b3e1aca0a4caff15562b8c51d873b03c20f72058c9d501622c4430a84f509c624c41e1814900020d1452186cb05220e1c0c981e30dcd0e1e4ea89310d962ac427a84e30786278458e8629034e078a1a2c38702910a561be85568523290c5888ae709ea13c417e835f1402030c18e833f073620cc0528a248293185408ec303056902c630a8303126213d44ea84e3078613c4295829507220d7c00680b1075602041d18a39000e2aa449889d509d6138c17982eb009229f408e8da508f60a1c234827b125104764a38aa8816318541818a4f0161035e0d3819281630a4430a84f509e22754271893107860a541c8835f001a14ac18186750ce202c45548aaf156e035c08e86da81af2adc1c88035006e047406b81e3064e065c37982470b1216ca06bc6770ce2035c449801505e60bac5198d37013e110402482af050e1a5a08ec8930cee0bcc175855d0c221d3408e89be81630a440ee84f513aa138c49883c3112613c414a839106be14ac30a86750ce202c40c98149153e183c36d40b183c207640ef84f513aa138c49883c31126005429583090ce200d401b83450c1e028c41c844107c201441cd80b1106e1a54247870f0715110633a86710cce13ac17980a3139620e443a816707c202c412b82b705c20a5c0a188a6868b00544f242918c2a13d427889d509c624c41e1829507220d7c00680150a560c0c33b86750ce619c43338943127a250449f83450dce161c01a8037105a21bc0b38257088a27841ee8441124e)) (q (ReplayFast.packedGroup 6 0xe8422f8335066207641b0800700360bf417581fb0116069c1ec80e3007108c6118893100c6025c5798aaf05662c4a118c93100c6025c5798aaf04e21bac56c86750ce608c2159c2b3038509c6299801b03ae19dc33986c70e1206fc138836685671684580427980c6025c13c89310742117c58f427980c6025c557893115e614cc00d81d70cee19cc13c85510716153a13cc4f109ea025c1ab8063155e24c457985330036075c339867109c614d429b83c3162e266c30e899883e324c457985330036075c0e281d5037e288c36483811371025e33b867509ea13c428f851d068a24e41ee4063812e018c49880d115e1018e0318279012e07c4269867f0b5a03441048aac83e308ec49882f305d60a0c0688b0708ba2bc204bc06305e60bac04b8283047624c417e82f905e60bac5608aa3160e10e204bc27900c6006c33a867105fa0bac2698acf012e07c40fb818d0bc107c6031827909a62b3c04b8931003619d433884eb09c6117c0f883dd031a11dc56285e31582118c196838683e3117c13c84d3159e025c2818931003613d427183c503e202641d689e3060625b204bc4d3126213ac2718477012d09e6031801b0cea19c417e82eb0a6a178412381f6847724c400d82fd05e60bac6ec82790a6a14dc0fb818d0506108c11d42798cea19cc2e389310036075c33b84eb09c60acc2a7837d07aa05c413c845b08ee134c13682d301a22b04299840a85a724c41b98af084f319cc33882f305d6188c141823b812e1a02031c23b04f2018c16983ce86df101405142d38a66006c0eb8946810314cc1b740638102117c1d0827900c62c8c2d3823b156e070e00d81d70cee19cc29985b510e219f4169408184f2018c59185a709d624c427184770476006c0eb82fd05d62c742208ab703f616d4689867d0102070c232826d0e8e2a3213cc06304f22c3222fc6770ce2274a13cc23b04f2117655684398a6e006c0eb86730ce214cc68986c713cd0dce29b801b03ae19dc33986710566153c31181c506fa116c55688790a66246a13ccb090b522b1211dc93101632bc4498875680c70dcc13c8063016209b429885891a22355400d40b18a621624498801b03ae19dc33980b104122bf42f5823b0c8e2bdc29a899d0aa10e2e1be81c506df246c1b340b18b1214c4498801b03ae16d4104867d15f602c433b867306de155a11dc9310cea19c44c882770a4a0824560406380c60dca04bc38b0475018e27884f50a060d5c1ee801b03b20c141b0860d126213ac27182fd05e60bac00380630a6a07ec0218049012a0a1c23d8141034e0e2c04b406389e213d42818357060a076400389e30cee19cc2a880630a9d0f7600d86770ce20bf417581f703ea14d41df857883b324c437c81d8847708ec2b18574871719dc33a86730716158c308898b131e141c47b438b8ce61ac41c58507121a184c47a438b8cea19cc4ee86131309025e04b845f0ce2048c07f8a8b151109e61b9860d0a0624c400d82fd05d62aac55a83dd156610e40fd8ab1071611741828279012d117e33a867113be158c4c8445d8c1a13d427884eb09c62aa41e183a308ee10cc36186ac887316946d0837d0ce214d433b8579074224c4555852f10e10f762d28931155614bc33b867107ba191c55885350af20e844988aab0a5e344c384836b08c62ab21eec5eb003619dc33882fd05d61a1c27e85b30df61bdc39b85d50a2608e40cc83d90a6a15e41d0819503ea0efc1938aa887b30bf4175819503ed0eb633b86731b590dce306893109d6138c17982eb08ee0dcc141838686e7183417982eb0506158c339867106e50e1e339867112e2268c30989a086e725d43088972852b14d428042098a6213f42da870b0cfa14c400d81d70cee19cc0df81c3038a158c2588556829b0ce41d640f18dee0c9a017c52d0759006e00d8539005e01b61828500803703c469a806d003600bc18286770ce6140429b8adf15fe2adc0f184fd0b6a1bb46a6814d162e08240c981a714160d04187837d0702155c0ea8a2a841300bc03680f1060a140429b8ab71a6a078c00d85b51a9a053410486c715fe19dc33984f509d60bf417c8a9f03ba06fc0e2855711320df41cf817d0d9a21c40dd8a47074234da0a6c14d1272066454f829183ba061a104c06d01e200bc18285010a6e078c69a8d1283c72c342d78ace810319dc33986c70e120dac43c808105a503c6036802f060a27545278b1c80db13d44ea84e301e20f240368043005e0c146d5406d89ea275407883a1003601b456d8ab115ee19dc33984eb144a0e7c1c08557038a117413b8ac881e3006c01784f509e2078c0c980f10661078e03689d5052a078c521860d09d6138c10485f708f5082603689d50c1a0be417982eb05060a441ec824904110a564ea806d1562275457b8759005e36d458d85a5052a19dc33984fd0b6a1c2c33e887905a709c40df4295963616942b18d1484e3071414a41d98cee19cc27a84f109d60e7c1c3855682ef00a406240ab8f921b82051c965062101b617582f305f20bf40368aa301a22ab2036c60d05e60bac141806d07b227543ac8acd15fa162413b837305a501b632385cd003600bc4ea82f905d601b412489390c1a0bcc17582830ce213d427884eb09c6064c0d3836106620ccc1e480e508ee368c05586b9131101b601783050a02) (q (ReplayFast.packedGroup 6 0x17fc28f467383b60202104c2090c32184c47142098412233a324c7c90c6d00666e482b708860062129c4f302d2094c12788bb1196170422e43df89e60bdc0b4877f0eea19342e686070b6216f41ef441589ca0ba42ec8414841705a43da816b055a0ac4466871b01fd04a6129820b002e0b8434f82b7025106be0b4816b01fa1ed438d80ff02de209c1f0828f09e60bdc0af81af0c12254c38788e10c4e140c2d88b210c6a1dc43b988a50d0a1924339471b89ca0ba42ed841487bf18d4470401980320f7c0798129825202ca34fc01704161a7c0794105820a2222213c4db0e36109a390c8af01fa237a387c0fd09262382382c16902d605b443380fd10a5187e0b4816b0c3e184c13c463d892e18f230ac6dd0c291bfe0b1816702c2204401988828df3098c377c45301ed15960f0852d0ac91b9e08886e58932050220ac6611aca1992209c413082a0c02370c38f06f1089619a822506611b7619983e506691b6e18f83e907ea15fa316c5370c591b5e1bc83e306f51b2e29b863b0c551b0e006831a89a70754346839b0aa6134c2aa46b9869a0cca35ac4c90cc10a4e18182928d6317fc2e346ad90f214cc697469f8d42375a34dc2970c69024e1f480928d2f098412c81948d2b0a8c2aa4639881a0d042f583110c72144a346c00f03aa0602344c04902a21d1c340c11f0932050a33fc25902fd19de1d78d3c8ceb14ac4de4673841e0f841014671860a0c1c2b683e7078510ce18284490865199e12d8213031a06ea0e8c1d3039e0a2a0e6c1cd03a20a2a0e3c2a3038d18fe29c85008c731bb439f4109860a0cb408489cd09360a4a318c5b712de166a317c7c90d7918a610b84ab0b6e0cc230ec5b70b360fd401e461b8482065a30bc1950586096400d4231810a1a4411841d980160764131817e83b300e40fe81d88c2b0d8419945f98bf218541d583af1939185665783a51945183e16684c902b917f61f480c48bf32eec5d983a3176917d60d4825f0329024e10a8093018117ce22a84510525042608484bf0526111c18045f180260c841bc89cd089e12e424a83e50601089625b82248bdf0fbc06245ed87020c3a189c3810e0a0c4a2f1c4a30285175e0c0826102f9175600581b502f9174e00581b502fd173e1a0830e8043029401045b787e2166a2c6c00b034e15f22c4cca1067632522c3c49b060115f60be829f02fd15d621880ea8ac706a40ca455d806203da2adc5e10bce112c3054545898a198a292c68d0ddd148e19d830e835b06b40c8450d854e0a2a112c449044913e624b839e89eb086414d828a89e3103418844eb8352148a271c16f02da002c0d3803889a7004c1518547038e0c82258c5510aa60a8c250864489570f9c2b882170b3511ee1f6859a88c312fc180445f8896182222ec2690dc909ee24987c91ac61ca431b812f04f60722220c38f13a110e622c826b01ed108e224845701d5102e004814287bb11643054011873600421ecc5910a3a16fc2a843d58b220f3c1658578879f16442be43c78a6a0e741d6c5910aa50e2e11f81948037006c4d54387803618fa1b9c01b11d5089600d82248213006c084436d80360db21a2c01b1b150c0600d84f88517006c180428985120b8c145431786fa0e841bb427984f2238217ec4b505721c8a17cc8a111aa03f44bb410390fa231c08188bc85e7118c33d42eb8336061a169c01302f90ad613b8d148567012441d42878b4a13f213cc98701fa22c2138c009105d09362b385a5078d077e2d281df016108ee392872e8413184446841f1874a05220f1c37d0291076600581a7007d070e00582868163191c2e940978e4e1cba00dc9310162076400d80638a6a01b200dc06300360764182820909ea24c427183c901320ad2031c1d90036082427a893109c60f2404c8305000e076410483a1012e002c44c81e302e6149c0e18063155e07c456c406383b208241d08063066e006c0eb85fd04761874553834113ed08ee19b86750ce6163428485051229070e0f1853703b208241d081c3156d078e1d689e28387078c0e14209925e018a0ecc01b03ae076455485330412251c576420983b22aa4104809715ca167c2d28ae904762baa0ecc24d04e2117c04b80631262076458f832507460ce419f8adb1402003413c4287834e05f213cc01b04e2117c0318337034e0f6401f80e30b6d076600d81d70cee19cc13c81d90aa2153c0e2837d0101076613c8533049a006c17e82eb04e2117c0fd809700c60cdc0eb82f309fe14dc0ec81c50a8a06fc4e686c90ec224dc385836b08b6118414380491aa1076629b82790a660934138845f012e018c498801b03ae19dc33a86730ce213d4275855706fa0d9c38385f505660e7c009817d034e06342f082d31622076458b42d3866e0cfc3b58a0b1402191c50342b380360bf4175845f03f6025c031839b1a3a1d8213cc24d04e2025c0318337155e0cfc4fb81a70c2d09c649884f509c60f0c1e285351b81093604b80630036075c33b867305fa0bac0fb81f50a6a117c6d08551074202641be81c50102047437f409780c60cdc1264063803619dc33a867309e20bf4175809700c614741aa82710a9e0c5c49c81f703ea117c04c8d8284e3018c00d82fd05d614d449c81f680c7018c43942318dea0c9a0ecc5671629025e27a84f1012e09e418283dd0462) (ReplayFast.packedGroup 6 0x6644e2454d8a66319a2a3c52b0a66321a2a2c2cd0cc9150e31d85ca8a47114430444e3835205f2237c46f18fa14bc644446f8a6214cc67543b9990a14a464043b585c208da1bcc3b507720c041c9846f06f110fe2328c6886e310fc2ef40d789c6035a0a7c14f06e21dfa283c1dd133d13de2ff85de89e732242d68c7081af163406b81a7038606540bf821105861a5c14544ed92d206a40bf861702f913965e0859f1779134634b801a899b08d40c044cb8a7e1402262ccbb0b3a32e2257c29d02750c461cb8310883f071420f447f8a5a33a223ec6ed0e161d8c18744618a5613f222ec47506f111162d58ca888870b0c0fa443f8bca0b1c2a2442988520cca21dc25f0c15107e1be8270881f1c64207441d894604f220dc247182d0f761ee872e882b00e40fe803e87cb101c2028c2e87c31c043b943df92d61d4a043c087064d0f76692841e87b7168c2d68cfc86f711d41bd43d98b5a33e21d8c33b07610f5665a85ad19e90f3e05a806e878716bc2d08cbe8763254429143a986760c9a1cecbb70b5a2f8a1c4c5ab0b5e2f021c3c5a10b5e2ef21b5c33b09e10da626e84e907850d8619d8b5e86a30854145432d888e105a18ac06f00e6128c09f4311873a0c0217ec06f11da01da17dc965020109ee19c827a85c30a8414f82e105de0a8414f80c300dd0be65dd80d117b90bde29685b485e3090c174c1ef032d0b8603b83ef00dd0b4615d828a856f0dec36b8460855f194c31142ad81922e62147c247032909ee19d8b3284f30cec4c180c9164d09ce0eb89c684df0cdc199420786a210ac1994205840e08145ef42578a660daa103c405040d094e4bc8bce844b0ddc112837a84a310c4199424f883a139c20d424b977203245ce420f86d21baa105c0d10413032c5c94207881a2e6a102c405080e2e820fbc5330d99077e29481de83b314d41ec41cb82c20bf20e4c1a703b106be2f8837681631694058416f8b3a16ea00bc017070d00ae336802a82630a5c09840f387c603ca020c205008105b612d867e80ff16fc03f406584d201920b5c4930d3505a629c86e0828f14d41e7412d8a6a0f52095c53306cd04a6262867082470b3435a410b88aa1172083c26b07b9041618185f28207115c4e4406b893e01aa080c341062103fe1f480c081f7164428f40f387ca0c72059c47f09ba11f2057c247032d01fe15182650c8a139c305406588a21c7a029c00f03aa05f2020c55f040500765e88be507462f5a00cc213058606340fa40178246005c085801702460404091801702d205ac0838880802f05ac00b889b024605a40824017824605a407d870501fa01fc079801d05a209cc1058721088a014c13c870f028e1dbc3508065024603ec07e816902de209c382807f01e60074168827300a61c3c13c81470ee600644698771114a0abc46482ad119a005400b88bb0cce140c28c889d0081014e09180fb0e0a03f403f80f3003a082c390844502d205ac15880ff055e232415688cd04de05bc413828f09ca057c27b812900820f8402981030a9a235402a849101661d4415b87130d0a02bc1c483a900f60d8c46b8577079102ce0b78169104e0f8417d82e90b1e1cac2838559117606340fb405387c2014c0e486d10e520adc3a480b30b1e005400b85030cce22ea094c16902de209c0b585470a92235403a8055142d03ce0b78169024603ec07e882702d619bc335804111c2151c2a488d500ea01544f5407f82de05a409180fb01fa209c107804102d6081c08185430f6a140200ec169024603ec07e87b5051e1c140af816b05e213b400e84cd09a210ec21f84450886236c46c872111a6105412980ff107a0f7c306861f0b7a191200ec169024603ec07e87b50e0a05ac03f824b04ae093c466872111961c6c07f80f304f21c3c313861f028e1dcc3b48777025212bc46d85dd003a06bc020412982de05a409180fb01fa209c0af868507c2193402085cd003903ce17884ed0b7e18b4322407f82de05a409180fb01fa209c147870509e6057c0b584f70dbe20f46c482e10d9e22943ba8dc90032234c1288129025a01fc371870f092204ac24682f901e623642a38015062a01041b0850302d901fe09180fb01fa05a445d88d302de209c14784f705f6132c13d858b008214642cd81cb04f218dc104856d0ade01fc46b41cb82de05a409180fb01fa209c147816b0a92040c02981ca84f701ec0b4812301f603f43da84e502d613dc17485590762235c1e5832d11b612bc07f8a4f0cc504b60af80fb051e3624128883d0eea1b7c452868302de05a409180fd104e13940b582e9025a02bc265805300aa040c17c854d0a9609e402086370e56183410485590cc509460b78169024603ec07e8827051e05ac1ed83e105f201042a3854b04f2040c029827a825b1b7c3718683025a02ba07dc12302d203ec467416d841e0f84128404182d205ac45680fd11b900760b4816b02461394174866101fe13cc17b86090e0a05bc0b685910a2e1454020874d0e7e005c00e88348e9b05a40b5889101fa22ea39fca09140a191c4ff472182461c844c24279824605a40b582788e4305a40b58720813f14b404f424d8a520932113cd09044e062a39dc5350b2215ea395c20f0b1515062a08500824705a40b5812314ea05a40b5812301922922393c5a91a251c8e0dc817c8d3f))))) (q (q (q (ReplayFast.packedGroup 6 0x943c580170e1e050c089885d022a1d320a1c1c500161c3c0b6816702c2059401287f90f16005c0af81790542012c42c81bd0226217208ac115003104e609c885f03fa045608a8da282730cdc01f405f85be0b6c284820d07be0682025c2c306a1009602f8031004a012c0bf409381820fd41f785568097017c01880250096097400b82a10e0213a40af817d0ea6074415d868880bf012c071825d002e059c0b08015104a017c40b809305de04dc14e82a90542206c414813908a6050c0068416828705840b382c30f06135416f82db05ae04546ce8827003207d430c8813030604f60ce862f0c6d04e60b08167103220a43c180f909aa0b5c41185b900160454413861901320f8431a4115822a001a04cc4d5099e18641fb846c81270b0c0af81430bc6085c14584a50422155a02fc04b01c6005c387816702c20264049881d005a017a049c143093e178c19b86c301250266152829d102a06f440d409382c2059c4128143093e1c84411405f82c2059c07188250f0603e426a82d7099e044c40d81bd0126205408a82a5104e050c24f84a5104620a41fb861908da1c743b486368097005c02280090126005c12e804b00be04cc387815f02c202f41a2828b05861d043d681bd0f55017e02280090edd012e00b816702c2019c3c18740802f059c0b080170096017c04c8139001202d404d881503ae0844152831a8273012c02f809902ce058409d82a5102a1ea401280068133017c0b2816702c21fe442b80670271017e00b81c500be0a8409f813b094609c202fc04b002e017c00480b50125017e02f813c8127059c0b0875880bf127c02f804b02ce058407180930f06208c4128007001a00b4390881c81270714012803102f1017e02580170e1e05940b381610ff2216c05c84af10ba06f442c82c30126017c13a849f0946219404c886084eb012c0b081650f161cfa04cc16102ca0aa4436878b014e1da43b8871d0e221cfc1be816102ca0aa4436886309b21354267849906ea219c1b2861914c211ac203838480bf05840b2886302ce1fe40af86cf0dca0504145886106ea219c24f84a504be0d942e4870515f1012e00b870f02ca059c0b0804300be012c3fc808b10b206f4257885c8097017c0e280170086000402580310ec204ea025c0170086059c0b0804b083a207a025c16102ce005c02f870f008604ec14e881b037a205c04c88210096038c09e8825093e1264411882707ee0d94577405f802e010c0b3816100be205409cc2a50275017e3898017011a02e4021816502c2215c12e8033068a10740b088bd117e230c0b28857002e012c02180010e1e230402f827501c6231419783251579017e5088a7f07020c7453c40178eae005c012805f0e1e1c6c02c80bd027209741a281610ede06f43b9c7ad000d1dbe0b0876e8273005c38d80bd00b21d5c012831b054204e23b7c7a9000d04e600b871b0eae009402c80bd02720c6e12e815f02c20a2c161876e82731d5c00b80250e3601a402c8033055204e418d476f8f56001a18dc31b08a61dae18e84168637058418d85cb0e321d8e3d980068e3704ec09e82ef09d2030200bc05f0eae0974387816702c2205438d80e3027604f441282e305de0a7415482a1093e126440d88291032208c41381bd0b720fdc30c881716162c1400b81fa8e37059c0b0871b103e018400487598f06001a38dc16702c21d6438d881a8eb3017c00487570e1e05840b38815037a205c00c825d0eb21d8615081788eb30df40af8217027e12942ab405f82ce058415287590f0604ec004805f000d1d5e0b2816702c21fe43ab8759854a019c3a984e902811d5e0b3816102ca1fe438788570e3621740de8859058608540e181f48ea7019c18f474d837a2162367c0690d9d01e605a80bd00f11d2608884990e7f08bc003472b8072096c10c46458b921c644034079858a05742708079000d0fd61fa86448e5329740638a7a8e43059c0b084a30932207c413830b07ee2b5238cc71915aa298c2068b048e331c6452c840915b91c66202840714d90866152828b04321c6238fc10f0e370a746b64719843600e2387c70f15411c4e152805f02751c3e0648a508e0b05940b08d7110b51c0615081428dc705940b1816702c22104012881085a3096416846e183ce239236fc1ef0c35119e36f86e108ca119c66746e199ae11a466646df988a310c2318c408dab004c0bf443f887e31ac61a846918cd10fe21f846708c630ca21fc43f186d1b4613180e68d9f128c0a046b58daa1dfa322c2230181085e16182170515127621580f701cd0a9e153849d0c890abe29d82ae8d4305c4290462d87e2153a2c3c62d18a1111e6c3831d088e161a34dc11f097a0492316c0d118a9132e007862c86f301341bc41cb8cd2072a1edc3070995072617a81c8826319ac09843d38b5e0f6a020c3d300811176026845c86f701341bd4685801202d401e46838a6e01b233fc29b0501188e31d86228ce306e4337c00b02fd19b600184ec87770eec19a46678c7635d2331c1d7032114762c8851c8c9b18ec2a845778de634241938577030d117629f845c86f714fc1bd462d82fe06040d281cc8c3f14f428046178bfe17122f9c1b900a517c62338cdc8ba718ec2a745bd843e030a1bcc53906f116ee17383528b1714cc2958c728a47171c2e985228aef) (ReplayFast.packedGroup 6 0x19e685890a80c314b448b405d83ba0e8c040405b80261b540c081a30a1901660828608809700cc0cb82c9051501061c08d268067065410981968053087c062402782e2172a012c025188e17c466c4025804a338c2348c48804b11942318c4a802f0c1c4b04009804a037c004801702c6059c0b088110dc61e5c013808b000d009e0b1801702c200940b38811006221ec00480bb01721bfc3cb86e300f61c3c26c84d705be0b6c267801510fe010444580590e2a00cc02580270051012e3cb807b06861c0c4b5819f03ba0ecc014403384ba140c02580330b36221c4428559064a0eca02cc16102c6005c00a802500121b8c37f8167102200c443d84d909ae0b6c6bf86fd00ba221402d8059111e17342ed888d0a1617ea02ec16302c21e5c0b38dbd102100ce3cb85030065016e37e8d7f002e058c0b0887f004a059c408803110f6002437f807b04ba136426b82db05aa133c00a856100b21734328877d0e2e0ecc1928887009617742fd888c80b3009c1a185030a16223422c89ce8083058c0b0887f0f2e059c40884d909ae0b7c16d85090082067c0ee8203000e023402c8884808314243cb86bf0e960104014cdbd11090026012801709b20b7c0b1816702c20054004802910221bfc01883f510f6222c284805b0d7e1d2c2c7405b85be0b6c0d040598ea21b641a18027864a0162004c02501be009c012801702c6059c0b088110f2e1bfc01880bf017a21ec00485030a12222c019c59b0ad21402004c163002e05840128167102200c405e80330dfe016c01380090e1e005402e8183088621fc0ed81dd147a290402fc5910a4101760b1816110f61e5c26c84d705be0b6c0cf86bb0d821afc3bb86d30db21d2c1a1832300ba34e40ff405d82c6058443d83a105be0b5426781670ab221dc44585710ada21fc44781e50c9e194429885d101061a446894027804e016e0b18161002e009406f805981c6221a025c5030a1622342ee845e804f10840138025002e058c0b080290dfe2214192801702c2058c3cb87410e5100a606f8024804f009400b832f066e037c37f4025802e00940b1816502c221040728851004e0b140b387f70f12001c01488450436016c06080ff03fa13841f7884f065e212c0ae884d064a013408c8ae106ca214a014c16502c6005c3c4816110821c3c0128027000e059c3fb802907e6012c06082ef042a211c0de8849022e35b2025c16302ca059c00b87f70f1205844208025004e001c162874100ba011c0ae884d097a131c429884f06ca29fc0668abe805305940b180170f120584420870f004a03944288027000e059c3fb884b007e087c00c8847037a212444b84e1097a131c0608853109e0cbc02e8047064a21341b28ae0804f058c0b281670fee0054004802700520fd4421884b00be2152012c16302ca005c0b387f702c221043c480910112213c0728151000e2144014884b065e0c943944017802e0b1401280610542057c12c828b00ce02e4034810d0096086c387871f00b20594089406982ba13740a040678016016400b82a102ca059c387871f058a057c12c828b022a0864034406180b2005c38784d505be0b6c16b816502ce0054033806b0306018414e82a9012601e404c8781100201a43fd880f012a1d240ce880b0d7a186432440998126018414e813880f3024c030829d00d6019c02c80170e1e05940b3818d00d20224013807881270184154829d05de019c035818300b2009400b82c50e1e05940b38093003201a4060802709c201e4086815c8127005c02c802509aa0b7c16d82d702ca059c00a84150002000c3a480931002202c3fd880f0c3204f2035c025002e0264087809900ce016400b870f02ca059c14e82a901ca054409c878100d202543a48007001a08bc24f806a8273019c02c80170e1e059404780890227002c03c409980ce0164012870f02ca059c03082ef053a0aa4221809300d1018600b80e50226019c02c8025058a1c3c0b2815f0dce026409d828b021a0184006840b0bc6127c252806b0446155a035c16502ce202c4008809100e203c1fb87190c321b2c585406180c201ac10a8115842600e2089c059004a005c0b2816705ea0bb412f825b021e1054006840b09d2127c25280c10c89043e0a8813a8133043c09d407980c201ae089800680d31ffc3fe81bd1001019e02c8017058a057c033821902be005c162802500b20a9403386e702ca059c145821b1016135416b806b081604ec40384a501f2043c40788010c3218dc072876910121c7404c4067801605b202cc0df002d009600b80df001205940b38025016a010c3c08006804b005c162815f004a019c02c80bd00d204541458133055201e427f8554822b1c3c00b8025017a1c7c02c806700120b140b28061000e044c11e81f482271e340de878e80c31e4400340258012005c162870f02ca057c0b387810e5600e43fe825b00321ffc0de8801021e0d14307815d000e088425e84c700c2011c406857f10162014401855f06ca2bd200bc165004a05840898017008a00243c580068227059c0b08165004a1fe43c58017001605b4089885704360d1409c816502c20094005816d02ce1fe408988570436057c152828b058e012c42c878b002e00d40dc885f1b3a091407483f501fe1b6c22f886910c621ac2af8505161d044e005816102ca)) (q (ReplayFast.packedGroup 6 0x12b41e880aa823703043338a4f060e036c16684c90a6e18ec2a885c507da0c1408683030006150c1328299018a16642ca82210446041c2a2803d0bb60ef206dc5370c7618940b78497097a046c23c40c18c76171433385370aa20fb45278305021a150c1f685370c7603b40748459018218940b7829902b2125c2cc859501be11cc06d40c184ca0b1c2ed82b7139e03042c88664821b112c085816f0bb20d2a085c497096e037a050c0050142027410a825c820f11541ab40fd896e03b2070c48b082220c431940dd8b76166a06dc59b05ce0a02060c5370c76030423984bb0c4a0a646b640c184ca137c0b786cb058e19540ac89cf049216640d58520814f087c04d405584a2091c147851b00a90246121823f0189011e0238daa80ff0cfc078828680e3076c33c88fe80cb06e41aa80c080ab10c42f240258442009414a859a807700ec02a848b091a228a02ac03b113e124c4d7403b8912123c24888aa804b08842cd85350ab209a403f8307081e152c01285cb020e1814305810b00e2139c26f84350896110401d847708f2105413e86248077001401d82a5027e0d1420e80c4807717342e58303051600ec032871900aa1fb43eb87f50f861f7c3f887950cd60f5c06d40558006001402a80910ca2104c3bd87c901ba029c3ea83d70fb903763df83d70f81024615582b1057204343b94065800600143e987d90fce1fa43f2876307ae18440e54025881e09a42288609004a09140874055895212d43da403b858a043a012c2210b36103c13484510c1201c422184dd0a6a00942ae80e700761604164808f02260c7a01dc305060e02441e2402588860c1413484510c1208842cd840f00e2179c210807f092a0abc032854b060624cc2238003000a0c1c0cc8055021e0bc40dd803b01c2048414480dd059e075c25580fd08ce10fc012818702ce1adc37b8901060e0d940638c4c81fb0c0c3f787cd0f461fc43f087b50262184c25980fd029501c6134865f021d015613484510c12111c08785350b62058c001800500e20abc17881bb007609142f380e102420a2406e81cd0fde1e8c02a8786839b0c0c18381cd08ce109c1c08c208887103c2a58451060a0c0c49980030ed504c63e682b10fe1015602a813081bb1f043ee87b10fb61f2c06e87c482c7058c3cc844300aa1e12223c003093e1daa221c79902621f52220c55b0c0910de002869a884f0c0c182830708ce0ce4012421786060c1410b441d858a049a03fc07f0a821524207c003030101fe2a080030546099403f85bf081e182c225854902fa1056110859b018a09146b344138cd2363a207c2650b7e1812135c45904d61822205c9b702f5063e6078c15080a3022097c18f025d0fde009813887d30ce427843bd887203aa0b7c5370c4500ce01981970d2e097204bc59d012e05ba1cbc1d5072e199a17fc0c9167505e62978178841b0ef4106419d83da186a03ac0750aaa36440ce40c385fe030c1f7855287c713bc6bd41eb808605440f580c501fe248a0f5c04303d602dc04d43e188ae114c27784e71b0e0e7a0acc29902b10f7e22a8606876f12fc0b043b3828614021c2c2bb030205fc12d810c86f30e94193429d824e048414e85e280af16742f58056805716a42d18cfa8047008c015851286eb0e04459437381922fca199c69301090426198833307c6042215ac5ad05690a5e2a985550c860a5a1b6c4230c290d7606480d1019a2fca014c09b005202821a8c61b04820b2407343438a5e323a197c3a50eb50c96064831d81a2307218dc3a301e2118218bc0c901a2168c613430f8dee1bb41938317061d0c4e19c834116b10c4606480d1183d0c0606482f381a2306a16fc0d118450a5e110825b018905ae329853b0af5052e0a586af0f92093c2d8816a83cb194435a81e4825f124c14b812e85b70b8c17781fa85970b2c33042d78b5616bc61f42d5897611da168c2210a3216da15bc51506b90aa630180de85170a2c154889f09022282154c483091222a2145c48d0922121c4d64275894e109a12fc3eb01bd097614c82bd018906f62d582f282f316ac0bc41698026064c0ca86d502fa01ae161806a81c716444e94079888205a4071807882cb169c4d9897a80530fa401440db890a059406d85b9037908be1f5862c844b2cf40658b4c84332d1c19c8b48842f085c5a38b4906722d3a10bc58904230cfc1a08c90841b0edc06f42038192309a0fac4071971063e0c7816a83a3054408f41cd96e22dd42348b6c837b129c1fb8437081e136a0d7c0051ac906860a880e8833f048414e8282833b1294154813e82f3118c68c41679a96061a0b1c7cf0a0101ae03584d082c301ac223405b80d6016a0afc06b042d057603582b682b301ac168404b80d6012a0a1c06b0cd9050603584ca827b01ac188413980d613b208cc06b06f1045e0358224822b01ac209411380d60732087c06b03a104260358108821b01ac27a410580d606ba00dc06b003503fe035837281c701ac1b640df80d60c02062c06b05150306009817d139a152c29040bf839e08840be40bd809205644e140bb89f60c4a05cc1510d320266074825d01ed024e1c7844100020c72046c38f0a72153a044c1fb032d020e38586748103002c391406780ce354a035c06b1586032c52a4079871e0c72035c0d101922992034c533037d) (q (ReplayFast.packedGroup 6 0x9440d0802d08ae02e2134cd31025500ee134803a83c70e840f1444b88fa13f2223c52b07460fc20fac18f01aa07d2221c8fb196d02760a8809c888303245a0443f884208e434c440181962cf2113c5b3044e34521f8c5b31a321bcc200832a87a30f441f8443d8936105a21dc413183e03246554413819603446064291882603ea0b5c3a302d60a42175c19905d500ae01584c486a70974135c26b0075051e0a38353038d0d960688364886b03240688683183910a60648c1e87af03441eb442787420e442fc420984122eda20ec995193d0b3e1d2859103b614cc2bb86c50e0e06fc167812a882b14dc20a806d193d105629b806d1329049e34081268827170400444119956032c6064409875620aa0b5cd45075103e629d865301f205aa1ffc5ff09ee170c2f043fb8b4e168466243f98b4232921fac5a70b5e2efa1f9c0d116950fc663883d7819230121e8c0cb01a2300a1dec38f08b9009e1b98026876f032c601437183360dc21d6c5a317bd0e4e2d08c96871b0a546094373819e09aa1b8c1dd0a5a1aca1b7cbb706cb03245cd42dd867e0c6a16bc2d705b909c61cd827086af16442a8435586760dba1a9c1c503ae01a21a6c3a5075108361068244868b0e8c0bc431f8606350a18cc5ff063201b41c884310ae613da18cc39108620dc216ecc4f0b5a30f201dc03b05b90c361d1874286170c0c14a42ef867e015a165c0e3028e0cd407e82ca85d70cdc34242cf86fa0b3a16ec37318790b56201800885a3046c29a84d2821304244e642cf838a071a094c199032606540eb8239063103ce09480f3018a166434f42cd886215d430a84590bc90b1e250839e857f25941b542b98de623f2107c4fb05720ca41fc83ff041e0c3215cc6f10dea3494384830d07f621e200ec01d057233b41d28ce485730ebc1d58cda856f31840648bfe84070344101419f833e049a15ac2e705de0a0a158c2990505079613b85ad03c90aae0e2809e8553118c2348c3c853f0cfc6ab82ea851b07540e3428b8bbe10ec2f342899ade0432143c5390aa9024e1f383f101250a064e6876701ae0fdc227835e842b137426f841881330264076417787d60d5a0aec04d021614e4026811906ed042e29c8393071a042c0ae409d9b3a01242fb809d042a05da0c2c5af030909ae0668269818e303a12fc6a70b9d097606580d104ab033c5f8424586620cd4217825e847f034463c422f848e0f32111cc2b019232f210ec1a3034a031210cc1a3034a0504108c23501890806005817c83fb24245c2418b831600fe1d0803e8117167c298872e807f075c2fb4039800200fc01c808b042a07f20f2c5310d3907362d4872e83970cec39a41bd828e071c1d081bc838f14d41d6402186820082091c123023e049c24c82d4837b0df409541ab869210a20c2c5a10b56331a0b3c5310a66333a0b1c49d01d903ce09481b703660312006c00d0d720d3407983b7066103ce079891881ab16c406a414f8a620ad20a5c52f037904fe1088218817b138405e410d821a1d7a09dc3070c3d011e1838046804b145c01240d7801a035a015c5af005502fe00980be8263002c06b412f8a5a141a094c2350c861ac208dc01107360754029868d05a235bc086403587e600d42de41118c52064a086c2d300260c844e681c70aae155429a82d0820f031408981b305a503f625f84c10af103e61f3858081c3194c2ad40318062039a06dc0d1184903560c78409081a324a055c45301d500f64ab82bb0491006e15e801a80770344013c0cb17e100265278543001218ec2e282650a6e0c1c18283030156009c01e803b01a9036627384ef073d035629b862b0c4a12ec23c84e709d2125c304854f0ca6030e10e859a807b08bc083403b801202ac01d82bf0cfd00ee013863b0a86171413280090156000c14f85370b6218340ea817101b604ec2a7803b043a03140ac825d05560b04073843904d6187401e85cd0ab20fd403d80e101aa036407c87f50fae030c3ef40f9896a053c32540e18fd21f1c3d987bd0f7612d40c2820103c9035606a87970f321e9c3cd843d07ae072a06dc26503aa0c0c18380db02de0b0408740db892e11e4270839e81b31ecc3db87b10f5e030e21e830b01c1009e31d85c5004e16443018617060a14dc061862b0c4a255c25d834b0a8a03b2061c009004e18ec0558543053e1714132821d018a180c30b830705820afc0ac816f018603f423c40c3860a137435140278c76150c2e2826500120c0c18385370a9e009c08780530a420fac1cf84970c7a0b040b740c186060c141f583588157150c00481710c7617142a1826500120a7c29b80ab0a9e03040618005021e014c2f182c1059a047a061c303060e14dc31d862502de09fc24b8113073d030631d85370b8a150c1328009053e02ac060862504fe043a060c5370a9e0fac2778265021e099432b86a10c1102ae29b863b043a03fc062862b0c4a196c32e865708e202ac27785970c1102ae154859a801318ec2e2854304ca14dc2d8860d0cce15441f68a4f060e001400183050606043406080db02521324166811b0c5618f41cf80df08f2014421a845908aa180407c81a1022203ac1a9806f0b2a030c062801500120a34055812f0faa1f9c3f187eb0f26095424684ad07a2036416e873c81571e7c3d287a10f321e74335848b0c66) (ReplayFast.packedGroup 6 0x11fc2828507197a2e145a6833b126232ac1c08d3304d217b40f8862105520e84375839d04e617da01dc30907a2051c0ad8cbd170a2d34298833b007624c46558381094607c41428149176e02f465b415b828e0f440ad85310901056e0a383d1019203345f984e9019a11645f9414781a2137406883d101962dbc60c8b3d067624c412a8c0d0702056c1ee81f1050a05243868c111726304c1d0867d028e0edc1f782b283171bcc684818b0751141e28285ad090114162d585af090d137606584dc89ff031c61e42238a62088c06580d109b913a65b98b41183e0cec1c083dd03e20a140a48c231736309405ec3a102a20edc09680bd09d211dc0cf4459809a2d0461582771a0e0c3c29e8c24831f0c240c780a281df0ce4077416788b2059c63b44f5874a0e041d844f3874a0eac66543e796620c3c5e742cd993e16b46714025804a043a077c33b1689009629a865f01de15ec1f38549004a171a010c341004214942f64189831208e416644f19aca133a26bc3f5176d03c622f83a301e1083e1c0820e8107020c22f439389ae0e4c64944bf874a0a7a038c17f00e206021e2c11302f9006600c80e08517054407340f98ca603e42c083e3078a12fc14542ab85560202273c52d09cd089e29681dd044d13b65ea840517890fe627683f9193d13b62d785a319c10a3605281db08be0eac19940bf8736075402985d71ade02fc0dd411b851a046a1d6c67d1a9a04ba1c3c3ad070d139e68985b30d8e34240974221844206ea146c39b05190f0e1e18cb4870f0e1c5db44cf9982168465b43d387a616bc26743d987b232da0cfc049033d139611d851087830b0c087412b88be0e8c37b870b02561d3c19342498d9a2eca0adc46310f103f60ad85350b2203f41e080ed025a0922257c1810daa01c60e2819900e1097e176825e881314dc2e943438686102223fc4af09e5112e22584e4878f01244dd400d86c60032165c5910a6a0b2a042c08504ad083609d82c7078e081c10644238a8e11fa1afc5ab0b4e2fba061c42306bd024e4be8bc6811b023404980c289c316bc2d68b90868b0d145da44dd983214c46014377809a0dda26dc52d182513662ff80fa89af16bc2d18cd489ab16a42d78c2889a710442998c0289a331c42998caa896b162c25a8c6e86870d8c2998342899f16b46754079809a01e21b9c5af06e512b6259875c87a732ac2d58cb2830b06141e9445588aa12b2265cb4d0b562d4a264cb3101962c9a262c0c9174113060688b9a897b034422044bb875e0ea21d6c5af075905762d785a917c101d64a782c6806b00d403a41199242324a02ac2070232057419a4037806e01521a7c11906f5015602a834e896f25942e740b7816e0c5212fc47101fe097a25ac58b0a5a32ba061c28701860232259c403001207d21bac33b06e9114e229846b18dd1156294852d18e90ee622a83b8893b0da424e44af8b5e16ac63a44ad998614c463944a98b4e16ac67343df87be1482253c0d101923092252c997135111162d7844487a70f4c65e859f1971109627484ef083102c621280b0894732d41ee8c928943043c2a9449f98460344608435b8ace0d6c095411182220884318449d897211da1dbc3b70bed114622885de89330e04142430f86760c3a24bc4df097e131c04c449389ce137c23b40f581ea10b40d0449187020f72017c33b075e00ba14ec04d08ba11d414e448f86f611741d0837d076108c619d80a5075e0784118448d889a1a62245c9b3075112263488d490dea1c1c3aa4483875e1592187c30f09f90fee20380a2876f2704159436d848e15d21a7c2510862091c1b6409d869e0272163c591058e071a1b9c5ad16c5083610681c6810b1a3c04242d7819632aa013c2d708220036006800b09060b5c1b98305000e12241db848b004e1d04024800b091e0e040a5848d07f61a0c1c443fb87020c14341829507f6330a247cb6703ee16ac3418b8c804f0b5c013448d8a660ff2245c489060a002c0038c3900922ec40fb83050b56293c64d43b786e60b5c24183b709130c140058007187a324c3a08049170a31c45db838100c60fec65b43fd87020ff2243c0cb1831120e0068482890b243c62f448389060b5c1b98305090a121c3a0813116f60e040a5868318c5121e0988c30890b04c462c448385ae04c462f447d81962fea16bc0d10852003406883d7060211f41b983050016001c2418683090a0c1400580070a6602b42d682d700ce01245f1448596ee2e4402481e516d1019e115822900cd120e182874106b912060648c2a815b0e0429984fd015a1bb41d0892f0bd911f6098847381a211b60648bfc806f09441478247006e15d2204cc830a6233ca1fdc4090e16117a015c3fb0055097e09b81248313097c0c4446b8a6614c4659445788ae31fa1a1c343190511a60d88200858f0b1c2a8446581922fea1dcc465077214b4678424d87420932233c1e1029d0f7e1ef851e88cb14c41dc446184ee341a137c26f17de167c5f5445f8d6e1b2409744598a6614bc63d44578a5e322a137c59d04dd1156299852b0a5e3232225c5ad0b462fb2137c5a517d9077e1c0844a82531ccc35485eb0b4a191c0ef8129084209bc4d344538a6614bc63a41f5861207d21fdc5af07f5113e24a832c850f0e3c14342598a6e193201ec259007900b61828d9d0862)))) (q (q (ReplayFast.packedGroup 6 0x76c25f400d87a2003402f8410801b027c006802c81eb032c65a409f845600b402f800b03fa03d404f817719420fe415541778256020c1c08118813f002c299817718160fe404f8249038a07940638c3a82ef04ac1d1808301e2117c1d6838306fe0e0419e86f70e160bdc6048abb1572325c48982570196167413a40f5845607f402f802d01ea05dc0d5801a82ef0f0c03c84ce81eb017c20e81fd00be14cc07a8c1502ee303c1fe81ab181105de2d08c0e81eb08ac0fe802d00be03d400d81ab01eb140c299825d09e2093c1c9802b07020ce40fa80cb0fa607c41a987d902ee03d45db425d801609720fec05f03f909a62738b8684cb0324208425d860613c409583f8845706140334229818a1654250422796fe0e0463e420f801e0f12103c6570ab5080e37c80f707c20c82046c38f011a0c84153810c8403337c15f8b608373054c0934121808602d40f9812082af055c04d41218136055c18a411b838a0432071c3a306e90336062810f08d102fe00782d1023602fa05bc043001e044c05b80c481430ca4195801d067223f459584f316a9022e062811308d1006e02f801b0a66104200dc02d00be006c0668c9080cf00b4005809900be07f402f81ab00be1074229802d0037046420883fd0232002c20884e708860e0413584a3059e006c5db405f805a017c045802700ce0f6c23f4067804e0f6c2d685a90b5e13ec67f806708620eec5f1408b87a2022c181805f0b5e13ec016800b00ce00ee064803a8117017c016808b06c6002c2d780c901c5022e02f85ad0b52168c2d784fb005a002c033822b01920c94045826b0406307c60d8c2b18522e6c1c081e50106071461286ad0ca6116c0b7401b8102073c00581b90afa19c40a8868900360564368823680bf017c1e8401b8092002c00381b9010219c44ae857d021e055c093827f00360b04050873b093a0da4380812080bf00b402f80c901a20c0c005803b03ee038a02fc02d00be009c005801706b9017e02f830083cb012400585d5040206040d880ff0d120a840e8405f805a002c06880c9064a017c5b98c2301c614cc248405f805a017c03c80c901a2089c61240798ce206e41488078835f0274333405f8116017c18040fd80aa01e202fc22700bd038e1358017183d017e016800b03060344064826b064a30ac6128531002e307c1c083dd184606e4040807900aa0b3c2be895b00be00ec5cd810f01fa1a240a882bb086603b203cc00b037219c42be823704ca03ea02ac1b909b100b601681e5044900b61e8802d03ca046402a8013060604140fe8007035e110c14680e280ab00b402a81e50232004c18184fb020a02e40c283cd03b612bc052823300f2107414a844308be0ebc19941e583ca004c02a85af09f6081c03383d6840f0324181803b807609aa0f2c02d060106ae00983030822063e0fb8104831310e428e810301f5038e2088099802e0d4a03cc1ab01ee15d41c8843104720e8404c81450e61015602a80e300260c0c1e8810500f607dc208807906a5041608280cb04ba36745c9410584d636745db40e380aa00b408c4055805a015406880c907ae0c04181801304d60ef46ce8c1f03ee2e6a05ec2af0ca612542278451082d02b629b8992815314e41c7810480ab0f5c01680d10192306c1358c2b0606004c0f2803b9b3a2e6a016c0a9007610541e880bd00aa16a42d784fb00ce03241358c29005a2e6a054c05501520dcc26540a980aa00ec28380a9017202b449883d2815b0e0405640b9971a16ac5c240ad815a16ac24340ad830a0f34184831903120f52054c4450599015602a8225097a01561e88055007602a420e80ad0276038c0c780cb09b602e20c7ccb506e232da071c20701c60d3c12e40e3869e09aa056c0a903fa00ec054841d015a1042066cc9d0a660ff464f40a980aa02f41ed80a9011502f601d8324813b036421e405580aa07f4045c0d1128901561e8803b00aa02f4235841d08220e0425b808b07fa303a045c41107020c1418480cb197a09ac65a808b19720c6465d80cd196e07741ad83a107560cc404e8bb6819b253c29a82cb058e0e841df81c50ce62eda05ec3250153034406480ad183d0156054841d0276115405c80cb196e09ac0ee890500aa32d205cc13b181e304c12e81dd120a015460840a9819204ec0688c2b08c23092045c08b081a02a201dc03b0172033405e83d102b6252c19d84fb01c609ac0648cab070209a469985ed03e20e8422d86eb176e1d1c363876d0bed038e19d84fb181e307c13580670bda2e6c3748229031502f601d80b9019a02f40ad40cd81c60f440c7833b0199063e06581478b5e30341078b6e81c7051c06640b98172038c0adc4411699038e05c80cd81a2100205cc3d10076063c05c8533017a10a426840bd891e09aa05cc33b061202f405c80c9057e031c5c28411197230f41c0828503e205242518cb702b62eda05cc33b06462dcc6078c1f019a0e0414281f117e60f740a48c251736308c1d080e3076e194c277834b017102f613980c9018e02f461e42738a7e303c0668bf3009a0c3a0c7c3d10076063c29981470825063e19d803b028e0344065841104ba2dbc0c7838107ba0a140f881491822304c5c9815b8742164415983b707de10220a3c0d104ba02f6259833b06f611741d0837d0e5a0ea201dc03b09f6) (q (ReplayFast.packedGroup 6 0x20409d8079026202645a880d116c1026629682ff1685025e0e48236810301e4040853302622d0c29982fe810f05b4041c241021d020603c813107e62d6a03cc91100bd01ce1de8c6480cf019c2c3407181962fd2033c52d056d019622b853308ae14c4677405f88da317a02ec18f183603446044055812e240c02b403d87120e7201acb89170a072c592403197c616945f0402d81ee10e421685e4801b0264006402782de0b04365401b8b5e16a45c7400d803600341888c0c801b00340c38026801b0034013868d046607540c18035005a020404180310a6e18ec00480730cce1bbc24d832d010e00f407540318062006c01381d5005a02040c18035001e015402e83b905e6036c19284e70746122c59d405d83aa020400680830d1a060c01a81d9038e04b41f58359052a0f8c00281f30e76197c160812306a500c600d802703aa00b4040800d0106014c0cc8183006a302c60184d318122cf40b5833b1826071c0f1812c805b009c0c1803500360034018802d00be0174179831d00aa019c297806480cf0344615406589820e940a682de80bf006c0c1800d004e00c40168055006a003c1dc82f301b60c7427383a3029a301a02ec0430d1a08cc11a805300e2258c1738213043e23cc05b403f8672053418d83a5173d00b600d8183001a009c01880530332003c60184d31832303c2d581790d66095401f81e4804f009c01640558b5e16b4615402d80be006c6058b6f001a300c016809b00ca020460481c507020174609805500f2019a04dc01b09a6300c6058b6f1822026c604838106720f740a38c0e8137006c605802d0016300c181812b0719022e06480f48037006c0c3801b004f009c0164069970a169c5c54031806a00c4034401b84ca032400d40878cae13da041c00f12ba044c107818103660842039c53b010500c629d863b00121a3402981d50062155424d8235046606c420b808b09be196c0b7862501fe11e2034c5370c761a3402981d500d21544119822080d314dc31d805303aa0e5c2a881b10b3500c629d863b0d1a014c0ea8551046616540dd401b883a01a400d803100e6032c1e885f3001e021c08c40838c7607541ab4073801e1de4065808280d3107400d80310136032c03983d100d22edc08c8cb5074a0ce42564069801a003c0da8043016a01a41a988f3196e07cc0f5407387a2032c0398b4d03ea027c65a407386a62d3408c8cb500e61ba4259810080d30e8c0ee8533025e1b143838069083e0d9a04dc01b001e0c0c06580c7196a30f41e88105008a0c7c1d281db017500c6064803080e3003c0da868d03aa08d4090808a8063107400d80310be600c4038801b07a2003c0658087969a0cec0788443010e0b3c5db408786a6003c006807b020a1a340ea818903b2071c0d08449018101ce379818b087e22e2018c07108a6006c05383d1001e026c0658353196a2edc0228339074a076c45986ab010e0df402981d50472051401880728137003400781b5008602d406583531a3a32d40a882b301360ce40bb83a109560524221837d03e61282053c0710612006c16c83d1014e07d41d281db019632d405dc29f1699029e007818300f6010c0658353020a32d45a68151042e066c3dc868d12c6084c05340718176046400d8303001e00344ae845301960f4408281ab010601c41d281db079a08d41ff865f020d02ee08c801b001e0c0c06583d106a6041465a81ab0e820e940ed829f0995020e638812b196d010607f81b8803703240fe801b170632746488083195201046368381001a14cc16a86a4808313ec00d81fd17063274648808319520034016800b036a0024201804108b605bc36582c1021e133406640838702052c64f401b8192104406480bd03fa020c05d801b07a102ee016800b04d22df2041c0cb017a08040068b850106002420180bb074632da041c201017a2e141c0802d001631c404183d8817b032c006802d001606d429a81fd01fa18ec0048079017a148c11a80c7019a0b9c32d862501fe30f207ec1fd0402067c5c28381005a114c07e806718e103f607e84a2833f00345c2802d001606d427d819f0c76002403c8403017a0104291845b046a05bc32d80cc833f13ec5c28381005a0f3407e80c7196a30f419c875b1a6607c41d0845b176e05440cf81f30bed080608c81fd83fa017c16b41fd819607f2033c3cd00cd07f60648c9f00260c0c1e8812b052a110a0dac1b512b507de133817a831f032408c400d801a02660238098817f005c5d34099805a002c04c400d801a0f4201ac0bf0023003c02981d505a20e6c00885370069061e3b28352817f075413880be801b003421d412f9a121bcc19382eb030d00360c7800d062e003c0fb812f037b0c94182803a825f14cc346805304c208dc1518209062e344c38486c70b66342400781f7054206644db81d5030e04bc0eb81bd04560d920dec3230a66060c0dd81bd01a23094669820119ed00ee068803a831f0034007868d00a60754130823705420a6415181fd031e0794115c043079d063e346805304c208dc151800f03aa0a640fe868d05320a84007822b031e0014170422b801e0754299804300ee0df433d845b024a0d4a104c1d505a20e6c6ba41fd830a00ac29b86250d06155432983f906fa020c26741f581962eda0f2c1f7041105de19c80f0813f) (ReplayFast.packedGroup 6 0x1cba01ec0151a2500c600a81be804b00542454023802a0fea002c005060e02cc23b8135023d0076105836e8017002c341801c8023082c008800f0026000c098800b17ba2cc45e38b690676126431f8bd48023005419181310046020c00588ef002224c4018801d004a2f745f18bad16622f6c5ea833f07460a14193837d0dea1b1c01e8bb7029a09dc5e3811b038100c60d480f304860652012c9310016034404940118646002c00e801106be00c2008c00b004a004402381d509c600fc065805581922eda012c00b0262009402a83070075015600a805501a22f745b48b31178e038c5ea4055860600ea012c323001600745e08bbb176e2efc18680cf017e2ed2011c0230646002c00e8055004a004c09c85b10896004c0468093055a03445ee8b3105ba2f6a049cbc117760d145db4055804a00442d880a8804b16c401281a700e216340298096804b008c19185b100160074225802500aa024a02bc01509f9015600a85b100460c8c005801d08961a1c27e86fb0dda015405a8b3080ab1cd419b827b067613ac0d48b390bd20a3c0588b36804b00545ee8b3506aa2f2a011c5b10016008c0d480548047005402b802304a616c4182802502622ca45dc8bb101aa0bea02bc02304a61a0c2d88305004a002c02a81a9006e005434385b301921bec39b8b9f174a2e740948ba280ab01540ca402384a6015c01140af82d206940848347069204c40818351021e0a241cc8245092e037a02bc0130379008e0b4819902120cdc341800b00260fdc2d8808d00220c1401281310496005402b802317822edc5da842702f1008e00a8be917de2cdc5f08b6b17b2027c27e85b30296032c0bc85850d161cdc1c183a700450206025816280ff0b240b1405583260b0c0fd81cf08150096527844a8017018c1298055015e00540128055017606a40cc800b026214d4137807f17ce2cdc19f85b3013e1bcc2c1883f064d01fe09884c9002a01fc0128083017606641778015004a002c13780bb0352020c5ce82bf1792004c36f806c80ff0094005826f017606a404181990a6a05c425885830496005411d850e804b009411a8020804b009418180130075009605d8055004a06a4031800b0262020403f824a81032f3c2548b971786101c040407f802a04c405d81a900aa00940cc800b0a6a024c13d80bd16622f8c5f0807f0b4a0e8445a809e804b069429a8501004a103a05ec01500aa02ec29a80af07ea008436f819707ba074c1be829680ab02ec0d2853503de043c02a89930301015600a80bb034a07bc087821d03ae06a40cc8063001604c429a822d02ea0a8c11a844b0aa2020c2c180bd00aa16cc39787371a4a03042878bd116662f241b58b9c81832f4c5d18be707d22f3202ac0150106092c02a8bef177e053c5d740bd817606940f7810f0a6a087415185510ade08d40c681a90ab500ee01d81048177065436f8535032607a44c9857d02da031204fc01509c9021e00a8d3a8033069434b817a8017021c341809f0032002c3bc8bc6816f00542d940878d0614d41d98131016e006406883f5010d006629a83b30a020f6c00182f111ce01b434b810f018a05f411a801901f1021e00a8bb117722ca404382fa816f0c2c00e409f803a04c429b83b3179e2ecc2d787791786021c040401d803a094a043c403080a027a005c0150a6e2f8404c8bdb016e021c000800f00160f741f38b6907022f5205bc15d176d021e5db801501322f6c19c85a9039a1c9c39286c7010e066402b85110106160c1ee837d0811021e00a817d175a07140438663037d02d615f8b9a815301c42c680968133050c527401d8a6e14041ed814302620be418182d903fe00745958bc501320e8c3e8401d802a0c0c16c81ff04f61f441d1801d0bf22f5459785af05f6100c276809f8012020a01fc015172a2e7401f8b9881330cec19f8bc8810713145de4081802a2cb45e182fb17a101c60d3866e80db05fc0c081d3043900d601a8b8080cf039c076844d04c607da010c8e70dbe031411e802080cb190411b4041847a020a00ac01506a5008636f821d0329005e02480b5043623ca00ac017008202dc00b8067013e008404080150a4e1b7c473810f01fe031412f86410aa215542c980650026003c1cf4065800e060418182a101520e7a020c01700ce027c0108081002a0ee436f88e7021e0314020800702720604182830300ca08d416c816708de093c1a08343080a1f4a020c5271325005e04c809f00ce005c02380210a4e11d41bd8041053a1b5c0a8815502a601c403683ca80e3149c47380ff018a19042a8856d0c4d019e038813b001a019a054c1d105f9010600781cf03a60104087409f800a149c28040218042026e0d28924804300840268071801a01c2039c26304ce05fa010c00d010202ec0cc81a504c2096c0db82670d1a0a2c03980bd013614cc5bc8c57004204746294073813e11741be837b074202a405d825b04ce069400680eb021610ac060890700e5027e05d81a5001a0f44298809e818302041d889b48177003405d892507a214c41ed809f813e300205dc00d124a01c605d847d0a6601c205ecba90a662eaa05dc54d18a902de25a80d108460f5a05ac5f70bfa23ca00cc1a50031029e00788ef0432083a04fc0cb18d5026e0068c5d001a1192040c00d0101026611183d08103))) (q (ReplayFast.packedGroup 6 0x25a402f800105b6049c072806a802b14d44b480b9078201d2007c3d1060a01f4004813101a22cf45b78c19014a091c0208c17001e30341c08463010a005401f8c11129e01a2007c3d10012306429c813b009a304c08b81e10499000e002805d0022038c0ca8131000612940cb806300fe07e2001c1a9001e00740018021807e00b41d780b4800706a4001800f0a6a1b7c010810f0c8615541be8097005b022c24f4003801e04c400181a3005a12940cb806303f60d4c0a98162805b00740cc81a9005a005c02b808306fa1bdc33e8033006a154c29c803f097619dc1d78b5d017a2d7a01ac3d1038a018401f40338a6a0ba4250402d87a2160c01484a5002e00f404f837d0d52120c01685350dbe00844c9810f0d2a01b2016cd0116ca02ec616402980c6044200bc097010e024c1f283608007014c00182e3002e08dc0bf401785c600040c882bd0592049c1a94003821e05f404e8002801f158c00782e505ea0bb40d2800311de00ac04881848007000c0c8829503f5003e098800f002e029c03d83cd005a0d4200bc01d02620d4c00483cd009200b4498803701d610ec252842107020232007c0650056061408780e1013a0222002c011000a01dc0988353091a0a2a002c005001e005c11a835304821a2400482b0802f003c03b82370532005a00cc0cd1969005e15080db06a5003e007800502620d4c0a8817b030206340008028801f0d4c007829b054a036a007c00500ee04c404d801706a50016002819d0281001603b835312b200643708047001e00cc04c80590012016c01a8005078d00ce0218033032e026c150806f011e047a03bc1a500ee003c0be801902fd01ee004835280ef08f40d2838b05da04c40c881d700f623bc119817b00ee0d4a03dc3d1005602c4136868906a501c62c6807080e701ec01d403980e600e40d64065805601940c2407782e6074c0e78009001e0204050405f856a06a44b48563057a056405b828280b723bc10840059b4612e40024059801e07542eb81c3008a1a3400480c7046e367414c82a1024a01dc21b849302790046008800d00bd002e0b48109020606941a380c506a2016410e823500b6171408a800b085e03a2063c00f00a61a340d283b4818b0944147810306d902e60d485f501f502de0e9817a81672edc5c284f5169902b60078045034a068c10e811302660bf2050c1510002064403381ed03a60a0c093409f8672027a04dc1e703da031204cc1590709020611e8241018901ae19a86dd092e0f22034c5350419019617280f88037006c034404b82ba135a024c4e1017100fe2538442806b0b94025401982e2065403581928017131c261833480130024006801912210026004800d0032317a004c0090a6e0ecc005401981320022008c00d122100260068009090a0024005c00d08e500261ed89e100ca002c00480f480171a0c09880d50056002c0e9802100221bdc02b400b803202b4005401980ca278407a4011815a0044005c09b0015004606a8065002202b40e989e10136012402080a1084203b40a9821d03f60642008c9e1086a0202005c019001600440e180d500ca27840158035007e0c8c06880490042007405b86f301662d6c5af831306f102ce05b86f3005e0d34674403f81aa070c0058011005600644f080d1004233346698b5705ba334201ac23f01de021c0688226803303540058011004200ac00c8cc11972111c658401981aa002c008803f1a4a27840e18065006a006401f8d25016e1bcc0598c95018e32b2059c323027e1ce44bd8c988033324c6558cb50702025a008c1c301aa01944f08537086a00442a9808102221b7c00c8228810332846528b83194e324464e813f0b3a03f2008c43513c20df43418ca1194a329c648813f0b3a021a005c1c301aa02b403289e10a6e0bb432085510aaa1a0c23d80d9000205f40cc800b064a03c46508ca5194e324431c8c0a80170bb405685370c821554040800b01aa00ac1be8011007a1c24059841081ab02b403289e10a6e293c048830701b9012603289e10a6e1d1c024815108ea074409388e903a6035204dc09b01fd038e0d2819481bb074c320827d01ed02b60e7809d8346102a008c081002227841be80c90622034402e832f184502060e180650bde278429b80e3018a190406a874680cb01140ea800f00a61a340e180650bae068c07f8081046e04cc0e882e08103014c0d1800f03aa138c29b80f2804f074c0988041032a069404040098a6e0ecc31d8009039e07544f0809d015a1024477810f01fe009c31284710cae196c06e84ef082d03f61c08086812302440ca81a5043a03e6121820681ef035431540d993c214dc06a86270aaa154407b81250cb203641f680c5026e037a07bc2e70a6e15542a880d508f6196c31340f5835e0022079c63b014e0964312865b08f501963338537001e1a342aa85d700c903c659f80c91691039e212828080970b8c162804a81c701240f6815680e308dc03840db8092074206ac5550aa20fb427c40c1874607840608744810b0eac0f08084802b005425b40cf802a2632066c01505f5031e00a83fc8183005424440bf802a077a05ec01507e1028e00a80a28177005415f40b5802a0532059c01512fd02c600a8d14815300540b24097802a0f72049c0150d49023600a88f8810700542da403f802a) (q (ReplayFast.packedGroup 4 0x160098139000600140138009072a0e6400780c30525003e0018013042a287c20c8161015500260738766800b004c3af85d71362004c2eb800300ce1d7c08e8287040603ac2618005009e00240868399072a037c2248160800b02540cb40038006004c18180728007000c1fb8029015e000e00180410385000e1e8811d0026091c25283030006005401d8353009a10ec067801b079a03043bc803e8007090411e820f015a0d4a000c01100ba0014001800102621294007833b002b12f4112400f894a04c400780170032091c00a80c9169a0f4400a80c90482029c5c280b3046210ec09d803e802b0f445a08c0f09aa00bc012803f074a005200cc0cb01a202a420d4017894a005c123804a802f005c00c820b173500660118054802f0cec264400f8262003c1c3820504f2028a007c00f0262091c11e835300ae1bdc00c8021002e00b41be8339016a0de41d0843b0a7a0dda00cc1a912d20f7c0af82db0ad60eca000c00300220004341822e801f091c01540018022017400280030002003c0194001801e0074000868318560f446078467017e309400ac13b08750006098800f02b6007406480a500a200644988015000213fa00cccb50682006402b80d30d16007a019c30506a601f44a5400f84160d4c065800e80030c1403e80090272) (ReplayFast.packedGroup 2 0x800d00f2000c16980050ebe08d410e81c3002623bc0038350800700140018009094a158c0054009801207141e880d7002600144778003027206540cb800703ae03ac01884210d8a0ae4016400981ae0052003c1030dde0a4a002c0130606001c002804506a500160018013000a0c7c0d3803900e1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22018 : (runProg 6 (evenMask 217) (s22018,get4 s22018 0) p22018).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h9 h50 h51 h67 h74 h75 h82 h85 h89 h105 h114 h115 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s22018 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z4740,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1206 32),Z6016,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u9 Z2096 9),(R Z7226 u74 74),(R u9 Z2096 9),(R u9 Z2096 9)⟩,Z3081⟩,⟨⟨Z310,Z5062,Z310,Z310⟩,⟨(R (R Z1513 u85 85) u89 89),Z6320,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2349 48),(R Z7663 u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3333⟩,⟨⟨(R u9 Z625 9),Z5389,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1658 96),(R Z6632 u105 105),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u121 121),Z7837,(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u121 121),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u121 121)⟩,Z3658⟩,⟨⟨(R (R u82 (R Z934 u81 81) 82) u114 114),Z5731,(R (R u82 (R Z934 u81 81) 82) u114 114),(R (R u82 (R Z934 u81 81) 82) u114 114)⟩,⟨Z1931,(R Z6982 u89 89),Z1931,Z1931⟩,(R Z2839 u115 115),Z3976⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4776,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1245 96),Z6068,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2189,(R Z7266 u74 74),Z2189,Z2189⟩,Z3124⟩,⟨⟨(R Z352 u67 67),Z5160,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1557 96),(R (R Z6449 u85 85) u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2388 112),(R Z7699 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3434⟩,⟨⟨(R Z666 u73 73),Z5505,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R Z1763 u114 114),Z6710,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R (R Z2677 u114 114) u115 115),Z3756⟩,⟨⟨(R Z1015 u18 18),Z5781,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1977,(R Z7050 u74 74),Z1977,Z1977⟩,(R u49 Z2901 49),Z4168⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4904,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u75 Z1403 75),Z6153,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u48 Z2259 48),Z7445,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u118 Z3193 118)⟩,⟨⟨Z403,Z5213,Z403,Z403⟩,⟨(R u96 Z1602 96),(R Z6504 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2433 112),(R Z7727 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3514⟩,⟨⟨Z721,Z5564,Z721,Z721⟩,⟨Z1834,(R (R Z6757 u74 74) u105 105),Z1834,Z1834⟩,(R u118 Z2762 118),Z3820⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5830,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z2023,(R Z7127 u89 89),Z2023,Z2023⟩,Z2988,Z4436⟩⟩,⟨⟨⟨Z282,Z4928,Z282,Z282⟩,⟨(R u96 Z1450 96),(R Z6201 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2310,(R Z7584 u89 89),Z2310,Z2310⟩,Z3260⟩,⟨⟨(R u75 Z545 75),Z5305,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1642 32),Z6569,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2474 112),(R Z7779 u105 105),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3618⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5671,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1870,(R Z6865 u105 105),Z1870,Z1870⟩,Z2807,Z3862⟩,⟨⟨Z1164,Z5868,Z1164,Z1164⟩,⟨(R u48 Z2050 48),(R Z7156 u105 105),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z3047 u115 115) u121 121),Z4632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4745,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1216 32),Z6026,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2146,(R (R Z7238 u74 74) u89 89),Z2146,Z2146⟩,Z3103⟩,⟨⟨Z328,Z5068,Z328,Z328⟩,⟨(R (R Z1517 u85 85) u89 89),Z6340,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2359 48),(R (R Z7672 u85 85) u105 105),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3351⟩,⟨⟨Z634,Z5404,Z634,Z634⟩,⟨Z1712,(R Z6648 u105 105),Z1712,Z1712⟩,Z2647,Z3665⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5746,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1948 u54 54),(R Z6989 u89 89),(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R Z2861 u54 54),Z4052⟩⟩,⟨⟨⟨Z180,Z4782,Z180,Z180⟩,⟨(R u9 Z1270 9),Z6096,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨Z2223,(R (R Z7276 u74 74) u105 105),Z2223,Z2223⟩,Z3155⟩,⟨⟨Z357,Z5173,Z357,Z357⟩,⟨(R u96 Z1561 96),(R Z6460 u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2404 48),(R Z7704 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3452⟩,⟨⟨Z676,Z5537,Z676,Z676⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6737 u89 89),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u49 Z2692 49),Z3762⟩,⟨⟨(R u82 Z1019 82),Z5787,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1992,(R Z7095 u85 85),Z1992,Z1992⟩,(R u49 Z2908 49),Z4196⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4910,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1408 u89 89),(R Z6174 u74 74),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2273 112),(R Z7454 u105 105),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3228⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z5230,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u96 Z1606 96),(R Z6520 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2437 112),(R Z7732 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3524⟩,⟨⟨(R Z746 u11 11),Z5582,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1846,(R Z6830 u89 89),Z1846,Z1846⟩,(R u118 Z2775 118),Z3827⟩,⟨⟨(R Z1119 u54 54),Z5834,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z2027,Z7131,Z2027,Z2027⟩,(R Z2995 u121 121),Z4512⟩⟩,⟨⟨⟨Z288,Z4933,Z288,Z288⟩,⟨(R u96 Z1457 96),(R Z6212 u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2315,Z7611,Z2315,Z2315⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5330,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1646 96),Z6592,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2478 112),(R Z7799 u105 105),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3633⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5700,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z6894 u105 105),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,Z2816,Z3873⟩,⟨⟨Z1181,Z5872,Z1181,Z1181⟩,⟨(R u112 Z2065 112),Z7168,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3052,Z4672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4751,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1229 96),Z6041,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2162,(R (R Z7242 u74 74) u89 89),Z2162,Z2162⟩,Z3108⟩,⟨⟨Z335,Z5083,Z335,Z335⟩,⟨(R u32 Z1523 32),(R Z6404 u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2363 48),(R Z7688 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3385⟩,⟨⟨Z648,Z5413,Z648,Z648⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6660,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R (R Z2651 u50 50) u51 51),Z3675⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5751,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1957,(R Z7021 u105 105),Z1957,Z1957⟩,(R u118 Z2867 118),Z4080⟩⟩,⟨⟨⟨Z184,Z4848,Z184,Z184⟩,⟨(R Z1333 u18 18),Z6120,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R u75 Z2235 75),(R Z7412 u89 89),(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3165⟩,⟨⟨Z378,Z5185,Z378,Z378⟩,⟨(R u32 Z1576 32),(R Z6480 u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2408 48),(R Z7709 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3467⟩,⟨⟨Z697,Z5547,Z697,Z697⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6741 u105 105),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R u49 Z2699 49),Z3767⟩,⟨⟨(R u82 Z1027 82),Z5810,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1997,(R Z7118 u89 89),Z1997,Z1997⟩,Z2946,Z4220⟩⟩,⟨⟨⟨Z247,Z4915,Z247,Z247⟩,⟨(R u32 Z1426 32),(R (R Z6185 u74 74) u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2280 112),(R (R Z7567 u85 85) u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3236⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z5267,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u32 Z1628 32),Z6536,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2461 48),(R Z7748 u105 105),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3533⟩,⟨⟨(R u75 Z761 75),Z5597,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1852,(R Z6835 u89 89),Z1852,Z1852⟩,(R u118 (R Z2782 u114 114) 118),Z3831⟩,⟨⟨(R u82 Z1138 82),Z5852,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u48 Z2035 48),Z7139,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3011,Z4560⟩⟩,⟨⟨⟨Z295,Z5001,Z295,Z295⟩,⟨Z1481,Z6300,Z1481,Z1481⟩,⟨Z2331,(R (R (R Z7636 u85 85) u89 89) u105 105),Z2331,Z2331⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z590 u11 11),Z5339,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1650 96),(R Z6604 u105 105),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2482 112),Z7814,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3642⟩,⟨⟨(R u82 Z920 82),Z5712,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1906,(R Z6909 u74 74),Z1906,Z1906⟩,Z2823,Z3877⟩,⟨⟨Z1193,Z5956,Z1193,Z1193⟩,⟨(R u112 Z2073 112),(R (R Z7191 u74 74) u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3066,Z4708⟩⟩⟩,⟨⟨⟨⟨Z159,Z4771,Z159,Z159⟩,⟨(R u96 Z1238 96),(R Z6056 u85 85),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2185 u74 74) u105 105),(R (R Z7247 u74 74) u89 89),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,Z3115⟩,⟨⟨Z342,Z5137,Z342,Z342⟩,⟨(R u96 Z1546 96),Z6428,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2378 112),(R Z7695 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3395⟩,⟨⟨Z659,Z5417,Z659,Z659⟩,⟨Z1753,Z6692,Z1753,Z1753⟩,Z2673,Z3710⟩,⟨⟨Z989,Z5766,Z989,Z989⟩,⟨(R u118 Z1967 118),(R Z7045 u74 74),(R u118 Z1967 118),(R u118 Z1967 118)⟩,(R u118 Z2879 118),Z4152⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4882,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1360,Z6136,Z1360,Z1360⟩,⟨(R u48 Z2248 48),(R Z7434 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R Z3184 u54 54)⟩,⟨⟨Z385,Z5192,Z385,Z385⟩,⟨(R u32 Z1582 32),(R Z6493 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2429 112),(R (R Z7715 u89 89) u105 105),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3506⟩,⟨⟨Z717,Z5558,Z717,Z717⟩,⟨Z1821,Z6747,Z1821,Z1821⟩,(R u118 (R u113 Z2713 113) 118),Z3774⟩,⟨⟨(R u82 Z1031 82),Z5823,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z2014,(R Z7122 u89 89),Z2014,Z2014⟩,Z2965,Z4276⟩⟩,⟨⟨⟨Z275,Z4923,Z275,Z275⟩,⟨(R u96 Z1440 96),(R Z6193 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2287 112),(R Z7578 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3251⟩,⟨⟨Z472,Z5293,Z472,Z472⟩,⟨(R u32 Z1636 32),Z6548,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2469 48),(R Z7769 u105 105),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3613⟩,⟨⟨Z765,Z5652,Z765,Z765⟩,⟨Z1866,(R Z6849 u105 105),Z1866,Z1866⟩,Z2787,Z3855⟩,⟨⟨Z1152,Z5864,Z1152,Z1152⟩,⟨(R u48 Z2044 48),Z7150,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3031,Z4596⟩⟩,⟨⟨⟨Z299,Z5056,Z299,Z299⟩,⟨Z1485,Z6309,Z1485,Z1485⟩,⟨(R Z2343 u105 105),(R (R Z7645 u85 85) u105 105),(R Z2343 u105 105),(R Z2343 u105 105)⟩,Z3320⟩,⟨⟨Z618,Z5372,Z618,Z618⟩,⟨(R u96 Z1654 96),Z6617,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2487 112),(R Z7829 u105 105),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3651⟩,⟨⟨(R u82 (R Z930 u81 81) 82),Z5724,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨Z1922,(R Z6959 u85 85),Z1922,Z1922⟩,(R Z2834 u115 115),Z3881⟩,⟨⟨(R Z1197 u85 85),Z5992,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2086,(R Z7218 u74 74),Z2086,Z2086⟩,Z3075,Z4734⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4742,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z1209 32),Z6020,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2136,(R (R (R Z7227 u74 74) u85 85) u89 89),Z2136,Z2136⟩,Z3092⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z5063,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6324 u105 105),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2350 48),(R Z7664 u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3335⟩,⟨⟨Z628,Z5393,Z628,Z628⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6640 u105 105),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2628,Z3660⟩,⟨⟨Z936,Z5743,Z936,Z936⟩,⟨Z1933,(R Z6983 u89 89),Z1933,Z1933⟩,Z2840,Z3984⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4777,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1247 96),Z6080,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2201,(R (R Z7272 u74 74) u105 105),Z2201,Z2201⟩,(R Z3152 u121 121)⟩,⟨⟨Z353,Z5163,Z353,Z353⟩,⟨(R u96 Z1558 96),(R (R Z6450 u85 85) u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2389 112),(R Z7701 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3436⟩,⟨⟨(R Z667 u73 73),Z5508,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1765,Z6712,Z1765,Z1765⟩,(R (R Z2678 u114 114) u115 115),Z3758⟩,⟨⟨(R u82 Z1016 82),Z5782,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1989,(R Z7051 u74 74),Z1989,Z1989⟩,(R u49 Z2902 49),Z4172⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4905,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1404,Z6156,Z1404,Z1404⟩,⟨(R u48 Z2260 48),(R Z7446 u105 105),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u118 Z3202 118)⟩,⟨⟨Z404,Z5214,Z404,Z404⟩,⟨(R u96 Z1603 96),(R (R Z6506 u89 89) u105 105),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2434 112),(R Z7729 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3515⟩,⟨⟨(R Z723 u74 74),Z5565,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1843,(R (R Z6818 u85 85) u89 89),Z1843,Z1843⟩,(R u118 Z2764 118),Z3821⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5831,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z2024,Z7128,Z2024,Z2024⟩,Z2991,Z4468⟩⟩,⟨⟨⟨Z283,Z4929,Z283,Z283⟩,⟨(R u96 Z1451 96),(R (R Z6205 u74 74) u105 105),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2312,(R Z7587 u89 89),Z2312,Z2312⟩,Z3261⟩,⟨⟨(R u75 Z548 75),Z5306,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1643 96),Z6572,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2475 112),(R Z7781 u105 105),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3619⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5679,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1871,(R Z6868 u105 105),Z1871,Z1871⟩,(R Z2809 u51 51),Z3863⟩,⟨⟨Z1167,Z5869,Z1167,Z1167⟩,⟨(R u112 Z2058 112),(R Z7157 u105 105),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z3048 u121 121),Z4644⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4746,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u32 Z1218 32),Z6028,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2153,(R (R Z7239 u74 74) u89 89),Z2153,Z2153⟩,Z3104⟩,⟨⟨Z329,Z5069,Z329,Z329⟩,⟨(R (R Z1518 u85 85) u89 89),Z6344,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2360 48),(R Z7677 u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3357⟩,⟨⟨(R u9 Z637 9),Z5405,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1723,(R Z6649 u105 105),Z1723,Z1723⟩,Z2648,Z3668⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5748,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1950 u54 54),(R Z6990 u89 89),(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R Z2864 u54 54),Z4056⟩⟩,⟨⟨⟨Z181,Z4798,Z181,Z181⟩,⟨(R u9 Z1273 9),Z6100,(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨(R u75 Z2224 75),(R (R Z7277 u74 74) u105 105),(R u75 Z2224 75),(R u75 Z2224 75)⟩,(R Z3156 u121 121)⟩,⟨⟨Z359,Z5176,Z359,Z359⟩,⟨Z1572,(R Z6464 u85 85),Z1572,Z1572⟩,⟨(R u48 Z2405 48),(R (R Z7705 u89 89) u105 105),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3456⟩,⟨⟨Z678,Z5538,Z678,Z678⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6738,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u49 Z2693 49),Z3763⟩,⟨⟨Z1022,Z5788,Z1022,Z1022⟩,⟨Z1993,Z7099,Z1993,Z1993⟩,(R u49 Z2910 49),Z4200⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4911,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1419 32),(R Z6176 u74 74),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2274 112),Z7460,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3233⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5242,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1607 96),(R Z6524 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2456 48),Z7737,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3525⟩,⟨⟨(R Z747 u11 11),Z5583,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1847,(R Z6831 u89 89),Z1847,Z1847⟩,(R u118 Z2776 118),Z3828⟩,⟨⟨(R (R Z1121 u18 18) u54 54),Z5836,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨Z2028,Z7133,Z2028,Z2028⟩,(R (R Z2997 u114 114) u121 121),Z4520⟩⟩,⟨⟨⟨Z290,Z4934,Z290,Z290⟩,⟨(R u96 Z1458 96),(R Z6220 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2316,(R Z7617 u105 105),Z2316,Z2316⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5332,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1647 96),Z6596,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2479 112),(R Z7802 u105 105),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3635⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5704,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1897 u5 5) u33 33),Z6899,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z2817,Z3874⟩,⟨⟨Z1184,Z5879,Z1184,Z1184⟩,⟨(R u112 Z2067 112),Z7170,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3054,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4768,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u96 Z1232 96),Z6044,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2176,(R (R Z7244 u74 74) u89 89),Z2176,Z2176⟩,Z3109⟩,⟨⟨Z336,Z5087,Z336,Z336⟩,⟨(R u32 Z1532 32),Z6412,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2364 48),(R (R Z7690 u89 89) u105 105),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3388⟩,⟨⟨Z652,Z5414,Z652,Z652⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6664,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R (R Z2652 u50 50) u51 51),Z3677⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5752,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u118 Z1958 118),(R (R Z7042 u74 74) u89 89),(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R u118 Z2869 118),Z4116⟩⟩,⟨⟨⟨Z185,Z4860,Z185,Z185⟩,⟨(R u82 Z1348 82),(R Z6124 u85 85),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R Z2236 u105 105),Z7415,(R Z2236 u105 105),(R Z2236 u105 105)⟩,(R Z3179 u54 54)⟩,⟨⟨Z379,Z5186,Z379,Z379⟩,⟨(R u32 Z1577 32),(R Z6484 u85 85),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2409 48),(R Z7711 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3500⟩,⟨⟨Z705,Z5548,Z705,Z705⟩,⟨(R (R Z1815 u67 67) u115 115),Z6742,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R u49 Z2700 49),Z3769⟩,⟨⟨(R u82 Z1028 82),Z5813,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z2002,(R Z7119 u89 89),Z2002,Z2002⟩,Z2958,Z4228⟩⟩,⟨⟨⟨Z261,Z4916,Z261,Z261⟩,⟨(R u32 Z1430 32),(R (R Z6188 u74 74) u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2281 112),(R Z7568 u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3248⟩,⟨⟨(R u9 Z463 9),Z5272,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨(R u32 Z1629 32),Z6540,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2462 48),(R Z7750 u105 105),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3536⟩,⟨⟨(R u75 Z762 75),Z5624,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1854,(R Z6838 u89 89),Z1854,Z1854⟩,(R u118 (R Z2783 u114 114) 118),Z3832⟩,⟨⟨(R u118 (R u82 Z1139 82) 118),Z5857,(R u118 (R u82 Z1139 82) 118),(R u118 (R u82 Z1139 82) 118)⟩,⟨(R u48 Z2038 48),Z7143,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z3020 u51 51),Z4564⟩⟩,⟨⟨⟨Z296,Z5028,Z296,Z296⟩,⟨Z1482,(R Z6304 u85 85),Z1482,Z1482⟩,⟨Z2337,(R (R Z7639 u85 85) u89 89),Z2337,Z2337⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z591,Z5362,Z591,Z591⟩,⟨(R u96 Z1651 96),Z6608,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2483 112),Z7816,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3644⟩,⟨⟨(R u82 Z921 82),Z5715,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1907,(R (R Z6910 u74 74) u105 105),Z1907,Z1907⟩,Z2827,Z3878⟩,⟨⟨Z1194,(R Z5964 u74 74),Z1194,Z1194⟩,⟨(R u112 Z2074 112),(R (R Z7195 u74 74) u105 105),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3067,Z4720⟩⟩⟩,⟨⟨⟨⟨Z160,Z4773,Z160,Z160⟩,⟨(R u96 Z1241 96),(R Z6060 u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2186 u74 74) u105 105),(R (R Z7250 u74 74) u105 105),(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,Z3117⟩,⟨⟨(R Z347 u67 67),Z5143,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1547 96),Z6436,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2385 112),(R Z7696 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3397⟩,⟨⟨Z660,Z5453,Z660,Z660⟩,⟨Z1760,Z6696,Z1760,Z1760⟩,Z2674,Z3719⟩,⟨⟨Z999,Z5767,Z999,Z999⟩,⟨(R u118 Z1969 118),(R (R Z7046 u74 74) u105 105),(R u118 Z1969 118),(R u118 Z1969 118)⟩,Z2891,Z4156⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4900,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1375,Z6140,Z1375,Z1375⟩,⟨(R u48 Z2249 48),(R Z7435 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u118 Z3189 118)⟩,⟨⟨Z386,Z5203,Z386,Z386⟩,⟨(R u96 Z1599 96),(R Z6495 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2430 112),(R (R Z7716 u89 89) u105 105),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3508⟩,⟨⟨(R Z718 u74 74),Z5561,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1822,(R (R Z6752 u74 74) u85 85),Z1822,Z1822⟩,(R u113 Z2718 113),Z3793⟩,⟨⟨Z1040,Z5826,Z1040,Z1040⟩,⟨Z2016,(R Z7124 u89 89),Z2016,Z2016⟩,(R Z2970 u50 50),Z4288⟩⟩,⟨⟨⟨Z276,Z4924,Z276,Z276⟩,⟨(R u96 Z1444 96),(R Z6196 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2295,(R Z7579 u89 89),Z2295,Z2295⟩,Z3252⟩,⟨⟨Z475,Z5298,Z475,Z475⟩,⟨(R u32 Z1637 32),Z6556,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2471 48),Z7770,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3615⟩,⟨⟨(R u75 Z768 75),Z5658,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1867,(R Z6856 u105 105),Z1867,Z1867⟩,Z2795,Z3859⟩,⟨⟨Z1160,Z5865,Z1160,Z1160⟩,⟨(R u48 Z2045 48),(R Z7152 u105 105),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3032,Z4604⟩⟩,⟨⟨⟨Z300,Z5057,Z300,Z300⟩,⟨Z1486,Z6313,Z1486,Z1486⟩,⟨Z2345,(R Z7651 u85 85),Z2345,Z2345⟩,Z3326⟩,⟨⟨(R u9 Z619 9),Z5374,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1655 96),Z6620,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u49 Z2499 49),(R Z7830 u105 105),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3652⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z5727,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z1923,(R Z6960 u89 89),Z1923,Z1923⟩,(R Z2835 u115 115),Z3882⟩,⟨⟨(R Z1198 u85 85),Z5996,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2089,(R Z7219 u74 74),Z2089,Z2089⟩,Z3077,Z4735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4743,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1210 32),Z6022,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2144,(R (R (R Z7231 u74 74) u85 85) u105 105),Z2144,Z2144⟩,Z3100⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5065,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1515 u89 89),Z6328,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2351 48),(R Z7666 u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3337⟩,⟨⟨(R u9 Z630 9),Z5394,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6641 u105 105),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2645,Z3661⟩,⟨⟨Z941,Z5744,Z941,Z941⟩,⟨(R Z1945 u54 54),(R (R Z6985 u89 89) u105 105),(R Z1945 u54 54),(R Z1945 u54 54)⟩,Z2846,Z4012⟩⟩,⟨⟨⟨Z178,Z4778,Z178,Z178⟩,⟨Z1255,Z6088,Z1255,Z1255⟩,⟨Z2203,(R (R Z7274 u74 74) u105 105),Z2203,Z2203⟩,(R Z3153 u121 121)⟩,⟨⟨Z354,Z5164,Z354,Z354⟩,⟨(R u96 Z1559 96),(R (R Z6452 u85 85) u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2390 112),(R Z7702 u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3437⟩,⟨⟨(R Z669 u73 73),Z5531,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1770,(R Z6720 u89 89),Z1770,Z1770⟩,(R Z2680 u114 114),Z3759⟩,⟨⟨(R u82 Z1017 82),Z5784,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1990,(R Z7052 u74 74),Z1990,Z1990⟩,(R u49 Z2904 49),Z4184⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4906,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u75 Z1405 75),Z6160,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u48 Z2261 48),Z7452,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3207⟩,⟨⟨Z405,Z5216,Z405,Z405⟩,⟨(R u96 Z1604 96),(R (R Z6508 u89 89) u105 105),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2435 112),(R Z7730 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3519⟩,⟨⟨Z724,Z5580,Z724,Z724⟩,⟨Z1844,(R Z6823 u85 85),Z1844,Z1844⟩,(R u118 Z2770 118),Z3823⟩,⟨⟨Z1095,Z5832,Z1095,Z1095⟩,⟨Z2025,Z7129,Z2025,Z2025⟩,(R (R Z2993 u114 114) u121 121),Z4480⟩⟩,⟨⟨⟨Z284,Z4930,Z284,Z284⟩,⟨(R u96 Z1452 96),(R (R Z6206 u74 74) u105 105),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2313,(R Z7590 u105 105),Z2313,Z2313⟩,Z3262⟩,⟨⟨(R u75 Z557 75),Z5309,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1644 96),Z6580,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2476 112),Z7783,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3620⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5686,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1873,Z6870,Z1873,Z1873⟩,(R Z2810 u51 51),Z3866⟩,⟨⟨Z1173,Z5870,Z1173,Z1173⟩,⟨(R u112 Z2061 112),Z7159,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R Z3049 u115 115) u121 121),Z4656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4747,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z1219 32),Z6032,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2156,(R (R Z7240 u74 74) u89 89),Z2156,Z2156⟩,Z3105⟩,⟨⟨Z330,Z5070,Z330,Z330⟩,⟨Z1519,Z6348,Z1519,Z1519⟩,⟨(R u48 Z2361 48),(R Z7684 u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3359⟩,⟨⟨Z646,Z5410,Z646,Z646⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6652 u105 105),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R (R Z2649 u50 50) u51 51),Z3670⟩,⟨⟨Z967,Z5749,Z967,Z967⟩,⟨(R u118 Z1953 118),(R Z6991 u89 89),(R u118 Z1953 118),(R u118 Z1953 118)⟩,Z2865,Z4064⟩⟩,⟨⟨⟨Z182,Z4818,Z182,Z182⟩,⟨Z1307,(R Z6104 u74 74),Z1307,Z1307⟩,⟨(R u75 Z2225 75),(R Z7279 u74 74),(R u75 Z2225 75),(R u75 Z2225 75)⟩,(R Z3157 u121 121)⟩,⟨⟨Z375,Z5183,Z375,Z375⟩,⟨(R u32 Z1573 32),(R (R Z6468 u85 85) u105 105),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2406 48),(R Z7706 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3460⟩,⟨⟨Z680,Z5541,Z680,Z680⟩,⟨Z1796,Z6739,Z1796,Z1796⟩,(R u49 Z2694 49),Z3764⟩,⟨⟨Z1023,Z5797,Z1023,Z1023⟩,⟨Z1995,(R (R Z7111 u85 85) u105 105),Z1995,Z1995⟩,(R u49 Z2911 49),Z4212⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4912,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1420 32),(R Z6182 u74 74),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2275 112),Z7462,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3234⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z5253,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1608 96),(R Z6528 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2457 48),(R Z7741 u105 105),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3528⟩,⟨⟨Z748,Z5585,Z748,Z748⟩,⟨Z1848,(R (R Z6832 u89 89) u105 105),Z1848,Z1848⟩,(R u118 Z2780 118),Z3829⟩,⟨⟨(R u82 Z1133 82),Z5837,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z2029,Z7135,Z2029,Z2029⟩,Z2999,Z4536⟩⟩,⟨⟨⟨Z291,Z4935,Z291,Z291⟩,⟨Z1466,(R Z6221 u74 74),Z1466,Z1466⟩,⟨Z2318,(R (R Z7634 u85 85) u89 89),Z2318,Z2318⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5336,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1648 96),Z6600,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2480 112),Z7804,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3639⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5706,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1899,(R Z6902 u74 74),Z1899,Z1899⟩,Z2821,Z3875⟩,⟨⟨Z1191,Z5930,Z1191,Z1191⟩,⟨(R u112 Z2070 112),Z7171,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3055,Z4692⟩⟩⟩,⟨⟨⟨⟨Z141,Z4769,Z141,Z141⟩,⟨(R u96 Z1235 96),Z6052,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2179,(R (R Z7245 u74 74) u89 89),Z2179,Z2179⟩,Z3111⟩,⟨⟨Z340,Z5107,Z340,Z340⟩,⟨(R u32 Z1534 32),Z6416,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2375 112),(R Z7691 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3393⟩,⟨⟨Z653,Z5415,Z653,Z653⟩,⟨Z1749,Z6668,Z1749,Z1749⟩,Z2671,Z3683⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5764,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u118 Z1962 118),(R Z7043 u74 74),(R u118 Z1962 118),(R u118 Z1962 118)⟩,(R u118 Z2870 118),Z4120⟩⟩,⟨⟨⟨Z186,Z4863,Z186,Z186⟩,⟨(R u82 Z1351 82),Z6130,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2242,(R Z7416 u105 105),Z2242,Z2242⟩,Z3181⟩,⟨⟨Z380,Z5189,Z380,Z380⟩,⟨(R u32 Z1578 32),(R Z6488 u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2411 48),(R (R Z7712 u89 89) u105 105),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3501⟩,⟨⟨Z706,Z5550,Z706,Z706⟩,⟨(R (R Z1817 u67 67) u115 115),Z6744,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R u118 (R u113 Z2708 113) 118),Z3771⟩,⟨⟨(R u82 Z1029 82),Z5815,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z2004,(R Z7120 u89 89),Z2004,Z2004⟩,Z2959,Z4236⟩⟩,⟨⟨⟨Z262,Z4917,Z262,Z262⟩,⟨(R u32 Z1431 32),(R (R Z6190 u74 74) u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2285 112),(R (R Z7571 u85 85) u105 105),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3249⟩,⟨⟨(R u9 Z466 9),Z5280,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u32 Z1630 32),(R Z6541 u105 105),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2464 48),(R Z7751 u105 105),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3543⟩,⟨⟨(R u75 Z763 75),Z5631,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1860,Z6840,Z1860,Z1860⟩,(R u118 (R Z2785 u114 114) 118),Z3842⟩,⟨⟨(R u118 (R u82 Z1140 82) 118),Z5859,(R u118 (R u82 Z1140 82) 118),(R u118 (R u82 Z1140 82) 118)⟩,⟨(R u48 Z2039 48),(R Z7145 u105 105),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z3021 u51 51),Z4584⟩⟩,⟨⟨⟨Z297,Z5035,Z297,Z297⟩,⟨Z1483,(R Z6306 u89 89),Z1483,Z1483⟩,⟨Z2341,(R (R Z7642 u85 85) u89 89),Z2341,Z2341⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u75 Z600 75),Z5368,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1652 96),Z6613,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2484 112),(R Z7822 u105 105),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3645⟩,⟨⟨(R u82 Z923 82),Z5716,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1919,(R Z6916 u74 74),Z1919,Z1919⟩,Z2829,Z3879⟩,⟨⟨(R Z1195 u85 85),Z5980,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2076 112),(R (R Z7215 u74 74) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3073,Z4732⟩⟩⟩,⟨⟨⟨⟨Z161,Z4774,Z161,Z161⟩,⟨(R u96 Z1242 96),Z6062,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2187 u74 74) u105 105),(R (R Z7258 u74 74) u105 105),(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,Z3118⟩,⟨⟨(R Z348 u67 67),Z5147,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1548 96),Z6440,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2386 112),(R Z7697 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3399⟩,⟨⟨Z664,Z5484,Z664,Z664⟩,⟨(R Z1761 u114 114),Z6700,(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R (R Z2675 u114 114) u115 115),Z3733⟩,⟨⟨(R Z1010 u18 18),Z5775,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u118 Z1970 118),(R Z7047 u74 74),(R u118 Z1970 118),(R u118 Z1970 118)⟩,(R u49 Z2895 49),Z4160⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4902,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u75 Z1394 75),Z6145,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u48 Z2253 48),(R (R Z7437 u89 89) u105 105),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3190⟩,⟨⟨Z391,Z5211,Z391,Z391⟩,⟨(R u96 Z1600 96),(R Z6497 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2431 112),(R (R Z7717 u89 89) u105 105),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3509⟩,⟨⟨(R Z719 u74 74),Z5562,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1826,(R (R Z6753 u74 74) u89 89),Z1826,Z1826⟩,(R u113 Z2719 113),Z3794⟩,⟨⟨Z1044,Z5827,Z1044,Z1044⟩,⟨Z2020,(R Z7125 u89 89),Z2020,Z2020⟩,Z2984,Z4396⟩⟩,⟨⟨⟨Z277,Z4926,Z277,Z277⟩,⟨(R u96 Z1445 96),(R Z6197 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2306,(R Z7580 u89 89),Z2306,Z2306⟩,Z3253⟩,⟨⟨Z478,Z5303,Z478,Z478⟩,⟨(R u32 Z1638 32),Z6557,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2472 112),Z7775,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3616⟩,⟨⟨Z774,Z5661,Z774,Z774⟩,⟨Z1868,Z6857,Z1868,Z1868⟩,Z2796,Z3860⟩,⟨⟨Z1161,Z5866,Z1161,Z1161⟩,⟨(R u48 Z2047 48),(R Z7154 u105 105),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3035,Z4616⟩⟩,⟨⟨⟨Z308,Z5058,Z308,Z308⟩,⟨Z1502,Z6316,Z1502,Z1502⟩,⟨(R Z2346 u105 105),(R (R Z7660 u85 85) u105 105),(R Z2346 u105 105),(R Z2346 u105 105)⟩,Z3328⟩,⟨⟨Z621,Z5376,Z621,Z621⟩,⟨(R u96 Z1656 96),Z6624,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R Z7831 u105 105),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,Z3654⟩,⟨⟨(R (R u82 (R Z932 u81 81) 82) u114 114),Z5728,(R (R u82 (R Z932 u81 81) 82) u114 114),(R (R u82 (R Z932 u81 81) 82) u114 114)⟩,⟨Z1924,(R (R Z6971 u85 85) u89 89),Z1924,Z1924⟩,(R Z2836 u115 115),Z3884⟩,⟨⟨Z1199,Z6008,Z1199,Z1199⟩,⟨(R u9 Z2090 9),(R (R Z7220 u74 74) u105 105),(R u9 Z2090 9),(R u9 Z2090 9)⟩,Z3078,Z4736⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z4744,(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R u32 Z1215 32),Z6024,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2145,(R (R Z7232 u74 74) u85 85),Z2145,Z2145⟩,Z3101⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5067,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1516 u85 85),Z6336,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2352 48),(R (R Z7669 u85 85) u105 105),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3339⟩,⟨⟨(R u9 Z631 9),Z5396,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6644 u105 105),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2646,Z3663⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5745,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1946,(R Z6988 u89 89),Z1946,Z1946⟩,Z2847,Z4032⟩⟩,⟨⟨⟨Z179,Z4779,Z179,Z179⟩,⟨(R u9 Z1266 9),Z6092,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R Z2212 u11 11),(R (R Z7275 u74 74) u105 105),(R Z2212 u11 11),(R Z2212 u11 11)⟩,(R Z3154 u121 121)⟩,⟨⟨Z356,Z5171,Z356,Z356⟩,⟨(R u96 Z1560 96),(R Z6456 u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2402 48),(R Z7703 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3439⟩,⟨⟨(R Z670 u73 73),Z5534,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6731 u74 74),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2681,Z3760⟩,⟨⟨(R u82 Z1018 82),Z5785,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1991,(R Z7071 u89 89),Z1991,Z1991⟩,(R u49 Z2907 49),Z4188⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4907,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u75 Z1406 75),Z6168,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u112 Z2269 112),Z7453,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3222⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5217,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1605 96),(R Z6512 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2436 112),(R Z7731 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3521⟩,⟨⟨(R Z745 u11 11),Z5581,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨Z1845,(R Z6829 u89 89),Z1845,Z1845⟩,(R u118 Z2774 118),Z3824⟩,⟨⟨(R Z1116 u18 18),Z5833,(R Z1116 u18 18),(R Z1116 u18 18)⟩,⟨Z2026,(R Z7130 u105 105),Z2026,Z2026⟩,(R (R Z2994 u114 114) u121 121),Z4488⟩⟩,⟨⟨⟨Z287,Z4932,Z287,Z287⟩,⟨(R u96 Z1456 96),(R (R Z6208 u74 74) u105 105),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2314,(R Z7605 u105 105),Z2314,Z2314⟩,Z3264⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5312,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1645 96),Z6588,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2477 112),Z7796,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3632⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5692,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6890 u89 89),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R Z2813 u51 51),Z3868⟩,⟨⟨Z1180,Z5871,Z1180,Z1180⟩,⟨(R u112 Z2064 112),Z7161,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R (R Z3051 u115 115) u121 121),Z4668⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4749,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u32 Z1221 32),(R Z6036 u74 74),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2159,(R (R (R Z7241 u74 74) u89 89) u105 105),Z2159,Z2159⟩,Z3106⟩,⟨⟨Z334,Z5072,Z334,Z334⟩,⟨(R u32 Z1522 32),(R Z6402 u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2362 48),(R Z7686 u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3384⟩,⟨⟨Z647,Z5411,Z647,Z647⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6657,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R (R Z2650 u50 50) u51 51),Z3672⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5750,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u118 Z1956 118),(R Z7020 u105 105),(R u118 Z1956 118),(R u118 Z1956 118)⟩,(R Z2866 u54 54),Z4068⟩⟩,⟨⟨⟨Z183,Z4825,Z183,Z183⟩,⟨Z1317,Z6112,Z1317,Z1317⟩,⟨(R u75 Z2233 75),(R Z7280 u74 74),(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3164⟩,⟨⟨Z377,Z5184,Z377,Z377⟩,⟨(R u32 Z1574 32),(R Z6472 u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2407 48),(R Z7708 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3462⟩,⟨⟨Z695,Z5543,Z695,Z695⟩,⟨(R Z1813 u67 67),Z6740,(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R u49 Z2698 49),Z3765⟩,⟨⟨Z1025,Z5800,Z1025,Z1025⟩,⟨Z1996,(R Z7116 u85 85),Z1996,Z1996⟩,(R u49 Z2913 49),Z4216⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4913,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u32 Z1425 32),(R Z6184 u74 74),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2279 112),(R Z7473 u105 105),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3235⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5263,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨Z1624,(R Z6532 u89 89),Z1624,Z1624⟩,⟨(R u48 Z2460 48),Z7747,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3531⟩,⟨⟨(R Z749 u11 11),Z5586,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1850,(R Z6833 u89 89),Z1850,Z1850⟩,(R u118 (R Z2781 u114 114) 118),Z3830⟩,⟨⟨(R u118 (R u82 Z1134 82) 118),Z5849,(R u118 (R u82 Z1134 82) 118),(R u118 (R u82 Z1134 82) 118)⟩,⟨(R u48 Z2032 48),(R Z7138 u105 105),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3009,Z4556⟩⟩,⟨⟨⟨Z294,Z4971,Z294,Z294⟩,⟨Z1480,(R Z6224 u74 74),Z1480,Z1480⟩,⟨Z2330,(R (R Z7635 u85 85) u89 89),Z2330,Z2330⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z588 u11 11),Z5337,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1649 96),(R Z6601 u105 105),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2481 112),Z7807,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3641⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5707,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1901,(R (R Z6906 u74 74) u89 89),Z1901,Z1901⟩,Z2822,Z3876⟩,⟨⟨Z1192,Z5946,Z1192,Z1192⟩,⟨(R u112 Z2071 112),Z7172,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3056,Z4704⟩⟩⟩,⟨⟨⟨⟨Z158,Z4770,Z158,Z158⟩,⟨(R u96 Z1236 96),(R Z6054 u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2184 u74 74) u105 105),(R (R Z7246 u74 74) u89 89),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,Z3112⟩,⟨⟨Z341,Z5114,Z341,Z341⟩,⟨(R u32 Z1535 32),Z6420,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2376 112),(R Z7694 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3394⟩,⟨⟨Z658,Z5416,Z658,Z658⟩,⟨Z1751,Z6672,Z1751,Z1751⟩,Z2672,Z3684⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5765,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u118 Z1966 118),(R Z7044 u74 74),(R u118 Z1966 118),(R u118 Z1966 118)⟩,(R u118 Z2878 118),Z4124⟩⟩,⟨⟨⟨Z187,Z4875,Z187,Z187⟩,⟨(R (R Z1356 u74 74) u89 89),Z6132,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2243 48),Z7422,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R Z3182 u54 54)⟩,⟨⟨Z382,Z5191,Z382,Z382⟩,⟨(R u32 Z1580 32),(R Z6492 u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2428 112),(R (R Z7714 u89 89) u105 105),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3505⟩,⟨⟨Z707,Z5555,Z707,Z707⟩,⟨Z1818,Z6746,Z1818,Z1818⟩,(R u118 (R u113 Z2712 113) 118),Z3773⟩,⟨⟨(R u82 Z1030 82),Z5816,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z2009,(R (R Z7121 u89 89) u105 105),Z2009,Z2009⟩,Z2962,Z4248⟩⟩,⟨⟨⟨Z263,Z4922,Z263,Z263⟩,⟨(R u32 Z1432 32),(R (R Z6192 u74 74) u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2286 112),(R Z7572 u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3250⟩,⟨⟨Z471,Z5287,Z471,Z471⟩,⟨(R u32 Z1634 32),(R Z6544 u105 105),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2467 48),(R Z7753 u105 105),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3564⟩,⟨⟨Z764,Z5649,Z764,Z764⟩,⟨Z1865,(R Z6841 u105 105),Z1865,Z1865⟩,(R u118 (R Z2786 u114 114) 118),Z3854⟩,⟨⟨Z1148,Z5862,Z1148,Z1148⟩,⟨(R u48 Z2041 48),Z7146,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z3025 u51 51),Z4588⟩⟩,⟨⟨⟨Z298,Z5053,Z298,Z298⟩,⟨Z1484,(R Z6308 u89 89),Z1484,Z1484⟩,⟨(R Z2342 u105 105),(R Z7644 u85 85),(R Z2342 u105 105),(R Z2342 u105 105)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z617 u74 74),Z5371,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1653 96),Z6616,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2485 112),(R Z7827 u105 105),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3649⟩,⟨⟨(R u82 Z926 82),Z5720,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1920,(R Z6939 u105 105),Z1920,Z1920⟩,Z2833,Z3880⟩,⟨⟨(R Z1196 u85 85),(R Z5984 u85 85),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2084,(R (R Z7216 u74 74) u89 89),Z2084,Z2084⟩,Z3074,Z4733⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4775,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1244 96),Z6064,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2188 u74 74),(R (R Z7265 u74 74) u105 105),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3121⟩,⟨⟨(R Z349 u67 67),Z5158,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1556 96),Z6448,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2387 112),(R (R Z7698 u89 89) u105 105),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3433⟩,⟨⟨(R Z665 u73 73),Z5487,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R Z1762 u114 114),Z6708,(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R (R Z2676 u114 114) u115 115),Z3739⟩,⟨⟨Z1014,Z5776,Z1014,Z1014⟩,⟨Z1972,(R Z7049 u74 74),Z1972,Z1972⟩,(R u49 Z2898 49),Z4164⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4903,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1395,Z6148,Z1395,Z1395⟩,⟨(R u48 Z2255 48),(R Z7443 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3191⟩,⟨⟨Z392,Z5212,Z392,Z392⟩,⟨(R u96 Z1601 96),(R Z6501 u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2432 112),(R Z7720 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3510⟩,⟨⟨(R Z720 u74 74),Z5563,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1828,(R Z6755 u74 74),Z1828,Z1828⟩,(R u113 Z2724 113),Z3799⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5828,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z2022,(R Z7126 u89 89),Z2022,Z2022⟩,Z2985,Z4432⟩⟩,⟨⟨⟨Z281,Z4927,Z281,Z281⟩,⟨(R u96 Z1446 96),(R Z6200 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2309,(R (R Z7581 u89 89) u105 105),Z2309,Z2309⟩,Z3255⟩,⟨⟨(R u75 Z544 75),Z5304,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1639 32),Z6568,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2473 112),(R Z7778 u105 105),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3617⟩,⟨⟨Z777,Z5662,Z777,Z777⟩,⟨Z1869,(R Z6863 u105 105),Z1869,Z1869⟩,Z2797,Z3861⟩,⟨⟨Z1163,Z5867,Z1163,Z1163⟩,⟨(R u48 Z2048 48),(R Z7155 u105 105),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R Z3046 u115 115) u121 121),Z4620⟩⟩,⟨⟨⟨Z309,Z5059,Z309,Z309⟩,⟨Z1508,Z6317,Z1508,Z1508⟩,⟨(R Z2347 u105 105),(R Z7661 u85 85),(R Z2347 u105 105),(R Z2347 u105 105)⟩,Z3331⟩,⟨⟨Z622,Z5381,Z622,Z622⟩,⟨(R u96 Z1657 96),Z6628,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2516 113),(R Z7832 u105 105),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3656⟩,⟨⟨(R (R u82 (R Z933 u81 81) 82) u114 114),Z5730,(R (R u82 (R Z933 u81 81) 82) u114 114),(R (R u82 (R Z933 u81 81) 82) u114 114)⟩,⟨Z1928,(R (R Z6975 u85 85) u105 105),Z1928,Z1928⟩,(R Z2838 u115 115),Z3886⟩,⟨⟨(R Z1200 u85 85),Z6014,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2095,(R Z7223 u74 74),Z2095,Z2095⟩,Z3080,Z4737⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22018 ok22018)
