import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s29928 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3375485) (lf 9224263834251578359834) (lf 2113540)) (node (lf 61026049777679) (lf 7822257249148155150376) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609439695047) (lf 141296774578190) (lf 122609439695047) (lf 122609439695047)) (node (lf 1144045712696787118) (lf 93468823470106) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 936836693155233928) (lf 6346382606463792283672) (lf 1062940779310055462) (lf 936836693155233928)) (node (lf 1515577) (lf 7896107279136445759534) (lf 1515577) (lf 1515577)) (node (lf 990910679573102740) (lf 1157536166317735978) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 140204578791643) (lf 137454523727976) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 10478164982626875818004) (lf 7527091320773662916632) (lf 1044942873609175108) (lf 10478164982626875818004)) (node (lf 12819325111) (lf 8855419042361449857082) (lf 12819325111) (lf 12819325111)) (node (lf 1810525) (lf 137447141703713) (lf 1810525) (lf 1810525)) (node (lf 3326217) (lf 1044913186661007374) (lf 3326217) (lf 3326217))) (node (node (lf 57728185999397) (lf 7379454321087469649950) (lf 137447141720180) (lf 57728185999397)) (node (lf 57729259986953) (lf 9372063014101892137072) (lf 57729259986953) (lf 57729259986953)) (node (lf 1062977070777794724) (lf 9224254817156718952456) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3522881) (lf 7453232285785140805654) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1630375) (lf 6641512492847125954576) (lf 7453232293481722200100) (lf 1630375)) (node (lf 8781505959783715651726) (lf 9150512894450206359592) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436448841) (lf 945838393777602582) (lf 5436448841) (lf 5436448841)) (node (lf 974965) (lf 93469628776486) (lf 974965) (lf 974965))) (node (node (lf 116560313385109) (lf 7379409281792660979736) (lf 7453376411968333201450) (lf 116560313385109)) (node (lf 16711622825) (lf 8043744282121173909550) (lf 16711622825) (lf 16711622825)) (node (lf 8191327264458147414166) (lf 141300398456900) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792886373586534460) (lf 8707538820807587446798) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 7010483411371519295630) (lf 9371846792941266337816) (lf 8560235114981610897478) (lf 7010483411371519295630)) (node (lf 466977) (lf 9150566955237920948296) (lf 466977) (lf 466977)) (node (lf 14832803997) (lf 9127755784) (lf 14832803997) (lf 14832803997)) (node (lf 3473689) (lf 675621315885056020) (lf 3473689) (lf 3473689))) (node (node (lf 128105521160329) (lf 7896026205547059920926) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107132035209) (lf 9529729038) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020815994978472) (lf 8781596009781667708936) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3457353) (lf 7453367393773962166294) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13490135177) (lf 6420178585559972954128) (lf 909817292467552292) (lf 13490135177)) (node (lf 16174686381) (lf 9297942734051098345516) (lf 16174686381) (lf 16174686381)) (node (lf 1728595) (lf 141297579884570) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 108864805060676) (lf 8121147479) (lf 8121147479))) (node (node (lf 118209782210711) (lf 7527028270378879615000) (lf 8707809052178392956970) (lf 118209782210711)) (node (lf 138001260044443) (lf 9371864822732938641460) (lf 138001260044443) (lf 138001260044443)) (node (lf 14564368585) (lf 1157554860163170378) (lf 14564368585) (lf 14564368585)) (node (lf 9445881521099197104318) (lf 747675611388231694) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 24741763391493) (lf 9372080980121890029592) (lf 945866980341727306) (lf 24741763391493)) (node (lf 2105505) (lf 9372081008709192351820) (lf 2105505) (lf 2105505)) (node (lf 17114587351) (lf 7453160220494521352200) (lf 17114587351) (lf 17114587351)) (node (lf 3326245) (lf 9224137730163476873236) (lf 3326245) (lf 3326245))) (node (node (lf 129205167055019) (lf 9371900839435329765406) (lf 129205167055019) (lf 129205167055019)) (node (lf 1053962173398221003) (lf 13154656324) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 68727060930605) (lf 107761669537806) (lf 68727060930605) (lf 68727060930605)) (node (lf 3318163) (lf 945838393039405078) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13892722831) (lf 9371702673355143708688) (lf 765703203903062054) (lf 13892722831)) (node (lf 12416622741) (lf 8043744281021662281772) (lf 12416622741) (lf 12416622741)) (node (lf 48933972254741) (lf 1157518573862993958) (lf 48933972254741) (lf 48933972254741)) (node (lf 140754200232120) (lf 137452242026566) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 50031738724379) (lf 7379481339386699038744) (lf 7453376426261984362564) (lf 50031738724379)) (node (lf 12685058221) (lf 9372062982216054931510) (lf 12685058221) (lf 12685058221)) (node (lf 121510733439131) (lf 1157554862176436328) (lf 121510733439131) (lf 121510733439131)) (node (lf 3252619) (lf 882783600209592334) (lf 3252619) (lf 3252619))) (node (node (lf 1324087980348211239) (lf 9297915703657241051164) (lf 1062964968565866578) (lf 1324087980348211239)) (node (lf 125358554316997) (lf 9372081013107238862932) (lf 125358554316997) (lf 125358554316997)) (node (lf 1810649) (lf 7231889363602151653384) (lf 1810649) (lf 1810649)) (node (lf 3391789) (lf 1071938082960162836) (lf 3391789) (lf 3391789))) (node (node (lf 103915460059301) (lf 6715425583125804515368) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854109071898132676) (lf 1319030) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007367613317292) (lf 111060607123476) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3309935) (lf 747682208323780634) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 2483200005) (lf 3473789) (lf 945840592062660634) (lf 2483200005)) (node (lf 131403519221927) (lf 7600959370658021179432) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405532717199) (lf 725164212334313492) (lf 131405532717199) (lf 131405532717199)) (node (lf 111225898279995991730552880) (lf 129752707727386) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1220629) (lf 7600761203478323494936) (lf 1071947978699030566) (lf 1220629)) (node (lf 3825639465) (lf 9298059828740921819182) (lf 3825639465) (lf 3825639465)) (node (lf 65426781003847) (lf 1157554858015686698) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144052860663447738) (lf 15972860014) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 103914386186389) (lf 8043600154838469885976) (lf 1071964471373447236) (lf 103914386186389)) (node (lf 12819292335) (lf 9298077857433082495048) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 81372987424776) (lf 6241820749) (lf 6241820749)) (node (lf 3440913) (lf 1062927585304739854) (lf 3440913) (lf 3440913))) (node (node (lf 89464347826477860678565896) (lf 9150341752166807830558) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 99135754527527676485861384) (lf 17248092168) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129453998121) (lf 8781541966586139164680) (lf 62129453998121) (lf 62129453998121)) (node (lf 3227973) (lf 9224119716864478986262) (lf 3227973) (lf 3227973)))) (node (node (node (lf 22541129293829) (lf 7822104113566684741648) (lf 9224119724561060380708) (lf 22541129293829)) (node (lf 7583703087) (lf 9371909852132142661672) (lf 7583703087) (lf 7583703087)) (node (lf 5436416017) (lf 1157552657650221078) (lf 5436416017) (lf 5436416017)) (node (lf 974931) (lf 11141021734) (lf 974931) (lf 974931))) (node (node (lf 47830836387863) (lf 7895918115857467949080) (lf 8781541985277836836906) (lf 47830836387863)) (node (lf 11585104751533025091610) (lf 8855419035764380090414) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973401685) (lf 945864778902454305) (lf 5973401685) (lf 5973401685)) (node (lf 1153060609606779068) (lf 8781343811501069385742) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 8191210140627843072142) (lf 7896134288639582126104) (lf 945864781318471750) (lf 8191210140627843072142)) (node (lf 1564857) (lf 9372081006510169096264) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 6272532570977943535624) (lf 1826911) (lf 1826911)) (node (lf 3293467) (lf 693635714394570772) (lf 3293467) (lf 3293467))) (node (node (lf 8560118005452542083208) (lf 7600959365160463040542) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262138234951729288) (lf 17248190484) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846266603) (lf 1044909888260341768) (lf 16846266603) (lf 16846266603)) (node (lf 3244363) (lf 882787998256103446) (lf 3244363) (lf 3244363)))) (node (node (node (lf 110512261177481) (lf 7526983229984559317008) (lf 945846089620799524) (lf 110512261177481)) (node (lf 12550856885) (lf 7527172396562072010796) (lf 12550856885) (lf 12550856885)) (node (lf 6107619411) (lf 1157518573728776228) (lf 6107619411) (lf 6107619411)) (node (lf 66528440148023) (lf 129755526299716) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 84628054252200188107210772) (lf 8043537104443686584344) (lf 8781695107665167712298) (lf 84628054252200188107210772)) (node (lf 4094124077) (lf 7822320307239519846454) (lf 4094124077) (lf 4094124077)) (node (lf 14564270233) (lf 111059332415562) (lf 14564270233) (lf 14564270233)) (node (lf 1056893) (lf 7453250295785603809294) (lf 1056893) (lf 1056893))) (node (node (lf 1315079681179164676) (lf 7600770212876601507868) (lf 8781713139655863271498) (lf 1315079681179164676)) (node (lf 1459212463857270853) (lf 9298122896727891165262) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587295) (lf 675614718815289352) (lf 17114587295) (lf 17114587295)) (node (lf 3260711) (lf 882786898744475668) (lf 3260711) (lf 3260711))) (node (node (lf 128655344107691) (lf 6420241649148895789096) (lf 128655344107691) (lf 128655344107691)) (node (lf 128657491869899) (lf 13288611910) (lf 128657491869899) (lf 128657491869899)) (node (lf 132507057873101) (lf 127552879132686) (lf 132507057873101) (lf 132507057873101)) (node (lf 3473761) (lf 8781713111068560949270) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11745353871) (lf 7600842263873569800208) (lf 7748515307749944885286) (lf 11745353871)) (node (lf 846777897163456660) (lf 9371909854331165917228) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 102762974726248130400632852) (lf 1157540564095877158) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523849851) (lf 130855440597066) (lf 8523849851) (lf 8523849851))) (node (node (lf 102815008792731) (lf 7895990173451506008088) (lf 891820486278299716) (lf 102815008792731)) (node (lf 16980091053) (lf 8043681238323460374586) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356819) (lf 1157562558757945448) (lf 138003676356819) (lf 138003676356819)) (node (lf 3318163) (lf 891790799464349710) (lf 3318163) (lf 3318163))) (node (node (lf 100617059377319) (lf 7379517370382741323804) (lf 9224444021117626990696) (lf 100617059377319)) (node (lf 179226167279687) (lf 9371927891819419615318) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105561) (lf 8560054936911655288840) (lf 2105561) (lf 2105561)) (node (lf 3391797) (lf 1125981278891327508) (lf 3391797) (lf 3391797))) (node (node (lf 8707709976289488486564) (lf 7896017203845363302440) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695823) (lf 738668406630522894) (lf 1695823) (lf 1695823)) (node (lf 62129856700463) (lf 9933062164) (lf 62129856700463) (lf 62129856700463)) (node (lf 3457393) (lf 8781415875692177211418) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1237129) (lf 3441023) (lf 9224434971037418749978) (lf 1237129)) (node (lf 131403384971431) (lf 9150485872852442087464) (lf 131403384971431) (lf 131403384971431)) (node (lf 8191291231262545068174) (lf 945837291111456788) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192074449) (lf 107763145932836) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 46732801155093) (lf 9297861658262689251352) (lf 7305793452179133595690) (lf 46732801155093)) (node (lf 12416639157) (lf 9298077843139431333934) (lf 12416639157) (lf 12416639157)) (node (lf 65426780905495) (lf 141298653642794) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144052309766652090) (lf 16778215540) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 8117414157133615939732) (lf 7379535382582227583000) (lf 1126007667170394180) (lf 8117414157133615939732)) (node (lf 17114325167) (lf 9371873840927309676616) (lf 17114325167) (lf 17114325167)) (node (lf 6241755165) (lf 93467615510536) (lf 6241755165) (lf 6241755165)) (node (lf 3277077) (lf 9224443971639603740686) (lf 3277077) (lf 3277077))) (node (node (lf 128104447402149) (lf 7822194193255813709854) (lf 128104447402149) (lf 128104447402149)) (node (lf 110514274869385) (lf 1157516372826439688) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388489) (lf 7748542312855034740744) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211591) (lf 7748398205363540017174) (lf 3211591) (lf 3211591)))) (node (node (node (lf 40134926016521) (lf 9297843639466133225488) (lf 8781415881189735350308) (lf 40134926016521)) (node (lf 7583703081) (lf 9150666016837537234984) (lf 7583703081) (lf 7583703081)) (node (lf 16174948559) (lf 1157562553255018518) (lf 16174948559) (lf 16174948559)) (node (lf 8389566549) (lf 108863060230186) (lf 8389566549) (lf 8389566549))) (node (node (lf 1252047977422454807) (lf 9297870665461944008728) (lf 7748542331546732412970) (lf 1252047977422454807)) (node (lf 16845873339) (lf 9372026949020989390894) (lf 16845873339) (lf 16845873339)) (node (lf 8120901717) (lf 1157554859894734918) (lf 8120901717) (lf 8120901717)) (node (lf 115457138711704186634616894) (lf 7231862345302922264590) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 270361) (lf 9298086838244058185752) (lf 1062958371630317638) (lf 270361)) (node (lf 1548473) (lf 9371900864724097204300) (lf 1548473) (lf 1548473)) (node (lf 6376054815) (lf 639585921796259848) (lf 6376054815) (lf 6376054815)) (node (lf 3473693) (lf 747678909788897300) (lf 3473693) (lf 3473693))) (node (node (lf 32438747504683) (lf 9150485867354883948574) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033081294923) (lf 11006148641) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943819) (lf 1062924286769856520) (lf 16040943819) (lf 16040943819)) (node (lf 3391821) (lf 891795197510860822) (lf 3391821) (lf 3391821)))) (node (node (node (lf 25840603766799) (lf 8043492064049366286352) (lf 9224443983734231646244) (lf 25840603766799)) (node (lf 1482805) (lf 7600977387255553949740) (lf 1482805) (lf 1482805)) (node (lf 14363033811) (lf 1157536165915082788) (lf 14363033811) (lf 14363033811)) (node (lf 69826975031351) (lf 137452107808836) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 101715094446217) (lf 9371702677753190219800) (lf 8781713122063677227050) (lf 101715094446217)) (node (lf 8389107765) (lf 9150485880549023481910) (lf 8389107765) (lf 8389107765)) (node (lf 52232909840411) (lf 1044950569250865185) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105597) (lf 765690009763528718) (lf 2105597) (lf 2105597))) (node (node (lf 125906229469349) (lf 6346436651858344083484) (lf 1071967769774112842) (lf 125906229469349)) (node (lf 117111747322053) (lf 9298140911126400680014) (lf 117111747322053) (lf 117111747322053)) (node (lf 761889) (lf 6272631650169745866760) (lf 761889) (lf 761889)) (node (lf 3424553) (lf 909808496374530068) (lf 3424553) (lf 3424553))) (node (node (lf 33538124898341) (lf 6641611585233067819048) (lf 33538124898341) (lf 33538124898341)) (node (lf 12249052440094493458500) (lf 17248878696) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 132507057627309) (lf 9530425358) (lf 132507057627309) (lf 132507057627309)) (node (lf 3178857) (lf 1071939182606008342) (lf 3178857) (lf 3178857)))) (node (node (node (lf 927837191354318991) (lf 7600959357463881646096) (lf 882796794349125670) (lf 927837191354318991)) (node (lf 34638307581975) (lf 9372080991117006307372) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307530389) (lf 91267250044961) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389615675) (lf 127557442535506) (lf 8389615675) (lf 8389615675))) (node (node (lf 119857371906203) (lf 9297942723055982067736) (lf 8781560013969997512772) (lf 119857371906203)) (node (lf 4228341807) (lf 8043708259921224646714) (lf 4228341807) (lf 4228341807)) (node (lf 138003407855819) (lf 141303082827884) (lf 138003407855819) (lf 138003407855819)) (node (lf 3449251) (lf 8707773007988211138574) (lf 3449251) (lf 3449251))) (node (node (lf 100067236446375) (lf 9371846795140289593372) (lf 1071986461606002796) (lf 100067236446375)) (node (lf 14430052551) (lf 9298276023513268551766) (lf 14430052551) (lf 14430052551)) (node (lf 1925349) (lf 765686711362863112) (lf 1925349) (lf 1925349)) (node (lf 3506491) (lf 9224065673668950442006) (lf 3506491) (lf 3506491))) (node (node (lf 1062952877965025444) (lf 7379517376979811090472) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 61028197556239) (lf 882783596853862414) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203907735727) (lf 111060741341206) (lf 140203907735727) (lf 140203907735727)) (node (lf 3252619) (lf 7305793443383040573466) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1368207) (lf 5829855753602429288464) (lf 84670315135002) (lf 1368207)) (node (lf 131404458745999) (lf 9298077839840896450600) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092016033906830) (lf 141297177247764) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057856689) (lf 129753378816036) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 117110136316053) (lf 6420178589958019465240) (lf 8781532978078582079530) (lf 117110136316053)) (node (lf 12416622761) (lf 8855364992568851546158) (lf 12416622761) (lf 12416622761)) (node (lf 122609976631495) (lf 945863679390810145) (lf 122609976631495) (lf 122609976631495)) (node (lf 68727731888189) (lf 666610818095415310) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 34636696838159) (lf 7822320290746845429784) (lf 8781560015069509140550) (lf 34636696838159)) (node (lf 516129) (lf 9150548940839411433544) (lf 516129) (lf 516129)) (node (lf 16980353243) (lf 115457848393736) (lf 16980353243) (lf 16980353243)) (node (lf 3293463) (lf 6272568606372032331796) (lf 3293463) (lf 3293463))) (node (node (lf 128104984289445) (lf 9150368773764572102686) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912455598217) (lf 1157552656710696968) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835670185) (lf 909801899304763400) (lf 136904835670185) (lf 136904835670185)) (node (lf 3342663) (lf 765694407810039830) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10268844169) (lf 7600761199080276983824) (lf 882795694703280164) (lf 10268844169)) (node (lf 11879702673) (lf 9372080988917983051816) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 1157536165243994138) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867061) (lf 130853293113386) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12282175639) (lf 6641584554839210524696) (lf 909820591002435626) (lf 12282175639)) (node (lf 16845889723) (lf 7822320306140008218676) (lf 16845889723) (lf 16845889723)) (node (lf 14564384981) (lf 1126008766681628705) (lf 14564384981) (lf 14564384981)) (node (lf 140204578824383) (lf 7231871352502177021966) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1319065) (lf 9150548914451132366872) (lf 1126008766682005574) (lf 1319065)) (node (lf 1515681) (lf 9298239989218691383372) (lf 1515681) (lf 1515681)) (node (lf 14967070927) (lf 7748299118475156291592) (lf 14967070927) (lf 14967070927)) (node (lf 3473695) (lf 7748398204264028389396) (lf 3473695) (lf 3473695))) (node (node (lf 163831125229611) (lf 8043708244528061857822) (lf 163831125229611) (lf 163831125229611)) (node (lf 181425459003467) (lf 17248337958) (lf 181425459003467) (lf 181425459003467)) (node (lf 15772246187) (lf 81373390077966) (lf 15772246187) (lf 15772246187)) (node (lf 3391829) (lf 8781559988681230073878) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1215997190170869775) (lf 6346436645261274316816) (lf 7231889380094826070054) (lf 1215997190170869775)) (node (lf 11363716799950966136868) (lf 7896134299634698403884) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 64327135158341) (lf 141298250989604) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955258445145505848) (lf 129755660517446) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7969822190145161576584) (lf 7895981166252251250712) (lf 9224443987032766529578) (lf 7969822190145161576584)) (node (lf 12685107381) (lf 8855401025763917086774) (lf 12685107381) (lf 12685107381)) (node (lf 67626072629275) (lf 115456506216481) (lf 67626072629275) (lf 67626072629275)) (node (lf 3187075) (lf 7453367389375915655182) (lf 3187075) (lf 3187075))) (node (node (lf 125356406538405) (lf 7379454319987958022172) (lf 1126010965705261130) (lf 125356406538405)) (node (lf 1026937276964864197) (lf 9372026966613175435342) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1827037) (lf 7748380183268449107976) (lf 1827037) (lf 1827037)) (node (lf 3244331) (lf 8781596016378737475604) (lf 3244331) (lf 3244331))) (node (node (lf 90673421238059478307651620) (lf 8855220874082240544808) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121509793849541) (lf 17248927854) (lf 121509793849541) (lf 121509793849541)) (node (lf 9298240007368016167116) (lf 91269397528596) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3178861) (lf 7231862351899992031258) (lf 3178861) (lf 3178861)))) (node (node (node (lf 82209907429036952849072136) (lf 9372062961325334003728) (lf 909818392113397798) (lf 82209907429036952849072136)) (node (lf 12416639127) (lf 9150404811357684154414) (lf 12416639127) (lf 12416639127)) (node (lf 119311307415701) (lf 141298385207334) (lf 119311307415701) (lf 119311307415701)) (node (lf 69827243499579) (lf 14093828178) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1286173) (lf 7600869289869380583448) (lf 8560235113882099269700) (lf 1286173)) (node (lf 4228309023) (lf 8043744288718243676218) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956933029675210) (lf 141303217045614) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3383707) (lf 9224281842053018107918) (lf 3383707) (lf 3383707))) (node (node (lf 22542605918217) (lf 6420223629252828135454) (lf 1126029657402949740) (lf 22542605918217)) (node (lf 44535120453701) (lf 9298239996915272777818) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241445) (lf 8707745983091911983112) (lf 15638241445) (lf 15638241445)) (node (lf 3408193) (lf 8781388851895389683734) (lf 3408193) (lf 3408193))) (node (node (lf 34637770743823) (lf 8043600163634562908200) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405666967755) (lf 1157536164438687758) (lf 131405666967755) (lf 131405666967755)) (node (lf 1144046262788374734) (lf 10067279894) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3449251) (lf 9224254827052323602458) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 1409359877) (lf 3391869) (lf 909811794909413402) (lf 1409359877)) (node (lf 97318524510375) (lf 7896044225443127574568) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405532717255) (lf 141296774594574) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974385) (lf 107762474844186) (lf 1974385) (lf 1974385))) (node (node (lf 936845490254913678) (lf 6420169582758764707864) (lf 1062940779444273190) (lf 936845490254913678)) (node (lf 3825655861) (lf 8043681231726390607918) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 945849385739436065) (lf 1761367) (lf 1761367)) (node (lf 140204578660539) (lf 130857722298476) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 85837127663781805736280084) (lf 7600878297068635340824) (lf 9224416979728653418564) (lf 85837127663781805736280084)) (node (lf 12819325103) (lf 9372026955618059157562) (lf 12819325103) (lf 12819325103)) (node (lf 6241869909) (lf 141304022384756) (lf 6241869909) (lf 6241869909)) (node (lf 3211535) (lf 1044913186795225102) (lf 3211535) (lf 3211535))) (node (node (lf 57727112224777) (lf 7527028273677414498334) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745221) (lf 9372081028500401651824) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 7453376393276635529224) (lf 1908841) (lf 1908841)) (node (lf 3547567) (lf 8560036930209727168534) (lf 3547567) (lf 3547567)))) (node (node (node (lf 891803995751956616) (lf 6862873421732043227152) (lf 8707610890496253411364) (lf 891803995751956616)) (node (lf 8781505959783715618958) (lf 8855392010868080934952) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7583965261) (lf 1157540563022135318) (lf 7583965261) (lf 7583965261)) (node (lf 1007733) (lf 107763280150566) (lf 1007733) (lf 1007733))) (node (node (lf 116560313417877) (lf 7526983234382605828120) (lf 7748524317148222898218) (lf 116560313417877)) (node (lf 16711622809) (lf 8855401021365870575662) (lf 16711622809) (lf 16711622809)) (node (lf 999917878962176150) (lf 141300398473284) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 139105067180221) (lf 675618017215954958) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8191075032088930599054) (lf 7600977376260437671960) (lf 8707809067571555745862) (lf 8191075032088930599054)) (node (lf 401441) (lf 9298239987019668127816) (lf 401441) (lf 401441)) (node (lf 16980353229) (lf 9127772168) (lf 16980353229) (lf 16980353229)) (node (lf 3195163) (lf 6051225691885624573972) (lf 3195163) (lf 3195163))) (node (node (lf 6789194545579406164104) (lf 9150404802561591132190) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443769540) (lf 17248141326) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1117024664621220008) (lf 945830696323792904) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3490121) (lf 7748515298953851863062) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13490266249) (lf 6641539514444890226704) (lf 909817292601770020) (lf 13490266249)) (node (lf 11879653521) (lf 9371729710346070769708) (lf 11879653521) (lf 11879653521)) (node (lf 50033618231379) (lf 141297579900954) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147447) (lf 111063828348996) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429905047) (lf 7600815246673852039192) (lf 8781596028473365381162) (lf 14429905047)) (node (lf 9224227824150619963546) (lf 9150666023434607001652) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16711885013) (lf 1157555959674814538) (lf 16711885013) (lf 16711885013)) (node (lf 1153061708313116862) (lf 9224119712466432475150) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 29140078338053) (lf 6198817663272125448220) (lf 8781695125257353756746) (lf 29140078338053)) (node (lf 9445588753034933305504) (lf 8043744299713359953998) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038111) (lf 8559964864919107715080) (lf 14967038111) (lf 14967038111)) (node (lf 3162407) (lf 7453367392674450538516) (lf 3162407) (lf 3162407))) (node (node (lf 102266259734699) (lf 9372026940224896368670) (lf 102266259734699) (lf 102266259734699)) (node (lf 119860593524939) (lf 13154394180) (lf 119860593524939) (lf 119860593524939)) (node (lf 62129722466349) (lf 108861181181966) (lf 62129722466349) (lf 62129722466349)) (node (lf 3375457) (lf 1044917584707518486) (lf 3375457) (lf 3375457)))) (node (node (node (lf 96217938927759) (lf 7895981161854204739600) (lf 765703204037279782) (lf 96217938927759)) (node (lf 12685058213) (lf 8855401020266358947884) (lf 12685058213) (lf 12685058213)) (node (lf 64327672045637) (lf 882796790993436705) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153058409375531192) (lf 115462277578826) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 50031738740763) (lf 7527055291976643887128) (lf 8707755023276515573828) (lf 50031738740763)) (node (lf 12685058205) (lf 9372080996614564446262) (lf 12685058205) (lf 12685058205)) (node (lf 138003542139083) (lf 1157555961688080488) (lf 138003542139083) (lf 138003542139083)) (node (lf 3260675) (lf 9224254820455253835790) (lf 3260675) (lf 3260675))) (node (node (lf 161631296618535) (lf 9371702679952213475356) (lf 1062964968700084306) (lf 161631296618535)) (node (lf 1630279) (lf 8855419057754612645974) (lf 1630279) (lf 1630279)) (node (lf 1810641) (lf 7305676339897124077576) (lf 1810641) (lf 1810641)) (node (lf 3440941) (lf 1071938083094380564) (lf 3440941) (lf 3440941))) (node (node (lf 130303739125925) (lf 7379508369780556333096) (lf 130303739125925) (lf 130303739125925)) (node (lf 990906280989769924) (lf 2105462) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1957999) (lf 115458653700116) (lf 1957999) (lf 1957999)) (node (lf 3342703) (lf 747682208457998362) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 4630683653) (lf 3506557) (lf 1044919783864991770) (lf 4630683653)) (node (lf 131403519221903) (lf 7822320299542938452008) (lf 131403519221903) (lf 131403519221903)) (node (lf 131406606491847) (lf 1157509776561881108) (lf 131406606491847) (lf 131406606491847)) (node (lf 111225898279994892218925104) (lf 10335715354) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 15944596496389) (lf 8043483061248158040088) (lf 9224443984833743274022) (lf 15944596496389)) (node (lf 8120639541) (lf 7600977388355065577518) (lf 8120639541) (lf 8120639541)) (node (lf 47834326425623) (lf 1157555957527330858) (lf 47834326425623) (lf 47834326425623)) (node (lf 1144052860663316666) (lf 15972876398) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 121506572230805) (lf 9150404799263056248856) (lf 9224444001326417690692) (lf 121506572230805)) (node (lf 12819292319) (lf 9371864833728054919240) (lf 12819292319) (lf 12819292319)) (node (lf 8389369941) (lf 82472499068936) (lf 8389369941) (lf 8389369941)) (node (lf 3457297) (lf 9224434964440348983310) (lf 3457297) (lf 3457297))) (node (node (lf 97318121824421) (lf 9297915704756752678942) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912455614661) (lf 1157503178686709768) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500509225) (lf 891787500795248648) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293509) (lf 7231889371298733047830) (lf 3293509) (lf 3293509)))) (node (node (node (lf 40133315338245) (lf 7895891089861657165840) (lf 7453250307880231714852) (lf 40133315338245)) (node (lf 3288702993) (lf 8855419032465845207080) (lf 3288702993) (lf 3288702993)) (node (lf 7583965201) (lf 1157555956185153558) (lf 7583965201) (lf 7583965201)) (node (lf 1007699) (lf 11141038118) (lf 1007699) (lf 1007699))) (node (node (lf 47832447000599) (lf 8043492068447412797464) (lf 891806192492920874) (lf 47832447000599)) (node (lf 94905178124558541550600218) (lf 9371927869829187059758) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973401673) (lf 1157540566243360838) (lf 5973401673) (lf 5973401673)) (node (lf 9445872513899808129212) (lf 693632415725469710) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1318945) (lf 8043708241229526974488) (lf 1044943972986585158) (lf 1318945)) (node (lf 1564849) (lf 8855365009061525962828) (lf 1564849) (lf 1564849)) (node (lf 6376087639) (lf 7231763262812585050120) (lf 6376087639) (lf 6376087639)) (node (lf 3375389) (lf 738671710668357652) (lf 3375389) (lf 3375389))) (node (node (lf 8560118009301034123400) (lf 7822320294045380313118) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443769480) (lf 10066599958) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726091) (lf 9224416946743304585224) (lf 15906726091) (lf 15906726091)) (node (lf 3260747) (lf 7453376400973216923670) (lf 3260747) (lf 3260747)))) (node (node (node (lf 110512261243017) (lf 7600770206279531741200) (lf 1044925281288912932) (lf 110512261243017)) (node (lf 1491124) (lf 7822320301741961707564) (lf 1491124) (lf 1491124)) (node (lf 1522266157846528083) (lf 882795695575695396) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 8523800663) (lf 130855037943876) (lf 8523800663) (lf 8523800663))) (node (node (lf 84628054252200188107210760) (lf 8855193843688383250456) (lf 1044928579823796266) (lf 84628054252200188107210760)) (node (lf 4094124061) (lf 7896107283534492270646) (lf 4094124061) (lf 4094124061)) (node (lf 16711884953) (lf 141300801126474) (lf 16711884953) (lf 16711884953)) (node (lf 1056889) (lf 8560054940210190172174) (lf 1056889) (lf 1056889))) (node (node (lf 1315079681447600132) (lf 7895918118056491204636) (lf 1062960570519355466) (lf 1315079681447600132)) (node (lf 1459208065542299652) (lf 9371909873022863589454) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 778273) (lf 7231817306008113594376) (lf 778273) (lf 778273)) (node (lf 3309863) (lf 9224254823753788719124) (lf 3309863) (lf 3309863))) (node (node (lf 128655344124075) (lf 7822194198753371848744) (lf 128655344124075) (lf 128655344124075)) (node (lf 1679437) (lf 17248600134) (lf 1679437) (lf 1679437)) (node (lf 139104396091621) (lf 129751902421006) (lf 139104396091621) (lf 139104396091621)) (node (lf 3490145) (lf 1062931983217033238) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13892837519) (lf 9371756716550672252944) (lf 8707745999584586399782) (lf 13892837519)) (node (lf 1499191) (lf 9150666019036560490540) (lf 1499191) (lf 1499191)) (node (lf 102762974726246480931749908) (lf 1157552658723962918) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 69827377979483) (lf 13556940874) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 120407194837147) (lf 8043564126041450856472) (lf 9224263857341322543172) (lf 120407194837147)) (node (lf 16980091037) (lf 9150485882748046737466) (lf 16980091037) (lf 16980091037)) (node (lf 122610245066907) (lf 1157555961956515948) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326211) (lf 9224263827654508593166) (lf 3326211) (lf 3326211))) (node (node (lf 11745435815) (lf 7379535384781250838556) (lf 127551268618344) (lf 11745435815)) (node (lf 179226167328839) (lf 9150666042126304673878) (lf 179226167328839) (lf 179226167328839)) (node (lf 1777825) (lf 8707628889501600137224) (lf 1777825) (lf 1777825)) (node (lf 3424565) (lf 8781343815899115896854) (lf 3424565) (lf 3424565))) (node (node (lf 1062946280693907620) (lf 8043591156435308150824) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 44535523139599) (lf 1157515273717448718) (lf 44535523139599) (lf 44535523139599)) (node (lf 69826438094895) (lf 9933078548) (lf 69826438094895) (lf 69826438094895)) (node (lf 3482023) (lf 765696606833295386) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1368201) (lf 3473791) (lf 1071941381495046170) (lf 1368201)) (node (lf 131404458746027) (lf 9298059825442386935848) (lf 131404458746027) (lf 131404458746027)) (node (lf 8781587041621250719886) (lf 1157554856539291668) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507192074417) (lf 108862657576996) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10182981059645284720644) (lf 9371648634557661675544) (lf 7453367404769078444074) (lf 10182981059645284720644)) (node (lf 12416639145) (lf 9371864819434403758126) (lf 12416639145) (lf 12416639145)) (node (lf 103367511432038939215151126) (lf 1157562554597195818) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727732084845) (lf 16778215542) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 990895282853224602) (lf 7600896311467144855576) (lf 7748542346939895201862) (lf 990895282853224602)) (node (lf 17114325151) (lf 9150539933640156676168) (lf 17114325151) (lf 17114325151)) (node (lf 8389369885) (lf 107761266884616) (lf 8389369885) (lf 8389369885)) (node (lf 3211543) (lf 78073245368334) (lf 3211543) (lf 3211543))) (node (node (lf 97318121824393) (lf 7895981169550786134046) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107132035271) (lf 1157532865501102088) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108474212521) (lf 8560199052099731406856) (lf 128108474212521) (lf 128108474212521)) (node (lf 3227975) (lf 8560054944608236683286) (lf 3227975) (lf 3227975)))) (node (node (node (lf 40134926082057) (lf 9371630615761105649680) (lf 765702104525652004) (lf 40134926082057)) (node (lf 7583703057) (lf 9298239969427482083368) (lf 7583703057) (lf 7583703057)) (node (lf 14027448465) (lf 738675003700289562) (lf 14027448465) (lf 14027448465)) (node (lf 8389566517) (lf 111062083518506) (lf 8389566517) (lf 8389566517))) (node (node (lf 1252047979033116695) (lf 9371657641756916432920) (lf 8560199070791429079082) (lf 1252047979033116695)) (node (lf 103916399583387) (lf 9372062977818008420398) (lf 103916399583387) (lf 103916399583387)) (node (lf 8120901705) (lf 1157555959406379078) (lf 8120901705) (lf 8120901705)) (node (lf 115457138711704186097745982) (lf 7453223274187839537166) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 270353) (lf 9371873814539030609944) (lf 1071965570750857286) (lf 270353)) (node (lf 1548465) (lf 8855401037858544992332) (lf 1548465) (lf 1548465)) (node (lf 8523604047) (lf 5534689829625983565832) (lf 8523604047) (lf 8523604047)) (node (lf 3490077) (lf 747678909923115028) (lf 3490077) (lf 3490077))) (node (node (lf 1342104577880981547) (lf 9298059819944828796958) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1486237360290627659) (lf 11007172644) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16040943787) (lf 1071931485890396168) (lf 16040943787) (lf 16040943787)) (node (lf 3457357) (lf 9224263832052555104278) (lf 3457357) (lf 3457357)))) (node (node (node (lf 43432789811215) (lf 9150296708473952649232) (lf 90167873273892) (lf 43432789811215)) (node (lf 64325524299813) (lf 9150503889449974857772) (lf 64325524299813) (lf 64325524299813)) (node (lf 14631469267) (lf 1157552658589745188) (lf 14631469267) (lf 14631469267)) (node (lf 66528440393833) (lf 111063962566726) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6789122479188201341064) (lf 6420241640352802766872) (lf 1062942978467528746) (lf 6789122479188201341064)) (node (lf 4094009373) (lf 7896134305132256542774) (lf 4094009373) (lf 4094009373)) (node (lf 67626072694859) (lf 1157552661676752978) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105593) (lf 765690009897746446) (lf 2105593) (lf 2105593))) (node (node (lf 125906229502117) (lf 6420223628153316507676) (lf 1071967769908330570) (lf 125906229502117)) (node (lf 125907840344261) (lf 9371927887421373104206) (lf 125907840344261) (lf 125907840344261)) (node (lf 729121) (lf 7453223270889304653832) (lf 729121) (lf 729121)) (node (lf 3522857) (lf 909808496508747796) (lf 3522857) (lf 3522857))) (node (node (lf 59926403964965) (lf 7379481348182792060968) (lf 59926403964965) (lf 59926403964965)) (node (lf 12249124504285802504260) (lf 15838576673) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 139104127590605) (lf 82473304375316) (lf 139104127590605) (lf 139104127590605)) (node (lf 3211625) (lf 9224443976037650251798) (lf 3211625) (lf 3211625)))) (node (node (node (lf 26939175854089) (lf 9150485859658302554128) (lf 9224254833649393369126) (lf 26939175854089)) (node (lf 65425170161687) (lf 7379508373079091216430) (lf 65425170161687) (lf 65425170161687)) (node (lf 121510330785989) (lf 91268123099174) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727731871803) (lf 129756465823826) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 981886983952629915) (lf 9371729699350954491928) (lf 909834884653596740) (lf 981886983952629915)) (node (lf 4228341791) (lf 8855364999165921312826) (lf 4228341791) (lf 4228341791)) (node (lf 120410684874907) (lf 1126029657402867745) (lf 120410684874907) (lf 120410684874907)) (node (lf 3482023) (lf 8781559984283183562766) (lf 3482023) (lf 3482023))) (node (node (lf 1384489) (lf 9371864809538799108124) (lf 9224444023316650246252) (lf 1384489)) (node (lf 14430101703) (lf 9372062999808240975958) (lf 14430101703) (lf 14430101703)) (node (lf 1917156) (lf 7305793433487435923464) (lf 1917156) (lf 1917156)) (node (lf 3522875) (lf 6272631657866327261206) (lf 3522875) (lf 3522875))) (node (node (lf 1433647) (lf 7600878305864728363048) (lf 1433647) (lf 1433647)) (node (lf 52232104501263) (lf 882794047180668942) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507191861423) (lf 115458787917846) (lf 132507191861423) (lf 132507191861423)) (node (lf 3375481) (lf 8781532969282489057306) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1630351) (lf 6198790635077291409424) (lf 1125984577426194458) (lf 1630351)) (node (lf 7010555477762724118670) (lf 9371864816135868874792) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436465229) (lf 738672804677034006) (lf 5436465229) (lf 5436465229)) (node (lf 9445818464107209818288) (lf 11006804004) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 117110136348821) (lf 6641539518842936737816) (lf 882798993238163498) (lf 117110136348821)) (node (lf 12416622745) (lf 9150512897748741242926) (lf 12416622745) (lf 12416622745)) (node (lf 122609976631447) (lf 1157554859760517188) (lf 122609976631447) (lf 122609976631447)) (node (lf 68727329235005) (lf 6272568603073497448462) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 52228882882575) (lf 8043681219631762702360) (lf 909835984165224518) (lf 52228882882575)) (node (lf 499745) (lf 9298122893429356281928) (lf 499745) (lf 499745)) (node (lf 14832853149) (lf 127552476479496) (lf 14832853149) (lf 14832853149)) (node (lf 3326231) (lf 7231799298206673846292) (lf 3326231) (lf 3326231))) (node (node (lf 101716168319113) (lf 9371729702649489375262) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906181) (lf 1157555955245629448) (lf 128107668906181) (lf 128107668906181)) (node (lf 1117024664621449416) (lf 909801899438981128) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3375433) (lf 765694407944257558) (lf 3375433) (lf 3375433)))) (node (node (node (lf 11342585993) (lf 7895909104260166680592) (lf 882795694837497892) (lf 11342585993)) (node (lf 16174686383) (lf 7527055302971760164908) (lf 16174686383) (lf 16174686383)) (node (lf 16174948553) (lf 1157540563290570778) (lf 16174948553) (lf 16174948553)) (node (lf 66528305913909) (lf 11409457194) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429659287) (lf 6715371531134182948888) (lf 909820591136653354) (lf 14429659287)) (node (lf 12550758555) (lf 7896107282434980642868) (lf 12550758555) (lf 12550758555)) (node (lf 14564384969) (lf 1157562556476244038) (lf 14564384969) (lf 14564384969)) (node (lf 1153061709118554334) (lf 7453232281387094294542) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 1319057) (lf 9371909843336049639448) (lf 8707809069770579001418) (lf 1319057)) (node (lf 2105529) (lf 9372026965513663807564) (lf 2105529) (lf 2105529)) (node (lf 17114587355) (lf 666607519560531976) (lf 17114587355) (lf 17114587355)) (node (lf 3178789) (lf 8781415872393642328084) (lf 3178789) (lf 3178789))) (node (node (lf 102816082665643) (lf 9150512888952648220702) (lf 102816082665643) (lf 102816082665643)) (node (lf 181425459019851) (lf 11408850977) (lf 181425459019851) (lf 181425459019851)) (node (lf 9224444023324234301610) (lf 82472901722126) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424597) (lf 909809595886157846) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1216014783430656015) (lf 6420223621556246741008) (lf 7453250308979743342630) (lf 1216014783430656015)) (node (lf 11363716799950966136852) (lf 8855364991469339918380) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 46734814781461) (lf 1125990077601628196) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955257345633878072) (lf 130855172161606) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7969822190145161560200) (lf 6641611576436974796824) (lf 93466408157226) (lf 7969822190145161560200)) (node (lf 12685107373) (lf 9150548930943806783542) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357961242) (lf 141301337981010) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195139) (lf 8707745986390446866446) (lf 3195139) (lf 3195139))) (node (node (lf 125356406571173) (lf 7600815248872875294748) (lf 1126010965705277514) (lf 125356406571173)) (node (lf 116561924391109) (lf 9372062995410194464846) (lf 116561924391109) (lf 116561924391109)) (node (lf 1827033) (lf 747672312719130632) (lf 1827033) (lf 1827033)) (node (lf 3260715) (lf 945837293393559572) (lf 3260715) (lf 3260715))) (node (node (lf 11068532865974057410596) (lf 9150368779262130241576) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 130305886871749) (lf 950305) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368016167084) (lf 93468420816916) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3211631) (lf 7748371185964799000602) (lf 3211631) (lf 3211631)))) (node (node (node (lf 10035389090458612408328) (lf 9372080975723843518480) (lf 9224281855247157641254) (lf 10035389090458612408328)) (node (lf 12819292327) (lf 7527172397661583638574) (lf 12819292327) (lf 12819292327)) (node (lf 121510330671253) (lf 1157562554328760358) (lf 121510330671253) (lf 121510330671253)) (node (lf 8255135803) (lf 130857453863016) (lf 8255135803) (lf 8255135803))) (node (node (lf 33537051025429) (lf 7896017195049270280216) (lf 945863681672626244) (lf 33537051025429)) (node (lf 8523341879) (lf 9150548933142830039098) (lf 8523341879) (lf 8523341879)) (node (lf 8191345281055680184474) (lf 1126030756914511905) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3178761) (lf 945833994858676238) (lf 3178761) (lf 3178761))) (node (node (lf 57727112241189) (lf 6641584558137745408030) (lf 130849803501678) (lf 57727112241189)) (node (lf 48933166964805) (lf 9372026973210245202010) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676933) (lf 8781532959386884407304) (lf 15906676933) (lf 15906676933)) (node (lf 3440961) (lf 738672810045767702) (lf 3440961) (lf 3440961))) (node (node (lf 61027123585067) (lf 8855256902879259574312) (lf 61027123585067) (lf 61027123585067)) (node (lf 114912858300559) (lf 1157552657113350158) (lf 114912858300559) (lf 114912858300559)) (node (lf 1144046262788374702) (lf 10067296278) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3473785) (lf 8560181047596826542106) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 2483101701) (lf 3416479) (lf 909811795043631130) (lf 2483101701)) (node (lf 97318524510351) (lf 8043618178033072422952) (lf 97318524510351) (lf 97318524510351)) (node (lf 113813078204559) (lf 1125977980355747854) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856946281) (lf 108861986488346) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7674638256168252850312) (lf 6641530511643681980440) (lf 9224434977634488516646) (lf 7674638256168252850312)) (node (lf 3825655833) (lf 8855337970971087274030) (lf 3825655833) (lf 3825655833)) (node (lf 48934106587159) (lf 945849388893880362) (lf 48934106587159) (lf 48934106587159)) (node (lf 138004481663163) (lf 15838642284) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 10478164998020239958042) (lf 7822239225953552613400) (lf 1062957271984472132) (lf 10478164998020239958042)) (node (lf 12819325087) (lf 8855355999663247949896) (lf 12819325087) (lf 12819325087)) (node (lf 6241869901) (lf 141304022384758) (lf 6241869901) (lf 6241869901)) (node (lf 3244303) (lf 8781713106670514438158) (lf 3244303) (lf 3244303))) (node (node (lf 89462576903014139050622984) (lf 7822176178857304195102) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 57729259970569) (lf 9372081032898448162936) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 8560181037701221892104) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178821) (lf 747680009300525078) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122313) (lf 7526956208386795044880) (lf 747687705881919524) (lf 1122313)) (node (lf 8781505959233624260750) (lf 8855401018067335692328) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436448785) (lf 1044917583901630486) (lf 5436448785) (lf 5436448785)) (node (lf 958547) (lf 129753513033766) (lf 958547) (lf 958547))) (node (node (lf 1237015) (lf 7600770210677578252312) (lf 8560181056392919564330) (lf 1237015)) (node (lf 1531963) (lf 9150548926545760272430) (lf 1531963) (lf 1531963)) (node (lf 999917878962077846) (lf 1157562556342026308) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 1153060609606910172) (lf 675618017350172686) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 8191210140627843104918) (lf 9371864807339775852568) (lf 8781596043866528170054) (lf 8191210140627843104918)) (node (lf 96718788214909369626001440) (lf 9372026963314640552008) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832738461) (lf 137448081276936) (lf 14832738461) (lf 14832738461)) (node (lf 3244315) (lf 7231817312605183361044) (lf 3244315) (lf 3244315))) (node (node (lf 8560118009301034123428) (lf 7379535385880762466334) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7969930299079227113608) (lf 10805739540) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052578913616040) (lf 945830696458010632) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3162443) (lf 8707745990788493377558) (lf 3162443) (lf 3162443)))) (node (node (node (lf 92919001391241) (lf 6862900443329807499280) (lf 9224281854147646013476) (lf 92919001391241)) (node (lf 16174686377) (lf 7896026213243641315372) (lf 16174686377) (lf 16174686377)) (node (lf 5839167571) (lf 1157562553523453978) (lf 5839167571) (lf 5839167571)) (node (lf 69827109511255) (lf 115461874925636) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1253401) (lf 7822176175558769311768) (lf 945849388021465130) (lf 1253401)) (node (lf 1548349) (lf 9298239976024551850036) (lf 1548349) (lf 1548349)) (node (lf 14564368537) (lf 111058459639841) (lf 14564368537) (lf 14564368537)) (node (lf 2105473) (lf 7231889366900686536718) (lf 2105473) (lf 2105473))) (node (node (lf 1315079681447624741) (lf 6420178592157042720796) (lf 1044946172009840714) (lf 1315079681447624741)) (node (lf 1613893) (lf 8855401038958056620110) (lf 1613893) (lf 1613893)) (node (lf 17114587343) (lf 8707538817509052563464) (lf 17114587343) (lf 17114587343)) (node (lf 3211559) (lf 7748515297854340235284) (lf 3211559) (lf 3211559))) (node (node (lf 1053944579064430763) (lf 9372062969021915398174) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 128656686547147) (lf 17248583748) (lf 128656686547147) (lf 128656686547147)) (node (lf 68726792233005) (lf 111060204470286) (lf 68726792233005) (lf 68726792233005)) (node (lf 3408225) (lf 1044917584841736214) (lf 3408225) (lf 3408225)))) (node (node (node (lf 113810124972175) (lf 9371720687753653223440) (lf 9224137740059081523238) (lf 113810124972175)) (node (lf 12685058197) (lf 9150548925446248644652) (lf 12685058197) (lf 12685058197)) (node (lf 64327135043605) (lf 1157533967026012198) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153058409375531192) (lf 127556905664586) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1270046982769180699) (lf 7600842268271616311320) (lf 8781541999571487998020) (lf 1270046982769180699)) (node (lf 16980091061) (lf 7822320309438543102010) (lf 16980091061) (lf 16980091061)) (node (lf 121510733373595) (lf 141302814376040) (lf 121510733373595) (lf 121510733373595)) (node (lf 3285391) (lf 8707754993589701623822) (lf 3285391) (lf 3285391))) (node (node (lf 161631833489447) (lf 7379472334386467536924) (lf 1062977063193772136) (lf 161631833489447)) (node (lf 47834058006599) (lf 9150566962934502342742) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105565) (lf 7453250292487068925960) (lf 2105565) (lf 2105565)) (node (lf 3457325) (lf 81371780251668) (lf 3457325) (lf 3457325))) (node (node (lf 130304812884139) (lf 7600869298665473605672) (lf 130304812884139) (lf 130304812884139)) (node (lf 1062970472298815690) (lf 17249026170) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 69826572574799) (lf 127553281785876) (lf 69826572574799) (lf 69826572574799)) (node (lf 3375473) (lf 9224119719063502241818) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 4630814725) (lf 3359103) (lf 9224416956638909235226) (lf 4630814725)) (node (lf 105015105904807) (lf 7896107275837910876200) (lf 105015105904807) (lf 105015105904807)) (node (lf 122609439662223) (lf 882786895388745748) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507192107241) (lf 10335731738) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 29139004497941) (lf 8855139800492854706200) (lf 91267384901670) (lf 29139004497941)) (node (lf 8120639529) (lf 7896125293534955274286) (lf 8120639529) (lf 8120639529)) (node (lf 65426781003799) (lf 93466273333281) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372081034554964132026) (lf 137454926381166) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 846764701413228692) (lf 9297978751853001097240) (lf 107760059318340) (lf 846764701413228692)) (node (lf 17114325175) (lf 8855365006862502707272) (lf 17114325175) (lf 17114325175)) (node (lf 6241820701) (lf 90169080578056) (lf 6241820701) (lf 6241820701)) (node (lf 3490065) (lf 1071934784425279502) (lf 3490065) (lf 3490065))) (node (node (lf 101716168335525) (lf 7379472335485979164702) (lf 101716168335525) (lf 101716168335525)) (node (lf 119310502125765) (lf 1157507576733286408) (lf 119310502125765) (lf 119310502125765)) (node (lf 1621357445551554600) (lf 891787500929466376) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3342661) (lf 7305676347593705472022) (lf 3342661) (lf 3342661)))) (node (node (node (lf 22541666230281) (lf 8043465042451602014224) (lf 7748398213060121411620) (lf 22541666230281)) (node (lf 7583703085) (lf 9150566937645734903848) (lf 7583703085) (lf 7583703085)) (node (lf 14027448525) (lf 141297311449110) (lf 14027448525) (lf 14027448525)) (node (lf 8389599349) (lf 137450094542886) (lf 8389599349) (lf 8389599349))) (node (node (lf 47832447049751) (lf 8855148807692109463576) (lf 891806192627138602) (lf 47832447049751)) (node (lf 12685107371) (lf 9150666020136072118318) (lf 12685107371) (lf 12685107371)) (node (lf 8120901719) (lf 1044943972181000225) (lf 8120901719) (lf 8120901719)) (node (lf 1153060608667254972) (lf 693632415859687438) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 270367) (lf 8855364980474223640600) (lf 9224416980828165046342) (lf 270367)) (node (lf 1564833) (lf 9298086866831360507980) (lf 1564833) (lf 1564833)) (node (lf 6376087631) (lf 7453124191697502322696) (lf 6376087631) (lf 6376087631)) (node (lf 3391773) (lf 7453232284685629177876) (lf 3391773) (lf 3391773))) (node (node (lf 8560118009301034107016) (lf 7896107270340352737310) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262142083443753096) (lf 17248206870) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726059) (lf 8781713103371979554824) (lf 15906726059) (lf 15906726059)) (node (lf 3293515) (lf 7748524306153106620438) (lf 3293515) (lf 3293515)))) (node (node (node (lf 900812294652559497) (lf 7822131135164449013776) (lf 1062939679798427684) (lf 900812294652559497)) (node (lf 1523892) (lf 7896107278036934131756) (lf 1523892) (lf 1523892)) (node (lf 120410953392339) (lf 1157532867380150308) (lf 120410953392339) (lf 120410953392339)) (node (lf 8523800631) (lf 13154287684) (lf 8523800631) (lf 8523800631))) (node (node (lf 84628054252200188107194376) (lf 9150341748868272947224) (lf 1044928579958013994) (lf 84628054252200188107194376)) (node (lf 4094074925) (lf 8043681236124437119030) (lf 4094074925) (lf 4094074925)) (node (lf 1794139) (lf 1126010965704917025) (lf 1794139) (lf 1794139)) (node (lf 1056881) (lf 8707628892800135020558) (lf 1056881) (lf 1056881))) (node (node (lf 99517413531813) (lf 8855148809891132719132) (lf 1062960570653573194) (lf 99517413531813)) (node (lf 1459212463588810756) (lf 8855419053356566134862) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 761945) (lf 7305604282303086018568) (lf 761945) (lf 761945)) (node (lf 3326247) (lf 7453376399873705295892) (lf 3326247) (lf 3326247))) (node (node (lf 1417261) (lf 9150359772062875484200) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 14093533217) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057823949) (lf 130851414065166) (lf 132507057823949) (lf 132507057823949)) (node (lf 3514795) (lf 1062931983351250966) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13892968591) (lf 7896026197850478526480) (lf 8781532975879558823974) (lf 13892968591)) (node (lf 31339772698647) (lf 9298239971626505338924) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400518164) (lf 1157554857747251238) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69827377979451) (lf 13556957258) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 120409073885339) (lf 8855220865286147522584) (lf 7748542345840383574084) (lf 120409073885339)) (node (lf 1564735) (lf 9298059835337991585850) (lf 1564735) (lf 1564735)) (node (lf 138003676356811) (lf 129750157590561) (lf 138003676356811) (lf 138003676356811)) (node (lf 3350935) (lf 7748542316153569624078) (lf 3350935) (lf 3350935))) (node (node (lf 12282306727) (lf 7896107269240841109532) (lf 1126027458379677800) (lf 12282306727)) (node (lf 118211393167559) (lf 9298239994716249522262) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105553) (lf 8781415865796572561416) (lf 2105553) (lf 2105553)) (node (lf 3359035) (lf 693636813771980822) (lf 3359035) (lf 3359035))) (node (node (lf 1062952877965025450) (lf 9150395800859894513704) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 61028197556295) (lf 1157516373229092878) (lf 61028197556295) (lf 61028197556295)) (node (lf 1648379043718479918) (lf 137448886583316) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3506545) (lf 765696606967513114) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1630345) (lf 3539327) (lf 1071941381629263898) (lf 1630345)) (node (lf 131404458746023) (lf 9371846801737359360040) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781650092566125297806) (lf 1157555956050935828) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507191877809) (lf 111061680865316) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 99516339658901) (lf 6198817661073102192664) (lf 7748515309948968140842) (lf 99516339658901)) (node (lf 12416639129) (lf 7896134300734210031662) (lf 12416639129) (lf 12416639129)) (node (lf 119311441748167) (lf 891820483057057825) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727732084797) (lf 6272559595874242691086) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 990895282853224596) (lf 7896044216647034552344) (lf 8560199086184591867974) (lf 990895282853224596)) (node (lf 516157) (lf 8043744296414825070664) (lf 516157) (lf 516157)) (node (lf 14832853205) (lf 108860778528776) (lf 14832853205) (lf 14832853205)) (node (lf 3227927) (lf 1125977980356427790) (lf 3227927) (lf 3227927))) (node (node (lf 128104447402121) (lf 7379481342685233922078) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906183) (lf 945830694041690120) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803273) (lf 8707773004689676255240) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260743) (lf 8707628897198181531670) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9740205152083120300036) (lf 5829873768000938803216) (lf 7305793448880598712356) (lf 9740205152083120300036)) (node (lf 11879702701) (lf 9372026945722454507560) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 1157516374034399258) (lf 14027432137) (lf 14027432137)) (node (lf 7852433461) (lf 115460130095146) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671562903) (lf 6346436649659320827928) (lf 8707773023381373927466) (lf 10671562903)) (node (lf 12819325099) (lf 9372080992216517935150) (lf 12819325099) (lf 12819325099)) (node (lf 5973286937) (lf 141300532674630) (lf 5973286937) (lf 5973286937)) (node (lf 115457138711701987074490430) (lf 738668411999256590) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1319071) (lf 7896161310237346398232) (lf 1071965570885075014) (lf 1319071)) (node (lf 2105533) (lf 9298122895628379537484) (lf 2105533) (lf 2105533)) (node (lf 8523603999) (lf 6272559592575707807752) (lf 8523603999) (lf 8523603999)) (node (lf 3359007) (lf 9224119715764967358484) (lf 3359007) (lf 3359007))) (node (node (lf 163830319906859) (lf 9298077834343338311710) (lf 163830319906859) (lf 163830319906859)) (node (lf 1486237360290627659) (lf 11006910500) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16846250187) (lf 1071931486024613896) (lf 16846250187) (lf 16846250187)) (node (lf 3490125) (lf 8560199059796312801302) (lf 3490125) (lf 3490125)))) (node (node (node (lf 43433863553039) (lf 9297870661063897497616) (lf 1125990074984333348) (lf 43433863553039)) (node (lf 64324987297813) (lf 9298077842039919706156) (lf 64324987297813) (lf 64324987297813)) (node (lf 14631485651) (lf 90167738400801) (lf 14631485651) (lf 14631485651)) (node (lf 113643749955258445950943288) (lf 115462009143366) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7969714099905612644488) (lf 7379472332187444281368) (lf 1071950177588068394) (lf 7969714099905612644488)) (node (lf 8389107757) (lf 8855364996966898057270) (lf 8389107757) (lf 8389107757)) (node (lf 50033349713947) (lf 1157554860700041298) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105585) (lf 9224137726864941989902) (lf 2105585) (lf 2105585))) (node (node (lf 98967590600869) (lf 6641584557038233780252) (lf 9224444004624952574026) (lf 98967590600869)) (node (lf 125908377215173) (lf 9150666037728258162766) (lf 125908377215173) (lf 125908377215173)) (node (lf 663585) (lf 7748371176069194350600) (lf 663585) (lf 663585)) (node (lf 3162411) (lf 8560235087493820203028) (lf 3162411) (lf 3162411))) (node (node (lf 59927477723173) (lf 7600842277067709333544) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912724082885) (lf 17248911468) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307497500845) (lf 84672327663636) (lf 130307497500845) (lf 130307497500845)) (node (lf 3309929) (lf 82471291879446) (lf 3309929) (lf 3309929)))) (node (node (node (lf 44531361898505) (lf 9371864802941729341456) (lf 8781559997477323096102) (lf 44531361898505)) (node (lf 65424633159703) (lf 9371756733043346669614) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330785941) (lf 141298385190950) (lf 121510330785941) (lf 121510330785941)) (node (lf 8523833435) (lf 130855977467986) (lf 8523833435) (lf 8523833435))) (node (node (lf 119859250954395) (lf 6715425574329711493144) (lf 909834884787814468) (lf 119859250954395)) (node (lf 8523341883) (lf 9298086856935755857978) (lf 8523341883) (lf 8523341883)) (node (lf 138003407855771) (lf 1157562559026380908) (lf 138003407855771) (lf 138003407855771)) (node (lf 3514795) (lf 909805197839646734) (lf 3514795) (lf 3514795))) (node (node (lf 26940786663461) (lf 9372026939125384740892) (lf 129750291873900) (lf 26940786663461)) (node (lf 117661570236615) (lf 9372081014206750490710) (lf 117661570236615) (lf 117661570236615)) (node (lf 15906709733) (lf 7453367386077380771848) (lf 15906709733) (lf 15906709733)) (node (lf 3350935) (lf 7231862349700968775702) (lf 3350935) (lf 3350935))) (node (node (lf 25841409253391) (lf 7822239234749645635624) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197523471) (lf 1157532865903755278) (lf 61028197523471) (lf 61028197523471)) (node (lf 131407411798191) (lf 127553416003606) (lf 131407411798191) (lf 131407411798191)) (node (lf 3408249) (lf 882790197145141274) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1368215) (lf 6346364587667236257808) (lf 1125984577426210842) (lf 1368215)) (node (lf 8781505959783715651750) (lf 7896134297435675148328) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436465225) (lf 1157518572789252118) (lf 5436465225) (lf 5436465225)) (node (lf 9445818464106941382832) (lf 11006820388) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 98966516727957) (lf 6715326495137909162008) (lf 882798993372381226) (lf 98966516727957)) (node (lf 16711622837) (lf 9298086850338686091310) (lf 16711622837) (lf 16711622837)) (node (lf 118211661586583) (lf 1157555959272161348) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672658288700) (lf 7231799294908138962958) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86441664369572614550798358) (lf 9150485864056349065240) (lf 909835984299442246) (lf 86441664369572614550798358)) (node (lf 1056829) (lf 9371909869724328706120) (lf 1056829) (lf 1056829)) (node (lf 14832804045) (lf 129751499767816) (lf 14832804045) (lf 14832804045)) (node (lf 3408153) (lf 7453160227091591118868) (lf 3408153) (lf 3408153))) (node (node (lf 128104447385737) (lf 7379508364282998194206) (lf 128104447385737) (lf 128104447385737)) (node (lf 119310502109321) (lf 141296371925000) (lf 119310502109321) (lf 119310502109321)) (node (lf 1117024664621449384) (lf 8560235080896750436360) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3408201) (lf 9224137731262988501014) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13490069641) (lf 6198817656675055681552) (lf 9224254832549881741348) (lf 13490069641)) (node (lf 11879686313) (lf 7600842279266732589100) (lf 11879686313) (lf 11879686313)) (node (lf 14027399313) (lf 1157552657918656538) (lf 14027399313) (lf 14027399313)) (node (lf 68727329169461) (lf 11409473578) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118209782161559) (lf 6862945483724127797272) (lf 9224281857446180896810) (lf 118209782161559)) (node (lf 16845856939) (lf 8043681235024925491252) (lf 16845856939) (lf 16845856939)) (node (lf 16711885015) (lf 1157540566511796298) (lf 16711885015) (lf 16711885015)) (node (lf 1153061709118554302) (lf 8560036925811680657422) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1351717) (lf 9372026936926361485336) (lf 8781596046065551425610) (lf 1351717)) (node (lf 1450145) (lf 9298276018015710412876) (lf 1450145) (lf 1450145)) (node (lf 14967070879) (lf 9224038644374604775432) (lf 14967070879) (lf 14967070879)) (node (lf 3195173) (lf 765693308298412052) (lf 3195173) (lf 3195173))) (node (node (lf 129204361732267) (lf 9298086841542593069086) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410416455883) (lf 17248370730) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941613) (lf 90169483231246) (lf 1941613) (lf 1941613)) (node (lf 3424599) (lf 909809596020375574) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1216014783430770703) (lf 7600815242275805528080) (lf 8560054953404329705510) (lf 1216014783430770703)) (node (lf 93091568025198314593222676) (lf 9298086849239174463532) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135158293) (lf 1157562554194542628) (lf 64327135158293) (lf 64327135158293)) (node (lf 140754200363224) (lf 13288505414) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 1269787) (lf 6715398552731947221016) (lf 1125993373519216682) (lf 1269787)) (node (lf 12685107357) (lf 9298122883533751631926) (lf 12685107357) (lf 12685107357)) (node (lf 121510733439179) (lf 141301337997394) (lf 121510733439179) (lf 121510733439179)) (node (lf 3219847) (lf 8781532962685419290638) (lf 3219847) (lf 3219847))) (node (node (lf 1368103) (lf 7895963154052764991516) (lf 8707908153360427843666) (lf 1368103)) (node (lf 125358017413317) (lf 9372081009808703979598) (lf 125358017413317) (lf 125358017413317)) (node (lf 1827025) (lf 747672312853348360) (lf 1827025) (lf 1827025)) (node (lf 3309867) (lf 945837293527777300) (lf 3309867) (lf 3309867))) (node (node (lf 97318390292645) (lf 9297942731852075089960) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960629963) (lf 1319028) (lf 130306960629963) (lf 130306960629963)) (node (lf 8855504637150434525356) (lf 107762072190996) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3244399) (lf 738675009069023258) (lf 3244399) (lf 3244399)))) (node (node (node (lf 97316511015049) (lf 5829873772398985314328) (lf 8707908129171172032550) (lf 97316511015049)) (node (lf 12282290327) (lf 7600959373956556062766) (lf 12282290327) (lf 12282290327)) (node (lf 990910679573217476) (lf 1157532867782803498) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 140204713140411) (lf 15570206824) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 51129237069845) (lf 6863008534118911098904) (lf 945863681806843972) (lf 51129237069845)) (node (lf 8523341871) (lf 9298122885732774887482) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956933029675162) (lf 1157562559160598638) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211529) (lf 945833994992893966) (lf 3211529) (lf 3211529))) (node (node (lf 57727112241161) (lf 6715371534432717832222) (lf 1126030756914561134) (lf 57727112241161)) (node (lf 57729259987013) (lf 9372063002007264231514) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 882780301540491272) (lf 15906676901) (lf 15906676901)) (node (lf 3473729) (lf 738672810179985430) (lf 3473729) (lf 3473729))) (node (node (lf 61026049810447) (lf 9150404808059149271080) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405666967751) (lf 1157554856136638478) (lf 131405666967751) (lf 131405666967751)) (node (lf 1080995317913600174) (lf 137449020801046) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3187075) (lf 891797396399898650) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 4630585349) (lf 3441021) (lf 945840591928442906) (lf 4630585349)) (node (lf 131403519221931) (lf 7527172394363048755240) (lf 131403519221931) (lf 131403519221931)) (node (lf 131406606491851) (lf 1157562552718147598) (lf 131406606491851) (lf 131406606491851)) (node (lf 111225898279995991998988336) (lf 115459056353306) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 936845490254913672) (lf 7379400274593406222360) (lf 1071947978564812838) (lf 936845490254913672)) (node (lf 8120639543) (lf 9150485876150976970798) (lf 8120639543) (lf 8120639543)) (node (lf 52232641470487) (lf 1157552658992398378) (lf 52232641470487) (lf 52232641470487)) (node (lf 1144052860663447770) (lf 15838658668) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 10478164998020239958036) (lf 7896026202248525037592) (lf 1071964471239229508) (lf 10478164998020239958036)) (node (lf 17114325179) (lf 9150503904843137646664) (lf 17114325179) (lf 17114325179)) (node (lf 6241869853) (lf 78074452492296) (lf 6241869853) (lf 6241869853)) (node (lf 3293455) (lf 1062927585170522126) (lf 3293455) (lf 3293455))) (node (node (lf 89464347826477860678582280) (lf 7895963155152276619294) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 99135754527527676485877768) (lf 141302814277665) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642281) (lf 8707754990291166740488) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195205) (lf 747680009434742806) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13745036271621) (lf 7600743184681767469072) (lf 747687706016137252) (lf 13745036271621)) (node (lf 3288719401) (lf 9150548923247225389096) (lf 3288719401) (lf 3288719401)) (node (lf 7583965257) (lf 1044923634303172630) (lf 7583965257) (lf 7583965257)) (node (lf 1007735) (lf 130853024677926) (lf 1007735) (lf 1007735))) (node (node (lf 30238650343447) (lf 7822131139562495524888) (lf 8707755008982864412714) (lf 30238650343447)) (node (lf 67623924883483) (lf 9371909855430677545006) (lf 67623924883483) (lf 67623924883483)) (node (lf 1777753) (lf 1157536168196784198) (lf 1777753) (lf 1777753)) (node (lf 1153060609606910140) (lf 9224047654872394416142) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 8191210140627843104910) (lf 7822347312344609701912) (lf 945864781184254022) (lf 8191210140627843104910)) (node (lf 1564861) (lf 9372062992111659581512) (lf 1564861) (lf 1564861)) (node (lf 16980353181) (lf 6051171642093026263048) (lf 16980353181) (lf 16980353181)) (node (lf 3277083) (lf 8781343814799604269076) (lf 3277083) (lf 3277083))) (node (node (lf 8560081976655523119240) (lf 9371783745845017919518) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560226109437932765320) (lf 9933168660) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 1044909888126124040) (lf 16040960235) (lf 16040960235)) (node (lf 3195211) (lf 882787998121885718) (lf 3195211) (lf 3195211)))) (node (node (node (lf 110511187435657) (lf 7379409277394614468624) (lf 945846089486581796) (lf 110511187435657)) (node (lf 16174686353) (lf 7379535393577343860780) (lf 16174686353) (lf 16174686353)) (node (lf 6107603027) (lf 1157516374705487908) (lf 6107603027) (lf 6107603027)) (node (lf 69827109511223) (lf 127556503011396) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 13745439023113) (lf 7895963151853741735960) (lf 945849388155682858) (lf 13745439023113)) (node (lf 4094124085) (lf 9372026952319524274228) (lf 4094124085) (lf 4094124085)) (node (lf 16711885001) (lf 141300801110090) (lf 16711885001) (lf 16711885001)) (node (lf 1056895) (lf 7305676343195658960910) (lf 1056895) (lf 1056895))) (node (node (lf 1315075283132653572) (lf 7379409283991684235292) (lf 1044946172144058442) (lf 1315075283132653572)) (node (lf 46734412161093) (lf 9150548944137946316878) (lf 46734412161093) (lf 46734412161093)) (node (lf 14966972575) (lf 675614718681071624) (lf 14966972575) (lf 14966972575)) (node (lf 3227943) (lf 8781532965983954173972) (lf 3227943) (lf 3227943))) (node (node (lf 128654538801323) (lf 9372080983420424912926) (lf 128654538801323) (lf 128654538801323)) (node (lf 128657491853515) (lf 13288128545) (lf 128657491853515) (lf 128657491853515)) (node (lf 1639378441600868428) (lf 115458251046926) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3440993) (lf 9224416954439885979670) (lf 3440993) (lf 3440993)))) (node (node (node (lf 113811198713999) (lf 7379481334988652527632) (lf 7453367402570055188518) (lf 113811198713999)) (node (lf 12148056213) (lf 9298122878036193493036) (lf 12148056213) (lf 12148056213)) (node (lf 102762089264516544363790356) (lf 1157536166049300518) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2056315) (lf 129755928952906) (lf 2056315) (lf 2056315))) (node (node (lf 1270064576834289691) (lf 7822203197156533583896) (lf 891820486144081988) (lf 1270064576834289691)) (node (lf 12684992669) (lf 7896107285733515526202) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066955) (lf 141302814392424) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293443) (lf 891790799330131982) (lf 3293443) (lf 3293443))) (node (node (lf 161631833538599) (lf 7379481341585722294300) (lf 1062977063327989864) (lf 161631833538599)) (node (lf 179225630408775) (lf 9298140915524447191126) (lf 179225630408775) (lf 179225630408775)) (node (lf 1777873) (lf 7748398197666958622728) (lf 1777873) (lf 1777873)) (node (lf 3506477) (lf 1125981278891311124) (lf 3506477) (lf 3506477))) (node (node (lf 846773498580123812) (lf 7822230227550390878248) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1062970472298815684) (lf 1157507577135939598) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 69826572574767) (lf 130851816718356) (lf 69826572574767) (lf 69826572574767)) (node (lf 3441009) (lf 7305676349792728727578) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1171593) (lf 3383707) (lf 1062934182374506522) (lf 1171593)) (node (lf 96218744414351) (lf 8043681228427855724584) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125297862) (lf 891794094777704468) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192107217) (lf 91270471270436) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 46731190542357) (lf 9150287705672744402968) (lf 1125991174495977510) (lf 46731190542357)) (node (lf 8120639513) (lf 8855355985369596788782) (lf 8120639513) (lf 8120639513)) (node (lf 65427317907479) (lf 141298653626410) (lf 65427317907479) (lf 65427317907479)) (node (lf 1135045110511911098) (lf 966772) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 990879889489084564) (lf 9371765728147973521432) (lf 1126007667170377796) (lf 990879889489084564)) (node (lf 12819226783) (lf 9150512912042392404040) (lf 12819226783) (lf 12819226783)) (node (lf 8389369933) (lf 91268592222216) (lf 8389369933) (lf 8389369933)) (node (lf 3522833) (lf 1071934784559497230) (lf 3522833) (lf 3522833))) (node (node (lf 92919941079177) (lf 7527046288075924013086) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147973) (lf 1157515273314795528) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621361843598065704) (lf 9224263824355973709832) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3162439) (lf 7453250300183650320406) (lf 3162439) (lf 3162439)))) (node (node (node (lf 40133852274697) (lf 9150269686876188377104) (lf 8560054952304818077732) (lf 40133852274697)) (node (lf 3288670225) (lf 9371927866530652176424) (lf 3288670225) (lf 3288670225)) (node (lf 14027448521) (lf 141297311465494) (lf 14027448521) (lf 14027448521)) (node (lf 8121131061) (lf 107763548586026) (lf 8121131061) (lf 8121131061))) (node (node (lf 1252030385236410391) (lf 9150296712871999160344) (lf 9224263843047671382058) (lf 1252030385236410391)) (node (lf 12685107355) (lf 9298239972726016966702) (lf 12685107355) (lf 12685107355)) (node (lf 5973385289) (lf 1157552660871446598) (lf 5973385289) (lf 5973385289)) (node (lf 69827243729007) (lf 9224065669270903930894) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 270365) (lf 9150512885654113337368) (lf 8781713137456840015942) (lf 270365)) (node (lf 2105535) (lf 9371873843126332932172) (lf 2105535) (lf 2105535)) (node (lf 8523604055) (lf 639585921662042120) (lf 8523604055) (lf 8523604055)) (node (lf 3440925) (lf 8781397857995132813332) (lf 3440925) (lf 3440925))) (node (node (lf 1400875) (lf 8043681222930297585694) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 17248239642) (lf 1663051) (lf 1663051)) (node (lf 16846282987) (lf 1062924286635638792) (lf 16846282987) (lf 16846282987)) (node (lf 3342667) (lf 891795197376643094) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1171471) (lf 7895918111459421437968) (lf 1062939679932645412) (lf 1171471)) (node (lf 1523894) (lf 9150485875051465343020) (lf 1523894) (lf 1523894)) (node (lf 119861130461395) (lf 1157533966891794468) (lf 119861130461395) (lf 119861130461395)) (node (lf 7986667575) (lf 13154304068) (lf 7986667575) (lf 7986667575))) (node (node (lf 84122774184073) (lf 9297915701458217795608) (lf 9224416965435002257450) (lf 84122774184073)) (node (lf 4094074909) (lf 8855337975369133785142) (lf 4094074909) (lf 4094074909)) (node (lf 51133398212635) (lf 1157562556744679498) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105599) (lf 8781415869095107444750) (lf 2105599) (lf 2105599))) (node (node (lf 125905692598437) (lf 9371657643955939688476) (lf 9224434997425697816650) (lf 125905692598437)) (node (lf 1459212463857246212) (lf 9150566958536455831630) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1056861) (lf 8559982879317617229832) (lf 1056861) (lf 1056861)) (node (lf 3408169) (lf 891794097999233044) (lf 3408169) (lf 3408169))) (node (node (lf 26941055131685) (lf 9297933724652820332584) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551710789) (lf 14093918290) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091565) (lf 9530408974) (lf 139104396091565) (lf 139104396091565)) (node (lf 3539297) (lf 1071939182471790614) (lf 3539297) (lf 3539297)))) (node (node (node (lf 113811198828687) (lf 9150404794865009737744) (lf 882796794214907942) (lf 113811198828687)) (node (lf 65424767508503) (lf 9372026947921477763116) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311307530437) (lf 1157555957258895398) (lf 119311307530437) (lf 119311307530437)) (node (lf 8389615707) (lf 137452510462026) (lf 8389615707) (lf 8389615707))) (node (node (lf 102265185861787) (lf 9150368770466037219352) (lf 8707773037675025088580) (lf 102265185861787)) (node (lf 4228341815) (lf 7896134307331279798330) (lf 4228341815) (lf 4228341815)) (node (lf 122610245001371) (lf 141303082811500) (lf 122610245001371) (lf 122610245001371)) (node (lf 3416479) (lf 8560199055398266290190) (lf 3416479) (lf 3416479))) (node (node (lf 12282355879) (lf 9150485866255372320796) (lf 1126027458379694184) (lf 12282355879)) (node (lf 13893181639) (lf 9372026971011221946454) (lf 13893181639) (lf 13893181639)) (node (lf 9445732885817342951584) (lf 765686711228645384) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3473723) (lf 693636813906198550) (lf 3473723) (lf 3473723))) (node (node (lf 1062952877763674276) (lf 9371756729744811786280) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 43435743043599) (lf 1157518572252381198) (lf 43435743043599) (lf 43435743043599)) (node (lf 1648386740299874350) (lf 107762206408726) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3539313) (lf 9224137733462011756570) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1237135) (lf 5756068777307456864272) (lf 9224443978236673507354) (lf 1237135)) (node (lf 131403384938639) (lf 8855355982071061905448) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125265038) (lf 81371645354004) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057856721) (lf 115459727441956) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 117108525703317) (lf 6346391613663047041048) (lf 8560172049193664806954) (lf 117108525703317)) (node (lf 16711622839) (lf 8043708253324154880046) (lf 16711622839) (lf 16711622839)) (node (lf 119311441748119) (lf 1157536168062566468) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727732019261) (lf 666610817961197582) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 17044242358287) (lf 7600959361861928157208) (lf 8707773038774536716358) (lf 17044242358287)) (node (lf 516153) (lf 8855401035659521736776) (lf 516153) (lf 516153)) (node (lf 14832853197) (lf 111059801817096) (lf 14832853197) (lf 14832853197)) (node (lf 3277079) (lf 1125977980356444174) (lf 3277079) (lf 3277079))) (node (node (lf 97318121808009) (lf 7600842271570151194654) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035269) (lf 945830697196208136) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789159081) (lf 8781559980984648679432) (lf 132506789159081) (lf 132506789159081)) (node (lf 3293511) (lf 8781415873493153955862) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9740205152083657170948) (lf 7379400270195359711248) (lf 7453367401470543560740) (lf 9740205152083657170948)) (node (lf 11879702697) (lf 9372062974519473537064) (lf 11879702697) (lf 11879702697)) (node (lf 16174948557) (lf 1157518573057687578) (lf 16174948557) (lf 16174948557)) (node (lf 68727597867093) (lf 127554758180906) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 100615985504407) (lf 6420223625954293252120) (lf 8781559999676346351658) (lf 100615985504407)) (node (lf 12819325083) (lf 7527172400960118521908) (lf 12819325083) (lf 12819325083)) (node (lf 8120901657) (lf 141300532691014) (lf 8120901657) (lf 8120901657)) (node (lf 140204578824415) (lf 738668412133474318) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1319069) (lf 8043744270026546003992) (lf 108859570946118) (lf 1319069)) (node (lf 1515697) (lf 9150666036628746534988) (lf 1515697) (lf 1515697)) (node (lf 14967070935) (lf 7453151213295266594824) (lf 14967070935) (lf 14967070935)) (node (lf 3408159) (lf 7453250299084138692628) (lf 3408159) (lf 3408159))) (node (node (lf 163831125213227) (lf 7896134291938117009438) (lf 163831125213227) (lf 163831125213227)) (node (lf 181424653697099) (lf 17248321572) (lf 181424653697099) (lf 181424653697099)) (node (lf 16846250155) (lf 1125974681821560840) (lf 16846250155) (lf 16846250155)) (node (lf 3342675) (lf 8707773012386257649686) (lf 3342675) (lf 3342675)))) (node (node (node (lf 43433863667727) (lf 9371657637358869921808) (lf 1125990074984349732) (lf 43433863667727)) (node (lf 11363464596172608667668) (lf 9371864818334892130348) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1744981) (lf 141298250973220) (lf 1744981) (lf 1744981)) (node (lf 113643749955258445950812216) (lf 127556637229126) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7969822190145161576596) (lf 7600833261072361553944) (lf 1071950177722286122) (lf 7969822190145161576596)) (node (lf 8389107741) (lf 9150512902146787754038) (lf 8389107741) (lf 8389107741)) (node (lf 67626072694811) (lf 1157555960211685458) (lf 67626072694811) (lf 67626072694811)) (node (lf 3162371) (lf 7305793436785970806798) (lf 3162371) (lf 3162371))) (node (node (lf 125355869667493) (lf 6715371533333206204444) (lf 111058594201674) (lf 125355869667493)) (node (lf 125908377247941) (lf 9298239990318203011150) (lf 125908377247941) (lf 125908377247941)) (node (lf 106390194915959185433296928) (lf 7453232278088559411208) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3195179) (lf 8707809040083765051412) (lf 3195179) (lf 3195179))) (node (node (lf 11068316686594672508964) (lf 7895990182247599030312) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 130306155323595) (lf 15972810785) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127393965) (lf 90169885884436) (lf 139104127393965) (lf 139104127393965)) (node (lf 3342697) (lf 1125982378402955286) (lf 3342697) (lf 3342697)))) (node (node (node (lf 10035389090458612408334) (lf 9372026932528314974224) (lf 909818391979180070) (lf 10035389090458612408334)) (node (lf 12416639143) (lf 7896026214343152943150) (lf 12416639143) (lf 12416639143)) (node (lf 117112149942421) (lf 91268123115558) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523833403) (lf 14093811794) (lf 8523833403) (lf 8523833403))) (node (node (lf 119859250970779) (lf 7379508360984463310872) (lf 9224281871739832057924) (lf 119859250970779)) (node (lf 4228309039) (lf 9371873833230728282170) (lf 4228309039) (lf 4228309039)) (node (lf 138003407790235) (lf 141303217029230) (lf 138003407790235) (lf 138003407790235)) (node (lf 3547567) (lf 909805197973864462) (lf 3547567) (lf 3547567))) (node (node (lf 31338833174565) (lf 6346436652957855711262) (lf 1126029657402933356) (lf 31338833174565)) (node (lf 1646665) (lf 9150666044325327929434) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 7748515291257270468616) (lf 15638241477) (lf 15638241477)) (node (lf 3375425) (lf 7453223278585886048278) (lf 3375425) (lf 3375425))) (node (node (lf 61026049810471) (lf 7896026211044618059816) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912858300615) (lf 1157533965415399438) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203773255855) (lf 130851950936086) (lf 140203773255855) (lf 140203773255855)) (node (lf 3424633) (lf 882790197279359002) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1630359) (lf 6420151563962208682000) (lf 7231871364596804927524) (lf 1630359)) (node (lf 8781442908838841073806) (lf 8855364989270316662824) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7583965263) (lf 1157533965952270358) (lf 7583965263) (lf 7583965263)) (node (lf 9445818463007429755056) (lf 137449960325156) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 116558702772373) (lf 6862900447727854010392) (lf 9224254835848416624682) (lf 116558702772373)) (node (lf 12416524441) (lf 9371873826633658515502) (lf 12416524441) (lf 12416524441)) (node (lf 999917878962176198) (lf 107759924707361) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 114852675792889672121417788) (lf 8559964868217642598414) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 86441664369572614550765582) (lf 9298059816646293913624) (lf 9224281872839343685702) (lf 86441664369572614550765582)) (node (lf 466993) (lf 8855419050058031251528) (lf 466993) (lf 466993)) (node (lf 16980353237) (lf 130851011411976) (lf 16980353237) (lf 16980353237)) (node (lf 3424537) (lf 675621315750838292) (lf 3424537) (lf 3424537))) (node (node (lf 128104984289417) (lf 9371756724247253647390) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595131529) (lf 141296371941384) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992018976014504) (lf 8707809033486695284744) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3424585) (lf 7305793441184017317910) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11342651529) (lf 6346391609265000529936) (lf 891802893958037540) (lf 11342651529)) (node (lf 11879686289) (lf 8855220876281263800364) (lf 11879686289) (lf 11879686289)) (node (lf 16174948497) (lf 1157555956453589018) (lf 16174948497) (lf 16174948497)) (node (lf 8523817079) (lf 137450362978346) (lf 8523817079) (lf 8523817079))) (node (node (lf 12282224791) (lf 7379454317788934766616) (lf 8560235099588448108586) (lf 12282224791)) (node (lf 16845856923) (lf 8855355988668131672116) (lf 16845856923) (lf 16845856923)) (node (lf 14564384921) (lf 1157552661139882058) (lf 14564384921) (lf 14564384921)) (node (lf 1153061709118423230) (lf 747675611254013966) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 29140078370853) (lf 9372062965723380514840) (lf 945866980207509578) (lf 29140078370853)) (node (lf 2105521) (lf 9372062994310682837068) (lf 2105521) (lf 2105521)) (node (lf 14967038159) (lf 7231799291609604079624) (lf 14967038159) (lf 14967038159)) (node (lf 3309861) (lf 765693308432629780) (lf 3309861) (lf 3309861))) (node (node (lf 129205167038635) (lf 9371873817837565493278) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314800843) (lf 13153894433) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930637) (lf 93468018163726) (lf 68727060930637) (lf 68727060930637)) (node (lf 3359067) (lf 9224281846451064619030) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11745239183) (lf 7895963147455695224848) (lf 8707628905994274553894) (lf 11745239183)) (node (lf 12416622757) (lf 9371873825534146887724) (lf 12416622757) (lf 12416622757)) (node (lf 64327403610181) (lf 765703206922960934) (lf 64327403610181) (lf 64327403610181)) (node (lf 140754200363192) (lf 13288521798) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 50029859676187) (lf 6862972505321892069400) (lf 1125993373519233066) (lf 50029859676187)) (node (lf 16980091067) (lf 9150666024534118629430) (lf 16980091067) (lf 16980091067)) (node (lf 138003542139091) (lf 1157562557281550418) (lf 138003542139091) (lf 138003542139091)) (node (lf 3227907) (lf 882783600075374606) (lf 3227907) (lf 3227907))) (node (node (lf 1324087980348211239) (lf 9150341751067296202780) (lf 1044950570190569554) (lf 1324087980348211239)) (node (lf 125358554284229) (lf 9372026969911710318676) (lf 125358554284229) (lf 125358554284229)) (node (lf 2105567) (lf 9224119709167897591816) (lf 2105567) (lf 2105567)) (node (lf 3326251) (lf 1062930883839623188) (lf 3326251) (lf 3326251))) (node (node (lf 130304007577771) (lf 9371729708147047514152) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323589) (lf 2105460) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007368015970476) (lf 108861583835156) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3285391) (lf 8781397861293667696666) (lf 3285391) (lf 3285391)))) (node (node (node (lf 114910844559497) (lf 6198808653873847435288) (lf 1044926380934758438) (lf 114910844559497)) (node (lf 855785096552431766) (lf 7822320302841473335342) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 990910679573217428) (lf 1157533967294447658) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 139105067032763) (lf 15570223208) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10478020867438799962132) (lf 7379517368183718068248) (lf 9224317900536851087428) (lf 10478020867438799962132)) (node (lf 8523341855) (lf 9371909862027747311674) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956933029609626) (lf 17247944820) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293449) (lf 8781695092272004923406) (lf 3293449) (lf 3293449))) (node (node (lf 57727649128485) (lf 6862945487022662680606) (lf 1126030756914577518) (lf 57727649128485)) (node (lf 40136939708425) (lf 9298276037806919712880) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 882780301674709000) (lf 15369543845) (lf 15369543845)) (node (lf 3506497) (lf 9224110709665224228886) (lf 3506497) (lf 3506497))) (node (node (lf 34637770711055) (lf 7379535391378320605224) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858267791) (lf 1157555955648282638) (lf 114912858267791) (lf 114912858267791)) (node (lf 1144046262788145326) (lf 90170288537626) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3219847) (lf 891797396534116378) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p29928 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c9c3ef875aa08318848205233898a4842918c249113d489e0c58342a43b04e426480d8a42304e406c4bb586060b0a38bc135060a0482381c7030ffe1e9a243c05d245a1e4a138c00504e200a401381170e2e38f4913921d000e2ed402a84871c9e3874736857f0b7215ca5dac005000648441358623176a092a915c5b30ae548760148027022e1c5c13880a50006001c266922709ae1364915815d009e0094736922507d2008c2018e8b04024872917c05d0e8e48b63f88704a457376c71787ab1c69489e0148027022e1c5c13892271c7948a6148827ea44f00a401387171d260af4910824f03e609ac90852258b720f228e1c5b50791121e37283bb054a1e9c36e8713238602ba242c487090a155a910c5b72441488e407876c8e2f09d438b5221857a072a90fc5af0ae5487602e87050dc21d1c0b1521b84d6484a90cc6c70a661ad290bc6c70d69485636686090efb0c943f487eb0ef91eae23b84528dcb039c39386e50f560eea5e1c5570f7e203c3e14749871e0dd238bc0af0e2e1b943a48164976b386c1338de88fb31ff43ec427184e200a43a2c1f515561d5c0da42718052009c08b81f5242209c413680730266000c0038005039a0b4c3a281070e5a1bbc3bc832517862ed45d3857f04ce056a3a2c117004e00a40fa921104d6141c0b187450dba1c8c0739213854a093a2a7c7690ed61bbc37887790e5e0c942a78106a423057c057920f8e9248363ef8716a4171b5436886cf16ba179c5ab416182ba1b5436886cf067e0cbc0b085af0d120af42fc85fb00da086a8f5d1eb06cd48263e08796a36746cc1dd5207a3fe06e236fc6df000148160fa81b8a407058c0a492018e761d0a554d1a50e491d7e36a86d315511bb6376875ea3ff1d74374c0010dcf1ba43734c4d877631340dc51fda3960d9a8fdc6ed0e9947e63a6836b23ef1bb43cc51f5822e039c02e872323e71ffc38151f18ada157c278801f082147be0b9817b02ae31628f6c6d50da6166c2ce837702e60d9c0b191eb8f2e1f043a551e98daa1b4c2c4858b15bd2aa62c4858b16d51ea63f887a882c31b443678aa902c21a1a8f0c00d0295477e8f08cd68e831bb43a0416182c246568ef9194a3b31b5436891d8a3cf074c8f2c14b23c71cec3aa51e18c4a33da8efc6290c4a33fa8eec6d50da247728d4c0012352052a8eec1e30bb5476e0fb81b4a3b30f6c2ec51d78402059a0b0caa90da21b3c2788689057a05828e4ccf907da32da39dc7fd0e7546f623b80a2a36f0ee48d9c0010f5246963f886dea30b00f40424abf8ca22aca51dc64916b5277600681468f0b18b45ab46d98f5a0eea31ac6d50da246dc8d24161865e057419f821d054a133436a86d30ada15942b991b502c227742bc857707c22afc51d9185236632246248c8f06ee0f3c00685a3077205cc3d286d90e761e140a48635069d28ee19a833f03d21b543688c81198228ec62851b3a30a322462483cf001a0ee48e4834aa30b461c8de8c4d8eba1eb63e087ac957f0cd419f81e90daa1b4463e8c9b189a28ee0fb8a3a93bb05840ae832f067e087426689dd157e46140fb91b323ad46f61dc83bb079e46f255fc4cd0afe2afc0fb91870eba1ba43d691b3198e33bc65091bb879e0ee28d9c62123752afe2b2856d07c21b5436986d1190232246438c8f18fa18141e78b39142f18b459b49dd82c21b5436986d10ada15944ee857f07c246cc6408c89190e323c63e8605079e2ce459b8a170c72054455f49dd82ba0cbc19f821d0daa1b44367833b066a07a40d28bbd03ee461c4ec89dd13be27243ae85e50b821ba466087ad077505860ae832f067e08742bd857d0aea05848eb862118b205ec67351d798ae05ec672416182c2475665191a38c4232820b0c33b067e05740d291a30daa1b440b08c9118b233fc67381f7230e00344ec89dd0eaa161431b86d90f0a0d320b0d1a30d9e188464781f7230e277c3ab86470dba1d140b051a38daa1b4c3678a371462179c4ed4aa98da21b3c2d485b50b6e2aa4345919d099a468c6448ceb03ee46f41dd87a723a71b743a291bfa37e093a8dec3f107da2ff400d8cb0a34746f48d151d187da473e1dd91cd86d6472e8d087a6a3931e948e3c7fd0f0946f68ce815d065e0cfc10e91bd23694716005834ea38709ac12751bd899a46f412751c18c4209d461651bd83ee46f436e8745237f09ac0b351bd8eae1e9c0da83b9236f1b5436885c30b8a2aba51dc1d31476469652085bf147d2aa62db85b50b521a14554919d999618846634aa98ae20a9419786d3234a057419f821d0daa468c8da81f7230e46cc3ab875d02e61b74374859d0e8a1f6c3d68aa9233a46ec8db8166a3771b5436986d119e233fc6738605155a18b455751b784ea46dc8dcc62119dd46de3108c2d19ca465c3028cb507da17b28dad19f19ed46ce0fb918723631d5c555c6dd0e8a058a554c6d50d9e2aa455585e50775468e8d18c8ea35f09d40b251ad829246ae00091a98e761ff436b51a7879e0d3a8d2cc430c4231028d1c621192146863ff8790a33f188467c47598fe21d628cec4d52329466e36e874502cd46665a985e71699465e24e8454a32b336c3108cdca327461c8c8c167231f1d5c8c6c7ff0e89462e1f6836aa3131b5436782110bf5461e0fb81b8a30b321c0bd8c48a307109c11885890c11) (q (ReplayFast.packedGroup 6 0x225c45382c905aa227c07288b10e46149c36e8713016202bc24182670d52114433f867d115622cc2218651209149ee36886d30daa22c445788ad0a160b5431b84b10b8211b40ed87bb0ff21d8a93cc59306c149b61a884808f6b045c0138025000a001c001813300ea01cc014802b01ba03842a781211136228444a887d24da0b1417382eb112e22c428788a3086a1ed493c835106a6229c0ad863d1c3549e670883ad0b26056a3dac4a70976131c26088a9115e229c145863b0a16123a287c50f0b8a1d9e0ed83d30ece1f343da526d826601cc013811701c200940028007000601d4014802b01ba153c090889b24da21f409b8895068608f41228897115a0b3436681130a0214842928527114e228c458863d0b8a076c35087650fd6202293bc2830ca249d6192921724e71ddc938c80f101949be26080a0a4db000c00286c50d9e1b4436988b3116222bc1688639051609743b486ef0ef20c9417a82fb01ca02bc935c72324d31ffc38952678d8a1b3c36886d3116622c445782fd24cb0b4414592558c72148a090c025000e000c0998075004e00ac06e811701c2153c052804f026a0484091830f064e15642a3811312f1494e4708055122d49463238651127114461638283064a144412b5241900a1da291ec8f300aa24ca70fc8dd00aa240a707c98b136706ac01083aa931706441c7802292ff236c02a88f892f3220c02a88888a9f0294027813901a64844253855b0ac2131426484cb097e048c4d689ab1362251c04a899d0c760a2c247850b13660bac089452384ba0c94288c769100a1de2247c6cb08da1ee437787c50fea155c247865684e308f411b898d246a0b3412e87690ed61bbc37887790ec60c940fc81d681c3045c06e80a5004e00a40398133009e000c002898b0cce0384140832906624914138889505320a4c44d889d059e317491e82c3035e095c3b5854f0de20bdc3b1889903ae06ec44b427186620ca4140829b053e0a54929897f12fa25ec16182cf035e095c3b5854f0de20bdc3b1897903ae06ec4bb40e19316199c1388117014a00ac013802900e601d40998003000e001401280e11c3e22544508e0f175237746eb8ba7174a37642bf818b032249041a192511136053444b82d30a460b4c1a888a30a22041c39886f30eca076c2de85c50d4e22c2928c2ed059e4944453850d020e1cb43778779064a0a2c45784c70cc5494616782ed09820d444518511020e1cb43778779064a0a2c33188aea483495416d81e1113e0a9c6ed4e0f9142199c07c8003000e001492892411c22383c04f524184ce4902928c003000e0014920826524b6225c45080f904ce027c5db92651c211c963f887249c1f0cbc195832708f6383c35482d71161490607c809c9c3f199c07c80a50272034c90885610ad2131426484cb2482028c4c089ab13620c9c1958267035a2ecc35490390c6e26ca5d9c57706bd262e138811701ba02940158027005201cc099804f0006001c002802517660ca492280f91316225414c809d1bae06346ec498b86760ce419b833101f2029414d829f052a0a8c929897f130226244bd84c9059e03540518e1f02aa25dc708847b06a2260c70d85110c72041c4c587310d5a1bcc2de876503b5387e9288e1f057a079a928c1590afa15fc0f68e23037605c2291c8a706c2143408387310de61d940ed85bd086a148c30f88ad0b8222c2106c20d0395383e23d83511146144408387310de61ecc1e985bd0d5a22c42df88ad0876165c30f4bb3804a00140038003026601d40148027005609c405280e1176603e408b925124ce383c92e526585a611ec1a888a30a22041c39886f30eca076c2de85c50d5a22c2707ce0f04ce4992933c027004a02940708117005200140038003026601d401582711766494444a9267029a383e70f92631c1d499e0128027014a038408b8005000e000c0998075005200ac1388bb324a203e404e92659bda3764931c2b924c309ec1275251865a03e405280d32422129c26284c9099612fc0518981135a26ac4d8850d0d9649844c682d324a149861958327029a38440f8835f0baa0d6a5d9c11717654956131815a8b3316643325227916218e44574bb381f2490444a88a124aa49745d98ba91bae2e946ec8263244d2ece44b809f04ce09945db8bb31c22387c1a1835106aa091445188ad0b86386492fc5a90bb9497604e8ddd1bae15fc0ad5255847a495492d809d1752375c5d281e10685496e11e82e1029a49665db8bb30685495611e925524af08f4170814d03cd495604e8ba9174a0d0c16d824ca48303e405292112482129c26284c9099612fc4c689ad135626c4169850d0d964946083872d0e5e1bbc37887c50f7612142334c5d859e494262dcc5b18ba0d0a925c139242215a41a152478b6e15ca920c1392496034a070c0dd009e04d409080dd24820384923525385960a0414d829f052a25ec4be925185de493e2a78256a49b15d42b9524b827248442b484c50992028c4c082e1047a0d0a924c57d0afe0f82923c32d009e048c187855b0a7a151c90888eb00aa24aa922c1350241490e2d48572a4830cb40278123060a0c3c2ad8547242248fe489805511bd48f64bf829f113d48ee1f78366a4731ccc19286f50efd48de467921d1425317e62f8c61068548d64ca921d1131148e29186ac8eb7) (ReplayFast.packedGroup 6 0x1c92281290ab214f42a1854904ae03a412682e30a22234446488c70d8e14ac462876781360452288c0a5049e05b413f4257814a013c09a81290a92150c29e855f0ab214a408880e1004e00a403a81330006095c288887f11a2232446386c70a0e0404395872d0df21bbc3df87c5090a136c33386790cd622f446782d90d511446052804f026a04a42a4855f0ab6044401580270a221b1c391859912411446002800300e6009c01580a501c2044412b8767009e491409a85110251235e0a883608f9f098c6eb4767809e04d409485490a8e150c2af855b0a5204cc16c8343047a08dc929923d12f216643b382d301fe1cac39687310df21bbc379880d0ef21d940eb87cf0492387a3e7c2fb24a2485c19281fd050e23ba3b3c8d300aa235a12bc11101c2009c01480750006001c00282568e471b1c365893e8d6b1bdc3e745118a7a03d212bc0a5009e04d409485490a8614f42af85590a5204cc12b88b910fe234446488c7059e03fc36385070e561cb437c86ef0f7e1f1424284db0cce19e433588bd119e0b7c3544257809e04d4094853d0abe491412b80f4862b1b1c164c8ff11ee0bbc4884257826a497411e82db0685044609a80e1014a00ac014807300ea04cc0278003000e0014012811105020ca4198833706760a6c14f82950546491409485290ab2156c2ae853d0a86151c2a480d5062a095c07480970592144417789f913ee14ac4fa4511940628142958a00859327ac4f3852b13d1095e014831501c200ac0398133000603d416489e312b20b3c12b80fe862b1b1c3658a3685930384014807300ea04cc0278003000a0094164831504ae03fc4b1895d12aa255c4af84ad05f6048431c927712c2178c35482c10441095e00180050e5a1cbc37786f10ef21dac192825713de0bec4f04315862a14444b1895d12aa255c4af8647095a0b344a881bb0436088401085e307561ad42c188110cb21c4e37887f68a230b3c4f589ed13d2141c256830f8202155c39688050f890b2609982c9061e0b3c07f872f0de21dac12b430f92b601544a942c993a201544f24111826a02940699211094e156c2b08569098a132426584bf024604a4176830506160c3c18982c901d60254389872302221b1c3658b2682231d9c2818111157614445654767957a1444566472396262ae456486cb0a211c4e57586cb15ca2b9c574852b8a060442164c2ed059227fc50889f112b20b2c365828708cf48e407f42c981460cac176846712ce25a44b8896d12de25ac32486c7050e14ac0a68965059206c419281d70ef220143b0452b835a2ecc81d446786560c9c176852b01fe1cb439787310dde1bc437987790f8a1eec3b28713029a1c8c286846708da260c3b381db03ae16f40d886ad150e18dc5444767949a1d9c527498395ce2bac3b3c6cb09091c8e5258ae514fe06c40eb4713834606b40108bb3206a40ec6258491064a2c641438aca8a570cac19382cb05ae0b4c5768a47029a068c93186a8863b140428d85211156229c088c52b25150386099807500e600a4013802b022e0384088804f014a03741949245063a225436ec2990526092a177c2ef0a2119f60dd816b04350c7619c8331050203740528003000e0014012829b053e0a541518943130225f44bd89890992035404b89850c7612c409082c701ca11ac39189830dba1424389848f01610486365825d0ed21bbc3bc87f5064a09cc32b411181c2045c06e802b004e00a403980750266000c0038005004a153c090887d112a228409b867d064e0cac197831d24fe044429085250a4e229c45188b104d2053444b82d50ecd49fe18e867d065e0cac1938117004e00940028007000604cc03a8073005200ac06e80e10a9e048443e81371142225404d88a72502225c94388a30ece0b54458852702251d9e284927f115a10ec2cb861f0b7a1d9a943c117004e00940038003026601d401580dd01c2153c090887d0cfa0c9c23552818136045c45080dd029a06b42c9846b06c238423bfc5b10ae511ae09b9280863b00940038003026601d4013802b01ba045c070854f0242226c33e8327022e009c0128007000604cc03a807300560374070854f024221f409b9287114e044c280851b0a4a149c45588a311620c74364863d0efe19cc34e880710121bc437987bb0f6611ac26a83d0a51712a4221855708ce1ee63e288050f711dfe176889f01ca0c041838723113a22cc36e82830d8e1c4c19280b10efe12a429787cb8dea1f2c2ab528386064a0c44f431d8a1219f41768121004a001c001813300ea009c01580dd022e03842a780a5063a0b1c44f80e506020c1c1818723113a22cc91a86dd00aa1c4c05884a90a5e19442ab87c30f8a1be4377880d0f621ac41e8928989b21b92943c67d064e045c0138025000e000c099807500560374070854f024221f4942c1370a42044a941c2ed06120c4444e88b30f6b1b1c288467d822e009c0128005000e000c099807500e600a401580dd01c2153c090887d026e22543da82e30cfa0444292852724b6228c458889705aa143a33ec117004e00940028007000604cc03a8073005200ac06e80e10a9e048443e87b505c604dc44a809b114e496c44b927b06860914456867d24fe228c940c525022549fe28485c30ecd49f61b780228cfb009c014889510fa0b8c002809b24b6))) (q (q (ReplayFast.packedGroup 6 0x9c4295924b135e0bb407689a5058e148a07fc10101c200ac013802900e604cc00180ff0502044412b88bf1302256414d82a30232278c1878a1084af0a0414c829f054223dc4508887065a2472088c0ff0502040407080a5004e00a403981330006044419e889510fe014408c8053116e230c2868467059e22e414882568a1b10bc19d83370d8e1b2c36688d1119a232c2fb83bf8b2a187219ec29b052a092a19cc57f02b1044607f833b06720cdc19482810202038401380730266013c0018007000a0a64149829f054204446ea833d1bba375c2bf818d02b6086c0dd80f312d2014c4b38510867b04cc46e833d00a20bdc43e889b061e22ba19ec8991106236c477832d82320c3e16786cb08cd0b2602a80531131044607f829f0532027207fc10101c202940158027005201d40998003004a03fc08888bf13022564908811b094e13142658a0b14221434365830e822303fc08080e1014a009c014804f0006001c0028025243a22540288053116e230c08882c9175237746eb8ba50afe05640ab896705c208d407982cb86060d0a164c0a518123c8c6058f250afe05640ab823505c20d0c1848257917602b446384bb03af14fc1b684a48223029490e81d70221078611a81ec83af027c260842f112a02941b780f124fa05bc1d28539117611dc05684a1118d04466ff8e030afe099c0ac40ff82020384015802700e604cc0278003000a044407f88a1110e014408c811b00a6238448b832d17522e9c6eb8ba503ae0c9c16541d7846e075c12b834311aa078416d821b02d20b22196c887013a095c193832f0595095e0eb925b11a903fe12b8101009e000c003800501fe0cf4196832f077e37746eb81511236259c15b80f29237040412b833d022202940158027004a246c4a947cf8a7215ba1dfc11104ae040419e8025004e00ac052809f009e03bc0788303077e254a19ec111020202940158027000600944b7833d17522e944a987cf046e0d0a3e7c0ff000a25bc00187ce92a7254c472433d92de03fc12b81010052013c0018007000a260c19e833f1bba375c0a8818b12ce376407982a50576376c0fa8163231e48124c1cba91bba375c5d2815106860b640798967885e14e44b389550ade0ef4260836092df03fc12b8111020200ac013802512de260c07749858a6e15ba4c1c237000a0b6413392588c3f1b5421d861e92bb08dc4ae897f82d6068a4b7c0a512a6239404f804f12dd25e65e08bc5068525c61a8851d07c525be07883bf8a7210bc260836f08220eac1df896d8b2615ca4b5c539085e0cbc1968517077a15bc20a8411072a08540d54511911223e44898511120525a643e889d113e144444d49658daa187a4a9c05500a648d207fc11104ae0404070802700e6000c003800512ca246c197832d013a013c07880ef24ba0c1c07f842f06de14e420884e512a613042b740ff81fe1b1c91e49658222095c0808003000e00144b249678a2a145c1b04965813a03bc92e82db047a2ea45d2834292c710d41b7853912c30ef420849578da6256a18ac31106060c2418a48e5914a014447242d383ea057a07fc2ed026625e44bf82d3059e03fc263872d12ae1bbc145895f8ef20c92165c31106060b2a4aec98b02d606aa490c3030612093a47fc6050bd91cae056890285a70cbc176813312f225fc16780ff0e5a1bbc3bc8325051616644ab41d7846e0b4c07f872b0e5a1cc437c86ef0de620343bc876503ae06bc10d822102d2178c2fb88ff12421b1c90b826f0649095e08880e10006001412b4955885e25542b748dd913a014446e425784ae37541338dfe84af02746ea4111820203840528007000a009409c80d324221314264811104ae0adc077491b860603ba12bc32b04ae141613380a2822300940529211099213142b385610272034c08080e10056001c00281110146141411b848501e2001c00282671c220d7c1ad857b117b0ef41f245058272034c90884c50146492c16c80ee8223484426484c50272034c08880a2890b121402a8053132912164d4805114f9095e0d68bb31fb104466ff8e0302a20d7a080c0e1014a00ac013802900e601d4099804f0006001c0028025026a044412b82810652491409485290a7a150c2a38549020203a424288bf11a2232446388bd0d8e0bd433c8505052e0a4446688b90c8a0b1c33ec6b10b2f49cc192450591a21b1c463852b118a19e417a88bb0ca20bbc35888b9101a0a7404d86f9119a3d243e184ad06a2155c28288c0890b157419d8337065204cc027829905260a8418a8723090a05ac111821b0b6607242fc85970c3e078c0d34485826625fc70f82ef247d0406052804f026a0ca409485490a8614f42ac852906760cc4099867d10fe234446488c70d8e141c080872b0e5a1be437787bf0f8a121426d86670cd61aa4467467d814a013c09a8329025215242a3853d248a0a0414c829312360a6419b832901ea19f492e491b826648f44bc897f1c3e0b3c17d924e84af095c488c30b060a093a46bc14d03591db66f5809b1c9e235c70e42cb910e248448882cb01fe1cac37c876d0552199c33c866d1236247c28c86a892b7131c2cc4957925e01544774315862a24824aac38d0821254e1de8dd71bba053c1b0493f8822105c2d885fa8a230a0c62e4257822204d40528027005201d4099804f0006) (ReplayFast.packedGroup 6 0x44409088a100a2046408d88e104e20b1c36286d10da6247c48e8ba901360b3c48c42c785c608dc09b892106850a660a6826884e308dc09b88f7062a075c1a186c50da21b4c48f92651239075e16e824c824300940028007000601d403980270056040407f8111026e0294099804f02420b8c13881190236014c0eb84a70ad212ec26384c1053208dc18e834306220c0c18482ef058e241c49d891524a20cb449b896b0ed90b1e18883090e4608dc05682d5121e242c4b586450ed90a6602880a5009e254c47480ad059623720ebc053023604640528133009e0a6416386c50da21b4c17682fb03ae24bc4988927059f12c416742fb865e029429486d30d9e0bec483893b24a22f8a17dc6d30d9e02b4487852312150bbe48280ad12690bb604d8ba8858f08dc1718137014a0d0c18883030612166439182ed03ae24cc4898903125e191c1438283124e12c4196892b0a3614dc2b784350876248c49685090aae1f0c3e287c70df21bbc378880d0f621fdc90b82c707a50bb61718137046e0d0c188830306121664391831d085e095c14182d5120e24e449d8915126a24dc258925106590b5605689050a56242214cc11b00a20294099895303ae23a414188e709520a6436286d10da623c447782cf8c6e142c2ab87b908d90a66217825711d614ac365859911dd09c6099804f05de0b3c44e82710976131c45488af0c9225747274271859e227416a88a503ae22a413888af0c922f8c14c88a885ab0b3c44e823705da1b1436786d10da61b5445988b1115e22b429982fb050e191c2f29217101a1be43bb87e5064a182416a858311ae225a176c2cf113a08dc171813706860bb418883031166227c29982fd0b3222bc3238283114e12c4233832d1156146c4c2432d8d8e140c33c8557065a1ac217ec2e3026e08dc1a1831111661b1c17682cf113a22a43288599115e12b414188a70a5622ac28d84670ade0bf4277876d12ba0f8a233c5330d8e10d421d88a3115a14242f28557242e0cb693887c285df04cc027895305de12ec26384c1115222bc45386cb0a5622ac16588af1152227432489630ed90bf6171811285df10bc0eb88a904e222bc3658283114e14ac4558257065e49ec92d889685070b8c09b828285970dbc0b68022853322bc365842f05c604dc12b88ab0a56229c141c5210ecd095e09b8510824300940028007000601d403980270056040407f81110266013c12b81190236014c17e82370532129c2b484bb098e1304196831d02420a7c1264121846e04dc2338907127224d414186cb0c760bbc0908915058a0b2a233c237026e02b448589050d960a2c280863b0a560d0c24789090a1225ac480431d92520b3c3954299846e0294233831d085e09c40eb8299061214a60b4827e853304dc14c890712721b2c177891505ba0c0c1a186cf1276191c5f14299815a242c28082990d9e243c291c64517c50a6609b834306220c0c48788fd0c8a0a6448485118a361f3a280c28b0d960b141758325121a1de431c86ef0ed2097218ec237026e0b3c48182830a0209c449786cb05de244c16e83430da20c74498450186220c0c49987b51225119e05288f903ae0cb647d80ad11ea0b3e18482ce85fb014409b80a50266013c4a988db085e0bf4253855b0ac215a425d84c7098223a447788e70d960a2c31d852b091e23ac28488e3061f0ef44aa83e285fb10bc028811b02320294099827111de1b2c14581d711d202b446e830f05fa1b44478831d85a2495217ec13705fa15ba187c51b0a4223ac29588e685fb12b414586cb0a72151447588f30c8a0a6446f829f047a091446988ed059a076e19287770ef21dec37c86ef0de220343b087f7242e076c163c6050cb10a6614586cb058d095e0128005000e000c03a8073004e00ac08080ff022204cc027889b04ae07cc11b9283059e227414c8957115d0a6607f81370202009c039813300060014365828b05de0a6444f805d05ba1c141a186e10da21c5445880b105a218e42568120859f08dc0b4821b044606ac2d9896c85330a2c365813705de227c16e83430d9e1b4436a88b3116222b417d864705a217942cb921884e31b4c2cc425791360294099804f12a648d412b8271094e12ec26384c1115222bc45386cb051618ec295848f115614244b188a284e3226c933842f026e09c445482cf0b3222bc3658298859f09c4454889d0b3222bc324842f06de0eac1d2898b1e55095e93781371136499c4ad88af0d9610bc13888a904ae0a6614c831d0add0a6614586cb0a5214e42a288ab1166191417e8299053e227c163c2c70cf219f214fc13705ba0c041a1429985fa0a2c365823d048a225c45682cd0bce49d2138c42f026e14fc1b6856f07560e94290852524f1095e44d813724ce256c45786cb051610bc05288a9095a095c453863b091e14ac28087cf1155095e457889d1152192417b86cb085e226c09b85210ade14a42a288b304ae08f41228897115a0b342f3927684af38747078e4e822704dc0894111826e029409980d32422487404a8097094e15842b384cb097e04440288257046e093416e83032495095e099848514fe2a045398a870c760a2c365848f0a5614245418a7b077a0f941f1857b06bd04460529211097e132c09b80d3012e025490e80f9135a26ac2a7899d136218ec084828b0d96)) (q (ReplayFast.packedGroup 6 0x286c0248875077a04cc2ef81ed029a2b041688655022a25cc33281ab01b6249430e808d182a18146094665851600940258925096e0234066825d24821c7232ac6d30d9e2cfc14586d116820b4436a8b3b0b0e286c2c28b0b03f6022412e87690dde1c7432a80250096249425b80cc8cab160c19f833b035633bc3028cf70c3b16cc8c445f78ada15a419f833b008626ca2fac0210355177e1de86cf0daa2cec0fd86d11682295c2e08cee877b1b3c3698b3f0daa2cec12c8587143607ec3688b410c72177c56040498ada0d0419f8049010d096612c83bc8bc30b040b043bd877a1b542bc86d30b3909663678259158207ec3688b410daa2cec2efc14d05330a6452b454d8af21b5436981910b39096636786d116821b4c59f828b05a218e409e86c504b21da43b586ef0de21fd4403865b0caa15341dfc6270d390ef636786d116821b4c59f82d58c5a33920fdc5df04a21b4436a8597039a1b3c3698b3f16822cec19f833517be18dc0fd81e7005615d42bd8bd10ca6161465183bd18b107ee36786d3167e1b445a086371662177c36a85970b7a2cec362833f065e04f40a681e302a6286c2ec8281051a08c42c385a905aa321c5c38ce319d21a541df802503121d44378877b0fce0c9430581fb083e10ac5498b2f10ea019c11043bf8bbe1b54368859702a6176416a86d30d9e2cfc59d814d1436161c2b6856906820cfc19d8087173221d401683bf1249177e36886cf0da62cfc5a082fd1581169639688050e39166637987e88b2f17842b885de85ef0cfc19a81f0853317045ea40918fd61e8202fc0a505da029c03280ab0112157c1a0832f00be024414c812881230ddc04486d50da61b44367833b066a271c4e189c51382161431b809119de2e74672899f0aea16940ce826885330bb40078019172209d45cf40658daa1b3c2af8341065e109c214841d138621dc5ac80650251017e2b48565090211fc14286d50d9e15b42af8341067e0cbc17b805f0252270c119808310ad017e36a86cf0532270c11482331336017c42b42998ad2159424083450daa1b4c367859507121e8437987fb05322e0411482331566018c43c42998ad2157c36a86cf0d8a196c14c8b6f0036129214cc6d10d9e08a4116823104660a6431c887b00c62ad214cc6cf06760cd42cb806310d6219414c88608b2f1b3c19d833514ea290c14c89de85ef0d142af8341065e165c17b81288b2f1b5436986cf0d8a270c4e285850712182c3cf87f90fcd0bde0278441068a0a1409886d50da61b4436786c50abe0d04197812501ba16541c4879b0f3e1e8437c86f10de61efc38487e70ff601e4305887717062e045b782f700ca196c22686950d362d645bd852d09b5165636a86cf0b0616542c2858b0a9e28d22cac5830daa1b4c3678b810b1228dc2a7c0190a670cfc19d800f03550bde027828502621b5436786c50e121dec03c832510ee0bdc0318ab08a571bdc3a94529833a055a291cbb319c9140e28181068a230da4286c34d0a13471c3c745038ad21594280c089090112a626c8cbc894f08cc215860a891f0b44350446d8fea119e4028802877f026406d432d801a0cb41a743bd86920034196c78d0e82052a18ed20102c90c5639f830f8f821e2a17ec63917bd0bee3b582ef8ff2201a176c6cf0da62b843688ae30c5a2f7a16ac5ab0ae21b5436986d10ada16742cd814d12e21782167c63717bd0b3615d824e859715a41a0833b01ae004406d42c7857e093a162ccbb07da33f2140c6d50da2169c2ec4271800200dc36b82578ffa1bea0edc6d10d9e1a1c27a816082431d348fb836882370cfc19781118042006c10d4101a37233c207fc33f065e007400b821a81c3188c67b40738c56335a015c6d50da216b42ec40298abe1b3c49f40278056009c01480750266013c0018007004a040407f813700e60a0419d833d0dba225445f805100a622dc461850d085e03844628257094e156c2b084bb098e231c46680ad0a5622ec4648291117218ec2478509061e2302070c42f067604dc0528521098215bc29f827081a70a6c125407381fe040407080a50056009c014807300ea04cc0278003000e0014012811101a6225445f80510232046c02988b7118604840ed86c50da21b4c91b88cd05da0b3c46241db814a076c1418257097609c646380ad117605bc93e4121814a22e409086c50da21b4c91b92651199048645c88bf085e04dc0ed8121118a095c253855b0ac212ec26388c7119a14ac145863b1192123c2858509119e23041de841512aa0f842fa85d30ae5095e462842f04ae09c4464852b118d048645f84c10241076e36581db119909c621781370a7e0db42b783ab074a14942bb836083b710bc36386cd11a2232c2fb823b077d048645c88bf085e04dc05285210ade151429f88d1118e1b1c05688bb061204841a182350476055445a88cb059a09c4466828b0c8a12b40ed42718a4204dc08a8e1108ee199470b838f0916384a090c521117e0b1417382eb02aa22d491b850f11820d4493681091fb1034e09b80a50266013c0699211243a025404b84a70ab6159c2b484cb097e26044f18a0b1422283402880530c761b2c14580ad0a56274c504848f13e2283c28585090612284c50382eb077a0d0c20a820904fd044607f81010056009c03980750266000c0038005004a) (ReplayFast.packedGroup 6 0x16dc15d84f50d19036e39986f510161cb437787f50d9e1b5405d8b5f019224f43688b830a260b5c3698b81096e0a3c36283bf0cad02d609780b48193037c0478075014a1b4436786d517060b5c289812f0da62e04362856d0ad215941a0833f06760cd406b87690132022456381030e5e1ccc37886f50ed6202c06486a1027a16f40f880da81bf01d405286d50d9e15a42af834106760cbc06e81251386037c5bd822f127a035c3b48bde81771b3c36986d517021b441678b82816b03342d28102811f023c05d86d50d9e02d45bd84f300ea029436a86cf0ad2157c1a0833b065e003c00a81290942270c5b780a9127a035c3b48760811f1b3c36a833f065e0cd419d8075014a492c49e856d0682021c43b80bb016a2dec27985690abe2e240168a350eda12840478b6f0152270a05ac4cd017603e40788075011f157c052832f068204a436a86cf016a006c00c808e817701d405286d50d9e157c1a0832f024a270c05d8b7b01be2eba05dc075014a1b3c36a856906820cec05d825d127a035c3b48c4084bb1b3c36a86d3170202ec3688b83045e2d7c31b8c40845f1b3c36a832f0abe01d40528341024a270c2b480a916de08ae22684a2823f1b543688049020f165c11740bb8d9e1b54197855f00ea02941a08125138601d408b8ba3014a1b54367833f06760cd4197800f00360064925808f8f1624f203ac6d10d9e1b545c18513025e01d4377872d067602ec36286d31702200c08f822b00ea1bbc39686d50d9e15b42b283e7175a0044047810716be0d44592422b81760cfc19a8049045607c4117c31517a908ae05d80750dde200c39686d10d9e1b545c18513025e1b4c5c086c50676047e19a85bd091e2b1c1348089084502ee05d80111759036e1f283150091032631c828b04b902ee03a86ef0e5a1b4436786d51706144c09786d3170202ec31c8ac708461b54367808f16be15b419f8341010e21dc3d8872d0da22e0c28985690aca0cec044811f01b6120449e834506a20124212822b07a502ee36a86cf00ea1bbc0478b5f0ada0cfc1a0808710ee200c39686d117060b5c28986c50ad20cec35080c90112036c49e808d158e047c05d83ad06a20124115c315171205340168a34823f1b3c36a81071649032636786d50da22e0c289812f0845023e36786d50e5a1b445c18513025e108c36a86cf0ad20d0419d8089011e0322083c6cf0daa15b419f8341010e21dc3688b8305ae144c09785690676041c5c48089005e032606d893c8177153436786d50ada0cfc1a0808710ee01d437787b10e5a1b445c182d70a2604bc2b2855f01760d141a88049084a04145dc83d101ba05841d78be509fe1dea05dc6cf0daa01d4377872d0da22e0c16b8513025e140a03ac6d10d9e1b545c182d7025e1b4c5c0856d0ad215941a0833f0e3a0bf45638075127a12dc14780cb01920094044808f010e2d7c43b802d005e28d459280bb027a0534537848104560d141a88049084a143a05dc33b066a09a203ac56906820cec03a80d70ed230b203ac6cf0da61b545c0856d06820cfc03a8877010e1efc02280470f8501d636786d30daa2e0405d8b6f095a1f1439b86d11706144c09786c5045e0c5c14382ed059602dc06789c30a62155c08f8075171108be3fa86cf0daa0bf456386d3170202ec5b784ad045e1de43688b8305ae04bc362832505961da432b864905da02dc4e182f304922c0a117c6d50d9e0c7c117822b146a29bc16586cf0da61b545c086c50ed2033c32d85830e151f0e2d18bd085fb1b3c36a86d317021b4417e8b828f7f0114023866485f704c417d47bb8aee166a3dcc6d50d9e15b401485fe8f6b1b5436986cf067e0cec2cd85710af225fc2fd47a18daa1b3c19f832f02d6086c111879f8b6617e23b6c6d50d9e1b4c2af8341067e0cec197801f0036008409481ab0346270c2bc876d0b362dbc1b780a916b2014c5f3479b96be026c563478b8daa1b3c2b4855f06760cbc252827f16de02ac176477b89b22dea3b6c6d50d9e15b41a0833f06e600541b88b59010a2c9443b802f00a62e2a3b4c6d10d9e1b545c186d3170218dc31c8b5f01322b1a3b3c1fd18dd1d8665a8c2d0daa1b3c2b4855f19b612842458b6e8ea708a4305474d98ca31fc0fb8cb28e6b0f8c2cb42178daa1b3c10b85fa8e57194c6654723995e32fc1f68ce28e1f02f4908442385ae041a20dc6d50d9e108c20d8b58891f18e424746958b36010c2ce46658daa1b3c33285850d29199636a86cf0cca2c92385c33f0676235a37dc5570e3e1fe43e346f98de61c2a05ac5690abe0d0419d832f016a484400781288def1f94407873485df0bbc3dd46e1a3fa0eda34dc4a508a10bee06685a5020d096e17d825a8bbf32c466a848919e10c5636a86d10d9e0c542ef8b828d2b162c51a467d99460f3c66546658b0e285232ac6d10d9e1b4c5c286d5170615b42b483ad165216140178b988c3b1b4c36886cf170a19245ba45df8b8629c218ac6d50d9e0c521dec33f06760cd41978013003a492a18ac5bf0b8a29ba168c6d50da615b42b483a50b350a661cf835c84b30c540a441958daa1b4c0ca859c83f71bdc3874049809207ec19f833503e207ec36786d116821b5414c8b3a809304f40fd86d30d9e2cfc3688b410daa2cec2b4856506820cfc19d833504b2160c2c285871616)))) (q (q (q (ReplayFast.packedGroup 6 0x1b3c67e8d0519760b1461884910e132d2c2f38b4487130e2438486470c8a29da384c6cf0da60e241768649154d1c163d385ef0deb1ffc3ed46f387d20eea378d1f902cd1bbe2c28a268d432d9c3368b688d3f2dfc519858b16451a363118cfe8caf19e433980288cab19dc33880288c3b189c67346098b4a2d4c3368b508b4b1b443678af115ee19ac57a4595947e179451e456b8d9e297c36a8a5b147a179c5ec453182c22ee2289c60507da2d52287c5eb0bd200aa281cc3f09b233f2259cd050947188468144a1857a1a2223fcccf0c4e332a211cbe50837189c5f143d389b21abc5a943bf877e324a1e8c0490daa1b4459585e514a2170459643bf8d5e32421dec117075b017400091a50e0908c636682310b12182a08ac56b0ac20b8c08a43a9847e020a1d3c53b0d850e2653c8abf15490c7e1d3856707510c5e17586aa862b10b44b042fd886a145c2b742f38d9a1822167c43d01050b2e11486068533147c354428b826e0452143c23f03d9040e2bb829880ef02f414a807681b315642ae83e4811b12ec29f842f0add01e60008aa901c901de25f80d6805300a40078029002e1b3c368856d067e0d04043887b026602343698b850d8a15a419d80d912820a3c25b86550b0601dc3fc87f70e3e196c0818b29005e2e4c066808900f1040e2b6808d0ad2040c1d240778d9e1b442b6833f0682021c43d802b026600a4027870900ed0a0667181f718d509762b68565067e0cd40f683e5023d08be0908164811b0cec014801700320cbc13f86cf0da20d0419d8029002e15a400780d9128208bc07c8ae3011a15a42af84a4845f1b4436786d3170a00ac2b68569020608bc08180290da21b3c1a0856d0ad20cfc19d800f0032005c5cc83ab035603645948a3900662502117c5850b0e2ca451c80430755041e1ad835f0af60f92081c01b005103e636a86d301b70e3c3dd40cb83ce1cd2064c57d23b902ee0d1859c80f31b4436785690aca0d1423280ca80531b4436786d3170a00ac36283410ada15a42af832f00522ca42138585096601e400a80110252271c0648bfb195e30a406d8941007200fc43d8a390466014c1468b5d082e178c30487e90fd61fec05d865881b71b4436785690abe036a065c48116c1032636886cf0abe0cbc1a08079002204a44e3812d00260054012802b0da62e140148b290b0a109c36a86c50ada0cfc06f85a310f600fc1198941019218242f18417044603e2064c6d10d9e1b4c5c2828f096600ac2c284270d8a15a42af87e90fda1fac3e687fb0e421e8c32c80cb070e02ee24880c880f300ac36886cf0da62e140148b290b0a0d042b685690abe0cfc19d832f010a21ec05d8021003e03640948941138e00bc5c58b9900a201e41118ab4817702ec36786d10ada0cfc1a0808510f600a436a86d30abe0cbc2d18079082e03e40b5822281f31b443678b5d00562ad42f4810681771b3c368802b0da62e140148b290b0a2f4203cc6d50da61ed42d140298daa15b403c83e906de03e405d802881f301e407c85e306de00ac36786d1020621ec215823302661b4c5c286c5068215a42af832f004a00440218041025228e44a089c70b0e0a3425b86090fd21fac39080db019502ee0f986d50da615b42b483ab074a15dc2ce816b179647b45dc40798d9e1b44081887b0daa0cfc1978b5d017601e400e810704461e7c07f41078da21b3c5ae86d5156a17fc02a8bfe80f31b443678b5d00f202ec081887b0daa0d042b4855f06760cbc06c81291282271c0298b8b17fe00b42ff87a1147101e605d802b083e1b3c368810310f608cc09986d3170a1b141a0855f065e00940088043025228e44e3858700a6182403c87ed020b1f343864103868215b419f918481771b44367802b0ad2157c19f832f0bc617a455a8223077a05bc00e8021128202ec57140f98ada157c1b7841681bf1b5436983410ada0cfc042803d0076168a03bc233085601da06dc0a9019312945ba40bb894a023205ac6d50da615b42af841106de166a047c1d318a5023636886cf0c3a2dd40558c2e80eb1df43054065854e06da02fc6d50d9e17e2015cbdf066a15941a086cf0daa00ac4ba81150da22e0c3698b810c6e18e43cd402b8da21b3c36a8b830da62e042b68341067e0cec19a832f00ea029402f8087249621dc49e806500922e24017802d164a28d45ef8639158e041c19f83350e16053492b8593005607c2032c6cf0da61b545c0833f065e0cd419d8075014a017c925893d0ada0d040438877011e1b445c18bdf0c6e2d7c4b88b25005e2e2202fc12f0da21b3c36a8b830a260b5c05d8b5f01be041436786d5004a02ec5af80c9127a1b445c1851305ae037c3698b81096e0a3c05a808d158e02240478075014a1b142b685690aca157c1a0832f0e5a1ccc37786f50f3a202c23f8481068a036c024835107ca2c942de805f0d3e0924581867316f611345b780a91386019409485950711036e36886cf0daa2e0c28982d7004a02ec5af80df019224f43698b81096e0a3c05a80890ad2159406d808d158e0cec19a8269090215fc1a287310de61ecc04783cb06ba0e4407c83cb0ada157c1e98bd508360a0420740f98d9e1b543688b830a260b5c01280bb16be037c064893d0da62e0425b828f016a02242b48565066a11fc19f85bd0d260c545d781ed17ca) (ReplayFast.packedGroup 6 0x140c299c24f04fe072c00b82228a0715b4473855f081e199c0e0815d0aca0aec27f860908a6115448084830e661dec391850307da332c5fc86af0a661992281c5650abe13fc3698cc30a062ffc29988d10f8a161c43b473382ba0dac3c887970ffe1f043d3874b0fd21c840b9890302ca195e135824a8c13239c0ae85650cce157c27f84a90c121dec391807307da332c5fc86af0a6621e2304c55f0ada239c20786d10d9e17864078b528b4b169432b85e080e7239c03945e18da21b3c30441c18ada239c2af85730b72103c2db85ad0e66070436a86d3057617846678cfd1a0a33a467a82c50c0a2d543298d028bc315b4473855f081e1b5436880e10bc2339c6658cf107da18140158af30cda2d5a2f0c56d0abe103c357861d00561b4c367860519820fb45ad865319dd07060b085e10ad215942af85730b7213fc22a84a50382030c12741c182c212cc2b981bf038216e447385ad10ea235408f891b8aca05842af84ff0ada103c6218c0319961dec10084d9152d23562b281610abe13fc0ae86d50a66047c6218ce723de332c67884d90c0a28aa43ac8e701c117860ae85650abe15cc2db85b909f217843e7c33b065e0aec12780f7017e09fa2f0c8e70ae616dc2d685e10e6732cc65b8caf197623d4357802a8bc315942af85730b7216dc27c85ad0ad2127c47387330952178435088750eda235430285de8bc315cc2dc88e702ba16dc39984a90ada157c207856509f216b42b4849f03821f3c2f084890c46336a2f0c8db1542143c2f0406980d203da48cc2ed0bce2b6248bc37d069124562b9891386760cbc2bc8577049e242c487c01104fd243691781668e0f1f04383490b8daa1b4c2b68569067e0cec0d183a50b45239e2d984a111ce16cc250862717c924262b6856900220eac1ad490786fa1e3c8e38348920b12441b54903867e0cec0a881a4920315b42b48355074523f600881aa91d323a433248bf917e1bc247dc56d0ad20d4c1d1486d9342014c43648f998f2080467c48f78da61b3c47b8a3b05d923de322865115ad23d66598605196121be4d1805310dd21ce4d8805310e51c8636a872111ea162c2c38b0c91eb1b543698b550b122c3a479c6650ad2157c19d832f094a09fc474c8e90ddd23c60be816491df13cc1e448ed8da21b3c475c4f10d0d23a6328873091cf1a34682479d8f3a339a2f0c6d30da233e46378ce319ee33ac3298b710d26178467e48e38daa1b4c36886cf15de2d145a58b47169228742c3866d19d11ed63da8b4a8edb1db467c48df80aa015c42748dd8abe159427e8569093e1b5436986cf03e6236c45484a9169e2d345a986450bce33e246dc709119e33f23bcc6d30ef11c8636a86d30e411cbe36a86d30e5d22a665d88a91a0921ee43d8c7891af1b543688b451692170452c48d5995e339c2448cd291a31b4c46848d398ca0fd463748c582fa00445cd4883866a0cbc0b082c28ef723144418cb28ef31de43bd89db0b0a274a468c7c5145a161450748cf8da21b3c2b2855f16962d24406866d09fa0aec57748cd8daa1b4454c85c115391d9e3b381f50402322a3b3c76718c121ee632848918d11bbe36986ef10f5232e1b588c9a3421d5a463c693005123161f883f5194d128636886cf094123063498cb4917f09d43148c229173319413a8c1e916b21b402889a09153122466f48a798f609d4618489d8abe15b4027841719fa32cc661876d07de20323b6ccb30912335a377c6d30eda1d7c377488387de330a43dc76d1632161c50644d78d5e0bb43328c6b04ea30a2254c4d7095230ea26bc4d709a630e243cc6d30d9e00ac5be8587145d21de2c48b2090eb1b54368802b16f219b4580486b86d617b4432c7dd0f25218631b8a228efb1df465d480f8cea19a45a847b18daa1b3c3d88c3d19a6135c5508b690bce2d8a406c6d10d9e2d245a5866b16851fc636886cf163a2c543358b1a8d431b4436786a10cae2bfc3358afc8f3f1e7c1b547dd8fe21f72405c4d51685047e2b6856507ca2f64357811e8f9f1b543678cf9199633741f684d30f9d20168c68786900716fc02447fb99761fde3138cb68fd330f465f87db89b20eea3e7d199152d1a8636886cf0d422be23e2c6d50da62c7c5bb858b14551de636a86d30ef11b9e00086e70e951e7e3c986af0fe21f742f7478b99f21244615448d8f16123465b478b8f3e1e2a3e1cb5b15361efe2f38b548e131b54367870915291eee36986cf00562dcc2c28b1c8f6b2b4c3238b468f671b543698b6b0c8e2b62246ccab091a307a3d8c6650ed6179c3b6479f89121244611476d8daa1db23cec62919a51e6e65f872318991a7e36a86d30da21a7a3c5ccdd091630ba3b6ca250ebe2c5a38fc55f0ad212946038bff17f6300c5fb8be70d5e12443b646658da61b3c01586650e3e1624593477d8c5632aa3b5c6d50da61daa3bdc5870b122a1a3bccaad13b2162c542476d8da61b3c0158b730b0e28a23b5caa513ae161c551476989221d861b5873780021e443ff86da8e6b189c3158cdc8e631b54369873123d22b3c2c38ad08e6734143148cde8e631b5436989fb13fa16144f8472f95b227dc2c38ada8e5b19b43358c4c8e43287c510858514111c7e36986cf0cca28da38ec6af0bdd0e2636986cf07111c3636a86d315362a642c28a7c8e17157c2b484a50daa)) (q (ReplayFast.packedGroup 6 0xd041f383c48683032403483d3023e15341a085690aca157c19d8335065e1a34127824d04fa09a4252812908a2026c22a80ef09fd0f4e00c811f8192239c367856d0abe0cfc197811f196632ec65b8c650d5e00a410785730b7212a42078bf704461dec1008a9e841f15d44608cb0823f047c2dc80c911ce0d042b685690abe0cfc19d832f0ae615e42bb891312160aec00884a504fe049400784170446037c10782f71806310c61788f907ea045c4cb42f7829e143c1c4420f99f22ffc3c5814f11be0e2208fc6d301921b5410785710b3a16b447385650abe0cfc19784a90446047c27f82bb049a070c0a682f6823f083c25480690da6032436a85710b3a05cc2cd83770ada239c2af840f0d9e11543e78483023e09ac1178c7918f631bc6338c3517da234c1e9411f841e12a419788e70f9e0cfc11185ad049e06fc5ec8be5023e246c63c44a98aca157c19d832f095213fc15d8733049d12a603485690abe182422a420f841e239c197833f044615942af84a901c213fa254c0c900d215cc2bc8577121615a42af8455089b0044252420f819215cc2bc8577001e242a034c4a100d101ce8d0873c80d31df410780690b7212a4039420f803201ce2b4855f093e159403485b909f215b4473840f0ae21f3c03984d70a06134c1d183ed041d01a6064844d0a9a157c2b688e700d2105c2b2833f066a12a41e283c909fa0aec0e481f10daa1b4c2b685690aea0f6c2cd8195074912a62af856d11ce105c2b4849f0682159419784f9095218743508d0509ae053c15d827d025203da254c5650abe13e42b4849f19f222745ff444d80d2239c197833f0446157c2b684170aca12a41e4844d039512a603488e7065e0cfc111855f0ada105c2b4849f095233f445486a10e1112a6254807280d30064034855f0192159429983c909fa0aec48a45338ad2157c24f83e90a661cd4454801718f6341436a833b065e09fc4538919117d14ce47391de80d315942af84f90ada239c2078569093e01cc25488a9199e135c16282bb00d2236a254c5650abe13e42b688e7081e15a424f86d10d9e140c1d183ed0b4a0aec25485e08747332c2448cbc841f15b4473855f081e032446e91ec80e7239c0398cfc8193128406487fa81c30aec0e540c9841e16e406480e111ce15b42b4855f0942341467e8ce918f615cc00c8417180e0f141fa88fb0baa053c36a86d30e420e8c0b487090e1a19143df44d78ada157c2078ccf058a1b8a107c0e10192135c2b688e70abe103c2b484a11a0a333c10782c50d1a093c13e84a518621c2c2488a9502d2238a107c0c90942341429980e109ae15b4473855f081e15a424f820f0d4222a446d86e3029e05a415d88e28dc7157c2b284fb0ad2127c6678cdf1152202c622420f8ad2157c24f856d11ce103c1079221199e22a416288da8a67032447384a119f9135e63d84a18b6e12820a7c8f70da61b3c3da40c990ea135c06485b9029e239c2b685690abe15cc00c8417078a23bc2ea88fb08a20d5c00e86cf0a661c7c1fa8c0317ea1b8c357837d163914ce6738c290d5e1244299471f8abe0cbc1a0812707461abc6018c43185e328c08b837d13510e8e36986cf00562d6c2c28b10819316e4070856d0ad20cfc19d8c6b18f21abc015860518da03240d28665074615ec8ec44d781c2053c43a856d11ce157c20784d70cce0d042b48565066a0cbc346824d049e09f4252845508a213fc00c812901de026c14546e3980612445f346a18ef60fb45fc44d78da61b3c6358c7918ce1abc1f684d716b51a362b485650abe0aec27f84550bab007425245338d9e15b42b4802b16960fd45fd87bb0c0a0e8c47d91d917f9134e2b2855f0cce13e42b4849f10f6319c1f6880c89471b8c000414f829e16e4269861d0945134e2b2855f0cce16e427c85ad0ad2127c47386d50da2335c3b68ceb19861a8426981bf16c62d9c2e08a60829f128c2998073094618742b985690abe127c33388e70ada053c0e5820f049e105c0b4827d119e0fd438f414f8cce239c2b685650abe0cfc19a82bb09fa48941e3841711f6083c3d881c7029e17540f8461d8ad2157c24f88e70ada103c2818533803a1232281c5650abe199c27c86cf101a1a841f682bb199612a43578b68894715a42af849f01c231ac63c887b0946135e3298c748947199c36986d10d9e15942af8b7116e619b43358afb16ca113615d84fc828b05ec0a241c18c5a18cc56140e1838203842b884a11a0a03840e085710942128a070c7f709ae18740ae81c10f2214cc28188e70f2e11343ce80e10cca1abc346479d8ada15a41d188fb12111e5e0ae81c10f2214cc22889010cca1bbc3ce86af0f2e0fd400b8c028f3b199447386d319f219143cb8365118a28423cbc8e70ada157c3908017082d143628683668f230cfc19d88fc89af14cc0e0815d11ce15a42af833b065e129413f845104962404481879119c6135c673479191e61a323afc00d0699140e28188e70ada15a42af922508aa105c304c017094914ce0e0857102ba239c19f833b065e182415d85328e67005c13f46098ad2157c24f85030cce07042b888e70ada159427e9225078e0fa420b88fb0f3a182400b848c8c130dac3f8879923f615c40ae833f06761d7c3778163034a07cc0a781c68a071fdc47381c10ae2057419f833b065e) (ReplayFast.packedGroup 6 0x246c4b183770daa1b4c2b685730b5e103c28987bb168e2dac2f291de8a27032c2ef8513195618a465b45138daa1b4c28991de923724e420d83770b06032c2b68565123625ce1f2835c9273106c49c84b292b309f43268ade9273258c2b6855f127215cc2d78cf912b2006c20a49718b0617d439047678ece2ffa4b7c0cb020125b6065833f06760cd41978cf518b6074c649496b97aa2edc0e98bbc92c71614015896312d318fc67f49638ca62f8a3c2c6d50da21e1248fc37706ba247a4b0c33f035e0cbc10e86d5194231d467b83cf03ee2a3a2fac33f067600542fa495d8cd200aa4adc37701960df41ae8c9a92b324c43e1414d829a07a24a9c6d10d9e254a4abc4a1096525560bd816292a71a1c34484cd054a31324a0c255029124fe672862119cd24f68fd87d68197106c0658d030836032c494493ba3e23072065c5a90ae615ec25080ca927318845ef491d84d6094412548eb8d121a1c15f84fa8f63169c2b943e38f620eda065c8eb0daa1b442b6856507c6247406543bf877e322a49bc5ad0ae524d62d6891287470e8c653492f99c60df465948eb8b5624bc4754933822e0172498c33f065e006c010822291d733fc2d586d10d9e189c3148d0311d6336a497c6210da21b3c312862312521a1c2788cdc925b05ec0b249218402058a36cc6d90eb91f0e49086d50da61b3c3e1492b8c4624a63108d048f97179455746998582072a165c0210345087e11482cb0fca1fb43f79271043e1f2c34c86b2924b01a43bd8924924f0fb437049258ece47b2491c1fd03ee2fb22cac6d50d9e1652409c5991025248628786d50da61b3c55685e51565247e65f8ca706fa325a48ec57d0bb1246e65d8ca506fa33a2337c66f0cea00a2065c6d50da215b42b2833f066a032a2cac9190b2a290a48cc50f0daa1b3c52d85e714bd24563bc850f0e41244e2be85729217242c5cc817b1721242e0bc818318d524262d583c49207043c08982e30141240629082dd022523f628a84fe91f70b9c0f648f98476186a47bc4c109720dd2479cbf317ea15ba473c4f508a5239639b836691c70ddc2cf48df849a092c152826b232523761f683b691b730a4613834291ab1f743d4875907e207f43ff81b491a30f3c1a788cf8772115c2668452918b47fc0db48c184ce093245fc45708a122a627a84548fd3344c720817d07021fa40b2474d839a1d32453c2e1046a0d0a3fac6910d1214643fa489da3fe06d243cc43712c921de13182b090eb090430d44db9786136a407c26b02c920361bf8d4e90171ea41dc461f8afe187c122824102ad1c2e00587730e151ec63d887ae8fff0edc2e185ec8ffb0e7c5d947fb88a6114424a87c68ff31a3c344830d074d1fde348868705be18723fac2e50c391fc614b85d48f93114c228835b09d21f2236dc3ef0db51fae1e5835a8db71b6c1b347e986d219242c747df81c601723e9c577071e0d723e8c4570f9f1dcc1a7447588ea114a3e6c4cd09061152150c2a10ba91f2625d84a48f8f137c274856e8f8b1a3c30e83270c111f063b9834a8f7f000c25147bd8862186a3dac7070eb91ece13a81668f631bb40da470182f21c023d1c1fd03691e76216835c8f2f00143744791899a0eea3c1c1f502cd1e068c881b48efb12f42ea4777a3c606d23bac5770ae51dce8e380008ecb13341dc475383ea06d23a8c38106d11d360b981568e6b0e146a64733831e0552394c3ef239a0eda393d20d09451c7e001842685630ac4126471b8dda0a940db47198fea119c34e4711861604a2386c1d30e111c2e1e7845b23891c260c18701800a051a37fc6df00021d6439d86c9836e052c15286c88dfb033c04f46eb87d20eda371c2bf04991b6e1db86d786ee0f2c1ae46cb875246841b446c984a20932363c3ef06d51a862f186a085930b2447242cb8d9a0b2a361c7b30055123e365848e8d8301a43a646bf8d9a1d4a32dc6cb0cb5196636586588d631b1c35846b38d8e1aca03dc13300f5182e366860a819b04c4066469d8d921a72303c6cd0c0d1af63c187728d771f343d144278eea109a35ac7750e351ab63ba87008d571f0439446a98f821c62353c7c10dfd1a963f587648d371fe43de468d8fbe1c9a331c7df0e2119863ff87d28cbf1ffc37e465d8ffa1f422abc7c90aad129e3e3855680031b5c00044278dd600021d4c6db00010476096811c8463109c11843158a720c521d3c6cf074d0a663688298862f1b4418b413b82760ea2167c13b059d04de36684a6826b143c90540878276021a040c13b0101021609d8084810704ec041410f826e043a086c137021904a609a8128824b04d4092461b8daa186a09cc6cd2305035609c80d481af04e406b461d8da21ab2304c6cf0d85178636986628bab1b4c33045a58da6197a299c6d30cb9048e09a8122824f04d409345038d9e1b0227cc6cf0d7d135e36786bc89a71b3c35d44a98da21aaa20cc6d10d51104e36886a687a71b443524077827201da1a0c06918fd0c963fc875085a30c942ab86b50f01089619282a924461dda10fc3250f061e020cac4190aba104a08fc21f06560892034c4a100d103262af856d082e33e45ff877b029d01a6064811f0a9a01a42b4855f06760cd41a085710b720654168868d049a093c134827d08ee1a6a1a0c55f0ada239c1e98417019215942b985750aee))) (q (q (ReplayFast.packedGroup 6 0x5442b687bb0aca49242bf857101961b5436891b5020205346778ca10c0a25841e7802b191e2ce433484a11a05053606586230c4a05343028cf519aa076c636414d8daa1b4c36881c1158a18bc5bf4101a36a15b43dd8565041e4924024857f0196063c080828d0c42328c6788b9f079e0e140a6428d81961b546778ca1173a18141e783851609083e024833f0676069400981ac836700244a04101809217d4034404992de040402491b50c0a054c49f83cf026b15dc8ea4049a36a012401481010bce25bc30281b3026a1eec36986d10ada157c10782c5165a2a4450c8b3d082a0db4037828d166a26d432284ad0a5e0bfc32c87f324e2106c35842c58f76032c2b6856506a60f82107c6d50da6168c8da896f041e040636886d5009206cc5ab813512de040436a86d1058a2ce41aa86d10da61b545bf80290f76032c2c0867d0b4619141b68b6c86ab1b4436a8a330da62dfc014857706aa0e441b68b6d17a2191462c8183173d0d562bb869f17a10b163dd80cb0ada15941f24049836604d44b78101236a1eec06586d50da615b42b282c507c2054c2c085a3009200ac1aa8b3716560db459986450c5a33fa1aac7bb079e468c33e404986ee17042df856d0f76159406583e10092179c1f18669096615c436886cf0d0e13341d987a5238e128463e83d118910b163dd919d058a00ac0d9896f020215c436886cf06aa315c3348d030d0e1a2426682a50942323c0e986d9036d0d564b781350d2624a42b886d10d9e1a2415f81610c42008463c41c18daa1b4c0e042c58aee25bc8da820f8c0a24fa0d9c13512de46d40a983f1036615dc107860500362fea107c13500360efc0d98577236a054c1f883e9026a040436a86d317d62fec600820f06aa0e441628b8a877f46d428783e9077e04d21e8c00d069506ce2b687bb0aca032c1f08153026a25bc8da83d103660fc4015856d0f76159406583e10daa1b4c23f83cf11d911fe2b685690aca157c00d88f287a3143c1f483bf92621f2a162c18310c228c2107c931122906ce2f2880282a71eec8ce413592de040406587bb236a15c436886cf067e0cd403481e9026a1a1c34484cd054a083c28782c5077e074c0a981b30eba1d543d6873b07a211fc64b800d029618cc663447f8d9e1b442b881350d120a948da820f0a1e032c3dd83bf12de040416281d303661a1c266875d0f5a0f4419a833f00d207a40a986d50da615dc3918cc70c0a1a121e8c335067e032c03481e90f760b141df81d302a60fb41dc85bf0dc232d21dfc06919020fb41a042c598a20fb4627420f82020cd419f80cb00d207a43dd856d0abe103c4b791b50daa1b442b2820f14ba2d5c30285c3165a0f842bb82c4841f040419a833f019601a40f487bb0ada157c207896f236a159410785c507a20f841a985770e420b160478c86841f1b3c3688571026a1a241528687099a040419a833f019601a40f487bb0ada157c207896f236a1b542b2891914b618142df83d107c215dc3cd8c86826b1eec09a847e82a71b54368820e826b040419a833f019601a40f4896f236a1b54368813507da0b141a08c4f03a6054c107c0290bca29b20a9c7bb12de46d410787b50e4504d60808335067e032c03481e90f7615b42af840f12de46d42b28153123204d44b685c50d260f441f0835306ae1c84291415382020cd419f80cb00d207a43dd856d0abe103c4b786d50da2054c4b68c9314ba296c2df83e282a701a43378655189a0efa080c0cb020215b43dd8565249215e48da86d50da6127c6638cbf0c0a23ac39585c50c5a18cc535815315851cae65f8cc70daa1b4c368872b16fd23ae36a86d3142e23aa24fc579236a24fc47a83cf0afe32843dd849e91eb1814015856d0f76159492486d50da623ac476cb3712d21b543698a1691d71b5436986d1167228642c38b3c85970cfc19d80150595023e065808f19c1231e67881d318b11f2e01486d50da21f2c54e47bb8f7646523e1d26b01651eee2b888ed08451ed6302895c8f0b1ed402e43bf8196322464983bf118e323a370c34100d2032c36a86d30da20cfc19a81e9189e074c53686858c5a29aa31cc0cb067e0cd40f6856b119a2f640fe8bbc8a270fbc37043a38a262f7c8ce80690c720fa436a86cf177a188c1d18be48c731b5436785f90b5e24aa2efc62d14a5144e5ef896f233a15b42af840f1796467c36a86d30c0a0fb43c28b54893f188433e414d81961b5436986d1067e0cd45828b09160e127c31c85871492053455b449f8daa1b4458285c116110e8e2d7895303e617ea0a6c14d140d09f6289856d1272157c48d83a30ae616bc2078963093e120c22a868509ea093c0b085df196631bc13e878a8bbf01a41bb833f065e1f0c10e81690cca25d439045138ada24e42c180cb0aca0f9448f449f927215b42af891b0ae616bc207896306ee160c36a86d30ad2127c5b58b55094a47242ef8cb3125e144a2efc6d30daa00ac034833f065e1f0c4ac821c893f15b449c891b0ae616bc1bb80cb0aca23d41be849f0c0a0f944ad449f819615b42b2849e8a27032c2b6856507da127e4b98c9c8747246c49c896306ee1b54369856d0ad2157c24f88eb0b5e103c1d18b6b0f762d1c2f285df19850e8e2b6855f081e144c1d148eb8da21b3c2b2855f11d525d632591c88bbf157c49c8569093e) (ReplayFast.packedGroup 6 0x5400d9211025202140d5804306de0dc413f804900a62f9c5c58c0302fa09d44be89f7015222ea029c33b065e057413f80610e5e014c0be8b9f04ea2e32029c987143a014c42f406186760cbc0ae827f0ad24844030806d0c9e30ba036c275015a02ac5cf817d1129018636a86d300be2b544f9858715ad017e17686d307e221bc3228c9119f201462d9805e80930cec197815d04fe157c09486d3067e0cd45fd88db19ce053c13a82ed10da19144374043867e0cec0ae8015035615b400d8085003e008c8ce802b065e09fc0218373127e09f44b886650e6215cc0248c91180616cc1f88cf88093157c19781290da609d4323887317cd010e19f833b02ba00540d5801b0abe0cbc00f8129004600ac2b68375082a010c9158c8680870cec197815d04fe00ac13e86ef11d21cc46178b9f015a05f44c0402998d623a463c4023835e0cfc19a80cb03da00ac065856d0abe0144014802300420e8c208804302ae15340b58bfb19c21ee43bd8ce303fa2332021c02b004600841d1801d0052014436a86d30ad2157c047859d02da05ac25287b90ada157c208806d05ee0322011c02900a206bc01586d50da61b3c19f833b065e086c011848300c2010c2ce808f0746007c13f806d071223a4024836f0bfd01b606588c6808700ac36a86d3067e0cec0d18043034901860118483035e00a419f832f043600ac36a86cf0676055c030801f002a06ac13f80b50bfe01241c48be280c300ac0ab8023035e00a419f832f04360144065856d0abe0cec1d184110f72012403681ab00c232c45fb877b119901860158029035e0cfc197821b0f720124011848300c221ec3b686a123d901b619f833b066a0cbc008819d11b632bc2488ce6804700ac036815702e6008a036c02900a200ac36a86d300da0e8c0538695011d010e021859a80db06bc19f832f04361b54367801f002a0b2c053806d009217fc1b9927d0ddd01b63bc83710ed501260d789230ecd008e0d78029067e0cbc10d919d0056032c36a86d30d9e15b42b2833b02ae008c00a81ab0b3603e405a837107c217fc0248bd9177207dc54640238056055c0d78029067e0cbc10d919d01960e8c3dc8023033a2fec6708caf050218d43944023835e00a419f832f04361ee42b6855f082200ac0ab833b0356008c05d802b0daa1b4c2cd8377035e0cfc197821b0f724674065806d04d60594117874719622fdc46a8cb280db06bc19f832f04361ee48ce80c903ee01b205dc0cb18da2fb446988d680c30cfc01481af065e086c3dc802b019615cc22a85bb09ea14c2011c02b067e00a401181af065e086c3dc80cb018615cc12785bb057e220c5dc402980a200ac36a86d30ad2157c00c801b002e003c1d180a702ae056c0b9854f00c2166c1bb84a501961b4c368833b065e09fc05d86c3023603fc63685c1005218fc5b8411b86760cbc13f86c301961b4465888b90b822b7207fd1c1045d02ee5cf8cb706d2099c3cc871f1831029e01586d50da60cfc19d80bb011d018619d832f0032005c241827f00364674015856d0abe055c2a7806100da029c20786c10f1607dc17b8c78814f018400d86d5002e0064241848d233a06bc06586cf0bfe0fa422a84cd07762ee43d3825d231a2f8c328816480db00ac36a86cf071231e465b91ed07d217fc8e44061802e006419d832f04fe07cc5dc824f054a46c40dc4051835e0cfc19780ff0032014410e806d00be16bc211405181fe003c00d856900561b54369805102ae153c2cd83770676005c90883a3003205cc8ce86cf0236063c2f185fb0bfe16bc1f4806b00c215a42af833b065e129413f80a7091a115426683bb049e1c6c3d740a78daa1b4c36886cf0d8a264c4318a6914ce299453188d9148a04b417f8535085608cc25b828f242a029c10f86971861063e2b6855f081e1b042ca8c6f18561e2c117827519f1046e8ce856d0abe06d43ab918d0236103c2ca816318dd046e3678a430da2290406586d50bf617fc2d783e907c61cb431a8cf481ff00ac0288157035e1b54367833f067603fc010811b002a06ac05a85ff0b2a2f62028c1af00561b543698051031e03fc5f58021023600541658c47171e16740fa8c5302fa27220c7c02b0daa1b4c19f833b0032006c00783a303461674629405180561b5436986d1067e0cec02880190036003c1d181a30b3a242c4e782d5139901460d7802b0daa1b4c2b6855f067e0cbc07f8021003e046c00a82cb025202142ce890b12ee21644e4805117da2e2c080c701000a46aa07fd19d035e00ac36a86d3067e0cec19a832f074604043dc81f3043605ac07f81b50b3a236c3ab8bfb195e339c8d083ef120904062b6855f08220cfc197810104422ffc3bd856a82c30c3c1a641538b6e1a62015c02b02a505360e986fe805715c436786d5005617e41f485fb03e6108c4a986d10d120afc36786d10ae21a241528687099a1b5401585fb03e617e41f487bb0aca157c19f833b066a0cbc0b084fb094230dc62f821717de47d449d4049867e0cec19a832f12f20f3c4b7402b809200ac2c985f6826b09fc12541018ada157c19f832f082a08842ca402b8f764674015814d12de04d45ef83cf0af20cd419f80cb03d215b43dd85650aee0f8408080cb0af225aa09ac1350055053620d895682031b4c36885df14a900ae49f8049041e)) (q (ReplayFast.packedGroup 6 0x1eee3128de88f73001c68d47b5821a0b7417381c88f4339440058dec881339ec2048dc88df714ac3f740cd8df603323cdc3cb0fa11e2e0d581548f0b0fd410083bc8ef71244059477989ee0f223b9c0050e191db63ae87528ed70fd43b0476783fa0fd4435476583a61d4a398c25523511cbe2b8823a8e5b05ec407472b8c4a362a391c62522350966001837f04b11c861bf83668e370af40e447198c4a351a2fac5ed0bea255238bc62321f51c368d5870c8e0708e402f42fd801a060c06383850c660bf401b46f98ee618ca377c80b0f111b86244836a8dab14e447e46d38ae20ad4127830903951b4615682e103911b3e1be86ca8d8b074c8d446c3853612fc9084051870a060c02846c1841205c235ac27702e1120625c8480895b09a415e84ac8d5b0c2401146a18602017a33fc37f06d10b7e33f82df083107a61e4850f03d11a7e2ac855b0901172e2b885f90b961a1a091c53d02451a6e2b885f90b961a2234cc29501ad1a5e22884550a2a120234ac51907a50bb610882ec8d270bb402f447d88fa1a1628a851d078d19f626185328b2315c41ca859100c214ec2fc466f86fa0da2334c49708a1083e15e824c83b713c40ed820f079114261a7850906d519963d4876508a9196615d824c8cab484490e8651897e0dd22e1c09d2466028a2dfc1f711bd0ece00383b280eb04cc03a428d87160a32114c2290b8507b614981ec88ff0f6c23f454d8b5a16fa0d4c5ab0a99069e0d48337034d108e2d98422893f0e6c24f40bb8b4e02ea0b5c29502d5063e29b818e83b716d40ed432f8af20cba116c57904590b2e10882ca8c930aec07b43e38b720f1a189c2e706850a8e18983e2810f10fc04340c9854603221b7c30706dd18fe2dc81ca8c7315fc1ae43178a4e0c5a31ac1a50b1d18ce0038385069918be306859c8c5b0fd410086f08c0f12441b445f78402475c2f785f58fba1d1a2efc5190831170e2f482f282d308dc1848169043501d6119842b00e916fe0f181c48b2b169c92645938df201ea2b7c7190cb5129e2da85728927129c34d8492855f0abc126456d825e04cc0968835008e251a2b5c5b30bf915a60fe85ec8acb03ac2afc51b0225153e2dc83c48a9b0f6c1e34531a3ca06da297c117015d148e3c281b88a1f0f1c21683c889f7098c12644cb87e246ca25ec2bb118112de279845489670934256c291049d12862da87f6841f10b40568455041e114a24fc46f176512362d883c888ff037c29c83c688670e3c2bb859e884708442fe441ba402051a033c43300cd0ece1c28653069a0ecc2c7441581de0b6628d828a83df092c16c824e83d707ac19981ee881f0fbc3b041ed866e0cc4148815902aa15f40f643e38a9204a21f0c3e3049e1c5c182812709360f821f1c30b0182049c1f0c53d08a90efe18685410c110a66172829887670c3c3ea43a3862615240934389832215e414e815880cf08e4033808286df14ec34184f886ab16e41848301039508ee2fc86010476259214fc537053d0d4e2dc827d038e0c0c11b805e8687149414543418a420a2a0cdc19b02b10cfe1c2834a8677115422984b909490cd628e8060865f06440ab42fd8d5a1e32115c22b0b1d0bde278845485db072c16d81c685ab080c12081c6859716cc30042c5887e091c041429f89760232147c3f107750a361ec838d00c1030618580c10a8604a2140c3f107761c0c02e427d8b72072212ec23d05b6017a12cc465069908b60c885a0845748243ea421f8af611dc1b0835f08a2114c1ce8537011908762a18122842f02cc1b586b50f31083e25c81e98a7e01820edc4f1078d07061e783b6834b46348d083690c9205920a7c5c1029d068e25e85e0831f12e4115416b816e035a0a7c22d0c0d046e2a080ff861a13e207cc23f03e1037e1ed8908810f091c04340cb82fa163c49e81648193132c06b40c389e2114a05dc60d0bf902d62908452815b145c28e8452815718342ee40a98b524932011c023114d029e01187fa811f008c3e3408d80460bf2042c023011901b6011896680d3008c14f4061804615ba02fc023068500ae32885ee8047008c21185b5005615ca029c3cb07d20f12028c00d04b20d32024c5b705820722021c2a7037100a60e981468047467401580cb0daa1b4c19f833b066a0cbc0118043005201a41d183411912317c64380190b3a02d45f7816b07de1ee431c40298086008400d8bed0ada0cfc00a80850abe0cbc00f812900561b54369833b04fe31e4014837306e2166c2fa8c6b04fa25c433287310c8e21ca014c043004231e419d832f003e09fc00d8bed00460cd419f8c5f233a00ac36a86d300921674014836f029e0fc40288c6e8093010c0108c7906760cbc00f827f00362fb400a919d00561b54367833f035602d40a787a107e217fc63740438046467401580cb0daa1b4c367856d0aca010c2ce859b0092007c00d80f906de0dc406f87a107c217fc0298c0319e233e433e820107e22a2a029c33b065e057413f86d50d9e17fc2af8129029e0e2417b8c2b17fe09d402f88b4809300ac36a86d30086166c1bb859d02e6008c03483410092005c60e8c91092209d4117404980460d0403486d30daa00ac021859d02ba15b42af84110f422fbc3dc89248087008c02180690746321a021c15d004646742b685690abe0cfc19d832f003e) (ReplayFast.packedGroup 6 0x8e403486a1052e262467641bd8ab604b409888b1025e21f40998819177616e40df8897037a228c2e28bd2837b10e429283e483372eec2ad85e7026604b40988819025e21f4095889f01f2066c26b85f3062e22c433885b3037a140c44b855d0a7623e445588ad0ce6170467946718ab604b409884d7025e21f42f983171162227c5dd85e7026620640958993052e0a444c486711a0117ce26b8bbb0ab6179c099812d02622064097887d025616dc0e4899305ce0a5c148861b0adf26245ed44d7833604cc2ad812d026220640958bbb025e21f42f380f9113e154c2a88321063616f42d681c913260a5c1488293115e225426b86670be622c44c4856f0d27162c2f5c03d1141135e0968131113622bc097887d0aa6154419085eb1162262424788070e26196c2c388ad0be2135a2f5c2e712ed066e099855b025a04c440c812b177604bc43e85e7113e22cc0cd85ad0392264c173829705220a4c457889b112a1a4c4bb812d02620a5c14885ea8d2704c4097812d10fa0b9c2de889f0aa20c6c18c86670be622c4345848f0abe200406e89628be704c4097812d10fa0b9c2de855506460c6c18c85270b9e044c45680dd0b0e182c4c082aa833704c4096855b116604ac5dd812f10fa04cc40c85e701f2227c0cd81c913260b9c14b82910be61a2430dc5270c3917ce098812f025a21f418b85eb916226244ce419b826604b40988819047204bc43e85b70b6606f418b8897116219b467985c50b82228c45684390c3503e60e581c30ae216b411f82e701f2017c148819a8bcf04c4097812d10fa0cac1848301061a22640e58915113e22cc2d685b3062e22c43368cfb0bd6179c45287bd1159156e5dd812f026604b42ad85f30d260c24180830d039624542d68039106a211442b8095012e0c5c421884d10aa18f44cec66d1a01265611f8239038d264e0e581c904720b9c02f469380262eec2ad80cf052a09fa2f9c0cf0616003c92281290a7a0aec126809501e9156e14a85f3061605ac05b855b0d2604a2425c2bb01c2093401181c88d27006413f45f3852a17cc262801101ad184e1b28bc68be704cc09685f3007221322f9c5f300ee114422d804106bd113e03b810f0a36113a22dc45b193230442328cd888b7116c606845d193d116e22c845b182d17ce03b8451001e15c414a812b026604b400a8011008200fc01c80d701922134427884710a620f42b3855b0b1623ec2bb85a30be6212c1b28ca9181e116c64a45f3882e10442f9861306aa1a4a47dccad184a122c668423d847a23ea393c727015d262e641862519192626098812d244e226a4c3c24908a6026c07a489185c60a2a445c2e30681067e14a819e8cd704c4097888b112219ac44946a185221a82356c1f702c5107e148841f0d5a4882353c6a7061e00dc1a680c50e1f115c05043a1813a4a140504213854a09320cfc4bf0e1d01fe03f819f0742013204cc09901ad081e1098206841b16e415a820c930b120422949738d0a25ca4c1c5b9038d26062cc876e92ff093c914824c92fb03bc185824e8407062c10141f183e216b40e549798a4e044a4bbc5270831080e0ee82030ae2055a101c1dd0406071a4bac0c70006024a4b9c4b903d125c61c088e482ff05fc0a4496f8a2a12e429b8060853f0d7c1b0829f08a50cd61af835d09720cd238dd09904024162366c6291c7918ae3158e908ca3074c71c462f8c4a3a22035c06b01ed01d6366807483b716d40ed42ed8b660bb220fc5b70e3508a620f8228899315d4317447f8b5611fa1cac4c90ca102361ca808c840f081c02f496d83e62452441c377110525ae0bd814692d310ec43a4931a422158408948ff833a0562471c93111c5219647f886506cd238e8d0918d06ce238c0b147798b6a1de24b3c2750f0521ee08b887a92cb18948654963a4460aaa4b0c37d02f608ba057c12d026202ba4adc43712b525762d0895b848a186a4acc26b1235255e3a5892092a716b40f282b30391251e3128629203125063128fd4927f2aac1d4493d89aa0eea49dc54109a50f1e2d583c6927318342cf48e382e6238a498c6030bd924be37391d692571b9c3c14929800e1ba2272c11701cd0f1e1fb840100c20f7427283c6828f0c740a349258c121a1a491c6252171246e08b891b09451a3608b868d0945247e314862520a5246e90680b2923318946e7474d83ee06d43a68162922b16dc0e5490b860e1822484d0c70c424312482ce790c4239da47acf5d0c423d6a479d1410c4244fa476c3f1113923ae8ff918691d3429c2ba90a491bf445c2ba911491b744842ba912291b340fc2bc912a91af116c319871f0f1923560bd840c805305ec01448d384020172466c7a703e6466a463c1f5077922ee232863291730ddc22b834c916b18846d248a783a606d244ec1fd0779220e1e583d088c307f40dc440d8dce24821ffc40d07fe01821c1c38308c20d3243dc0c501611db6374876c90e707f444e468d8d1a039a437c17d02c521b626a91ba90d718848b14863801611943e7486187de46ca302c3ef239d17d630285f490bf120c3634859a28a15dc879480f9ef615e47e1480b8f5e2372401c00d1c291dee08b877a8e63002439847fb8aea39f23f9ce7d0aee39323eace710aee39123e8cfa70afe3dea3e5cfdd0afe3fd220dc17b083625523e3c6251cf9))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf6098803b025e04b443e800f0616004415181290aba151c09781311112224c0998817058a020c446823900c500ee01e803b06160a44009890e807b00f401d81d7049a03a4037403d807600fc01e80e9049900fe04a811502d500f601d830b016e04942ac810f012a075c089403b826604b4098803f103201240d7803d027a011c44b82e7050e16f40448131025a00fc099803b1031011e099812d026200fc40c803b039a00f402481af03da04cc0968131007e2064095815505c601dc44c81b1246100f6023803d05c60aba01ec049007e04b409881af007a025c44b807d0266206409580c900d21a8405740c9809200fc0968131035e00f404b889700fa04cc40c812b113e06c444c8077052202be149889b112a04fc044c5eb025a04c444a81331032009404488ad001e0b1204bc2e703cd00f6099812d026200fc40c8049047e08e41218247112e226444a88ad00fa06c444f8133025a04c401f8819004a00f44508249011204fc44d403f807202bc01f8097012a04cc0968843109a215431e8bda815f00fc04a80470212042c371841881130c8c190858904621bec0c4407786121c0a01fc039025a04cc03b884f052a00540088041007e032406b8847107a214c262858b109a114447d8bb308b5011e007804680fb074c5d8404b8afe055a023c049025a09ac03e80890096011402380f9019e025404b8155015e26344c880eb06b6263c1a38bbe81d710e42358333010502be09680af175603ac4bd81410e4d03ae0a18726815f04bc099812d18662fa460d80eb015d03e6025810d021e0ccc2b18082809701f4099812d009601dc086810f109e0bac17185210a362154421884d089e214431e844319b1012e099812d011220fc03e8295009206bc13580cf012a025c07c8169108206c442282dd00d2044c0258525109103e60968133108620fc098812f107a055409f8c3317d2306c29780eb8e2a48b4392805903620392025c133025a21341e5804b0326211c1ad834717e207d4631408980fa012417380eb035e1544190831b026604b4086855f0226022404a809710a2149c421884d10aa18f4093884506020b0c33380f8824f18f42a88321063619cc07cc25b0d3901f60988133025a206403e80eb85ce04ec2b1811280fb04cc0968131103201240d7855506460c8418c854b0256009444b807d113e06c444c8169061208e4110821b112a178c0ae827700be0bac17188b1113604fc0c283250e6630cc40887e7054e1acc0a788b30be222b203ec2dd049201be0df810c8093003c03e855b009201bc0a9830b177606ec098812f0ab214f42a4854701ea222491282c1056612a43358c05199a0fbc00a8cb880fb054c09781310266156c02488170616003c1d18127058a06f44498547111a08e444480638bca17fc5eb404981d601240a9830b0ab62eec095806305ba043408983a10ab21a8403e812681d701240a98bbb025603a4031c30b01f208e403181c7010501260a9830b0ab62eec0cd813102660054008800f248a04a4151804901d203ac2a388330392208c13e882d104e19e42d98cb9199a0fb467d419b85ce01bc0a9855b177615940078011026204cc416830b0256491409482a3033603a42ac855d0a8e20cc4178823104e489433c829707ca212c41285b7076233320cdc30b06360c642a581310266030492282a3105603740748833104619e432282ab03c61ac2037c1530616156c5dd831b0632152c098812b026616b40cd81cb039208d40f2805f052e0a440ef856503b2208c416801100de004c00783a104460a8c06e85e3106619e415586b303c71af440a406f8aca04c4099882d105e2084189828b104a0f8c2ac8521025220a4037863b104e0ec466241df861604c40978133102e0766031813b038f15740ddc0110251066e5dd85ad02a6156c098812f025604cc0cd81e503be1a840e381bb102d071e07487b5037f240405041bb82a62eec0cd81df0376003c0de41bb85762eea0cdcbbb0b5a16f40a9830b0ab60c8c190831b026204bc0958025038e066c0dd8063037e22040de89530d42017c44282970526223c43f813f03b21d8c19281890b1600f444341bd861606f20dfc063061603a40dec1270aba020a0ddc5bd0ab61544191831b026204bc0958133102e207407482dd00d21a8414b8293104220bc40d813f03b21a94404848f12f220c20cdc131025e04cc11c8205102e03a4008924482a7156c5dd8131026604b440c819b037a16b44ca85bd0262156c097812d10fa0b740998819177604ac03486a1052e0a4c44d88af112a06fc44b81bb03c6226418b81530b16161c0bd88a1115a0b3c2e78019131231c20a9c131025a22bc44d85bd0aa61544190815311622624247846d0cb5054e098812f025a21f4293811302a6106218bc131025a22bc44d85bd0aaa15441918321004a0c5c0c4874f064a119c3f3848f0d7e22c42e788ac862f04c409688af0b0e22b42e7898918a906fe098812d0266206419183210636009409f81d90ec60c943498188837b04c42ad812f025a21f40cd82dd0c3604c42ad812f025a21f40cd82dd177606f445185250576044a0dec55b033604b4098812f10fa0b740998819025606f444b823f00d21a8414b856e837b156c0cd812d026222c40de812f10fa0b740998819177604ac0e685c5038e) (ReplayFast.packedGroup 6 0x12fa189c201062510be2da84f107810d861f887df051d02f62bd83db01be11fc1b0835d085e02f231fc6231f0900f614d803c8987073401d41979f0a18847c34155832e05521cdc4c30735184e2ae85b10c2518f63c687410f0e463430ec165123a05a2167c19d073e0b3a290c4f3078610041fb845308aa0c1425c852100c1104e1c785770b36130c0a14257892209d43164037800e095c39d91c7006e031420941bb86ee06ea30dc6750bdd184e203823a8c1305e46b045f385fe1ac22f8c3d500c117162e288c08bd705ec18e45e780aa0d4a11cc4e70aba1564477823907850b8e1fb82e28bcb15dc1a945e184ca0ac22ecc45508a6174624c847300c1173e2bf85c584ce034e069824a8b8318946b745ad86fa12fc33743fb87f60f1218fc437063d168e90680b08b2312ec22843b588160ed22c5c24d04960a94135812a87c700341f14589822e4a2210ec21d08a9161e3148d228adf001c69086211a4515b63118d248ab7363c3118d8a8aab35bc3108d708aa70fd4432454b8a96154600580071a11152e6ee80031a25152613f818b00bd151e2a38d7700063d122a3c00b000e34e22a1c62522a114e677a86251dd914be1fa889c8a5743947f88f9f1dae23b487045298c4a42aa04cc2770131131e382828e88d348243d686da85df1a741778468898b131c2ea40d38602056c0ac829304b9022604484c50d32034a293c2bd04fb093413e824e86ab11c4334434389e60f541ec847708de018407882378a8612da078c0f701e20b741a1421b8f460fd44648366835708dc10d8329035509f6148863f04fa0d54011451384921fe201ac03502c510fe21f84390b2d140e281837d1019140e39a8ffa863b0c740a4430581e20c1407a44d78bfa0c442fc44bf890622fc1a6434b879e144a0b0c17b02d1014e904830f06ce014c1a540cb91e2032c3a5863b02c10156279805508a912a623b88e6891f240c04f431b8d86027a02ac57109e60c6a01ac055006911ee29c831506b610bc208845109ba021223cc45506370c6c229446d849a12cc011446b858e0c6432c445b85721a44186824e84430c9c199822086230c4427c444f88e6114a1cdc39b17650c1618281288887147421a8060883f384c71881d31cb1106621688bc882705241a682510e1d0ffe237806087c7001c68643c986660c9c0e481c30b66088a1e3c57512710ed61fe806087630034004909d08ee3cfa1d3c179000a24fa1d1c00d234d0e5e70481d31c010d9672686251c890d4e23b824286a313d416389870dc50c4e3d98117245d01b629c851508de0c4c030806d0f390d1e29e854308a902ce0b3920f01650cd62a084a4864b0e5c1ae432388a21b5422a43218c523b4a121c24308a10a7e8fc81628487090c14f42078486081a18fc243066902f612180bc8073090c01c431b848625ca0f4c24303d10c66121841e8107090c041408d8486023218bc243078d0c4e12183fe83b7090c0ed430b8486164210fc243043d0c1e121835284bb090c12e428d84860a32011c2430045029e12180a6811f090c047408584860212036c24300d90186121806080bf090c02f42f3802a3542175c7f504990b9e12182e3078a0f241a8896f06e90b4612182e305a21d22171c3d507890b464b783c8859f012c19c85790c720d7c2e885a309860a742ea42c587961baa160c3ef07750ace2bd87b085571b7c3d486f285470fbc1db42978af6187212dc3db0b561762123c3f1076d090e5ee862117c108e62d583e684630f2c3e742298cca1e22109c8eb03ee0ea415291d2840b1a341de82a512d9079e152920683cb094410741e389b246da0efc4d90d1907661bf88e483af07f490341c7854a14c20dfc575126d06f623b845081fb0af412740fb81fa03ec16841bb879618e20d8c5b30ee90486090816683470fc449e419b93a6216c01788b6832747fc02141898f4e1ebc8c681878dda06163c1921b240905ae0058426825704ac9024169801a05220a9c3ef0d8e472c1da414f800a05e48d64143871e2eca09fc6271cdd04ee1f881fd0e3904e60c8817082671d4c095d18f0f05049e152897e822b00cc018881e821f169c489410d8b52244a085c6d9036904263ac8213036d03e60fa841a81d70fd41b540e983ea058a06bc86700ae211a064d1e30ea502f623c847b00c102de2bc88fe815f0c1c161409984be092a04bc563075502561be8510811300fc06b4083867209740ad407d898e1fc203bc53b08a901be22a8453097214fc25240698826187426f851f08a5019e252869680c705b40aa40498bc2068c023c4c308a101160098021063d010630483a70a82115201fc4bf098a114201ec4c5013100ee2bc8528807312e428f8060804b003c01e803b009204bc099812d004a00e441a856d008a0b144a1894d0b1200fc4a48067128a010419287e7027207f45d0404186460c840c381f5174100fe2c48133025a04bc41a81af0aaa154c1918321007e253c1868041045204e44a285e304720882020c30d052a1fb43f786bb0a560e1c0c3836502ba252c05e827e807f16242aa83230632152c2f2804105e61f949388627242d00e601e803b025e04cc01c803e8083155419183190a96179417988130d6500e601e8039007a02dc18581290182151c00a803b025e04cc41d8613107100fe01c8041106d)) (q (ReplayFast.packedGroup 6 0x4062410cda520123bf42d18fc0903f207c00f81db0c5237ca40fc6291036076c00a84030ef2006c3108da3200e168c77d481b83b60b4440d481d9e3e1884790481b8f7623d240cc2751235205e03083e70a6e0f023c4c9050d2718a434946bb8c4a35f232ac86b22c1138e70884b5800a344a23ec6211df50b9e31490da85a3100c1688015003e0a6c3bc82e72386138c247429b85361952214c17902d10e5635d8dbe85a3100c168833105ce02841ca801f002a4842196c4030b620f12173c40311ee16c417342d1880616c416888f705cf076c173847c864f06d40e98e1085a3100c3bc85b10146044c2af8525078107c6201853b0919070e1c7857706be16c420182d083170c24180832b064e07c40e141318316063402f4109869e0cb43c482510211033625a8131085200bc06648119c76386c0e98e848167045c0fa80b2901b15c415c824f049a0c343fa48098c4218a487d48079f4e18847d448018c5239b22b5c5710bf615ac2a284f88ff709042fd47f98c4e397a0aac1dd02a91f9648d87cd0d191e1e71e86211c751dde70e86211c351d4631186271d1d1d3e3138e3c8e83393c39bc6271ca11be66e886211b9d1a260a38dfa8b1b0ab402f443f9c7a189c71f42fd83a61ddc0a5429380a21884344405180a23a3a144c699030700dc2b889131c3a188401b85711d0a244c70d4037806e060c3148e8e8307189401bc0371209051e3138dfc806f1f942d6869905fa00dc0c180150c423482065c6211cd500de2d687e50d32032c17e8453006e137c1d940378fca16b434c82fd003e1be401b86211bf209d471440378df216b401b8499092a01843f2869901960bf4229801f0c421d046fc8e29001a46bc3a781470e961d0c12881cd061e1cec32e824b049a0c04144827f087e0cf4149873707a20f2c2c647378e820ddc1c2804d1a411be601085ac8767188402842fd804238ac0bd8e2b0af61c1472740cb8b5a005422b86990af61f9417e8e4f0196348a17ec4570fca18843a08d210197003437c40518c4e3a4201bc5ad003e1a642bd87e508a2008400a8457006e38a47118e2b1a1e060c1d940378b5a005434c857b0fca00dc7278e8f1a4600341c280cb00a100de3f2817b0b5a005431087411bf2348417e91af070a37a401b87428c7718846fd4607849a093c4bf8291064e09a2301c4e709ba0ffc22845198a3201ce03987508b5b16b474785ad0b2e1a222d6c5970c4218a473b459782c61e7400685ad0da63974747837d003a37e439b86068b1b00340a489dd0b1a09440e68603049a0a242cb45ad8f3a188472f8e870aea39fc1be800d0f0d08ae0c1838104561d420b1c7bf0bd21f940b1892d0e964824187863b0f3a00342d647ef8c4639423f6c6211c9d18ee3f281630c761d043128e450af639ca31dc92d0e86197439d874b061e05ec1be896102d21d7c2c7863b088a39da3f3c57105621a1a0b1c1630fcb1a6436985750e251f7e3118e8082c7058c3dfce290f6b1884715473d8c4638a20b1c1630f3919863118e6082c709ac125817b04a205a439e81630bd339740d2c6211cbd058e8c6816303e619848d0857106fa0d9c2c7858d07d2069430185e90bfa3a2a3cec7410c423a1c2bd8e4e8f0f109c365878d090622fc3af4763a436057a31ec26b028d18760bd800d0c3a18f43a9c7990b591d3e0bd827506391d06742857b1c991cd6127868f0d1616bc1df42b180d20b94158473384ca0aba393c453049e093407a898711151c961fa88cb08c11c6e24184cd0c091c56153868c8e27188473f470f884e1ebc1dd87cd0ec11c16006800180020ea439d918d0df60522381c1f50dd21d2c0f3c16704d6079c127461da3f61d0430e46fb923a0592369c7fb1d0907262b886d303911bce00686578dbe109c3d482c58f1a2342040c4390101032e1288657019502ee05d82c50157169c2ba80aa8dd707d449f46db87e207f462646d98dce059a36ac2b1049609dc02f46d1849e1a3c12682e50522017a13cc5e100be098413c824a8b47045c06385a30f7d1b263149136880f101c03046c39e7a188479f46bf8c4a443235ed1ab0365168631286292219166e3df866312e9066e2d0895b0b3504564ae859a805b066c08a8867005a238225dc6bd09763ae235ec71b03ea07f4836431b8636028a31ac4dd00c118ae1c0817d0cc218d22f9c00502f20c722a4c51701b213fa069c0d3049914660c18005029113ee1498548898f0fc42634443856e25f2024c0990091020e2bf8082883314d42f943938c4a18aa1c1c5170831096e2bd825a86170ab427d42f180160e0a16fc4c108850a2628c82de84a70e4c185422788b62492112c00d03a61cfc3ae89dd029606dc0da8289044e094c17882248d7736f40e98dca8d6714fc2a0860089771acc76e443d897610f403046b383ee3b12352cd2f0c4234c2350cf0d0c423c3a34cce870c423a12349c6251d1d1a263128e788cf3023c22a46739412217401788c28ce31504485466b8d1e14ec34440238606008a334c5170a6e0182164c2c9104e206402b881e8ccb3ec47de83ef1d490bbe28582ee8cb7176427580608ac31ebc37687a50e76074c364446d8a6e12942b084fe839716cc14882490da2081c0e5431981fa0c6410741c98576038423681c886370c6c228464586fe12fe21386cb0f1a) (ReplayFast.packedGroup 6 0x1fc60068e468fab05ec38240f983a603e23e6c6211e9d1f2e0bd83d68f8b438c0e990910eda3b5a3dbc17b00011e3e3db814e8d931894364474582f61baa2e9c5b50ae6076c2e987450f1e39523c8c1790f2e255a3c7c01b0f1e15d42c187908f6f09442df4791835e07c43c882510b16371a3c8d1db0eaa1cec8f087d4864b030c17b84f10b6a126419245d383b639542da85730ba61e3e2938e348ba7006c2e98dc68ed309442c5475b800a05e490145d39ce20fde0bd83d70511089e0068e2e8073129c17b849909e2030c2da8227056200e42e983f7085d0cfe0e9876c864b0cfc28f868f064a1a1a3a2c7450146076c73a474583b61c5e89487098c42449a377c62121550ba61ab847305d118ae31583a88da30a6c10746ad801218d234ac6272001177e75686211d5515ae1bf85de835b06b40b842d585aa15aa342c5170ac11a06248840e853b17543f8829d049519a623b84510f56120c26691d08cbb13343d5465b80121da2039c0730e1118f680c8f2903a61cc21cfc39f1fd918d61f6870e8c33462c30bc7cd0775137e26f84748c2b1a8c02f46138b52060e2b985bd030518062db82b1041e144c07e45f186fa177e1b3850d0f26115c3d4879108a517760c483ba866b09ac19a42eb857a0baa2e4c7cd0d8d14b67b886231ed9136e0bc8590893b0a948df4463884e202a22fd0170c46404a20ed0010c463ff21d1cfef0c463faa112c3a3061e08921e8c26b01f906e62ba85a903ee0fb424e87570f4e06e48ed83b707760a940e683cb099a497c22d86190da107061e78225061e1eb41d183d103820ee422f8463083a14b426d449d8dea238a219c49d1fc50e361ac838c88270f2c081438d88ee1eac228846d092e126c27f8563015a146c1ad86fd07550d6604f84770f5602b4228849909fd0a863ba838f0aee172430b838d08ba0d6206dc43301b6104c15045cf8af624da2e6c63d038d16460fb86ad231e229a1afc35f014d163e2bd92428ac340742a3c62320310f1e0e680ab878e220c0554521879e0a8a28ec1cd0389145e3108627203513f615281b889f309442f544e583a60f3c00684e489df38343108e0a89cb1584467810889bb094421444c9a48e0af4406897e838f092c1278251038d12763108fe0873f18847f5433584a217ca03ec3c700fa1322197c5cf11810b3e29d868111f909e605b87fd007a0674081839f059e03641ff8439009904e61bf875e804704e4011832e811f165490f807f066a1f9a03fc497011e09e4067807e848b091402f44498d3e23f21ced0030c424012196c39d0659111e31187ca845f0e0411744458f3247ec3c7865d02fa23c4321858e8693111c1b4844508921bbc1a444478f1e1e4c8e387a90692111c1dc40c7818e3cd210ed1f902c9048e091821c889f0e048f5886e87a73ce4004902c81ab00fc06a436d87a61a5422742e387160db417144079ab236740bd8d5487230c242ff42e98b620f041fc840684b710c406f41a98af616ac12d81a905d217721b6c57106b90ba617485de813f11dc0de835b07220e3423b8499093a0d6c1c5836d0bb2018428d809e89af135c10081fd20b5135e75d81f71d910c1e27983c3232e0c1a260c4c10b21123626e844e88bb11cc2e886790cb60c8c1ba438d88de0e341ad444b8c423bd221acd2d1aae07d46b244059b36031c7a943ff8a3a0ffa201c46f03850e6e1cd811487fb08440b840f18bce03c21efc49509320c4420183df0ae20ff2201c49507ee17440e1845287fb126424a831107fa0e2c1ae43fd8932125418881c307850f7e17181c3078107c673981f11c2d0f761c5863884bb097413e4307880a148212ec6dd055a0ad412e830687b33eec6cc80c71ea10f5e0e9874487332034088802112fd04461fe85af0d060af42fc86010c2a04421afc38b06bd0e4e14e877c867f1fdc33887c4822b0e3c2bb8114865b0e640304325811a19c218bc27501650c461ec85f083d307a42d583170789010e15380430eb613920f4c5ab07ba0f5c33481e885a314dc29f83c0858b15ec24f808f07be0c92047c061011e126c22a429b895a03f4172851284e31ebc1624187a3f6061a051c08d04e20e4a04fc0a30536027a046c403011a12320f8c1d31c69023620185b1078a145c046834505a2112c0f842d1880616c41e281f10b9a1ec2146c007100a0cfa0f8c271080616c42fe85f903e20c420e1c4e70c69023604681c3051a0cb20e1c1c30b62100c24683c509ce13741eb8061092a11420e1c4030b6223dc24683c50d0a139c1eb8060811b070c20185b1078a09c420185b105a20dd421a848d09ce023427642d184e2100c2d88499092a1234334843709ad070e201848d065a09c420185b105a213bc22e82e3038613b611d831109f217f4195887888bb09c438b90fe889710dc1f342d1865a145c13884fd0aba14ec30981c307cd0a361ed8e4484e3100c8e184ed003e076c2d883c50796005401082d11036112c241837506ee0234146845d0c52151c13887c11f4509c63e08d7720d243e4063827088bb11742a387c121f9117622e87b71afe15443e047b78006031c3e0910120e209c60be827088bb35247e288d71f51112e20191c3003e076c40d84cd0ef2006c00a881f104225043bc8d230f6e112c22e8f128f6f168c411844b88961c7c3db482388ba))) (q (q (ReplayFast.packedGroup 6 0x43d42a0c62121e512be6d68015225d032e0658e6c893b428400a8d6481231274048847c875b07d48d983ad01c6481a048c49d012212ba227c44f0022359a257c7b71ce102460488029093a12bc47945218b5e1dd2015c20107de46848c686f50d8e00ac8eb44af884e0ea437487af0fc646342578321081e0fbc86385410a8a16bc3ba90c10a4242522a2c40f07de16542a0c32121860804015892e878f05cc1e3449d893a246226dcef1029a3b2224ec02901221ba43a5849d095f16dc15e80fd049a1286135825102ce07cc26a449d8dd20c8421387af12460fbc49e44759eae16447ac41e583ea15020e3d12f0eca42a20d1d21f064242a2048c1a31b8e068c25080911caa07947398e7102f60f5c0e38e3483cb15dc00a921f248e39cc73a8d1909b638d20d1c91909420244014847503461ba43ae849d03ca487c01b8765002a1b3415e80fd049a09ac128814f0bd6346a0f2ce7b1d0605ec3b281e4834700542bb84270f5e1ba43ae921f0632068c74187651c71068e0d187910642359223ac4a1012200a425786e90e96151423a8e56893b109c3d786e903461272257c4270f5e1ba42bb83eb243e068c72d447d88fa3bf2250c4a1095d101e0ae8179080d12be2de86bc8943024401489190af616a421387af0942068c3ba921f1cf605ec37581e5a35a079471c44a18dd215ec054921f1cd2127646a892f064209ac07e90b288eb1cb407e43eba43e4464497832104d611d2048c09106c90e1e310909c838f0af407e84a10499024624e8029038e17ec37d8dc7179a398c5e78e730dd20f3c25184270e7e1f3c3e0920d0f5e115c1bb84af07720edc26884cf07d20fac2ab8091070e007c1ba82511be6120c43d80a08df700a448c84270f5e200443681a3006e487c74145fb8b7a1af4014851d123216f401b84270f5e18940d187b11d1114764008e6289ab14748d441c789aa17ec6f186bd079e071a35ece73006e490a2fdc0291cc5135626a86251b9e18943ea84270f5e21b4369921f0346490c74144d5893a13540148dc50bf6378226ac4d5005220021c3c14f02c20e1a2fdc4270f5e189438281791cd61c2c1478037243e005468f449d8d92395223ac0fd21410c9681c86212075023604680388053076c014406b811a02a419240298bf600a423a849d00d63f6a2fdc02908ea127405f8fda805317ec03580288bf702fc014c02908ea076c70342f980d602fa03ac76d07ea074c0fb876d075a109c37583a911aa24bc0e882f90fc605dc8f9856900ea016a2e9cff101463fca27bcfe701463fa223ac5d308ea01ae27b8779057e01aa19ac6e3066a0b1a2e9c0bf08eb11d44a340bf89ee1de42da80be8a8b107c718876d1b8502fe05f85448b5b09d44974545857e16b42a286908b5b0b1c15f871101ed0eb60fa83ac8a831da43ad40bf89ee0b1c15f80bf01ed13e61b785fa894f34340018dd683cf07dc0f3449d805211d4214c429208d11d6014891e8853188482444099d6e188475a421d84ea124410e43a7901243f20c2c1f5036e0fd4383893282031d2c3ae8185218502f67d287651d3901fe6bf817903664432014c5270051014e0e68144809f00246f5402980fe014c01481db009e378c00780bd1a3207c4080404f83b6014c01485b500121ba439f87751ce205ec0d98e768053014c03f86cd074e013c05e800f0ffa1ba4314873f0051013e1d386cd00a601fc3dd80090dd218a439f804f005339fc0148e86809f1ba402780df0f6e06dc20443a788ea014e03f85d30d26076c722800d03b6014c0078d18864f06dc73a41c790c639da0dbc75d0e9607dc24e918680a716d40bc837f00a61cfc3a586fb085101fe293807f036e071c6e48dc102f60c9c6e384f10f5636e427c8dce864f24640e3c07f036e174c1b183a7064e1af425385ad03a604cc1fb826b0a8200240e345419ce215046f246bd894e0fdc31287f28a8313c43d54327874e07d403f81b70ba60d8c72389550e8e1d6419385ad094d0e9e03f83a71c6e05ec3668e3509e21eac6ed8e3b09f3002435e44a184d613e21d3c07f036e089c3db909680ff06dc2da807f0eea023e76f86211dc101fe03f808f074e11d62da8774874f06dc0fa83a71a25023e0db85b50eea38ba03fc693036e023c2da870300121dd42da8e451bba13c417b847508b6120c03f8def062e393a047c693036e174c0478009044e38d42f28dda811f16d43ba808e885f1504250408f86c616d484a84f108aa114c22d848309721d841f483f5085e4264056808f09011c8600281790dd21d2c370c16504d6092c173c251029d06de0db85d30dc2003417384270dd20ea43cc874b0cbe371c68c8035801a05e4390837f00691b860db870502f2161a347c92f0f0635b2343c491103106de29381b6812b120c22b8094836f06dc00685d305ce371c3c38395801a1c0a190c75d0e960612173c4f108a6115c22a84830ec21f3c1f483cb085d06de382817b0f8e0c84054800d0dd21d7417383952352094412682a50c4a06dc76842e7801a1ba43ae874b0c5e487c312881b05cd0c8605485d3001a1a1c1ca91a904a216fc1904687801a109c3cc878507ea1b840088dfa8ce31a1c338868e903707d445389550da5202e6b090990f223b12402c6291b691ff600285868ba71a4c2e945a1801a16823fbc62521b5) (ReplayFast.packedGroup 6 0x9ac16990b2819b1edc6c9407f80fe00ac136807f00b2160c014842707521ba43cc865f231a1cfc06685af243e1dd40a9803501d2366a0a9cd751e86061442c40e9806a18846cc40cd819a1b7c3ac802901d245240d18765216d03a601480750f22068c6b240cd8752463401480cd02f21e440748207216d03360148d97040e01d46b2407f80b200ac01480cd0366054c03f82058aee0e3c1af846f01b6117421b87d280ff1ba439f802b0152160c02c820504ae487c14f865700fe3d2214fc6d31ebe06146d842578dd202a412b83210c02202a12bc0a90cae45c43c88db0840b1b7c3ac83a9231a00ac054805902ba081490f8257099202f48d789670c1102f605e8f8a84af160c10fc657043d0816054815d0992081210fc6210da5081636f8759043e081432b87651f15087e1d4918d04ea46bc0bc868e840b35143c88fc88367007c0a9c1530aee487c02c86e903460c8485487911ac506160bc81b282a700a40158059019a0874014802b00b2095c066c0cd0152007c0c281531f7a045c25186df241a1d6414f845108aa08142bb806d0e91081687783190eca424a0a9c15d02a60ea48c691af0f6605e418c8434830b007c0548185043e045c21384a30f1a483414f845108aa115c266875f06ee0dd41f48205118e38ca14fc483080a02c210fc01f1e3a35040a782551f7506160a983a9231a46bc0bc8d1682a705746a084c902f21bac7c740cd9e9a360c0bc87970e7e06cc88d405986320162056c4770f561c6c2284059815a00ac16284df053e003402c83ef019a00440c284770f56114426684e90906054c19687ea830b3e2c08b909d092209d410b4059853e00340158029030a00440c4854508ee087c228848306260c5c02c43139f6a1f2c7db41858bca00448498fa1030a43c42ca90ef03a604cc13a90f4853f00ac13680290626004414f42c5815a00ac01482c50012378436180cd819a0c84266920910be1152162c02b015a09b416280ad00520c4e3db80111f6a1a1c8a342c5815a00ac008826d00520a7e36f8759053e16540c487651f6e1a1c8a6429f8dd20c847c78785216d09b61f7870e83130eec85d40ad80560374056800d0012062400a815d1c82377c23b821f09be123c06784c8831300540c441c78c4244220c4c0ad00120034015802902ba071c0088ddf09be098423b821f06a61eac2288591101a1334274832d06b60f2c18a826d02f606244bf84a505371a0c2b3872e83130ee43d38189231a2484854426d88ee137c3d584e9065a0d6c1e584cd214a06241dc4261a1d2188487341c781ba0f840ae80111bbe17948488f9f03ea045c0e3859521c6229c3ab918d12ce43a20e3d0e1032a047c87283f1132d02b605681b5841e03f415e85b70752463425040ad802a02b2096c3211f2502b605686e90f6e0c8485240ad805600a409685e50aee487c05681a38b6e1b42056c577243e040c05683cb002a042c21386df0f5e1d640d18247038d068e2bb86e9058a0c840d181b51f19095e1038e410cae396210ec4270dbe1d6413086e9043a095a130c2710eca424212bc321214d087621387e30dd215d40d1832104020fc42f7892f0c9a42b2096c12d002203f41078251057a16dc0ae897f06121352103c20f0b6e165414d412d805200ac00a812c81c7481c07191b2825b04b406e8011040e424429585950f89081e00887030b063e34374865711d2068c0dad0ad02830fc4189412d825a394c0ae801f01521322096c0150217160c85081f50dbe1ba43ac83eb114e237a015c02b02031a4c23e409187da155c0db40538f5a06da015c6930122001468c809100121a4c0158de30052398c0068e45002a3954080810b0b6e0af407e85e1049a09ac1488e7104a224b41038743038a1cec029410b87de03f41358e711cea24b410085f50e9600dc23441018b6e1dd2015c69301220014014810b0056359c6c88b97172a07d406683ef09a2133c19092090e0e1eb40da86c7247624cc15184210956124a015c02901221a4c0858e63005604b4863402b8d26042c014809101ce398c0158521028207d40668101036b07d41f792090e0e1b1c02e80e30c9e04aa0a0c3ef217e05ec10e80111f2100ae01480910d26042c0738e6306c6057408f819500560504096c1f5019a1344267812d02031d2c3ae810101d104b61f792090e0e1eb4363923b126601741518421095604b42498011184105060488693021600a4073815d023e0d8c0ca802b218d04060a081b4805700a473183ef0056040412b80cd03ea0c842c5870704c201742d280e31536190c0954257a18642fc1008257089e3e42080c00907a63d540bd858f08e900ae1f78577020611a41e583b70f4e00ac080410b8d26024400280e7021616bc1368d670eea163c20383d71b3d09b61368015225109b600a8708821700a4048869301ce001408588b51b45042e008829f000a042c10083f104da24cc91691f30e8e1d5c3d3892112aa0edc0a083cb0f46040c85f429f802a4492136c0151f59042e88980151b21039e00690fd001a2022066c3ef03ea042a02cc1f5001233247de9147022e02cc136817b12aa09ac14f874b049e0fcc90487070d521aac152836900b202c407280e70a0e03321ddc6212171042e08583bb02821e9c8c680e88b23445485087cb222d155e3d6893c8a8b)) (q (ReplayFast.packedGroup 6 0x45920cfc57b064211a472b80151a3505de2358e3682eb00a401584ef021606cc0a582c704d60014054817703ea067c2bb921f02ea15dc19087ad08d212bc12383cb02061f4c6c3419f83ea0b1c135800d02ea39220bbc02b09de0b1c13581b308d600143338177036a067c71a41b58aee487c2358e38833f0fc410091d70bee24343a5874705fe14d438387ad0fba016c12385ed0c52109411986b100f607ec40a417788d6089a0a5c2c704d611ac73280a9029607d4733817583a61e020a5c005001a199c8589093093a067c2bb921f216d042e085814b005613bc0d98101005613bc163826b0dc609440d9846b0bd605dc8ae8175217d05de01584ef058e09ac495802b09de11ac3718251058e09ac2f5896482eb479c3b2414b821600ac27781b3029611f40858919029700ac27786e3058e09ac12881b308d617ac0a5892b217d052e015814b09de0b1c13586e304a217ac2de81678c4a1b4c90f414b89de0b1c13586e304a217ac235892b125e4322085c10b029600ac27781b308fa24640a5c02b09de0b1c13586e304a206cc23585830cce052c495898b036a081c2f185af0eea1b348608c85212a0f3c1a5831d05460de40bb81750f4e1e948c6873b238e1f640b391e1234e07fc0ea895f242a119c2e386310a161a72103c2c704d61b8c128846b043a11ac163826b040d06d62ca802b09de0b1c135814b125606cc235890909de0b1c135892b036908ae1c3909a836b0b1c135846b036a12243fb41b58c4a18b486a414b805613bc3718251036611ac2c180a9029606d448481f505fa487c43586d2836b00ac27782c70152052c135892b0b5e00ac27782bf0dc61fd435c86e3058e0a440ae827f08d6007c294414b89de0b1c13586e304a211ac38181b5029619448d4421da18643040a5c3f10402475c3a587430e8e1eb439d87dd0ffe052a103c629125e435a0dac92f21a1042e01584ef0366042a093c12712cd06ce45484f50dc60b1c15f83510e6a0a4413486a30561042e01485390216160c014802b09de199c23586e3058e094413581b3216207d43c1874b0e861d1c383830f0e761d643ee8765227616a40da913d0eea43b40b483c723c106d61fa84610f4615a402d85ef05ea074409b8981055106ce014802b09de0b1c135846b1256248a0cfc3f50402475c316874b0e8e122438387590fba42ec3b2856900b624342f7813710261062085c0290a7200a401584ef021615dc2ba819f21da44ec23586e3216209443b281d323c647820cfc02b09de15d42b8802902ba1b8c16382bf05221fd4186827f003e1c8a085c029005613bc085846b058e02a490f90b104d644ec89e91d7024f463c3b2410b8052042c90f8542821700ac27782c7019b09ac49740ad8ca608aa015c721005500d61bf8005084e1b2c3c68483117e04e2015c0cd006a00ac0cf810b015a0034093802902be0d8c0ae808f08ee1eac1a986690d4215ec40684e908a21f24252897f062a0a6a0afc44b1ded049e056800d006a00ac08585e5011d042e01a815f015b00d40858029005600d406681270c6a02b46e08577243e3732056c02b019a195c31a80350159067e01a80110d49061600487b682bf00246dc41538c423b7a056c0ad0b2a1a82093c1b50dd21d2c76484db03ce165477940cd806a033402c8127003e054a093c02b005200d40668059003e02a4102800502f2057426484db02be1e5c09386570e9646bc784415f9d3a3a842728e9a82a700140bc87b70dd23a7c3a591af1e05033601a80cd0d4905263108f02825b1b9c8d7412782ba02a400f8edb09920534762410b8f6e3c0c3108f0081d33a943108ea2819b00d400a8dc2815b3c243108f0680b33b9c3108ee8806b00ac02c803501d20334002800d0052345c05684e281d300d402c802b019a03a426f800501ba042c23b8451024e03f40cf848e824f0d4c68883f71a35042e00684b481d30034002815d0bca35cc054801f1a7e03a42648d6081d302a46bc87650eae46344b38d7e819b016401a80bd80120014684407fa232007c7dc40759b06007c6a040358752463432f84270f3201fc02c802b005202f403a80cd07de1b1c1d68483037a052401a8971024e425a03ac3a9231a01d40bc86e080eb09b436f875900ea06d46b2407580ea1d946cb85951b2902f6015807f00b200a40748179017a0ea48c687b7025903a6014802b00b201fc05e87b71b0a007c6a18319075246346b489671b5102f62f2810b02f203a41d4918d024e0874054801f017a07d43b19206817b049c36f8759029e0944125824d04d60a943f280bd0cae3e52093c2e7041d042e2f280e902ba042c054801f0992057c90f880d02a607d4093920682a7054c6b0415f8dd20c8440581538cae35aa085c21d1ae603f432b826b1b0e24bc2ca8d8881d31b7c3ac80e902f20ea48c6810b003e053c128824b049a083c13582a502be1f940fa8f8e82171ba439f810b21c2137410740e982ba360c054801f1b2a1d942648d6480ff03a4015826d00fd05260da87b71ad101fe03f802b02921edc0bc83a9231a04b63748153003e053c128824b049a083c13582a50fca04b20a9c32102ca0f44852414980fe016401587b71b0a007c6a1815d1b5209d43f282a50c0d03a6014805900fe0336374873f019a05e40a48251075246343db824b041e) (ReplayFast.packedGroup 6 0x70683790870566420209dc021027506de454814f89ea0afc158873482770b8c2bc83af05de04ec0a783af0382095c0db41c18b7a0b8c0a781b70af207fa09dc14f05c60ebc0e081af05ea165417e8eb90276109c3f142fd8542036a09dd07320e204ec83642f58af215cc83585bb04af0e3c0a1849f08ba184406d41c1875e095c0df85950382416212bc5790ae6417c83585b303ff0e3c31c849f03370a740cd414f8cae07fc7128595029e109c3f18e2b1c4e04ec71641ff8cae095c0df81ff20c9095e12b908485df08140549247243e0bbc75c906b20b212ec83686e9084e21cc1f887e10f5e1ffa177c0a9044d0b8e01082e285cf3f343108fca85c706e405483af040a0b9c1d781b9040a007c05482e303f60ba431084e520dd0ba6310908085c7132417142e7a046195c80f42e3a0be195c82c41fb83f641c205ac55901690b8623782e885af159c1cd4111857204420d4c3db03510b4e158836c858b11bc2e840f189e603c2151d2630da901ae220806a853f0f8c271429b8b7211e214bc3d505c5009609e8024825f001c35340fb825e03ea148c0db09320e3c2bb831f0fa5045606d81150f7a0cdc2ea426d8e921f4c20583ff0285095e32b8627210505d60ba8ee2845f09a417083c8844f195c71242258b6608760e4857281370aec32c82cd01361c440774219a0da132c75c41ff8c4e418a0fdc657210507de76a86271da507ae75386271d4907063ba80db054216ea0dcc021034d06de839862720e106d62728e24834f1cf4716419f8c4e188482a41758c4e3b820a7cec30c4e3b0205ac4e1016a0c12073c17d045d033601284288057033407e402580560d8c01280a50f1206cc073800d001205d40a78132830b18846f5414f8f5613a423b845109be053c24740e78f6e039a0b2c4c10755053e01f84a480e7074c0394025804a18ec6fc40258f1206cc18c802b0d260094333815d01ce05ec30e814f030a05940cf85e109be0d541a98477022614cc3ce857b052e1bf40e981eb034e27344e78951139612c431b82d705dd067e073818502eb37ac3108de882cb039c30e8132805700ac00d85e882c718847cc414f86321e1a081c6211c79039e01280ab80a639fa048c6931ce101f63108fba80a7188473e40378012001469b4025806e11ac01b81b3005600dc012800f012100960158037004a00a403e80050176003c05582c704d615dc90f8005002e006c00780e70206122c02988048207001438c40e7800a1caa05dc00f1a2101f6012802b006e003c03e80370056003c2bb86e3243e09440a78213100902ae19a8d1680fb0cd42e04025804a00341b24025804a00dc03e80ab066a35da055c037066a1aea03ec025006e01f4048c3351a3101f603e80370b821b8c163825104d60c740b984272352084c0a686250f1a07346d980ab1b5d01f619a803680a70fb40fb86f0804b00dc163802502ea014c0a58365006e0b1c13586e304a20374333831d02e602445e78e77038239cc0dc807d1ce9024610986ff0c4a06d40cf8e8880a705d401b82c7004a1b8c12880dd0cce00547208e311caa2f2472e8459044a084c72c819f1cb500de18c803700120244014802b00a602ec2bb801b0bca487c6ed8de11bbe07fc6f340bb806e00340994053800a039c00d8e550aee487c05d8d671b2236841f681b700a648241e5836706ee0d7205dc1030796398c71a80531ce900de18c80290176058c01b8165043207fc2bb81fa843305942bb921f040f18d471c41658aee487c71982131cd102ee01b8163005208142bb921f0176084c72d40bb840a38c2029c05311b900de18c803702ca02ec0148e430c6a081c105ce2f029a3922103c5951c9500de18c803683ff0fb40db92090f5a18620bbc6211b6500de05d817702ca195c31a803703f7487c0eace8903431884745417781761ba40b28363005207540d0817703f6053471941fb8b2e487a0bbc177216d075637480290b2a06848a8862122a506860db818882cb0c6404883a701220594484814d0ca90596374874b02ca1ba4193890882cb067c128824b04d605940b9807c833f109c3c691a9078e46b205dc0bb003600aa05dc0bb03aa068418c81fb1ae642443c790e50b2a067a0fdc1fb0b2a487c2c181e709ca1b4c310913083f707ec85484e5015244ba0fdc1e70f1e362c0f8c6211b19079e8558621215906860488716817700541308319002a02ea0b1c0911c6a024405481f10dfd02ee0ea8091005605740f380bb243e195c0b140bb884e1e343d785af0b06428c0a686ff11b6448c0e6860d017602ac2ed82190416068430a41e78dd21d2c72d81e71c61075618c802900560754719801b1b0605e43c791190b2a445c0e985cc83ab00a400a8e5282ef05348a441678c42446a048c02909de05dc0b381d50b4215dc90f8801012218ba0eac02b00361b220b3c17703aa160c0a6816683ab02a4374814d0e96079c741419f829a438a0bbc3190d99051631a8ece82671fb4726410b882a03da015c02b09de06cc080802b09de1b8c163826b04a206cc235810b001a04cc0bd81650e961d0c39d814506ca05dc0cf81b583e21894408419f8af611a400286931caa005468c4177836605d6014851c82971b3471a4133805200ac27782c704d606cc0858005029605d40bb87f1033e04cc0e9915d0c4a)))) (q (q (q (ReplayFast.packedGroup 6 0x792113c0610056056405282190c02081413a823d0afe090c069845704a2005449781f90b361ba41908d6c840b06dc2e282051181045608a8213044d08f62d682278dd20c8486886572131089632685ee84330564015806102ba487c087801f029e2034264897f040b0a942bf82050dd21d749028114840b0814105c6e90642058a102c27502561f941cf41e58afe090c22b846f084e128c3d7866303ca3d8c4ba8db483f318847b041e58996091c26683cb07ba17620e7d17f0c4645ea0acc06102b2007c34481cf03bf1d4474941cf84ea24bc0e0c6271d1903e631380f8832f171413388c10ae2007c125830104fe0cc419e81ed04ce08741d04159805601840ac86e90642065c2bf8740832f48ac21f418b8e9e437a0acc1590055056e31081ce82b3043c0e040db82b208f40ad402b80c2036c01284090316018406d8025032e077c0cb80db03660184277802507e20eb4015801f1ee5077e00f8f78832f018406d81b309de045c36f922d032e1ba40c5802506420c64818419787e2234a0c5c0db00c2009420480db003e487c0308025032e062c0ef8f7d0c421f420efc02506321ba43a58321206640bc13a88f105e5062e012842704e2062a0cbc0db003e487c030802502ba0ebc2c18205015206cc40684ef12fe065c152903b1eea09d43f24197836613bc406802502ba25fc15281971efa18844074197884e1f941388275209d062e1778e18825b441c311910a813713ac04d40db81b6089c06d8218822b427432b90d281f324bc86c40db81b601840ae80f9025a065c0c58114832f13bc0cb820a83973f4446a8fc4822b094c1128114832f109c3d7819722fe23548b741978c461364147917a825b018406d80f9025a007c0cb81ca825b04b400f81468317007c12b818a8397189c7bf419784ea189c4979050825b09d431386e9125e1d2c496916881f3036c030812d01f2082c0cf80f98566065c0e580f903f2459c866876503a61d5439d8701002a36a20e5c197003e09b40ef81e4832f0acc0e58621032d072e00f81ca825b04b4105812d033d072e0a38275039504b603080db025a007c13681e503be0896311916f0e8a437a0efc22509de072c135824b049e094415291ad03be05ec8b7426d803e46047ea916b0e8a436c11281cb09de09ac90981de83f31d1413640f9a2ea45ac07c90da825b036c03086210259072e11284ef0fca0a9412681cb049d04b600f81f90b7a1ec4369814702f604b20fcc5810ae616cc0cbc62722ee45b407c90dc81b70ebc0fc80db032e067c105d053022b188c82b40db81b60a8408a41e58c463f5a0cbc1f900c2082c0cb8575126e0ecc129826d03ca188c00a8db684db188c86f4253a302436c8bd81f507e21774172867b0dda4812105c20b0cae087e88886232219082e32b873683f3050c0fc8143064a16541058657209d082e2ca86570c4241320fcc01f00c2082c12988071c9e16540fc8127043e120c40c84ef044a09b2105c01f0416201c2ca801f0cae0b9a105c0610416120c2ca82531c9e2064277822503f2049c136d09b0c46427a09dc6270275094e2ca865701f61654743420b8b2a1154228851508e20ed41ba8253084e15cc3c685b305ea082a08ac29101b60b5c3a484310229050e06d814304da1844162426d81b6184413642f18c4e3f4a174c6271f390b961f887af0fc6186c14742ab8c4e427a030c02100c109ce3118f688407080c185805e84df3f5c3118fd484ab0864113cf170c463c4a10cc6210c4e3c520fdc6211f4d07e63109104839f189c7b341c18cae065e07d8181a2f204ee311917481f7189c310917680c3007c03040a7a0e218848374061814e018407d81a7032e16a409d40a781f6069c0db8061014e065a030c1a70b6e0af407e897f0612071422d84cd041e03ec28982e500c218042a685d7095a027c10c40fb834e178c03080fb0b7a163c0e0862120e103ee0cb80fb034e018490f8319101a25fc152814f02fe10cc3f2826b0496094417486c5030218840fd857f204d0606837857f204905fe831862120c104ee08880a7814e10ca088c4f511520afc16383bf0d2103ee75f86211d8101860d3814f003e018421981970632029e05386211d82418c4769088814f418475f88ed210d018609d81a7029e018400f85af0556120c0538457031e116c219897f054a0af4113810d022231dc7608f87211a409c7999063022e1ba4346842710c6095490380790e7e13443c683cd235a05fc0fc82f1030203ea088c6211f0a3cc48308ebf18e6409408b868d1236109c37f87cf00f21344139826f0f1a073c1e682f101f5029e00f921f08a6029c0888399021a181a174c2e921050aae1a2821f88aa114434b84cd055623da09dc1a7243e04ec10f907e829f06cc454810d029d018600f81a709be00541a8921f0cae1ba421384ef0eba1e3417a8483092a12641da806105fa0c3c2298399022225fc35c869a861f115c3198d5d0c42356a17ec01f034e16bc09d8ebd1f0641f448d860f04d617f407e824f03e613f482e42f588a20b8c23883b485b3115422882d90a2a11bc1da42d988aa11441ba851509d623dc16c8060850307f414042ef85121ec2171c45111720dd216cc38b0d2d062e15d8659031625fc393826305b2110a12bc4bd031507fe0f6827e83170aec166818b12fd) (ReplayFast.packedGroup 6 0x19f43208998824f002c7a940e5804e06da015c141004e00840154039807203e40728027024d039601c80f901ca009c0b08025036d058601380e5004a04fa072c039004e03e40728127a082049a072c03901f203940a0c027004241e207cc29707be180c22a40e58042009c07c802101c904d6013813e824f009c82140f98c4e41ea06cc2a708c100e601c814104a901ae1f08911046e13cc8cb81288073036403580a31c3a00e40cf406b81b204d4035801f02c203e413e829b054a1334093819b0ac21a34137419b828e05663468516824f036409a806b033503e606c8135037205841f080a300d601dc00f815902ba047c0cd80f9024e3f447eb8f6f1f363f3415385bf03a6094429841278e060ba207cc0a301f2049c0fa81cb0326084c80a41cb842645fa093d0df1fda435c08b8201133619dc33a868c81f306e405180f9024e189c1099172837316ac92640f984ea028c07c419b801a1d020acc0d902b204d20b0c0a309e60c1c02a845308aa125424c81e905be066a0acc06b037104d606c80a3004205640068225040a16e413e821d0536007c15282b5099a0a3c09a868d039504d62dc821d001a4054805820112aa106c3a181cd0e76260c0b0822304a20cdc09a428f9fc61a347c3420581b205641128205051e003414f84f3060e114c1e58457069e0afc3c6429f801a0a7c0fa87450326402a14fc00d0146435c46a90cc851f00840a081a684ff0a9c0eb4205844a0564010814101b209fc102916f02b200343a2427f844a00840a0908e844b0564010814101b2089400f86270536133413e82b5054a16e410e800d01460a3c13f8fc711aa3f4a13fc5b9043a0a3c3468275201a17ac4b58251039a092c4c1827f066e088a147cf890d1a3f92112c62702b208941ca8021028238b2112c0d9028200840ac8627040b003405190cf21b223548324077927601dc26941e58dce259a0f0c4f308f10566727873702830364046c4410119036601380d91d66410c0a090370042408400f8f770632410c81589670e9624a400a8d5281b3009c06c8159036d046e08d90bc836f456c0d5c62322ad063e0a6914c82b3009c09f80d9804a008406c9078828701f47de41418c4e411208dc623217104463139154821b189c0d9862122b103ce3138ef881cb009c06cc025005502be31390f6813f13142ce408b9006390a036d0790057188483b402781e6009c00f802b0afe171412180d308e6224403682d90932063c182406d81e6009c15983af002a00ac2bf922b0042034c13181430116090c2378473076a15cc00f806d08aa0dd4167861f0bfd022e0f081ab009501b62378473076a15fc915921f06e20b1431c843700da02bc16183030bfd01b6127897f02360e42015c3af01e6009c00a801f00560a3c05e814305660d4c00a8477013e1eac1ac857108a20c6c1c180d909da10dc07685f90236093a013c02b01e6081400f857f0b8a005411280e500da044401087bf04ea02241f891d704021d2c3a387070fba016c38e80271a4902266f380031a3d01b6102801f0042020408681b700d902060f2860080db0f8401580f3040a15fc2e2801f0486022400a80210f7e0894237810d023e0b4c04084550cf201b41c58374810300540728483031e0dc41b987350c720a94040808b059103960ac8dd28117044413a812b073e03940a0808b1bcd08160158205002a02f2102c3af005603cc1478353002a11dc04f87ab06b2007c102831b079613340e480ed00420ee412787a70f5e09ac8c6829f03720afe0c3874e853f0bcc0c391d721b10a3e079802b003e005414780bc81e70a7c079802b057e1d443d042bf8042065a079c29f10ee0bf41a888e709ea22a415f82c70682030407942fd853e00ac00f82fd002a152a17ec8770b8a099c26f857d101a092c107811303da170c009827e853f00ac00a829e85eb07040e742f39abe001481442918aa20a42072c1170f860392177c45508921142173d09900163cea172cf2f001641b216bcfa9001a3df2150ceb7001a3b82148cf47000635ea147c4df095211dc3d584510636123c24a855f0662484205ec0bd094d09c62309205211109b62a88d4b00063c9212bc5511b02000c7a542538aa234fc0018f1a848f40f40028d80844f15bc71142258afe0d4c68380031b7108666de800d1b81082e1058d27001a34aa105c005000e3ac2102cdbd000a341a0acc0031a15044669180031bd500ae00f802b022203a2030c57f06a500ae0158159014a0444030815d041608640f28204843301840ac820b0c020444102c2050c423b4c1098f0e841700ac0ac8111243e043c2bf820b0c423c2432b8ee0841704440158159021e487c2bf8f070cae3b7a102cf0d04263b420acc11104a904563a5875d0e99044610c8159005601840ae8115041616a400f81e5022208141f88225044e3dba112c20107e21ba449787e10449082e0308159043204540db820b003e3f443008f6f07e2089e1d68f9a8417056408a821900c2007c300820a840b1c0c7cb411584320564015806102ba029408a85a902220794102822707e208041de823d84263fb2113c70321ad0816030815d00560564052811503ca086413a892f0dd20c8471c41e5841e03f415e825f04fe0c242a64115814a08640ac8061005618041028227022a15fc0698251002a)) (q (ReplayFast.packedGroup 6 0x188400a801d1f5d038e0fe83f101c60422078c1b309de498c08b80f102ce005489a80410211059e00a8319215903c60d984ef022e498c02080f102120054310913282130fc40fe82810a461334152868b0d2216a415840f18632005437740d98f12059c06c82cf04b503660b38789002a087406c81ab223d036610e80a502ce03c40068789002a0a5c06c84f303c2114c2d58457215a01bc89883c303a6042206cc015052e0b1489a80d91ffd0b1600a90ac852f005414d827d099a13cc152868d1ffd08760b380f10f12005410e80a5001a005414b82c509e6114c037879b07850b1672d80d90d290a5e0068297002a0a6c13e82bb099a0a94346869482cf03c43c48167058904261e5810882cf00540b382c72239059e00a8167058f02940068231802a13c406185b505ee0cec22b823105a103c607882c70f120b4e00a801d1f610b1e16380f10f120b3e00a801d0c4e3eca163c0f10f120b1600a81db003a3eaa078c0f10f12096e00a8e5e844342bc31190aa81e31e2412d801501e20876313911e81e3029400a821d09e60cec03783c3068e03c431390ea843b087403b801507c2381408b829f057e0a9c72d81fd0d5e266c4d3822117690afe00a8e60853f005471840d98dd21d7406c8e60852f005414b421d802a0a6c13e85b9043a1334152829f0d1a00140098d14853f005434a425b84b600540ed911c84b700540ed8166845f11ac12d80fc841b0844176820d0b6209dc02f82d50efd075e0fe842703ae1f8c11742978c4e42ba148c0131afd0a3e009818681c308442d980e0851b366c8a3870d22990a0e7db8d410e1a3ed213fc40f0ed642da09bc1fd0ece016c02e85ef026e14d417f86f70239088e3b5840f0d96088c6cb42759e123c0c3b98d3084e714f40944271829a0a2212dc95909dd095e3c68752825711dc3d5847b007e139c09542539df22344785423d8de63b3211cc6351e0908de05e85e7033508be33b85ee844b01543bf42238702450a102c5e306c6076c06f42018ae20d4a0facdab06fe440a0f4c3ef0fb5079677a86351e19072e21387990d8e1dac8a941b9a43e13c417080c28353003472841a78012001469d419f801237820cdc0051a2d065e0028d14832700347274187801a00146ba4161801237b20a0c2dd0b85027e04f859e82570c441e241278bca0e3208fc2bb0cb212cc117410f871a01fe23b848d0f5611ec273807e81bf037c23f81a904b6105a07cc3ef0ad503960c385dd0f32172206dc4530ce2147c24040c7822e0fd40fe848706d502ce279845308aa12e4252853f0471028e1fa81fd0f3d025636b88e4811b114c04a845480ff153c247803f062101ae1be84be807b00943bb40399a4a00ae3118d20804f09cc7b240218c4e360200fc1db034d006e14688f0802b006c00f806b011a009c07c80a3007201fc015827d0536008401e8015054a13340cb8ea91ed640541488158805701fc035802701f2028c01c836300563aa42e984f70042065c7ef8f270642002c374407f80d6023401380f9016600f4296807f0072009c01080b3011a065c03580f9007a005413680c70c4e151a059c06b0056177c010802b00d602342968039011a065c035802701f2005413680c7016610ca063d01d0b5a3f92059c627047901ae00f8027018e028c035808d1e22189c787406b807200840cb80c7004e03e4051806b04fa0a6c00a82a5099a0a443468df680d7031c01380a31bee009c05180f9011a031c0108039032e036c08f807700d602cc374875d0e9e0a9c31382708167045c17382e503ea02ca06dd17f1fa6422c3d081e521b1031e0468255007202340108197004e03e406385b904fa0a6c00a82a5099a152c3468dfd01b615e42b940db899a152c346863f0d1a1034685817d1be9031e01c808d0042065c013806b01f2028c08f801501aa031c12980db0101031e063874f03fa152c0c940db84fe084c7c440c7822e095c06d81fd042622640638d5e81b741942d690de8167010c33a899a811b0234013408185d23e6a03fcead0c4e3aba01ec0270b7200e4279830711de143c20083050a4a24d41f3402b804e12dc013805509e600e424a849903d20c14229828301b5009e013815f004e007c0a18039005615fc013835301a6090c1288457002a00f46cd859b1ea500f6013813f007200ac2bf801f0486034c01e801500420d4c013921f0102047c0a7839d07c2045c310915107b2135c44c402b8056009c03ec07d0c4e06aa03ec13f22b501d67df86271f7900ae01c802b002a15e40138363003e491c90f807d016601fc03a8fa11f1e001c10940b380fa00e401580150af2487c92380270b8a02cc09590f4816709d4059874b0dd215442a0407d805600840139067007200842bc921f004e41d4923905b03fa00546ab8007003e3e040a785c5073a3cb40b583bd0b461e341f4848305c500ae015807d01c900ae18c807d0056009c00f8fbc805701f4015815d0072009c05290f5217607d4095921f021e20344bf82a50b16049c903412ba176454c2c58213024f099c09340b3a3ae1e0c85b407d804e04fc013801f00fa00ac0ae80b3003e00e4087921f101a25fc1528319004e09d4310812b217104d60038d16816704d4015815d0072009c00f814f073a0f84040807d022e09d40ae811f077607d4059848308a2) (ReplayFast.packedGroup 6 0x17203ac5b30ae615dc1c6807500ba181426c816080eb067c02ec211041a246c3b0826b07d2093c0f7817108460ad4122405b808200ac06c81ab00b612440c5405b805601040d5805b00ee0e8a02dc00500261552020c7890056007406c831900823e6c18c801d02c5010608483190082120c248845108aa42ec266804f87de0ec48d94041a43e00740208043802a1814266833b00de1adc2e587e68083042418c81888057007403d8789008206cc01580d901ba010c03c804f0906115426681fd00ea1b6c26386770c963f5a027c1fd07ea1d9c39280eb054a1e4c126922d0eb21f74128805b00ba229c2f7842b046614d417f811d026e1ce428c85928087005427984550676120c1a380f7054a1c9403c40418056010c06c804f09de01ec3c4802b008200747e886211f9d0106931804107ea007403f800d01c61dac241845108ae14341bf80131a8101fe03f80090136120c228880708ee207204dc1fd0e4a03ac3c9922d0f520d846f8407f81c6050a03dc78901b200ac027804300f60c6400e8f9680f701ec0068319003a18d47c7407b863200747c78f8b0cd21ab478c404f8f12076c027407985e23f42027c02b0087010c00e826e808700740a3402b805603643c48043009e003403c81b300f6120c2488455099a01fc430915280ff1e242418455099a03640d9800d014501ee06e807b1d16037403d81c080f3013c0068043005603643c484ef084e14bc3d780790906124422a9153099a0b0203cc00d075249a4213878d022e0d140528015123602c413582850496093c12882a523521a3403c81d1099a141c22a84530676115c25c8559069a04e41bd850105f5013e021802b01b21e2403f81b30136120c248845108aa13340e7849103fa013c87a91110db619dc263404f892211dc02780a38922132c0db409b8056010c3c4807f0366037406c807b039e028c0048e4b1cd2026c30240a38d02044204dc4cd0f5607e203dc3f503fa03ac3b387250f260a9491687590fba093402e805b0f46229c2f782510232074403d8677055101ee21582330ee21dbc082859900f61464305407f808600ac06c878909de01fc241849108a21154266809b22a64424430847700123d8a04dc117050239b203fc0d9008613bc0158789018e01fc04d8009000a028c8a980fb01670fbc1538588815f136430240a3802605da04dc0c70396103c088407f81b200ac02184ef018e026c0a6840f229202a40098222808700ac05280d90f12005402183450166003403f84830922115417b84cd0146405438a917e81470fd429781d7203901fe00681af015e1dac22f8077923609ac125824f03de094416191ad060605cc0b840438056029406c8789002a010c05f84f308aa114c19d806f0786120c1a3834301ee0a94392812c808700ac06c878900ee120c248845105ee028c021807f2211028e17b8ff701e211dc31e404383fa120c22a84cd05ee12440218e9280ef076c03b812d00ff037c03f809b800a004c68f407f829a3a0a03bc3f503fa03ac3c9922d0eb224cc45380f1014640441028ff88057029406c878900fe00ac03b81b31c7a0aec1668659016a026c06081b68137120c228845509d6026c388889101dd01de3c480150056065403f80d907c213bc03b800d02460c6486b86352175048e0e5848308a21154266815880ef01dc86b90bb213a19a43568f3e80ef045c18c80770246120c2288455099a056400480fb1cda0fbc37289bf054a19b412682991379056603b8117084e1a343d782a5049a0a640ac81e922a60fd44df866d137905668ad84cb22fd048e08b80a5002a072c00480fb1cda0fbc26c89b708da26e207dd15b22fe44443348f68805701fc05280d90f12005401581e109e616e422a845300de435c241845707860fd41e58343213a0034284402b8f1201fc0ed802b1c7903c67fb80df201d00ae3c4827d054a0a6c2668e930a8e1a340028013005501fe06c8789002a124403f83af07de1b1c0ca8795241a03ec03b80f1014a124409140c1859a03043024123802a18143138621099a0cec1a3864921b903c624883e101e213ba07dc015032a124405281b324c6048c277804101e3045c3bd89bf136e09ac323824b072626ea03fc07f01e203640068167027d03c600680d90f1202bc1a280a5002a02cc313800d092203c43b590d881e3003414d827d099a0a940ac40af814a08c203fc07f01e203ec05780fb00fe03c406c8789042e15ec1a985cf216e3cdc1fa865a842f189c8a740fb80fe03c406c878902ce022c07d857b06a6067a0b3c491045e09fa07dc601216903c606c878903b612440788627221606a43b540f181f6037e00a80de80ff03643c4807f027e00540ca85bd014a06cc931812309de010408b80f10c0242da078c49107ea26fc326821680ff02943c481db00fe076c00a81e109e616e4229806f07860d0c155407f81b21e2439b849101e2189c00a8e3f00fe0582078c76b038103663c4825b0f1203640b380f0841b1b7435a41ab84ba08341fe4167a43e00540b38271000a188400a80131b15059e18c86ee821316bc90f801d002a13c406182f703720cec03784b90ab2157435b85cb102d030626684550182192206cc78901b2042415f8789002a188c89b410981b21e24078c627057d03663c480d901e20b4c3c480d901e2))) (q (q (ReplayFast.packedGroup 6 0x93c126826b04a2114c27084510a6e13343bb8483002a17cc03c807b00fe0ddc042843d00e207cc090841f0f0101fe1ad8107079610e421683b9119a01c203dc5f3017501e611b85eb1b25016602e829308ee114424183530af6114c2668073002a01dc3bb807d04aa18140cb8221067e016203bc05d052611dc22884530a6e005409384e1065a041c2b3844c80bb0a4c23b845108a614dc100848d0bce123c03b803f00ba070a03bc2930bce00542468477040204ac2474075837a11dc00a80750936125c3d5854909fe025c1ad4075802a1eac23681bc80e70a4c23b845306a611440e4853700e6005c007831b0a3613fc13e82ad022501ce1498353039215dc00a810e80df1fe4730405d86220fea02dc6b30949016620f8ee50192107c3808d86809f033c0ff40438b6e0baa013c15b004d010600a833a806f0264101402ba3f6095a010c3ef01c900163bb8021000a00746dd4021800a09543c4803700820084002802b0086004c1054043a43e109c0a6808f04ae1b4c02180a90291010e310804280571e24002802b006e0104010804f001a054c150404f884e053402780a900b2095c77786351dfd016676c86351db9013e11c8ef0806f1e240158021000a00dc02c804f03ee109c02d817504ae06fc6e4405b884e1ebc3c6817504a6189c6e8404f806e013c18c8ec51da63b2424886cf047a16547654059800a0862027c319028a3b22021c14d1e1100ae00282550042001410c80a50f12005427880c30b6a01bc1e0845707961f3c6e04021800a00740748021000a0952010c04100560acc01080050a42004c13a84910c423c1c78080731a5d01063c48005006d00ae3c480430af60d4c002802b006e057c02086211e1e1ab474c40438f120014010802b006e371402086211e123c3c0e986690e623a62020cf0d03ca19a40048e96806f005402c4021800a1e2401b8021003a3a6c18c80e10356010a010c037000a008402080050f12007402781ea8083007474d4037800a1e2400a8037056615ec1a9804100b63b1c7698ecf1d2a0fb432d405b8f120014027825480831e2401b82b3008200147648ef701e6013e2bd83530566068a020c1db01bd00de0028789006e01041d78021000a1e2400a80431d8e3b4c248825500863b4c00a8ec70a42004c7688ecb015a34a2020c021000a1e24020822501c23b22020c789000a00840208ec900870c6402e4041804200143c481b904a900de0d98254804300dc00287890042010400480431d9e19a474a4043800a1e24300825480830014010878904aa18040a240218f12001400a8ee91d8e18040104037800a1e240158ec91dee1804079402b800a1e240ed82548043189c77540058f12007401081b30d1200143c4802b0042010406c80370b4e060a01bc225036600dc0db80430276188c272910c808744442729178806f124409f86270c421ca48bb83cf221d00163c480210366007434487890056008411281b30082036401b80050086004c6914043801206cc248810d0c0a19740ad4037844a0acc01b814d030100de248840f027d008602087890056007406c8021006e010c027859500b600340fd82d680b7005402d86210cca3ef47e285f11f51016e7d38fbb1f860fbc2f8404f803a010c02d8621009d016e7de8fcd09ca3ea2027cfa71f7613947e54043803a04243444037804201043c4802b003a036434480370566007490f85210026010c266804f0906114423b805b00120014699405b90c20a0a027c6051f7a3eec7da80ad1a81010e00a833b0d6e1f9a01bc01d03721a22010c789008200ac06c8037009e13bc02180210b4e15cc1388013001a091c059818680430084241849108aa133403a800d00ed008602d800d000a008403bd111016643d202dc1af12360534374826b0e7e092c12781ef04a20b0c10a817102e605a47244043a43e010c2488271001a00141484043a43e00741388043051d013e084804f0906124422a84cd0326016c2ca8561084e1a34153911104ae45ba02dc4cd00b601d6346814d054e45e2027c109009e0424342405b829a403a027c1af00ee00340028e4f0043004c0104037808200ac06c87890566013c2778079006e120c248845108aa11dc266805b00123d4c0598f6880b721840c7403780ea004c2f28037081e053402d818e80eb0e340098075006f00240028037015e34f203ac40f00e901e61598521002601e4241849108a2115423b84cd034e218414640798566487c00e85210086066c03ac28d029a016e310914a809f1e24015877f0b62013c241845108aa100c1ab83f90789013e009878900561dfc2bb81b9008206bc027824f03de0b0c194832b042a06b2027c7890056010415981b900b606bc03a8265009d01d613b801d04d211dc24681130635016e0098789049a00ac0dc8041035e092c13d82c305ba46f4159804f817a01dc1cb86fe808300ac02080e10f1206cc21f40418f1200ac00e8041009e016c040805d803a005410885b300ba11b4228832311fa14ec165405d802a1154359833a80b7013c020802b003a06ac040404f808200ac06c878900b613bc02e84830922114422a8323099a23f429d82cb009e42ea02ec05d00ea046c2078605001a136484f40758236103c3028009099a13643d58f4080bb01d403c805d0c0a13640d440798116) (ReplayFast.packedGroup 6 0x360048037005600940d887b7009e18848b74009806e00ac0128009001a0164013400d8056003401e8036805700ac01b4029805200dc0018777008600da014c029006f01cc01b87be80cf15740334037806e09ec15a824e80e701443df405d80e615e40c8809f12d2017443a40738af201cc1c48969045901ce0c6807280c7018c028407f800a047a03ec48501ae21c2032c01d0032042c03281290ab20a2a038c0710e6101ce1c4859c80e338840e98e2480cb03d413980ee80bb159c2ea822c8017002c32b405590ee004c029c09904ce014a028c0190009013e001904b004a45b2026c6211e65011e278801508aa030c25c84a50ab210ba021c02500f900ae00187768053000c014802a807b00943a040218056000c01e401b87de1e643d786170d8d005e2bc819902ae090404f40038d262414001814f0055004614e877d008d001e13182ae8007000c00a8e5d002a0694001c02b0632006c0158007002e37a400881db1cd638ec7478e7d0042373c0078d21000618aa008c00703b639ac29080111e7a01747b040118afe076c00885210b0639ac02180550135005e00d802b012a040c2bf81db01a6090c00b800f009a00843108e6c809b18846e8401784a2115c3108e6d0042348c6e8859b002e37ea015c02b00a1004600882788087001c001808900ba344200dc01b000e013402788770b6e0af407e820f04d6097c039893500860c3402f81dd038a07cc36c404f80a2013600d83190057188c3108e928037006c00a81e70056001c00d8071009a013c032808d00fe38ca027c01b087d00ae00d8e3b009a001c00d80710056013c032c06b1c6d013e04682068057006c015404d8456006e27780150036397400d803b802a069200dc01b00760134027800700e6028a027c03b1c99013600380731c9a3a4421382a704ae23142618e7c807700ec02687ed009e019203fc4f10b6a036c17b406584260682027c04d011a109c12b8712809b1fb400580948077006c02787ef0076109c12b87de8077001c05b819d0076094413186231bda073423282130dd2128c25f875d0cc60ddc03280931d1a03142ca82870099013e00386230f41006e00d829f003638ec00d80070a9638bc322807f1a69006e047808b0102023c02780070a96005404887cd002a001c38f82130f1a006c00a808d1cb5024600a81f0811f0204003854b011e024432280968147109c109825701373a240468e7c812f109c04b808d04ae369a04bc2131b650246726808f8102001c2a5808f0c8a024204ac00703090246213821304ae346c0468d1e811f0204003854b002a109c37487990fae1d2c0478e470fd2393a047c213038e02362bc921e8117005472e407f82d61e3403f408180ea1d04003854b010212fc1bf8d20810312fc1bf856c80ff096468840678ace0054033407b88a61a7c0204079930a115203bc2ef002a01dc236845280ef1a7c47e804080eb005403740739c9a002c6f440719c5e002c6ed405587da0254231401b9bbe397445d8e56800f2304133824b0602001c00d84bd02aa01e42c6401b800e099c00d843f0b16003c12a402b8c4638fa003c8c104ce092c00384bd055a0e8414a80b900a5001e03b801500b2001c7208007003601dc2e288c104ce092c180815d0af207b403d82c304d6016401585c301da11542418e4d0c46360407391028057001c03b85c51182006c133824b060205742bc81ed00f60b0c02a8059002e095403e821f00420aaa003c01b00ee17142be88c104ce092c180815d0af207b403d82c300aa09ac00a805900e2170c0768007005601cc2ad402b80ea188c896400788a6115c22a848300fe0234003802b026a0f3c68e407f8f7214441bf81f50c46369a038c055049609ac00a801700e201fc6b18073214901c6038807f8b160952038c0710aaa095407c811a80f70ccc16d878a80a7014c1d04079866203441d0407780360a4a03ac13d11b2171200dc01b03b6006c293801b04ce092c17c85e1074207b403a82670296162c0804075801e005c029c9310b85006e03a801b02ba014c03c80151a29014e2e285790036014c03a8267049609ac00a80731cad01d602985c504ce092c135807500e6057403c85871a3101ce47880730e9501d62bc809080a7006c02c807f009f0054130401b80ee013c040801b09be171403a80530bc20d44089850508ae00ac48b84830451014e2e2857900a617142bc8e7e809f020400d85c50afa0574045808f0c4201ec13385e106a220346cc804f0495023e04085c50036022c2be815d04ce17841a8880d049609ac003804f1b35022e2bc8e6481030164726862100b2393a00dc081003601fc2e2808b06fa01d41a48e76811715e473e4081803644fc3149156803701fc2e285790afa057431286210102458c8af82670bc223041e7824b0dc60ae4135801b009e3692042c37d124d020631288f280ff016440486bf00b20e9a03dc37d000e1114327867e8057241c3374007800e00ac478407991820ae415e82670dc6092c2f0804e80ef0af4460404f809e0e8203ac3cf051101ce0be8385025d01c60038d1080b30164012807106a615fc3bb407180b20094197891f019901762bf83ed022a48243d683670376237202cc29300c2016414983530af601cc02e857708ee114c03b80750e66005c18d80ed0aca)) (q (ReplayFast.packedGroup 5 0x1152000c0510002006437c40018012004c00e800504f609dc126800d01060a9403d84cd06de0004151800b0a961a34344400b80060074002827b04ee0024126800d010601ec1b78001054601dc3bf8579002609b4005400d80260504029400b8012001413b827b049a020c01d80150026000c00e813d00ce01ec1b78001054601dc3bf872f07d2107400a800b0a062392005c4471ff10006004824d000a09ec00180010666082416180630b5e1fea004c00504f6000c00e82770076098c133801300be005c00481090efe16c42bf847900ce139c07f823b07d2152c00a80390e82076403740098006001413d827704c6017c104801d09f6006437c8017002a004c13380d5007601a41248009001a487c2d7857f0cd6019c02284110bfa021c00582c900fa00b4019802f0ce6015c41e400b8a96007a002c003003a0064127824b03de0014009825f04ce008c0059263006a08540b881510efe003603b802b0ac6157427f80408017006400281310d82017a001c00b0006093c1258029001d000e0108003075e004400d4003804200440128011004e029c008806d00061ddc01d800c804f00840018777002238a4005857706a600ec00080710099000e001801184ee0144005803b002a15e40098191013e004402e822d009610ec013402980a2097c011402789820e92005c029001e00fc00281d5009e005400586f903fa0fd401e81db032a498c04c804910ee04c402f804b047e08d400981cd048221a454d89d51532086c2c280311a35002e007803f000a002c01380610e81009e0058741001e00fc0028013003a15fc06982510486115c34480390b36009a015c57f048611cc01d802b07ca18e201fc019001d00f60058132801f003c31080211c55003e0108e28801702ac01f804f0042003c06584e500861ddc71382f5029e007402a800b1bcd003e01f8021068a00f4007806a807b013c010837d0df2011c71382f5003a00f2027c0010f0d011e0fe855280870f3c042403f80761a6201ec0470077184c1d9861303bd00de01f9210801f00640078226806b0adc930402b802a0592014c01500763972001c0030f7d0096000817e803f005468d8d1500d6344a00dc01f00d9003601081b480130d1c09240018012000401b803d00550026004803700560094014800d084e00d400d86f9001e00e2006c0370056009403a4001801a188c01b8059001200ac0148003002a0004213817b0086003c37c807f003613bc895841303c5010e0158037001200040bc8025007100360068009006e00ac0128029002a010c8be86352271010e0068009006e00ac0128029002a1884330863522fd) (ReplayFast.packedGroup 2 0xf1200840008e290f6a000600e800504f609dc0008051000e004c0b780370012000c12480648007000c00e800100a200140b78277002600dc0048019016a09ec003805f02da09340698063067215c412084f900f1002600180151182099c2e2809d014215c4076847100b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29928 : (runProg 6 (evenMask 217) (s29928,get4 s29928 0) p29928).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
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
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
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
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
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
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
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
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [15] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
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
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h6 h9 h50 h57 h67 h70 h73 h89 h115 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have good : Claims4 f s29928 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3873,Z7460,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1167,Z5366,Z1167,Z1167⟩,⟨Z2014,(R Z6160 u122 122),Z2014,Z2014⟩,⟨(R Z2839 u115 115),(R (R Z6934 u6 6) u70 70),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R Z401 u70 70),Z4906,(R Z7624 u122 122),(R Z401 u70 70)⟩,⟨Z1413,Z5545,Z1413,Z1413⟩,⟨(R Z2188 u122 122),Z6464,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3145,(R (R Z7026 u6 6) u70 70),Z3145,Z3145⟩⟩,⟨⟨(R Z693 u6 6),Z4993,(R Z7757 u123 123),(R Z693 u6 6)⟩,⟨(R u96 Z1599 96),Z5743,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2348,(R Z6705 u122 122),Z2348,Z2348⟩,⟨Z3359,(R Z7160 u122 122),Z3359,Z3359⟩⟩,⟨⟨Z1004,Z5198,(R (R Z7852 u122 122) u123 123),Z1004⟩,⟨Z1828,Z5870,Z1828,Z1828⟩,⟨(R Z2574 u122 122),Z6847,(R Z2574 u122 122),(R Z2574 u122 122)⟩,⟨Z3619,Z7324,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4738,Z7493,(R u67 (R u65 Z130 65) 67)⟩,⟨Z1198,Z5394,Z1198,Z1198⟩,⟨(R u48 Z2041 48),Z6267,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u57 (R u49 Z2895 49) 57),(R (R Z6959 u6 6) u70 70),(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4927,Z7652,(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1457 96),Z5572,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2237,(R Z6560 u122 122),Z2237,Z2237⟩,⟨Z3184,Z7063,Z3184,Z3184⟩⟩,⟨⟨Z771,Z5020,Z7776,Z771⟩,⟨(R u32 Z1637 32),Z5780,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2387 112),(R (R (R Z6728 u6 6) u70 70) u122 122),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3436,(R Z7186 u123 123),Z3436,Z3436⟩⟩,⟨⟨Z1035,Z5252,Z1035,Z1035⟩,⟨Z1863,(R (R Z6029 u6 6) u70 70),Z1863,Z1863⟩,⟨(R Z2678 u115 115),Z6865,(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3656,Z7354,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4770,(R Z7543 u122 122),(R u67 Z176 67)⟩,⟨(R u96 Z1242 96),Z5429,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2083,(R Z6340 u122 122),Z2083,Z2083⟩,⟨(R u57 Z3002 57),(R (R Z6992 u6 6) u70 70),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z557,Z4943,Z7668,Z557⟩,⟨Z1512,Z5624,Z1512,Z1512⟩,⟨(R u112 Z2279 112),Z6612,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3261,(R Z7105 u123 123),Z3261,Z3261⟩⟩,⟨⟨Z895,Z5056,(R Z7801 u123 123),Z895⟩,⟨(R u96 Z1657 96),Z5816,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2433 112),Z6771,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3496,Z7237,Z3496,Z3496⟩⟩,⟨⟨Z1083,Z5297,Z1083,Z1083⟩,⟨(R Z1918 u97 97),(R (R Z6062 u6 6) u70 70),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2749,(R (R Z6891 u6 6) u70 70),Z2749,Z2749⟩,⟨Z3756,(R Z7381 u123 123),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4798,(R Z7575 u122 122),(R u67 Z333 67)⟩,⟨(R u89 Z1336 89),Z5494,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2151,Z6404,Z2151,Z2151⟩,⟨(R (R Z3101 u122 122) u123 123),(R (R Z7008 u6 6) u70 70),(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨Z628,Z4969,Z7733,Z628⟩,⟨(R u96 Z1556 96),Z5706,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2328,Z6656,Z2328,Z2328⟩,⟨Z3322,(R Z7135 u123 123),Z3322,Z3322⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5086,(R Z7824 u122 122),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5852,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2477 112),Z6819,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3528,(R Z7287 u122 122),Z3528,Z3528⟩⟩,⟨⟨Z1126,Z5340,Z1126,Z1126⟩,⟨Z1971,(R (R (R Z6094 u6 6) u70 70) u123 123),Z1971,Z1971⟩,⟨Z2786,(R (R Z6909 u6 6) u70 70),Z2786,Z2786⟩,⟨Z3824,(R Z7420 u122 122),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3877,(R Z7472 u123 123),(R u1 Z43 1)⟩,⟨Z1181,Z5374,Z1181,Z1181⟩,⟨Z2019,Z6174,Z2019,Z2019⟩,⟨Z2865,(R (R Z6941 u6 6) u70 70),Z2865,Z2865⟩⟩,⟨⟨Z459,Z4913,(R Z7628 u123 123),Z459⟩,⟨(R u32 Z1424 32),Z5549,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2203,Z6476,Z2203,Z2203⟩,⟨(R Z3153 u121 121),(R (R (R Z7031 u6 6) u70 70) u122 122),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z703,Z4997,(R Z7764 u123 123),Z703⟩,⟨(R u96 Z1603 96),Z5759,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2359 48),(R (R Z6714 u6 6) u70 70),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3394,(R Z7165 u123 123),Z3394,Z3394⟩⟩,⟨⟨Z1015,Z5205,Z1015,Z1015⟩,⟨Z1844,(R (R Z5956 u6 6) u70 70),Z1844,Z1844⟩,⟨Z2647,Z6852,Z2647,Z2647⟩,⟨Z3635,Z7331,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z153,Z4744,Z7500,Z153⟩,⟨(R u32 Z1210 32),Z5407,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2048 48),Z6272,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u57 (R u49 Z2907 49) 57),(R (R (R Z6968 u6 6) u70 70) u122 122),(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨Z519,Z4931,Z7656,Z519⟩,⟨(R Z1489 u25 25),Z5577,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2243 48),Z6573,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3207 u122 122),Z7078,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z775,Z5030,(R Z7780 u123 123),Z775⟩,⟨(R u96 Z1644 96),Z5788,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2401,Z6736,Z2401,Z2401⟩,⟨Z3447,(R Z7200 u123 123),Z3447,Z3447⟩⟩,⟨⟨Z1039,Z5269,Z1039,Z1039⟩,⟨Z1868,(R (R Z6036 u6 6) u70 70),Z1868,Z1868⟩,⟨(R u113 Z2712 113),(R Z6872 u123 123),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3665,(R Z7360 u123 123),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z186,Z4775,(R Z7550 u123 123),Z186⟩,⟨(R u89 Z1281 89),Z5464,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u57 Z2095 57),Z6356,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3009,(R (R Z6996 u6 6) u70 70),Z3009,Z3009⟩⟩,⟨⟨Z588,Z4947,Z7674,Z588⟩,⟨(R u32 Z1521 32),Z5665,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2286 112),(R Z6623 u123 123),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7110,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5065,Z7808,(R (R Z907 u17 17) u50 50)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5826,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2437 112),(R Z6777 u123 123),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3503,(R Z7255 u123 123),Z3503,Z3503⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5313,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z6067 u6 6) u70 70),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2763,(R (R Z6895 u6 6) u70 70),Z2763,Z2763⟩,⟨Z3761,Z7388,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4818,Z7590,(R u67 Z343 67)⟩,⟨(R Z1359 u122 122),Z5498,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨Z2159,Z6424,Z2159,Z2159⟩,⟨(R u57 Z3106 57),(R (R Z7012 u6 6) u70 70),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z647,Z4973,(R Z7739 u123 123),Z647⟩,⟨(R u96 Z1560 96),Z5712,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2333,Z6672,Z2333,Z2333⟩,⟨Z3326,(R Z7143 u123 123),Z3326,Z3326⟩⟩,⟨⟨Z967,Z5128,Z7839,Z967⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5856,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2482 112),Z6823,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3564,(R Z7292 u123 123),Z3564,Z3564⟩⟩,⟨⟨Z1143,Z5346,Z1143,Z1143⟩,⟨Z1977,Z6113,Z1977,Z1977⟩,⟨Z2797,(R (R (R Z6914 u6 6) u70 70) u122 122),Z2797,Z2797⟩,⟨Z3829,Z7430,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3883,Z7482,(R u67 (R u65 Z116 65) 67)⟩,⟨Z1187,Z5379,Z1187,Z1187⟩,⟨Z2025,Z6205,Z2025,Z2025⟩,⟨Z2872,(R (R Z6949 u6 6) u70 70),Z2872,Z2872⟩⟩,⟨⟨Z475,Z4919,Z7643,Z475⟩,⟨(R u96 Z1440 96),Z5557,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2209,(R Z6488 u123 123),Z2209,Z2209⟩,⟨(R Z3157 u121 121),(R (R (R Z7035 u6 6) u70 70) u122 122),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z720,Z5002,(R Z7768 u123 123),Z720⟩,⟨(R u96 Z1607 96),Z5767,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2363 48),(R (R Z6719 u6 6) u70 70),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3417,Z7169,Z3417,Z3417⟩⟩,⟨⟨Z1019,Z5215,Z1019,Z1019⟩,⟨Z1848,Z5980,Z1848,Z1848⟩,⟨Z2666,Z6856,Z2666,Z2666⟩,⟨Z3644,Z7336,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z160,Z4749,Z7508,Z160⟩,⟨(R u32 Z1219 32),Z5412,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2064 112),Z6292,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z2952 57),(R (R Z6973 u6 6) u70 70),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4935,Z7660,(R (R Z534 u3 3) u9 9)⟩,⟨(R u89 Z1499 89),Z5583,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2254 48),Z6584,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3234,Z7085,Z3234,Z3234⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5034,(R Z7789 u123 123),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1648 96),Z5801,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2408 48),(R Z6746 u123 123),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3455,(R Z7224 u122 122),Z3455,Z3455⟩⟩,⟨⟨Z1044,Z5274,Z1044,Z1044⟩,⟨Z1873,(R (R Z6045 u6 6) u70 70),Z1873,Z1873⟩,⟨(R u113 Z2719 113),(R Z6876 u123 123),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3672,(R Z7368 u123 123),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z308,Z4779,Z7563,Z308⟩,⟨Z1307,Z5473,Z1307,Z1307⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6372,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z3018,(R (R Z7000 u6 6) u70 70),Z3018,Z3018⟩⟩,⟨⟨Z605,Z4951,Z7678,Z605⟩,⟨(R u32 Z1532 32),Z5669,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2310,Z6629,Z2310,Z2310⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7115 u122 122),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z924,Z5073,(R Z7812 u122 122),Z924⟩,⟨Z1749,Z5830,Z1749,Z1749⟩,⟨(R u48 Z2464 48),Z6794,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3510,(R Z7269 u122 122),Z3510,Z3510⟩⟩,⟨⟨Z1100,Z5327,Z1100,Z1100⟩,⟨(R Z1946 u6 6),(R (R Z6080 u6 6) u70 70),(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨Z2776,(R (R (R Z6899 u6 6) u70 70) u123 123),Z2776,Z2776⟩,⟨Z3793,(R Z7393 u123 123),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4860,(R Z7595 u123 123),(R Z350 u69 69)⟩,⟨Z1377,Z5508,Z1377,Z1377⟩,⟨Z2166,(R Z6437 u122 122),Z2166,Z2166⟩,⟨(R u57 Z3112 57),(R (R Z7016 u6 6) u70 70),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4977,Z7744,(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1574 32),Z5727,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2338,(R Z6684 u123 123),Z2338,Z2338⟩,⟨Z3333,Z7147,Z3333,Z3333⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5156,(R Z7844 u123 123),(R (R Z984 u81 81) u115 115)⟩,⟨(R u67 Z1800 67),Z5860,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u113 Z2507 113),(R Z6827 u123 123),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3595,Z7306,Z3595,Z3595⟩⟩,⟨⟨(R Z1147 u70 70),Z5353,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1993,Z6129,Z1993,Z1993⟩,⟨Z2822,(R (R Z6924 u6 6) u70 70),Z2822,Z2822⟩,⟨Z3854,Z7444,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4734,(R (R Z7486 u122 122) u123 123),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1194,Z5388,Z1194,Z1194⟩,⟨Z2029,(R Z6228 u123 123),Z2029,Z2029⟩,⟨Z2879,(R (R Z6954 u6 6) u70 70),Z2879,Z2879⟩⟩,⟨⟨Z501,Z4923,Z7648,Z501⟩,⟨(R u96 Z1450 96),Z5562,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2226,Z6541,Z2226,Z2226⟩,⟨Z3168,(R Z7051 u123 123),Z3168,Z3168⟩⟩,⟨⟨Z741,Z5014,Z7772,Z741⟩,⟨(R u32 Z1630 32),Z5776,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2377 112),(R (R Z6724 u6 6) u70 70),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3428,Z7176,Z3428,Z3428⟩⟩,⟨⟨Z1028,Z5232,Z1028,Z1028⟩,⟨Z1857,Z6008,Z1857,Z1857⟩,⟨Z2674,(R Z6860 u122 122),Z2674,Z2674⟩,⟨Z3651,(R Z7340 u122 122),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z4760,(R Z7528 u122 122),(R u67 Z172 67)⟩,⟨(R u96 Z1235 96),Z5417,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2071 112),Z6320,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2959,(R (R Z6978 u6 6) u70 70),Z2959,Z2959⟩⟩,⟨⟨(R u67 Z546 67),Z4939,(R Z7664 u122 122),(R u67 Z546 67)⟩,⟨(R u89 Z1505 89),Z5610,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2269 112),Z6597,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3252,Z7097,Z3252,Z3252⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5044,(R Z7795 u122 122),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1653 96),Z5812,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2429 112),Z6757,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3464,Z7231,Z3464,Z3464⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5287,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z6052 u6 6) u70 70),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2726 113),(R (R Z6884 u6 6) u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3708,Z7373,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4784,Z7568,(R (R Z321 u3 3) u5 5)⟩,⟨(R Z1329 u25 25),Z5482,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2144,(R Z6396 u123 123),Z2144,Z2144⟩,⟨Z3077,(R (R Z7004 u6 6) u70 70),Z3077,Z3077⟩⟩,⟨⟨Z616,Z4960,Z7684,Z616⟩,⟨(R u96 Z1546 96),Z5694,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2315,(R Z6641 u122 122),Z2315,Z2315⟩,⟨Z3318,Z7129,Z3318,Z3318⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5078,(R Z7816 u122 122),(R (R Z933 u66 66) u81 81)⟩,⟨(R Z1759 u97 97),Z5834,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2472 112),Z6811,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3521,Z7274,Z3521,Z3521⟩⟩,⟨⟨Z1117,Z5336,Z1117,Z1117⟩,⟨Z1955,(R (R Z6088 u6 6) u70 70),Z1955,Z1955⟩,⟨Z2781,(R (R Z6904 u6 6) u70 70),Z2781,Z2781⟩,⟨Z3810,Z7401,Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z378,Z4902,(R Z7610 u123 123),Z378⟩,⟨(R u89 Z1389 89),Z5529,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2177,(R Z6444 u123 123),Z2177,Z2177⟩,⟨Z3121,(R (R (R Z7020 u6 6) u70 70) u123 123),Z3121,Z3121⟩⟩,⟨⟨Z671,Z4983,Z7748,Z671⟩,⟨(R u32 Z1578 32),Z5738,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2342,(R Z6696 u123 123),Z2342,Z2342⟩,⟨Z3341,Z7151,Z3341,Z3341⟩⟩,⟨⟨Z992,Z5194,(R Z7848 u123 123),Z992⟩,⟨Z1819,Z5864,Z1819,Z1819⟩,⟨(R u113 Z2552 113),Z6843,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3615,Z7316,Z3615,Z3615⟩⟩,⟨⟨Z1162,Z5358,Z1162,Z1162⟩,⟨Z2006,Z6140,Z2006,Z2006⟩,⟨(R Z2834 u115 115),(R (R (R Z6929 u6 6) u70 70) u122 122),(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3861,Z7452,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3874,(R Z7465 u122 122),(R u1 Z37 1)⟩,⟨Z1175,Z5367,Z1175,Z1175⟩,⟨Z2015,(R Z6164 u123 123),Z2015,Z2015⟩,⟨Z2840,(R (R Z6936 u6 6) u70 70),Z2840,Z2840⟩⟩,⟨⟨(R Z403 u70 70),Z4907,(R Z7625 u123 123),(R Z403 u70 70)⟩,⟨(R u32 Z1414 32),Z5546,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2189,Z6465,Z2189,Z2189⟩,⟨Z3147,(R (R Z7027 u6 6) u70 70),Z3147,Z3147⟩⟩,⟨⟨Z694,Z4994,Z7758,Z694⟩,⟨(R u96 Z1600 96),Z5749,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2349 48),(R Z6708 u122 122),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3384,(R Z7161 u123 123),Z3384,Z3384⟩⟩,⟨⟨Z1005,Z5199,Z1005,Z1005⟩,⟨Z1832,Z5871,Z1832,Z1832⟩,⟨Z2628,Z6848,Z2628,Z2628⟩,⟨Z3620,Z7326,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z4740,Z7496,(R u67 Z139 67)⟩,⟨Z1199,Z5399,Z1199,Z1199⟩,⟨(R u48 Z2044 48),Z6268,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 (R u49 Z2898 49) 57),(R (R Z6961 u6 6) u70 70),(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4928,Z7653,(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1458 96),Z5573,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2238 u123 123),(R Z6564 u123 123),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3193,(R Z7065 u122 122),Z3193,Z3193⟩⟩,⟨⟨Z772,Z5021,Z7777,Z772⟩,⟨(R u32 Z1639 32),Z5784,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2388 112),(R (R (R Z6729 u6 6) u70 70) u123 123),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3443,Z7188,Z3443,Z3443⟩⟩,⟨⟨Z1036,Z5255,Z1036,Z1036⟩,⟨Z1865,(R (R Z6032 u6 6) u70 70),Z1865,Z1865⟩,⟨(R Z2679 u115 115),(R Z6866 u122 122),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3658,Z7355,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z4771,(R Z7544 u123 123),(R u67 Z177 67)⟩,⟨(R u96 Z1244 96),Z5430,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2084,(R Z6344 u123 123),Z2084,Z2084⟩,⟨(R u57 Z3003 57),(R (R Z6993 u6 6) u70 70),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u67 Z558 67),Z4944,Z7669,(R u67 Z558 67)⟩,⟨Z1516,Z5647,Z1516,Z1516⟩,⟨(R u112 Z2280 112),Z6616,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3262 u123 123),Z7106,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z900,Z5057,Z7804,Z900⟩,⟨(R u96 Z1658 96),Z5823,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2434 112),Z6773,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3498,Z7249,Z3498,Z3498⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5309,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z6063 u6 6) u70 70),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2750,(R (R Z6892 u6 6) u70 70),Z2750,Z2750⟩,⟨Z3758,(R Z7385 u122 122),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z334,Z4807,(R Z7576 u123 123),Z334⟩,⟨(R u89 Z1338 89),Z5495,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2153,Z6409,Z2153,Z2153⟩,⟨(R Z3103 u123 123),(R (R Z7009 u6 6) u70 70),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z634,Z4970,Z7736,Z634⟩,⟨(R u96 Z1557 96),Z5707,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2329,Z6660,Z2329,Z2329⟩,⟨Z3323,Z7136,Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5087,(R Z7825 u123 123),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1765,Z5853,Z1765,Z1765⟩,⟨(R u112 Z2478 112),Z6820,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3530,(R Z7288 u123 123),Z3530,Z3530⟩⟩,⟨⟨Z1128,Z5342,Z1128,Z1128⟩,⟨(R Z1972 u70 70),(R (R (R Z6096 u6 6) u70 70) u123 123),(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨Z2787,(R (R Z6910 u6 6) u70 70),Z2787,Z2787⟩,⟨Z3825,(R Z7421 u123 123),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3878,(R Z7477 u123 123),(R u1 Z44 1)⟩,⟨Z1184,Z5375,Z1184,Z1184⟩,⟨Z2020,Z6176,Z2020,Z2020⟩,⟨Z2866,(R (R (R Z6943 u6 6) u70 70) u122 122),Z2866,Z2866⟩⟩,⟨⟨Z470,Z4916,Z7629,Z470⟩,⟨(R u32 Z1426 32),Z5551,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2204,Z6480,Z2204,Z2204⟩,⟨(R Z3154 u121 121),(R (R (R Z7032 u6 6) u70 70) u123 123),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z704,Z4999,Z7765,Z704⟩,⟨(R u96 Z1604 96),Z5760,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2360 48),(R (R Z6715 u6 6) u70 70),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3395,Z7166,Z3395,Z3395⟩⟩,⟨⟨Z1016,Z5206,Z1016,Z1016⟩,⟨Z1845,Z5960,Z1845,Z1845⟩,⟨Z2648,(R Z6853 u122 122),Z2648,Z2648⟩,⟨Z3639,Z7333,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z154,Z4745,Z7504,Z154⟩,⟨(R u32 Z1215 32),Z5408,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2050 48),Z6280,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 (R u49 Z2910 49) 57),(R (R (R Z6969 u6 6) u70 70) u123 123),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z522,Z4932,(R Z7657 u122 122),Z522⟩,⟨Z1490,Z5580,Z1490,Z1490⟩,⟨(R u48 Z2247 48),Z6576,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3208,(R Z7079 u122 122),Z3208,Z3208⟩⟩,⟨⟨Z777,Z5031,(R Z7784 u122 122),Z777⟩,⟨(R u96 Z1645 96),Z5792,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2402 48),Z6738,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3451,(R Z7213 u123 123),Z3451,Z3451⟩⟩,⟨⟨Z1040,Z5270,Z1040,Z1040⟩,⟨Z1869,(R (R Z6037 u6 6) u70 70),Z1869,Z1869⟩,⟨(R u113 Z2713 113),Z6873,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3666,Z7362,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z187,Z4776,(R Z7554 u122 122),Z187⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5466,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6363,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u57 Z3011 57),(R (R Z6997 u6 6) u70 70),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z590,Z4948,(R Z7675 u122 122),Z590⟩,⟨(R u32 Z1522 32),Z5666,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2287 112),(R Z6624 u123 123),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7112,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5067,(R Z7809 u122 122),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5827,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2460 48),Z6783,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3505,Z7256,Z3505,Z3505⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5320,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1924,(R (R Z6068 u6 6) u70 70),Z1924,Z1924⟩,⟨Z2771,(R (R Z6896 u6 6) u70 70),Z2771,Z2771⟩,⟨Z3762,(R Z7389 u122 122),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4837,Z7592,(R u67 Z344 67)⟩,⟨Z1360,Z5503,Z1360,Z1360⟩,⟨Z2161,Z6428,Z2161,Z2161⟩,⟨Z3108,(R (R (R Z7013 u6 6) u70 70) u122 122),Z3108,Z3108⟩⟩,⟨⟨Z648,Z4974,Z7740,Z648⟩,⟨(R u96 Z1561 96),Z5714,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2334,Z6676,Z2334,Z2334⟩,⟨Z3327,Z7144,Z3327,Z3327⟩⟩,⟨⟨(R u67 Z968 67),Z5138,(R (R Z7840 u122 122) u123 123),(R u67 Z968 67)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5857,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2483 112),Z6824,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3566,Z7303,Z3566,Z3566⟩⟩,⟨⟨(R Z1144 u70 70),Z5347,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1981,Z6116,Z1981,Z1981⟩,⟨Z2807,(R (R (R Z6915 u6 6) u70 70) u123 123),Z2807,Z2807⟩,⟨Z3830,(R Z7431 u122 122),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3884,(R Z7483 u122 122),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1189,Z5380,Z1189,Z1189⟩,⟨Z2026,Z6216,Z2026,Z2026⟩,⟨Z2873,(R (R Z6950 u6 6) u70 70),Z2873,Z2873⟩⟩,⟨⟨(R Z483 u9 9),Z4920,Z7644,(R Z483 u9 9)⟩,⟨(R u96 Z1444 96),Z5558,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2212,Z6492,Z2212,Z2212⟩,⟨Z3163,(R (R (R Z7036 u6 6) u70 70) u123 123),Z3163,Z3163⟩⟩,⟨⟨(R Z721 u70 70),Z5004,Z7769,(R Z721 u70 70)⟩,⟨(R u96 Z1608 96),Z5771,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2364 48),(R (R Z6721 u6 6) u70 70),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3424,(R (R Z7170 u122 122) u123 123),Z3424,Z3424⟩⟩,⟨⟨Z1021,Z5216,Z1021,Z1021⟩,⟨Z1850,Z5992,Z1850,Z1850⟩,⟨Z2670,Z6857,Z2670,Z2670⟩,⟨Z3645,Z7337,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z161,Z4750,(R Z7510 u123 123),Z161⟩,⟨(R u32 Z1221 32),Z5413,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2065 112),Z6293,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2953 57),(R (R Z6974 u6 6) u70 70),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4936,Z7661,(R (R Z538 u3 3) u9 9)⟩,⟨Z1500,Z5585,Z1500,Z1500⟩,⟨(R u48 Z2259 48),Z6588,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3235,Z7087,Z3235,Z3235⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5035,(R Z7791 u122 122),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1649 96),Z5803,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2409 48),Z6748,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3456,(R Z7225 u123 123),Z3456,Z3456⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5275,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z6046 u6 6) u70 70),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2720 113),(R Z6878 u122 122),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3675,Z7369,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z309,Z4781,(R (R Z7564 u122 122) u123 123),Z309⟩,⟨Z1325,Z5478,Z1325,Z1325⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z6380,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3054,(R (R Z7001 u6 6) u70 70),Z3054,Z3054⟩⟩,⟨⟨Z612,Z4952,(R Z7680 u123 123),Z612⟩,⟨(R u32 Z1533 32),Z5681,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2312,Z6632,Z2312,Z2312⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7116 u123 123),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z927,Z5074,(R Z7813 u123 123),Z927⟩,⟨Z1750,Z5831,Z1750,Z1750⟩,⟨(R u48 Z2467 48),Z6798,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3515,(R Z7270 u123 123),Z3515,Z3515⟩⟩,⟨⟨Z1102,Z5330,Z1102,Z1102⟩,⟨(R Z1950 u6 6),(R (R Z6081 u6 6) u70 70),(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2777,(R (R Z6901 u6 6) u70 70),Z2777,Z2777⟩,⟨Z3794,Z7394,Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z359,Z4865,Z7596,Z359⟩,⟨Z1379,Z5511,Z1379,Z1379⟩,⟨Z2167,(R Z6439 u122 122),Z2167,Z2167⟩,⟨Z3115,(R (R Z7017 u6 6) u70 70),Z3115,Z3115⟩⟩,⟨⟨(R Z667 u73 73),Z4978,(R Z7745 u122 122),(R Z667 u73 73)⟩,⟨(R u32 Z1575 32),Z5728,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2339,Z6685,Z2339,Z2339⟩,⟨Z3335,Z7148,Z3335,Z3335⟩⟩,⟨⟨Z989,Z5164,Z7845,Z989⟩,⟨(R u67 Z1809 67),Z5861,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),Z6839,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121)⟩,⟨Z3596,Z7308,Z3596,Z3596⟩⟩,⟨⟨Z1148,Z5355,Z1148,Z1148⟩,⟨Z1995,Z6130,Z1995,Z1995⟩,⟨Z2823,(R (R Z6925 u6 6) u70 70),Z2823,Z2823⟩,⟨Z3858,Z7449,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4735,(R Z7487 u122 122),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1195,Z5389,Z1195,Z1195⟩,⟨(R u48 Z2032 48),Z6237,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2890,(R (R (R Z6956 u6 6) u70 70) u122 122),Z2890,Z2890⟩⟩,⟨⟨Z504,Z4924,(R Z7649 u122 122),Z504⟩,⟨(R u96 Z1451 96),Z5563,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2228,Z6552,Z2228,Z2228⟩,⟨Z3177,Z7056,Z3177,Z3177⟩⟩,⟨⟨Z742,Z5016,(R Z7773 u122 122),Z742⟩,⟨(R u32 Z1634 32),Z5777,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2378 112),(R (R Z6725 u6 6) u70 70),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3430,Z7178,Z3430,Z3430⟩⟩,⟨⟨Z1029,Z5234,Z1029,Z1029⟩,⟨Z1858,Z6016,Z1858,Z1858⟩,⟨(R Z2675 u115 115),(R Z6861 u123 123),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3652,(R Z7341 u123 123),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z4762,(R Z7529 u123 123),(R u67 Z173 67)⟩,⟨(R u96 Z1236 96),Z5422,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2073 112),Z6324,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2962,(R (R (R Z6979 u6 6) u70 70) u122 122),Z2962,Z2962⟩⟩,⟨⟨(R u67 Z547 67),Z4940,(R Z7665 u123 123),(R u67 Z547 67)⟩,⟨(R u89 Z1509 89),Z5611,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2273 112),Z6600,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3258 u123 123),Z7099,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5046,Z7798,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1654 96),Z5813,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2430 112),(R Z6762 u123 123),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3488,Z7234,Z3488,Z3488⟩⟩,⟨⟨Z1070,Z5289,Z1070,Z1070⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z6053 u6 6) u70 70),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2731,(R (R Z6885 u6 6) u70 70),Z2731,Z2731⟩,⟨Z3710,(R Z7374 u122 122),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4785,Z7570,(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1330 u25 25),Z5484,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2145,Z6398,Z2145,Z2145⟩,⟨Z3078,(R (R Z7005 u6 6) u70 70),Z3078,Z3078⟩⟩,⟨⟨Z617,Z4966,(R (R Z7685 u122 122) u123 123),Z617⟩,⟨(R u96 Z1547 96),Z5695,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2318,(R Z6644 u122 122),Z2318,Z2318⟩,⟨Z3319,Z7132,Z3319,Z3319⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5080,(R Z7817 u123 123),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5836,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2473 112),(R Z6815 u122 122),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3522,(R Z7275 u122 122),Z3522,Z3522⟩⟩,⟨⟨(R Z1121 u6 6),Z5337,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1956,(R (R (R Z6089 u6 6) u70 70) u122 122),Z1956,Z1956⟩,⟨Z2782,(R (R Z6905 u6 6) u70 70),Z2782,Z2782⟩,⟨Z3820,Z7404,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R Z379 u6 6),Z4903,Z7611,(R Z379 u6 6)⟩,⟨(R u89 Z1397 89),Z5542,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2180,Z6448,Z2180,Z2180⟩,⟨(R u57 Z3124 57),(R (R Z7023 u6 6) u70 70),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z677,Z4985,(R Z7751 u122 122),Z677⟩,⟨(R u32 Z1579 32),Z5740,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2343,Z6697,Z2343,Z2343⟩,⟨Z3351,(R Z7155 u122 122),Z3351,Z3351⟩⟩,⟨⟨Z993,Z5195,(R (R Z7849 u122 122) u123 123),Z993⟩,⟨Z1820,Z5865,Z1820,Z1820⟩,⟨(R u113 Z2554 113),Z6844,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3616,(R Z7317 u122 122),Z3616,Z3616⟩⟩,⟨⟨Z1163,Z5359,Z1163,Z1163⟩,⟨Z2007,Z6148,Z2007,Z2007⟩,⟨(R Z2835 u115 115),(R (R (R Z6930 u6 6) u70 70) u123 123),(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3862,Z7455,Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3875,(R Z7466 u123 123),(R u1 Z38 1)⟩,⟨Z1177,Z5368,Z1177,Z1177⟩,⟨Z2016,Z6165,Z2016,Z2016⟩,⟨Z2841,(R (R Z6937 u6 6) u70 70),Z2841,Z2841⟩⟩,⟨⟨Z404,Z4908,Z7626,Z404⟩,⟨(R u32 Z1419 32),Z5547,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2193,Z6467,Z2193,Z2193⟩,⟨Z3151,(R (R (R Z7028 u6 6) u70 70) u122 122),Z3151,Z3151⟩⟩,⟨⟨(R Z695 u6 6),Z4995,(R Z7760 u122 122),(R Z695 u6 6)⟩,⟨(R u96 Z1601 96),Z5757,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2350 48),(R Z6712 u123 123),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3385,Z7163,Z3385,Z3385⟩⟩,⟨⟨Z1010,Z5201,Z1010,Z1010⟩,⟨Z1834,Z5872,Z1834,Z1834⟩,⟨Z2645,Z6850,Z2645,Z2645⟩,⟨Z3632,(R Z7329 u122 122),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z141,Z4742,(R Z7498 u122 122),Z141⟩,⟨Z1200,Z5404,Z1200,Z1200⟩,⟨(R u48 Z2045 48),Z6269,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 (R u49 Z2901 49) 57),(R (R Z6966 u6 6) u70 70),(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨Z512,Z4929,Z7654,Z512⟩,⟨Z1466,Z5574,Z1466,Z1466⟩,⟨(R Z2240 u123 123),Z6568,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R Z3205 u122 122),(R Z7066 u123 123),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z773,Z5028,Z7778,Z773⟩,⟨(R u32 Z1642 32),Z5785,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2389 112),(R (R Z6730 u6 6) u70 70),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3445,Z7192,Z3445,Z3445⟩⟩,⟨⟨Z1037,Z5258,Z1037,Z1037⟩,⟨Z1866,(R (R Z6034 u6 6) u70 70),Z1866,Z1866⟩,⟨Z2680,(R Z6867 u123 123),Z2680,Z2680⟩,⟨Z3661,Z7357,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z184,Z4773,Z7545,Z184⟩,⟨(R u96 Z1245 96),Z5448,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u57 Z2086 57),Z6348,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3005,(R (R Z6994 u6 6) u70 70),Z3005,Z3005⟩⟩,⟨⟨Z565,Z4945,(R Z7670 u122 122),Z565⟩,⟨Z1519,Z5648,Z1519,Z1519⟩,⟨(R u112 Z2281 112),(R Z6617 u122 122),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3264,Z7108,Z3264,Z3264⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5059,(R Z7805 u122 122),(R (R Z905 u17 17) u50 50)⟩,⟨Z1712,Z5824,Z1712,Z1712⟩,⟨(R u112 Z2435 112),Z6774,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3500,Z7250,Z3500,Z3500⟩⟩,⟨⟨(R Z1090 u81 81),Z5311,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z6064 u6 6) u70 70),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2754,(R (R Z6893 u6 6) u70 70),Z2754,Z2754⟩,⟨Z3759,(R Z7386 u123 123),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z335,Z4812,Z7577,Z335⟩,⟨(R u89 Z1339 89),Z5496,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2156,Z6416,Z2156,Z2156⟩,⟨(R Z3104 u122 122),(R (R Z7010 u6 6) u70 70),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4971,Z7737,(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1558 96),Z5710,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2330,(R Z6664 u122 122),Z2330,Z2330⟩,⟨Z3324,Z7140,Z3324,Z3324⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5092,(R Z7834 u122 122),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1770,Z5854,Z1770,Z1770⟩,⟨(R u112 Z2479 112),Z6821,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3531,(R (R Z7290 u122 122) u123 123),Z3531,Z3531⟩⟩,⟨⟨Z1130,Z5344,Z1130,Z1130⟩,⟨(R Z1974 u70 70),(R (R Z6100 u6 6) u70 70),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2795,(R (R Z6911 u6 6) u70 70),Z2795,Z2795⟩,⟨Z3826,Z7422,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3880,Z7478,(R u1 Z45 1)⟩,⟨Z1185,Z5376,Z1185,Z1185⟩,⟨Z2021,Z6193,Z2021,Z2021⟩,⟨Z2867,(R (R (R Z6944 u6 6) u70 70) u123 123),Z2867,Z2867⟩⟩,⟨⟨Z471,Z4917,(R (R Z7630 u122 122) u123 123),Z471⟩,⟨(R u32 Z1431 32),Z5553,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2205,(R Z6481 u122 122),Z2205,Z2205⟩,⟨Z3155,(R (R Z7033 u6 6) u70 70),Z3155,Z3155⟩⟩,⟨⟨(R Z718 u70 70),Z5000,(R (R Z7766 u122 122) u123 123),(R Z718 u70 70)⟩,⟨(R u96 Z1605 96),Z5764,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2361 48),(R (R Z6717 u6 6) u70 70),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3397,(R Z7167 u122 122),Z3397,Z3397⟩⟩,⟨⟨Z1017,Z5212,Z1017,Z1017⟩,⟨Z1846,Z5968,Z1846,Z1846⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6854 u123 123),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3641,Z7334,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z158,Z4746,Z7505,Z158⟩,⟨(R u32 Z1216 32),Z5409,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2058 112),(R Z6284 u122 122),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2947 57),(R (R Z6970 u6 6) u70 70),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z531,Z4933,(R Z7658 u123 123),Z531⟩,⟨(R u89 Z1497 89),Z5581,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2248 48),Z6577,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3210 u122 122),(R Z7080 u123 123),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5032,Z7786,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1646 96),Z5794,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2403 48),Z6740,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3452,Z7219,Z3452,Z3452⟩⟩,⟨⟨Z1041,Z5271,Z1041,Z1041⟩,⟨Z1870,(R (R Z6040 u6 6) u70 70),Z1870,Z1870⟩,⟨(R u113 Z2714 113),Z6874,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3668,Z7363,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4777,(R Z7558 u122 122),(R Z193 u66 66)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5467,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2110,Z6364,Z2110,Z2110⟩,⟨(R u57 Z3012 57),(R (R (R Z6998 u6 6) u70 70) u122 122),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z591,Z4949,(R Z7676 u123 123),Z591⟩,⟨(R u32 Z1530 32),Z5667,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2295,Z6625,Z2295,Z2295⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7113,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z920,Z5069,(R Z7810 u123 123),Z920⟩,⟨(R (R Z1736 u33 33) u50 50),Z5828,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2461 48),Z6784,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3506,Z7257,Z3506,Z3506⟩⟩,⟨⟨Z1095,Z5324,Z1095,Z1095⟩,⟨Z1925,(R (R Z6073 u6 6) u70 70),Z1925,Z1925⟩,⟨Z2772,(R (R Z6897 u6 6) u70 70),Z2772,Z2772⟩,⟨Z3763,(R Z7390 u123 123),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4843,Z7593,(R u67 Z345 67)⟩,⟨Z1368,Z5504,Z1368,Z1368⟩,⟨Z2162,Z6432,Z2162,Z2162⟩,⟨Z3109,(R (R (R Z7014 u6 6) u70 70) u123 123),Z3109,Z3109⟩⟩,⟨⟨Z654,Z4975,Z7741,Z654⟩,⟨Z1572,Z5715,Z1572,Z1572⟩,⟨Z2335,(R Z6677 u122 122),Z2335,Z2335⟩,⟨Z3328,Z7145,Z3328,Z3328⟩⟩,⟨⟨(R u67 Z970 67),Z5151,(R Z7841 u122 122),(R u67 Z970 67)⟩,⟨Z1796,Z5858,Z1796,Z1796⟩,⟨(R u112 Z2484 112),Z6825,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3589,(R Z7304 u122 122),Z3589,Z3589⟩⟩,⟨⟨(R Z1145 u70 70),Z5349,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1989,Z6120,Z1989,Z1989⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z6916 u6 6) u70 70),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3831,(R Z7432 u123 123),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3886,(R Z7484 u123 123),(R u67 (R u65 Z118 65) 67)⟩,⟨Z1192,Z5381,Z1192,Z1192⟩,⟨Z2027,Z6220,Z2027,Z2027⟩,⟨Z2876,(R (R Z6951 u6 6) u70 70),Z2876,Z2876⟩⟩,⟨⟨Z497,Z4921,Z7645,Z497⟩,⟨(R u96 Z1445 96),Z5560,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2217,Z6533,Z2217,Z2217⟩,⟨Z3165,Z7041,Z3165,Z3165⟩⟩,⟨⟨(R Z723 u70 70),Z5006,Z7770,(R Z723 u70 70)⟩,⟨(R u32 Z1627 32),Z5774,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2375 112),(R (R Z6722 u6 6) u70 70),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3425,(R Z7171 u122 122),Z3425,Z3425⟩⟩,⟨⟨Z1025,Z5225,Z1025,Z1025⟩,⟨Z1852,Z6001,Z1852,Z1852⟩,⟨Z2671,Z6858,Z2671,Z2671⟩,⟨Z3647,Z7338,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4751,Z7522,(R Z164 u3 3)⟩,⟨(R u96 Z1229 96),Z5414,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2067 112),Z6300,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2956 57),(R (R Z6975 u6 6) u70 70),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u67 Z543 67),Z4937,Z7662,(R u67 Z543 67)⟩,⟨(R u89 Z1503 89),Z5586,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2260 48),(R Z6592 u122 122),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3236,(R Z7092 u122 122),Z3236,Z3236⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5036,(R Z7792 u123 123),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1651 96),Z5805,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2411 48),Z6752,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3460,Z7226,Z3460,Z3460⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5283,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z6047 u6 6) u70 70),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2724 113),(R Z6879 u123 123),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3677,Z7371,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z310,Z4782,(R Z7565 u122 122),Z310⟩,⟨Z1327,Z5479,Z1327,Z1327⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z6389 u122 122),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3074,(R (R Z7002 u6 6) u70 70),Z3074,Z3074⟩⟩,⟨⟨Z613,Z4956,(R Z7682 u122 122),Z613⟩,⟨(R u32 Z1534 32),Z5683,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2313,Z6636,Z2313,Z2313⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7117,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5075,Z7814,(R (R Z930 u66 66) u81 81)⟩,⟨Z1752,Z5832,Z1752,Z1752⟩,⟨(R u48 Z2469 48),Z6799,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3517,Z7272,Z3517,Z3517⟩⟩,⟨⟨Z1113,Z5332,Z1113,Z1113⟩,⟨Z1951,(R (R Z6084 u6 6) u70 70),Z1951,Z1951⟩,⟨Z2779,(R (R Z6902 u6 6) u70 70),Z2779,Z2779⟩,⟨Z3799,(R (R Z7395 u122 122) u123 123),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z360,Z4875,Z7608,Z360⟩,⟨Z1380,Z5520,Z1380,Z1380⟩,⟨Z2169,(R Z6440 u122 122),Z2169,Z2169⟩,⟨(R u57 Z3117 57),(R (R Z7018 u6 6) u70 70),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4979,(R Z7746 u123 123),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1576 32),Z5730,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2340,Z6688,Z2340,Z2340⟩,⟨Z3337,(R Z7149 u122 122),Z3337,Z3337⟩⟩,⟨⟨Z990,Z5189,(R (R Z7846 u122 122) u123 123),Z990⟩,⟨(R (R Z1812 u97 97) u115 115),Z5862,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u113 Z2549 113),Z6840,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3613,Z7310,Z3613,Z3613⟩⟩,⟨⟨Z1160,Z5356,Z1160,Z1160⟩,⟨Z1996,Z6132,Z1996,Z1996⟩,⟨Z2829,(R (R Z6926 u6 6) u70 70),Z2829,Z2829⟩,⟨Z3859,(R Z7450 u122 122),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4736,(R Z7488 u123 123),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1196,Z5391,Z1196,Z1196⟩,⟨(R u48 Z2035 48),Z6248,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2891,(R (R (R Z6957 u6 6) u70 70) u123 123),Z2891,Z2891⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4925,(R Z7650 u123 123),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1452 96),Z5564,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2230,Z6556,Z2230,Z2230⟩,⟨Z3181,Z7058,Z3181,Z3181⟩⟩,⟨⟨Z747,Z5018,(R Z7774 u123 123),Z747⟩,⟨(R u32 Z1635 32),Z5778,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2385 112),(R (R Z6726 u6 6) u70 70),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3433,Z7180,Z3433,Z3433⟩⟩,⟨⟨Z1031,Z5237,Z1031,Z1031⟩,⟨Z1859,(R Z6020 u122 122),Z1859,Z1859⟩,⟨(R Z2676 u115 115),Z6863,(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3653,Z7342,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z4768,Z7530,(R u67 Z174 67)⟩,⟨(R u96 Z1238 96),Z5423,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2074 112),Z6328,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2965,(R (R (R Z6980 u6 6) u70 70) u123 123),Z2965,Z2965⟩⟩,⟨⟨Z548,Z4941,Z7666,Z548⟩,⟨(R u89 Z1510 89),Z5612,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2274 112),Z6604,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3259 u123 123),Z7101,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z883,Z5053,Z7799,Z883⟩,⟨(R u96 Z1655 96),Z5814,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2431 112),Z6763,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3489,(R Z7235 u122 122),Z3489,Z3489⟩⟩,⟨⟨Z1072,Z5290,Z1072,Z1072⟩,⟨Z1899,(R (R Z6056 u6 6) u70 70),Z1899,Z1899⟩,⟨Z2734,(R (R Z6887 u6 6) u70 70),Z2734,Z2734⟩,⟨Z3719,(R Z7375 u123 123),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4791,Z7572,(R (R Z326 u3 3) u5 5)⟩,⟨Z1333,Z5486,Z1333,Z1333⟩,⟨Z2146,Z6400,Z2146,Z2146⟩,⟨(R (R Z3099 u122 122) u123 123),(R (R (R Z7006 u6 6) u70 70) u122 122),(R (R Z3099 u122 122) u123 123),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨Z618,Z4967,(R Z7686 u122 122),Z618⟩,⟨(R u96 Z1548 96),Z5696,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2326,(R Z6648 u123 123),Z2326,Z2326⟩,⟨Z3320,Z7133,Z3320,Z3320⟩⟩,⟨⟨Z936,Z5082,Z7818,Z936⟩,⟨(R (R Z1761 u66 66) u97 97),Z5837,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2474 112),(R Z6816 u123 123),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3524,(R Z7276 u123 123),Z3524,Z3524⟩⟩,⟨⟨Z1122,Z5338,Z1122,Z1122⟩,⟨Z1958,(R (R (R Z6090 u6 6) u70 70) u122 122),Z1958,Z1958⟩,⟨Z2783,(R (R Z6907 u6 6) u70 70),Z2783,Z2783⟩,⟨Z3821,(R Z7408 u122 122),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z385,Z4904,Z7618,Z385⟩,⟨(R u89 Z1400 89),Z5543,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R Z2183 u122 122),Z6456,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3135,(R (R (R Z7024 u6 6) u70 70) u122 122),Z3135,Z3135⟩⟩,⟨⟨Z678,Z4991,(R Z7752 u123 123),Z678⟩,⟨(R u32 Z1581 32),Z5741,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2344,Z6700,Z2344,Z2344⟩,⟨Z3352,(R Z7156 u123 123),Z3352,Z3352⟩⟩,⟨⟨Z999,Z5196,(R Z7850 u122 122),Z999⟩,⟨Z1821,Z5867,Z1821,Z1821⟩,⟨(R u113 Z2555 113),(R Z6845 u122 122),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3617,(R Z7318 u123 123),Z3617,Z3617⟩⟩,⟨⟨Z1164,Z5360,Z1164,Z1164⟩,⟨Z2009,Z6152,Z2009,Z2009⟩,⟨(R Z2836 u115 115),(R (R Z6931 u6 6) u70 70),(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3866,(R Z7458 u122 122),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z39 1),Z3876,(R Z7471 u122 122),(R u1 Z39 1)⟩,⟨Z1178,Z5373,Z1178,Z1178⟩,⟨Z2017,Z6168,Z2017,Z2017⟩,⟨Z2864,(R (R Z6939 u6 6) u70 70),Z2864,Z2864⟩⟩,⟨⟨(R Z405 u70 70),Z4911,(R Z7627 u122 122),(R Z405 u70 70)⟩,⟨(R u32 Z1420 32),Z5548,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2202,Z6472,Z2202,Z2202⟩,⟨(R Z3152 u121 121),(R (R (R Z7029 u6 6) u70 70) u123 123),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R Z697 u6 6),Z4996,(R Z7763 u122 122),(R Z697 u6 6)⟩,⟨(R u96 Z1602 96),Z5758,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2352 48),(R (R Z6713 u6 6) u70 70),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3388,(R Z7164 u122 122),Z3388,Z3388⟩⟩,⟨⟨Z1014,Z5202,Z1014,Z1014⟩,⟨Z1843,Z5930,Z1843,Z1843⟩,⟨Z2646,Z6851,Z2646,Z2646⟩,⟨Z3633,(R Z7330 u123 123),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z152,Z4743,(R Z7499 u123 123),Z152⟩,⟨(R u32 Z1206 32),Z5405,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2047 48),Z6270,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 (R u49 Z2904 49) 57),(R (R Z6967 u6 6) u70 70),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨Z518,Z4930,Z7655,Z518⟩,⟨Z1486,Z5576,Z1486,Z1486⟩,⟨Z2242,Z6572,Z2242,Z2242⟩,⟨(R Z3206 u122 122),Z7067,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z774,Z5029,(R Z7779 u122 122),Z774⟩,⟨(R u96 Z1643 96),Z5787,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2390 112),Z6734,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3446,Z7198,Z3446,Z3446⟩⟩,⟨⟨Z1038,Z5267,Z1038,Z1038⟩,⟨Z1867,(R (R Z6035 u6 6) u70 70),Z1867,Z1867⟩,⟨(R u113 Z2708 113),(R Z6871 u122 122),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3663,(R Z7359 u122 122),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z185,Z4774,(R Z7549 u122 122),Z185⟩,⟨(R u96 Z1247 96),Z5454,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u57 Z2089 57),Z6352,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3006,(R (R Z6995 u6 6) u70 70),Z3006,Z3006⟩⟩,⟨⟨Z567,Z4946,(R Z7671 u123 123),Z567⟩,⟨(R u32 Z1520 32),Z5649,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2285 112),(R Z6620 u122 122),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7109,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5063,(R Z7806 u123 123),(R (R Z906 u17 17) u50 50)⟩,⟨Z1723,Z5825,Z1723,Z1723⟩,⟨(R u112 Z2436 112),(R Z6776 u122 122),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3501,Z7253,Z3501,Z3501⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5312,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z6065 u6 6) u70 70),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z6894 u6 6) u70 70),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3760,Z7387,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z336,Z4816,Z7589,Z336⟩,⟨(R u89 Z1341 89),Z5497,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2158,Z6420,Z2158,Z2158⟩,⟨Z3105,(R (R Z7011 u6 6) u70 70),Z3105,Z3105⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4972,(R Z7738 u122 122),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1559 96),Z5711,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2332,(R Z6668 u123 123),Z2332,Z2332⟩,⟨Z3325,(R Z7142 u122 122),Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5105,(R Z7835 u123 123),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5855,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2481 112),Z6822,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3533,(R Z7291 u122 122),Z3533,Z3533⟩⟩,⟨⟨(R Z1142 u70 70),Z5345,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R Z1976 u70 70),Z6108,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2796,(R (R Z6913 u6 6) u70 70),Z2796,Z2796⟩,⟨Z3828,Z7425,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3881,(R Z7481 u123 123),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1186,Z5377,Z1186,Z1186⟩,⟨Z2024,Z6197,Z2024,Z2024⟩,⟨Z2869,(R (R Z6946 u6 6) u70 70),Z2869,Z2869⟩⟩,⟨⟨Z472,Z4918,(R Z7632 u123 123),Z472⟩,⟨(R u32 Z1432 32),Z5555,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2208,(R Z6484 u122 122),Z2208,Z2208⟩,⟨(R Z3156 u121 121),(R (R (R (R Z7034 u6 6) u70 70) u122 122) u123 123),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R Z719 u70 70),Z5001,(R Z7767 u122 122),(R Z719 u70 70)⟩,⟨(R u96 Z1606 96),Z5765,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2362 48),(R (R Z6718 u6 6) u70 70),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3399,(R Z7168 u123 123),Z3399,Z3399⟩⟩,⟨⟨Z1018,Z5213,Z1018,Z1018⟩,⟨Z1847,Z5976,Z1847,Z1847⟩,⟨(R (R Z2652 u50 50) u51 51),Z6855,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3642,Z7335,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z159,Z4748,Z7506,Z159⟩,⟨(R u32 Z1218 32),Z5411,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2061 112),(R Z6288 u123 123),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2950 57),(R (R Z6972 u6 6) u70 70),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4934,Z7659,(R (R Z533 u3 3) u9 9)⟩,⟨(R u89 Z1498 89),Z5582,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2253 48),Z6580,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3222,Z7081,Z3222,Z3222⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5033,Z7787,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1647 96),Z5795,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2407 48),(R Z6745 u122 122),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3454,Z7223,Z3454,Z3454⟩⟩,⟨⟨Z1042,Z5272,Z1042,Z1042⟩,⟨Z1871,(R (R Z6044 u6 6) u70 70),Z1871,Z1871⟩,⟨(R u113 Z2718 113),(R Z6875 u122 122),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3670,(R Z7367 u122 122),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z300,Z4778,(R Z7559 u123 123),Z300⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5470,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2130 u97 97) u121 121),Z6368,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R u57 Z3015 57),(R (R (R Z6999 u6 6) u70 70) u123 123),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z593,Z4950,Z7677,Z593⟩,⟨(R u32 Z1531 32),Z5668,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2304,Z6628,Z2304,Z2304⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7114,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z922,Z5072,Z7811,Z922⟩,⟨(R (R Z1737 u33 33) u50 50),Z5829,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2463 48),Z6787,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3509,(R Z7263 u123 123),Z3509,Z3509⟩⟩,⟨⟨Z1096,Z5325,Z1096,Z1096⟩,⟨Z1930,(R (R Z6075 u6 6) u70 70),Z1930,Z1930⟩,⟨Z2775,(R (R (R Z6898 u6 6) u70 70) u122 122),Z2775,Z2775⟩,⟨Z3764,(R Z7392 u122 122),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z346,Z4846,(R Z7594 u122 122),Z346⟩,⟨Z1370,Z5505,Z1370,Z1370⟩,⟨Z2164,Z6436,Z2164,Z2164⟩,⟨(R u57 Z3111 57),(R (R Z7015 u6 6) u70 70),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4976,Z7743,(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1573 32),Z5726,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2336,(R Z6680 u122 122),Z2336,Z2336⟩,⟨Z3331,Z7146,Z3331,Z3331⟩⟩,⟨⟨(R u67 Z979 67),Z5154,(R Z7842 u123 123),(R u67 Z979 67)⟩,⟨(R u67 Z1798 67),Z5859,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u112 Z2487 112),(R Z6826 u122 122),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3594,(R Z7305 u123 123),Z3594,Z3594⟩⟩,⟨⟨(R Z1146 u70 70),Z5351,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1990,Z6124,Z1990,Z1990⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z6922 u6 6) u70 70),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3832,Z7433,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4733,Z7485,(R u67 (R u65 Z125 65) 67)⟩,⟨Z1193,Z5386,Z1193,Z1193⟩,⟨Z2028,(R Z6221 u122 122),Z2028,Z2028⟩,⟨Z2878,(R (R Z6952 u6 6) u70 70),Z2878,Z2878⟩⟩,⟨⟨Z498,Z4922,Z7646,Z498⟩,⟨(R u96 Z1446 96),Z5561,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2219,Z6540,Z2219,Z2219⟩,⟨Z3167,(R Z7050 u122 122),Z3167,Z3167⟩⟩,⟨⟨Z735,Z5013,Z7771,Z735⟩,⟨(R u32 Z1628 32),Z5775,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2376 112),(R (R Z6723 u6 6) u70 70),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3427,(R Z7172 u123 123),Z3427,Z3427⟩⟩,⟨⟨Z1027,Z5227,Z1027,Z1027⟩,⟨Z1856,Z6003,Z1856,Z1856⟩,⟨Z2673,Z6859,Z2673,Z2673⟩,⟨Z3649,Z7339,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4758,Z7523,(R Z165 u3 3)⟩,⟨(R u96 Z1232 96),Z5416,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2070 112),Z6304,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2958,(R (R Z6976 u6 6) u70 70),Z2958,Z2958⟩⟩,⟨⟨Z544,Z4938,Z7663,Z544⟩,⟨(R u89 Z1504 89),Z5608,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2261 48),(R Z6596 u123 123),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3251,(R Z7093 u123 123),Z3251,Z3251⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5042,(R (R Z7794 u122 122) u123 123),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1652 96),Z5811,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2428 112),Z6756,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3462,Z7230,Z3462,Z3462⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5286,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z6048 u6 6) u70 70),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2725 113),(R Z6883 u123 123),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3706,Z7372,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z320,Z4783,(R Z7566 u123 123),Z320⟩,⟨(R Z1328 u25 25),Z5480,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2136,(R Z6392 u122 122),Z2136,Z2136⟩,⟨Z3075,(R (R Z7003 u6 6) u70 70),Z3075,Z3075⟩⟩,⟨⟨Z614,Z4958,(R Z7683 u123 123),Z614⟩,⟨(R u32 Z1535 32),Z5684,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2314,Z6640,Z2314,Z2314⟩,⟨Z3317,Z7128,Z3317,Z3317⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5076,(R (R Z7815 u122 122) u123 123),(R (R Z932 u66 66) u81 81)⟩,⟨Z1755,Z5833,Z1755,Z1755⟩,⟨(R u48 Z2471 48),Z6810,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3519,Z7273,Z3519,Z3519⟩⟩,⟨⟨(R Z1116 u6 6),Z5334,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨Z1953,(R (R Z6085 u6 6) u70 70),Z1953,Z1953⟩,⟨Z2780,(R (R Z6903 u6 6) u70 70),Z2780,Z2780⟩,⟨Z3800,(R Z7397 u123 123),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R Z377 u6 6),Z4900,(R Z7609 u122 122),(R Z377 u6 6)⟩,⟨(R u89 Z1388 89),Z5526,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2171,(R Z6443 u123 123),Z2171,Z2171⟩,⟨(R u57 Z3118 57),(R (R (R Z7019 u6 6) u70 70) u122 122),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4981,Z7747,(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1577 32),Z5731,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2341,(R Z6692 u122 122),Z2341,Z2341⟩,⟨Z3339,(R Z7150 u123 123),Z3339,Z3339⟩⟩,⟨⟨Z991,Z5193,(R Z7847 u122 122),Z991⟩,⟨Z1818,Z5863,Z1818,Z1818⟩,⟨(R u113 Z2551 113),Z6841,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3614,Z7312,Z3614,Z3614⟩⟩,⟨⟨Z1161,Z5357,Z1161,Z1161⟩,⟨Z2004,Z6136,Z2004,Z2004⟩,⟨Z2833,(R (R Z6928 u6 6) u70 70),Z2833,Z2833⟩,⟨Z3860,(R Z7451 u123 123),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4737,Z7491,(R u67 (R u65 Z129 65) 67)⟩,⟨Z1197,Z5393,Z1197,Z1197⟩,⟨(R u48 Z2038 48),Z6260,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2892,(R (R Z6958 u6 6) u70 70),Z2892,Z2892⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4926,Z7651,(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1456 96),Z5565,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2236 u123 123),(R Z6557 u122 122),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3182,Z7062,Z3182,Z3182⟩⟩,⟨⟨Z749,Z5019,Z7775,Z749⟩,⟨(R u32 Z1636 32),Z5779,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2386 112),(R (R Z6727 u6 6) u70 70),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3434,(R Z7185 u122 122),Z3434,Z3434⟩⟩,⟨⟨Z1034,Z5246,Z1034,Z1034⟩,⟨Z1860,(R Z6024 u123 123),Z1860,Z1860⟩,⟨(R Z2677 u115 115),Z6864,(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3654,Z7353,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4769,(R Z7536 u122 122),(R u67 Z175 67)⟩,⟨(R u96 Z1241 96),Z5427,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2076 112),Z6336,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z3000 57),(R (R Z6981 u6 6) u70 70),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u67 Z555 67),Z4942,Z7667,(R u67 Z555 67)⟩,⟨(R u89 Z1511 89),Z5621,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2275 112),Z6608,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3260 u123 123),(R Z7104 u122 122),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z894,Z5055,(R Z7800 u122 122),Z894⟩,⟨(R u96 Z1656 96),Z5815,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2432 112),Z6769,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3495,(R Z7236 u123 123),Z3495,Z3495⟩⟩,⟨⟨Z1077,Z5291,Z1077,Z1077⟩,⟨Z1911,(R (R Z6061 u6 6) u70 70),Z1911,Z1911⟩,⟨Z2748,(R (R Z6889 u6 6) u70 70),Z2748,Z2748⟩,⟨Z3733,Z7376,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4793,Z7573,(R u67 Z332 67)⟩,⟨(R u89 Z1335 89),Z5487,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2150,Z6402,Z2150,Z2150⟩,⟨(R (R Z3100 u122 122) u123 123),(R (R (R Z7007 u6 6) u70 70) u123 123),(R (R Z3100 u122 122) u123 123),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨Z622,Z4968,(R Z7687 u123 123),Z622⟩,⟨(R u96 Z1549 96),Z5702,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2327,Z6652,Z2327,Z2327⟩,⟨Z3321,(R Z7134 u122 122),Z3321,Z3321⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5085,(R Z7821 u123 123),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R Z1762 u66 66) u97 97),Z5849,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2475 112),Z6817,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3525,(R Z7285 u123 123),Z3525,Z3525⟩⟩,⟨⟨Z1125,Z5339,Z1125,Z1125⟩,⟨Z1962,(R (R (R Z6092 u6 6) u70 70) u122 122),Z1962,Z1962⟩,⟨Z2784,(R (R Z6908 u6 6) u70 70),Z2784,Z2784⟩,⟨Z3823,Z7419,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z398,Z4905,(R Z7621 u123 123),Z398⟩,⟨(R Z1411 u123 123),Z5544,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R Z2185 u122 122),Z6460,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3141,(R (R (R Z7025 u6 6) u70 70) u123 123),Z3141,Z3141⟩⟩,⟨⟨(R Z692 u6 6),Z4992,Z7753,(R Z692 u6 6)⟩,⟨(R u32 Z1582 32),Z5742,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2345,(R (R Z6704 u122 122) u123 123),Z2345,Z2345⟩,⟨Z3357,Z7159,Z3357,Z3357⟩⟩,⟨⟨Z1002,Z5197,(R Z7851 u123 123),Z1002⟩,⟨Z1822,Z5869,Z1822,Z1822⟩,⟨(R u113 Z2558 113),(R Z6846 u123 123),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3618,Z7319,Z3618,Z3618⟩⟩,⟨⟨Z1165,Z5363,Z1165,Z1165⟩,⟨Z2010,Z6156,Z2010,Z2010⟩,⟨(R Z2838 u115 115),(R (R Z6932 u6 6) u70 70),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3868,(R Z7459 u123 123),Z3868,Z3868⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29928 ok29928)
