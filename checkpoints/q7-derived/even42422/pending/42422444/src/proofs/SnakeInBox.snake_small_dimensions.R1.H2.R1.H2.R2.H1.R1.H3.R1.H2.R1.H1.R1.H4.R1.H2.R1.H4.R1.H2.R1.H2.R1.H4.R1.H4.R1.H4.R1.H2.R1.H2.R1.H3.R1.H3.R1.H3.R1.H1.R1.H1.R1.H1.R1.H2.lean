import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s24898 : Store4 := (node (node (node (node (node (node (lf 1597579) (lf 6641539514444890226704) (lf 1597579) (lf 1597579)) (node (lf 16174686381) (lf 9372026971011221946454) (lf 16174686381) (lf 16174686381)) (node (lf 14027432137) (lf 11140956198) (lf 14027432137) (lf 14027432137)) (lf 9445854497302812229816)) (node (node (lf 113810124955787) (lf 6715389547731715719196) (lf 113810124955787) (lf 113810124955787)) (node (lf 138001528610971) (lf 909815645750247450) (lf 138001528610971) (lf 138001528610971)) (node (lf 6241869909) (lf 127556905664586) (lf 6241869909) (lf 6241869909)) (lf 3318163)) (node (node (lf 50031738740763) (lf 9298140890235679752232) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515681) (lf 13556596769) (lf 1515681) (lf 1515681)) (lf 1990885) (lf 3547567)) (node (node (lf 161631833489447) (lf 9150512902146787754038) (lf 161631833489447) (lf 161631833489447)) (node (lf 120410416455883) (lf 1098955282677383180) (lf 120410416455883) (lf 120410416455883)) (lf 16175145169) (lf 3449251))) (node (node (node (lf 109961364504713) (lf 7822230214356251344912) (lf 109961364504713) (lf 109961364504713)) (node (lf 16443187381) (lf 141304022384673) (lf 16443187381) (lf 16443187381)) (node (lf 1761367) (lf 909835981346619434) (lf 1761367) (lf 1761367)) (lf 140204713140459)) (node (node (lf 82209907429036952849055752) (lf 7822338307344378200092) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8389107741) (lf 141298385125414) (lf 8389107741) (lf 8389107741)) (node (lf 14832803997) (lf 137455463252086) (lf 14832803997) (lf 14832803997)) (lf 3211535)) (node (node (lf 10478020867438799962124) (lf 8855274919476792344620) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 954875284611965122) (lf 17248977012) (lf 954875284611965122) (lf 954875284611965122)) (lf 66527500509225) (lf 3195211)) (node (node (lf 128104984289447) (lf 9150503897146556252218) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928551661581) (lf 9529802766) (lf 59928551661581) (lf 59928551661581)) (lf 68727597867123) (lf 3539325))) (node (node (node (lf 1207006484530069517) (lf 9372026932528314974224) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1107989974287311014) (lf 141296639754252) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5973385289) (lf 1126007667169984562) (lf 5973385289) (lf 5973385289)) (lf 114852675792889672658288700)) (node (node (lf 14295670941) (lf 8043564129339985739806) (lf 14295670941) (lf 14295670941)) (node (lf 8523341879) (lf 141300398063666) (lf 8523341879) (lf 8523341879)) (lf 14967070879) (lf 3473693)) (node (node (lf 10551960982613844549658) (lf 8043618181331607306286) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 57729259987013) (lf 1157562559563251828) (lf 57729259987013) (lf 57729259987013)) (lf 8255283307) (lf 3408225)) (node (node (lf 59926672416811) (lf 9372026955618059157562) (lf 59926672416811) (lf 59926672416811)) (node (lf 52232104534087) (lf 135249460641806) (lf 52232104534087) (lf 52232104534087)) (lf 9298276040563618513076) (lf 878300893853155356))) (node (node (node (lf 918828892453732493) (lf 8043492068447412797464) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416622745) (lf 88520215904270) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 111063828348996) (lf 1794139) (lf 1794139)) (lf 140204578693311)) (node (node (lf 1261056277933719577) (lf 9371864810638310735902) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 1056831) (lf 1157552660737228868) (lf 1056831) (lf 1056831)) (lf 1827025) (lf 3326251)) (node (node (lf 1319071) (lf 8855364995867386429492) (lf 1319071) (lf 1319071)) (node (lf 128107132035269) (lf 909801898767892488) (lf 128107132035269) (lf 128107132035269)) (lf 13429734148749316948012) (lf 3178861)) (node (node (lf 855780697969049742) (lf 8855419052257054507084) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8191291231262545068174) (lf 111061009776666) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 136905775308983) (lf 927853686511222860)))) (node (node (node (node (lf 40133852274697) (lf 7600770206279531741200) (lf 40133852274697) (lf 40133852274697)) (node (lf 32439284441139) (lf 9298239996915272777818) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027399313) (lf 107756703334442) (lf 14027399313) (lf 14027399313)) (lf 69827377979507)) (node (node (lf 927828394321764490) (lf 9371720694350722990108) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1126004373065261210) (lf 1157552657918656538) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241820749) (lf 137452510462026) (lf 6241820749) (lf 6241820749)) (lf 3482023)) (node (node (lf 120407194837147) (lf 9298275998224501112872) (lf 120407194837147) (lf 120407194837147)) (node (lf 2105505) (lf 111057922768929) (lf 2105505) (lf 2105505)) (lf 1990851) (lf 3293509)) (node (node (lf 11678318759) (lf 9298140897932261146678) (lf 11678318759) (lf 11678318759)) (node (lf 8043708269824413548682) (lf 111060070252556) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1990771) (lf 3187075))) (node (node (node (lf 9597722763) (lf 7600878292670588829712) (lf 9597722763) (lf 9597722763)) (node (lf 2007221) (lf 88519813185544) (lf 2007221) (lf 2007221)) (node (lf 1540282755513507910) (lf 13556596778) (lf 1540282755513507910) (lf 1540282755513507910)) (lf 140204578660539)) (node (node (lf 97316511015049) (lf 9298113862040845713436) (lf 97316511015049) (lf 97316511015049)) (node (lf 16980091067) (lf 141300398063658) (lf 16980091067) (lf 16980091067)) (lf 1826911) (lf 3408145)) (node (node (lf 10537361549) (lf 7527172396562072010796) (lf 10537361549) (lf 10537361549)) (node (lf 1630279) (lf 17248993398) (lf 1630279) (lf 1630279)) (lf 1621361843598065704) (lf 3457357)) (node (node (lf 15637815465) (lf 9150512904345811009594) (lf 15637815465) (lf 15637815465)) (node (lf 114912724082829) (lf 78072573739022) (lf 114912724082829) (lf 114912724082829)) (lf 68727329169461) (lf 3539327))) (node (node (node (lf 112709673787531) (lf 6346382606463792283672) (lf 112709673787531) (lf 112709673787531)) (node (lf 8120639543) (lf 1157533965281181708) (lf 8120639543) (lf 8120639543)) (node (lf 5973286937) (lf 111057922768946) (lf 5973286937) (lf 5973286937)) (lf 139105067245757)) (node (node (lf 14228553884) (lf 9150395795362336374814) (lf 14228553884) (lf 14228553884)) (node (lf 12819325111) (lf 409633) (lf 12819325111) (lf 12819325111)) (lf 17114587343) (lf 3162407)) (node (node (lf 12819095707) (lf 9297978767246163886132) (lf 12819095707) (lf 12819095707)) (node (lf 48933166948361) (lf 9076437670186895654920) (lf 48933166948361) (lf 48933166948361)) (lf 8255266859) (lf 3514795)) (node (node (lf 11879686285) (lf 7600977402648716738632) (lf 11879686285) (lf 11879686285)) (node (lf 12322848423588720590862) (lf 747682203357724698) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 9298276040562678857908) (lf 878300894926897196))) (node (node (node (lf 43433863553039) (lf 8855274908481676066840) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622809) (lf 9530515470) (lf 16711622809) (lf 16711622809)) (node (lf 12765696389844770185242) (lf 134153572876356) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 2105473)) (node (node (lf 1515673) (lf 9298140884738121613342) (lf 1515673) (lf 1515673)) (node (lf 401441) (lf 1157562556342026308) (lf 401441) (lf 401441)) (lf 1810641) (lf 3391797)) (node (node (lf 12148121769) (lf 9298113875234985246772) (lf 12148121769) (lf 12148121769)) (node (lf 128106595131529) (lf 134149546344456) (lf 128106595131529) (lf 128106595131529)) (lf 16174932143) (lf 3457393)) (node (node (lf 3288703017) (lf 9372026965513663807564) (lf 3288703017) (lf 3288703017)) (node (lf 7583965263) (lf 135250265948186) (lf 7583965263) (lf 7583965263)) (lf 1117028513516011702) (lf 5756068777307456864272)))) (node (node (node (node (lf 1188989885655154697) (lf 9297870661063897497616) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 7717969971) (lf 9372081016405773746266) (lf 7717969971) (lf 7717969971)) (node (lf 1531287651155116117) (lf 127550328553514) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 68727732068411)) (node (node (lf 1187857) (lf 9297969746852769595420) (lf 1187857) (lf 1187857)) (node (lf 4094124085) (lf 91270269976614) (lf 4094124085) (lf 4094124085)) (node (lf 6241755165) (lf 134155988795496) (lf 6241755165) (lf 6241755165)) (lf 3178761)) (node (node (lf 120407194820747) (lf 7822230229749414133804) (lf 120407194820747) (lf 120407194820747)) (node (lf 1663171) (lf 1157562556744679498) (lf 1663171) (lf 1663171)) (lf 1908965) (lf 3227975)) (node (node (lf 57727112241161) (lf 9372080996614564446262) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 134149814779916) (lf 1679437) (lf 1679437)) (lf 8255365235) (lf 3277179))) (node (node (node (lf 13624270987) (lf 8043618164838932889616) (lf 13624270987) (lf 13624270987)) (node (lf 65425170161703) (lf 909815644542287880) (lf 65425170161703) (lf 65425170161703)) (node (lf 14967038151) (lf 884778) (lf 14967038151) (lf 14967038151)) (lf 9298289549712696230074)) (node (node (lf 7674566190327676371080) (lf 9298140883638609985564) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12684992669) (lf 344097) (lf 12684992669) (lf 12684992669)) (lf 6376054863) (lf 3375385)) (node (node (lf 121506572230797) (lf 9298077842039919706156) (lf 121506572230797) (lf 121506572230797)) (node (lf 179226167328839) (lf 1157559260223012968) (lf 179226167328839) (lf 179226167328839)) (lf 132506789159081) (lf 3490133)) (node (node (lf 8560118009301034123400) (lf 9298113878533520130106) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912724033677) (lf 9076680867865308987406) (lf 114912724033677) (lf 114912724033677)) (lf 13724936101522781667380) (lf 878288798956634136))) (node (node (node (lf 95118293082253) (lf 7526974227183351070744) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825541145) (lf 1157552656979132428) (lf 3825541145) (lf 3825541145)) (node (lf 16711885015) (lf 16375513138) (lf 16711885015) (lf 16711885015)) (lf 2089087)) (node (node (lf 14429905055) (lf 9150404802561591132190) (lf 14429905055) (lf 14429905055)) (node (lf 12819292319) (lf 17247862834) (lf 12819292319) (lf 12819292319)) (lf 778273) (lf 3326247)) (node (node (lf 14966579343) (lf 7527172400960118521908) (lf 14966579343) (lf 14966579343)) (node (lf 99135754527527676485861384) (lf 909801896485928968) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16846250187) (lf 3228003)) (node (node (lf 26941189349415) (lf 9371864833728054919240) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027448463) (lf 891797393312727066) (lf 14027448463) (lf 14027448463)) (lf 66528440148023) (lf 1080971125033140276))) (node (node (node (lf 1216014783430770703) (lf 6346391615862070296604) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 34638576115755) (lf 1157559254183215118) (lf 34638576115755) (lf 34638576115755)) (node (lf 138003676356811) (lf 111063962566726) (lf 138003676356811) (lf 138003676356811)) (lf 1056881)) (node (node (lf 2080612379) (lf 9372080983420424912926) (lf 2080612379) (lf 2080612379)) (node (lf 1564849) (lf 13288128545) (lf 1564849) (lf 1564849)) (lf 2105561) (lf 3359031)) (node (node (lf 12081004712) (lf 9372080995515052818484) (lf 12081004712) (lf 12081004712)) (node (lf 8560262138234951729288) (lf 84671790792716) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 131957100495022) (lf 3178869)) (node (node (lf 7583703081) (lf 9150539936938691559502) (lf 7583703081) (lf 7583703081)) (node (lf 5436448785) (lf 909818389160345638) (lf 5436448785) (lf 5436448785)) (lf 66528440393833) (lf 6862873421732043227152)))) (node (node (node (node (lf 110511187435657) (lf 9297933711458680799248) (lf 110511187435657) (lf 110511187435657)) (node (lf 1387141674337476658) (lf 9372081032898448162936) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 14832804037) (lf 909834881834975274) (lf 14832804037) (lf 14832804037)) (lf 69827243696187)) (node (node (lf 26939175854089) (lf 8855274910680699322396) (lf 26939175854089) (lf 26939175854089)) (node (lf 4094074909) (lf 909818394999078950) (lf 4094074909) (lf 4094074909)) (node (lf 16980353243) (lf 16509747308) (lf 16980353243) (lf 16980353243)) (lf 3178765)) (node (node (lf 981886983818403978) (lf 9150404810258172526636) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 178125984563269) (lf 1319020) (lf 178125984563269) (lf 178125984563269)) (lf 1908841) (lf 3457353)) (node (node (lf 12416524455) (lf 9298059835337991585850) (lf 12416524455) (lf 12416524455)) (node (lf 42336231399437) (lf 84671925010446) (lf 42336231399437) (lf 42336231399437)) (lf 16846332147) (lf 3416479))) (node (node (node (lf 24740957921293) (lf 9371864802941729341456) (lf 24740957921293) (lf 24740957921293)) (node (lf 16577405111) (lf 1157559253780561928) (lf 16577405111) (lf 16577405111)) (node (lf 1777753) (lf 127550597431338) (lf 1777753) (lf 1777753)) (lf 68727732084797)) (node (node (lf 417819) (lf 9372080982320913285148) (lf 417819) (lf 417819)) (node (lf 4228341791) (lf 10805411882) (lf 4228341791) (lf 4228341791)) (lf 8523603999) (lf 3490073)) (node (node (lf 1302559) (lf 9298140892434703007788) (lf 1302559) (lf 1302559)) (node (lf 117661167575234) (lf 141303753916524) (lf 117661167575234) (lf 117661167575234)) (lf 1080992018976014504) (lf 3359067)) (node (node (lf 1342130966160048171) (lf 9298140900131284402234) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 990906280989769868) (lf 9076707889463073259534) (lf 990906280989769868) (lf 990906280989769868)) (lf 136905641074869) (lf 918841536568459288))) (node (node (node (lf 774704907479523466) (lf 6346391613663047041048) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12416639145) (lf 1157562552583929868) (lf 12416639145) (lf 12416639145)) (node (lf 14564368537) (lf 1108019656671526962) (lf 14564368537) (lf 14564368537)) (lf 14093889002893308837950)) (node (node (lf 14362787992) (lf 8855274911780210950174) (lf 14362787992) (lf 14362787992)) (node (lf 17114325151) (lf 13153894433) (lf 17114325151) (lf 17114325151)) (lf 729121) (lf 3162411)) (node (node (lf 270367) (lf 9150503893848021368884) (lf 270367) (lf 270367)) (node (lf 110514274869385) (lf 1098953083654127624) (lf 110514274869385) (lf 110514274869385)) (lf 62129722466349) (lf 3178857)) (node (node (lf 11879702671) (lf 9372026963314640552008) (lf 11879702671) (lf 11879702671)) (node (lf 13893197967) (lf 9076680874462378754074) (lf 13893197967) (lf 13893197967)) (lf 13798705064518622036022) (lf 981891933633462330))) (node (node (node (lf 96217938927759) (lf 8043492070646436053020) (lf 96217938927759) (lf 96217938927759)) (node (lf 67623924949019) (lf 141297579278362) (lf 67623924949019) (lf 67623924949019)) (node (lf 999920078253801626) (lf 13288439878) (lf 999920078253801626) (lf 999920078253801626)) (lf 2105585)) (node (node (lf 6107144219) (lf 9371783751342576058408) (lf 6107144219) (lf 6107144219)) (node (lf 1548465) (lf 1157552660871446598) (lf 1548465) (lf 1548465)) (lf 9445732885817342951584) (lf 3408193)) (node (node (lf 15302295724) (lf 9150503894947532996662) (lf 15302295724) (lf 15302295724)) (node (lf 50033081294923) (lf 9395585036) (lf 50033081294923) (lf 50033081294923)) (lf 62129722695729) (lf 3342711)) (node (node (lf 11879702673) (lf 9150666041026793046100) (lf 11879702673) (lf 11879702673)) (node (lf 14027448525) (lf 107763280150566) (lf 14027448525) (lf 14027448525)) (lf 113643749955257345633878072) (lf 7600761199080276983824))))) (node (node (node (node (node (lf 1589386) (lf 6715326490739862650896) (lf 1589386) (lf 1589386)) (node (lf 11879653521) (lf 9298276023513268551766) (lf 11879653521) (lf 11879653521)) (node (lf 16174948557) (lf 134151559610406) (lf 16174948557) (lf 16174948557)) (lf 9445854497302006923448)) (node (node (lf 113811198697611) (lf 6862963500321660567580) (lf 113811198697611) (lf 113811198697611)) (node (lf 104466222637210) (lf 1157536165243994138) (lf 104466222637210) (lf 104466222637210)) (node (lf 6241869901) (lf 13556875338) (lf 6241869901) (lf 6241869901)) (lf 3350935)) (node (node (lf 6107389979) (lf 9371927866530652176424) (lf 6107389979) (lf 6107389979)) (node (lf 2105529) (lf 13557309514) (lf 2105529) (lf 2105529)) (lf 1876163) (lf 3178821)) (node (node (lf 161631833538599) (lf 9298086854736732602422) (lf 161631833538599) (lf 161631833538599)) (node (lf 113813212455051) (lf 107761535320076) (lf 113813212455051) (lf 113813212455051)) (lf 16175145137) (lf 3473785))) (node (node (node (lf 109962438246537) (lf 8855247882485865283600) (lf 109962438246537) (lf 109962438246537)) (node (lf 16443187381) (lf 137449759055994) (lf 16443187381) (lf 16443187381)) (node (lf 65426915254343) (lf 13288128554) (lf 65426915254343) (lf 65426915254343)) (lf 140204713140443)) (node (node (lf 79724190736521) (lf 9298077833243826683932) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685107381) (lf 1157559255793827878) (lf 12685107381) (lf 12685107381)) (node (lf 16980353229) (lf 1099005860212736104) (lf 16980353229) (lf 16980353229)) (lf 3244303)) (node (node (lf 10478164998020239958042) (lf 9150422824656682041388) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1026932878649893058) (lf 16509747233) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1621361844068098120) (lf 3244363)) (node (node (lf 101716168335497) (lf 9298077849736501100602) (lf 101716168335497) (lf 101716168335497)) (node (lf 59929625468941) (lf 78072573673486) (lf 59929625468941) (lf 59929625468941)) (lf 68727597867093) (lf 3359103))) (node (node (node (lf 1207006484530167821) (lf 9298275985030361579536) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 3825655861) (lf 882794047046451212) (lf 3825655861) (lf 3825655861)) (node (lf 8120901717) (lf 13288128562) (lf 8120901717) (lf 8120901717)) (lf 114852675792889672121417788)) (node (node (lf 12080873624) (lf 7527082316872943042590) (lf 12080873624) (lf 12080873624)) (node (lf 4228243487) (lf 141300532297778) (lf 4228243487) (lf 4228243487)) (lf 14967038159) (lf 3490077)) (node (node (lf 86441664369572614550798350) (lf 8855274920576303972398) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 40136939708425) (lf 76974940848136) (lf 40136939708425) (lf 40136939708425)) (lf 7315742795) (lf 3440993)) (node (node (lf 59927477723179) (lf 9298276008120105762874) (lf 59927477723179) (lf 59927477723179)) (node (lf 43435743043599) (lf 137448483930126) (lf 43435743043599) (lf 43435743043599)) (lf 9298276040563618382004) (lf 878301993364799516))) (node (node (node (lf 1171471) (lf 7600842268271616311320) (lf 1171471) (lf 1171471)) (node (lf 16711622837) (lf 909815644944941070) (lf 16711622837) (lf 16711622837)) (node (lf 67626206978075) (lf 909834884116725828) (lf 67626206978075) (lf 67626206978075)) (lf 17114783967)) (node (node (lf 10330573028833030774792) (lf 8043708244528061857822) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 499745) (lf 141300398391364) (lf 499745) (lf 499745)) (lf 2105567) (lf 3391789)) (node (node (lf 1319069) (lf 9150512901047276126260) (lf 1319069) (lf 1319069)) (node (lf 114912455598217) (lf 9076707886164538376200) (lf 114912455598217) (lf 114912455598217)) (lf 13429788191944845393964) (lf 3244397)) (node (node (lf 1450033) (lf 9298140910026889052236) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 127553684439066) (lf 1712209) (lf 1712209)) (lf 140204310192311) (lf 981897981551394894)))) (node (node (node (node (lf 40134926016521) (lf 7822131135164449013776) (lf 40134926016521) (lf 40134926016521)) (node (lf 3691421747) (lf 9372026973210245202010) (lf 3691421747) (lf 3691421747)) (node (lf 16174948497) (lf 108856349179946) (lf 16174948497) (lf 16174948497)) (lf 69827377979483)) (node (node (lf 927837190414786698) (lf 6715398554930970476572) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 137451571470490) (lf 141297579819034) (lf 137451571470490) (lf 137451571470490)) (node (lf 8389369941) (lf 1107996566927278154) (lf 8389369941) (lf 8389369941)) (lf 3514795)) (node (node (lf 102814874558603) (lf 9372080988917983051816) (lf 102814874558603) (lf 102814874558603)) (node (lf 9445588753034933305504) (lf 141300801044554) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 133056612303042) (lf 3342661)) (node (node (lf 12215189671) (lf 9150666024534118629430) (lf 12215189671) (lf 12215189671)) (node (lf 8634004080183119200394) (lf 909804097791148044) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7986913395) (lf 3195259))) (node (node (node (lf 10403029131) (lf 9150404794865009737744) (lf 10403029131) (lf 10403029131)) (node (lf 1499191) (lf 141296371384328) (lf 1499191) (lf 1499191)) (node (lf 1540295950055702615) (lf 1044946171204288554) (lf 1540295950055702615) (lf 1540295950055702615)) (lf 9372081034555501134042)) (node (node (lf 114908697059465) (lf 8043744272225569259548) (lf 114908697059465) (lf 114908697059465)) (node (lf 12685058221) (lf 108862456250410) (lf 12685058221) (lf 12685058221)) (lf 6376087639) (lf 3440913)) (node (node (lf 12684861595) (lf 7600977387255553949740) (lf 12684861595) (lf 12684861595)) (node (lf 47834058006599) (lf 16778535034) (lf 47834058006599) (lf 47834058006599)) (lf 132506789388489) (lf 3359055)) (node (node (lf 12416524425) (lf 8043735281518988918842) (lf 12416524425) (lf 12416524425)) (node (lf 121509793849541) (lf 1098956382189010958) (lf 121509793849541) (lf 121509793849541)) (lf 13724936103172250681428) (lf 878285499884830736))) (node (node (node (lf 95118293049483) (lf 6420169582758764707864) (lf 95118293049483) (lf 95118293049483)) (node (lf 3825639465) (lf 1157536164304470028) (lf 3825639465) (lf 3825639465)) (node (lf 8120901657) (lf 1126010965704917042) (lf 8120901657) (lf 8120901657)) (lf 1153060609606975676)) (node (node (lf 12282224793) (lf 9297969747952281223198) (lf 12282224793) (lf 12282224793)) (node (lf 12819325103) (lf 1318962) (lf 12819325103) (lf 12819325103)) (lf 14966972575) (lf 3211559)) (node (node (lf 105014032031887) (lf 8043618184630142189620) (lf 105014032031887) (lf 105014032031887)) (node (lf 57729259970569) (lf 84671522357256) (lf 57729259970569) (lf 57729259970569)) (lf 7181262891) (lf 3539297)) (node (node (lf 12684992653) (lf 8855355999663247949896) (lf 12684992653) (lf 12684992653)) (node (lf 114912858300615) (lf 91269800181786) (lf 114912858300615) (lf 114912858300615)) (lf 2023543) (lf 981891932828155950))) (node (node (node (lf 43433863667727) (lf 9371864807339775852568) (lf 43433863667727) (lf 43433863667727)) (node (lf 1531963) (lf 17248141326) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357895706) (lf 135253084520516) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1056895)) (node (node (lf 1777817) (lf 9371927861033094037534) (lf 1777817) (lf 1777817)) (node (lf 96718788214909369626001440) (lf 909835981346619425) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 2105565) (lf 3424565)) (node (node (lf 15369347241) (lf 9150666023434607001652) (lf 15369347241) (lf 15369347241)) (node (lf 8560262142083443769540) (lf 135249057988616) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 17114456239) (lf 3482023)) (node (node (lf 3288702993) (lf 9298276018015710412876) (lf 3288702993) (lf 3288702993)) (node (lf 5436465169) (lf 137449289236506) (lf 5436465169) (lf 5436465169)) (lf 1144050661371592886) (lf 5829855753602429288464)))) (node (node (node (node (lf 1188989886728896521) (lf 6715389541134645952528) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 7718002739) (lf 9298276037806919712880) (lf 7718002739) (lf 7718002739)) (node (lf 12544308438262711230532) (lf 7248166954) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 68727732002875)) (node (node (lf 9346855575561) (lf 7527109337371195686940) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094124077) (lf 141298384584742) (lf 4094124077) (lf 4094124077)) (node (lf 8389369885) (lf 135255500439656) (lf 8389369885) (lf 8389369885)) (lf 3211529)) (node (node (lf 837756402579759242) (lf 9150395803058917769260) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1613893) (lf 15570108449) (lf 1613893) (lf 1613893)) (lf 16443547845) (lf 3260743)) (node (node (lf 10920724719606218145800) (lf 7527172404258653405242) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 59928820162635) (lf 135249326424076) (lf 59928820162635) (lf 59928820162635)) (lf 7986896947) (lf 3342715))) (node (node (node (lf 13624369291) (lf 8855274904083629555728) (lf 13624369291) (lf 13624369291)) (node (lf 11437260579666835947558) (lf 10805641224) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 16577716439) (lf 16375513130) (lf 16577716439) (lf 16577716439)) (lf 9372076526007534436538)) (node (node (lf 7674638256168252850316) (lf 9371927859933582409756) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16980091053) (lf 1318954) (lf 16980091053) (lf 16980091053)) (lf 6376054815) (lf 3408153)) (node (node (lf 12684861581) (lf 9371864818334892130348) (lf 12684861581) (lf 12684861581)) (node (lf 118211393167559) (lf 1157560359734657128) (lf 118211393167559) (lf 118211393167559)) (lf 136904835670185) (lf 3359063)) (node (node (lf 32438747504683) (lf 8855401027962940342330) (lf 32438747504683) (lf 32438747504683)) (node (lf 121509793800333) (lf 108861181181966) (lf 121509793800333) (lf 121509793800333)) (lf 134706483601589) (lf 878296495538143256))) (node (node (node (lf 112710479126669) (lf 7600761203478323494936) (lf 112710479126669) (lf 112710479126669)) (node (lf 8120639529) (lf 141296640294924) (lf 8120639529) (lf 8120639529)) (node (lf 14564384921) (lf 16509747250) (lf 14564384921) (lf 14564384921)) (lf 69827243728959)) (node (node (lf 12215107736) (lf 9297978755151535980574) (lf 12215107736) (lf 12215107736)) (node (lf 17114325175) (lf 141303619682354) (lf 17114325175) (lf 17114325175)) (lf 761937) (lf 3424553)) (node (node (lf 122608365592719) (lf 8855337974269622157364) (lf 122608365592719) (lf 122608365592719)) (node (lf 114912455614661) (lf 9127149576) (lf 114912455614661) (lf 114912455614661)) (lf 68727060930667) (lf 3260771)) (node (node (lf 34637770743847) (lf 9298140907827865796680) (lf 34637770743847) (lf 34637770743847)) (node (lf 122609439695047) (lf 10335174682) (lf 122609439695047) (lf 122609439695047)) (lf 69826975031351) (lf 1135014320561684532))) (node (node (node (lf 87420906365067) (lf 6420178592157042720796) (lf 87420906365067) (lf 87420906365067)) (node (lf 67624193450011) (lf 1157560353694859278) (lf 67624193450011) (lf 67624193450011)) (node (lf 138003676356763) (lf 909835983628353606) (lf 138003676356763) (lf 138003676356763)) (lf 2105599)) (node (node (lf 32437673631771) (lf 8043618178033072422952) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564833) (lf 13288874054) (lf 1564833) (lf 1564833)) (lf 1777825) (lf 3424567)) (node (node (lf 125356406571176) (lf 8043618185729653817398) (lf 125356406571176) (lf 125356406571176)) (node (lf 8560262142083443769480) (lf 9002704739286475030540) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 139654084542638) (lf 3211639)) (node (node (lf 7583703057) (lf 9298113889528636407886) (lf 7583703057) (lf 7583703057)) (node (lf 7583965257) (lf 11140415526) (lf 7583965257) (lf 7583965257)) (lf 66528306077753) (lf 7600743184681767469072)))) (node (node (node (node (lf 110512261177481) (lf 9371720687753653223440) (lf 110512261177481) (lf 110512261177481)) (node (lf 11363716799950966136882) (lf 141300398063649) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16443482325) (lf 13153894442) (lf 16443482325) (lf 16443482325)) (lf 69827243630651)) (node (node (lf 44531361898505) (lf 9150422815860589019164) (lf 44531361898505) (lf 44531361898505)) (node (lf 8389107765) (lf 11141390374) (lf 8389107765) (lf 8389107765)) (node (lf 14832853149) (lf 16778215532) (lf 14832853149) (lf 14832853149)) (lf 3244301)) (node (node (lf 981886983952621706) (lf 9371765739143089799212) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 178126521434181) (lf 2105452) (lf 178126521434181) (lf 178126521434181)) (lf 66528037642313) (lf 3490121)) (node (node (lf 11342766217) (lf 9371846811632964010042) (lf 11342766217) (lf 11342766217)) (node (lf 59929625469003) (lf 91268994875406) (lf 59929625469003) (lf 59929625469003)) (lf 16846348531) (lf 3441021))) (node (node (node (lf 42333143965709) (lf 9150539902853831098384) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819292327) (lf 693631310643806220) (lf 12819292327) (lf 12819292327)) (node (lf 5973401685) (lf 909834881834975282) (lf 5973401685) (lf 5973401685)) (lf 68727732019293)) (node (node (lf 12147990681) (lf 6641602572536254922782) (lf 12147990681) (lf 12147990681)) (node (lf 8523341883) (lf 17247862826) (lf 8523341883) (lf 8523341883)) (lf 14967070935) (lf 3522841)) (node (node (lf 34636696870927) (lf 9372026947921477763116) (lf 34636696870927) (lf 34636696870927)) (node (lf 117661570228418) (lf 137447141638177) (lf 117661570228418) (lf 117661570228418)) (lf 1117020815994978472) (lf 3391835)) (node (node (lf 1342130966965354539) (lf 9371927876426256826426) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 990906280989720716) (lf 127552879132686) (lf 990906280989720716) (lf 990906280989720716)) (lf 139104664330421) (lf 927848735823216664))) (node (node (node (lf 918820095555379338) (lf 6420178589958019465240) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12416639129) (lf 725164211931660302) (lf 12416639129) (lf 12416639129)) (node (lf 16711885001) (lf 1126034055449444402) (lf 16711885001) (lf 16711885001)) (lf 17114816759)) (node (node (lf 14362787998) (lf 9150422816960100646942) (lf 14362787998) (lf 14362787998)) (node (lf 516157) (lf 13154656324) (lf 516157) (lf 516157)) (lf 106390194915959185433296928) (lf 3195179)) (node (node (lf 270365) (lf 9298077846437966217268) (lf 270365) (lf 270365)) (node (lf 128107132035271) (lf 107761266884616) (lf 128107132035271) (lf 128107132035271)) (lf 68726792233005) (lf 3211625)) (node (node (lf 12819226791) (lf 9372081006510169096264) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 108861986488346) (lf 14966972615) (lf 14966972615)) (lf 13798732086116386258998) (lf 1080971125435793466))) (node (node (node (lf 113810124972175) (lf 9297870667660967264284) (lf 113810124972175) (lf 113810124972175)) (node (lf 67623924883483) (lf 1157532866709061658) (lf 67623924883483) (lf 67623924883483)) (node (lf 1126021967399051418) (lf 134153707094086) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 3187075)) (node (node (lf 50031738724379) (lf 7527172394363048755240) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548449) (lf 1157559257941311558) (lf 1548449) (lf 1548449)) (lf 942187) (lf 3440961)) (node (node (lf 1368103) (lf 9298077847537477845046) (lf 1368103) (lf 1368103)) (node (lf 1486246156383649867) (lf 882782497342373900) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 13577380161132188794928) (lf 3375481)) (node (node (lf 16174686383) (lf 9298239993616737894484) (lf 16174686383) (lf 16174686383)) (node (lf 14027448521) (lf 108862791794726) (lf 14027448521) (lf 14027448521)) (lf 136905775554793) (lf 8043483056850111528976))))) (node (node (node (node (node (lf 1122313) (lf 6862900443329807499280) (lf 1122313) (lf 1122313)) (node (lf 16174686377) (lf 9372081014206750490710) (lf 16174686377) (lf 16174686377)) (node (lf 14027432081) (lf 135251071254566) (lf 14027432081) (lf 14027432081)) (lf 9445854496202495295672)) (node (node (lf 113811198828687) (lf 7527046286976412385308) (lf 113811198828687) (lf 113811198828687)) (node (lf 137451705696443) (lf 10805788698) (lf 137451705696443) (lf 137451705696443)) (node (lf 8389369947) (lf 134153975529546) (lf 8389369947) (lf 8389369947)) (lf 3416479)) (node (node (lf 87421711769739) (lf 9298239969427482083368) (lf 87421711769739) (lf 87421711769739)) (node (lf 1450145) (lf 17248632906) (lf 1450145) (lf 1450145)) (lf 1990891) (lf 3195205)) (node (node (lf 100617059377319) (lf 9150539923744552026166) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410416439435) (lf 882782500026875916) (lf 120410416439435) (lf 120410416439435)) (lf 16174948529) (lf 3506553))) (node (node (node (lf 109962438312073) (lf 9150395787665754980368) (lf 109962438312073) (lf 109962438312073)) (node (lf 1548469) (lf 725156514947497992) (lf 1548469) (lf 1548469)) (node (lf 65427317907527) (lf 108858899480618) (lf 65427317907527) (lf 65427317907527)) (lf 140204578857179)) (node (node (lf 97316511015053) (lf 9371864809538799108124) (lf 97316511015053) (lf 97316511015053)) (node (lf 12685107373) (lf 1157560355305472038) (lf 12685107373) (lf 12685107373)) (node (lf 14832738461) (lf 9224480056511715786868) (lf 14832738461) (lf 14832738461)) (lf 3293455)) (node (node (lf 85837127663781805736280076) (lf 9297996777246626889772) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1026937276696404162) (lf 16510099574) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1621361844068098088) (lf 3293515)) (node (node (lf 128104447402121) (lf 8043708259921224646714) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114897932) (lf 909805195020877838) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 68727597867061) (lf 3383707))) (node (node (node (lf 86321394720907) (lf 9372080975723843518480) (lf 86321394720907) (lf 86321394720907)) (node (lf 3825655849) (lf 1157532865769537548) (lf 3825655849) (lf 3825655849)) (node (lf 5973385241) (lf 1126008766681628722) (lf 5973385241) (lf 5973385241)) (lf 114852675792886373586534460)) (node (node (lf 14228357272) (lf 7822230222052832739358) (lf 14228357272) (lf 14228357272)) (node (lf 8523341871) (lf 111055640870945) (lf 8523341871) (lf 8523341871)) (lf 17114587351) (lf 3359007)) (node (node (lf 10551960982613844549646) (lf 9298077843139431333934) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 57729259986953) (lf 639585917232857096) (lf 57729259986953) (lf 57729259986953)) (lf 7315742763) (lf 3473761)) (node (node (lf 59926403964941) (lf 9372062984415078187066) (lf 59926403964941) (lf 59926403964941)) (node (lf 12322848423588720623686) (lf 9076842997451894620174) (lf 12322848423588720623686) (lf 12322848423588720623686)) (lf 9150688575524852891828) (lf 878304192388087836))) (node (node (node (lf 25840603766799) (lf 9297969744653746339864) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416524441) (lf 9529729038) (lf 12416524441) (lf 12416524441)) (node (lf 67626341195803) (lf 127556503011396) (lf 67626341195803) (lf 67626341195803)) (lf 17114783935)) (node (node (lf 10330573028833030774792) (lf 8855419026968287068190) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 466993) (lf 1157559257807093828) (lf 466993) (lf 466993)) (lf 1826977) (lf 3277107)) (node (node (lf 1319065) (lf 9298086853637220974644) (lf 1319065) (lf 1319065)) (node (lf 128107668906181) (lf 127552476479496) (lf 128107668906181) (lf 128107668906181)) (lf 17114734799) (lf 3285391)) (node (node (lf 3288719405) (lf 9150666036628746534988) (lf 3288719405) (lf 3288719405)) (node (lf 5436465229) (lf 10335649818) (lf 5436465229) (lf 5436465229)) (lf 1144050661371822294) (lf 1144046259834699888)))) (node (node (node (node (lf 40134926082057) (lf 8043492064049366286352) (lf 40134926082057) (lf 40134926082057)) (node (lf 3959857203) (lf 9298276025712291807322) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 111055640870954) (lf 1744981) (lf 1744981)) (lf 69827377979451)) (node (node (lf 927837191354318991) (lf 6862972507520915324956) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 137451705688218) (lf 1157559254988521498) (lf 137451705688218) (lf 137451705688218)) (node (lf 6241820701) (lf 1126010965705195594) (lf 6241820701) (lf 6241820701)) (lf 3547567)) (node (node (lf 120407060603019) (lf 7527082324569524437036) (lf 120407060603019) (lf 120407060603019)) (node (lf 1614019) (lf 1157559258209747018) (lf 1614019) (lf 1614019)) (lf 16443580645) (lf 3162439)) (node (node (lf 12215238823) (lf 9372026953419035902006) (lf 12215238823) (lf 12215238823)) (node (lf 8634058123378647646346) (lf 127552744914956) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 8255348851) (lf 3219847))) (node (node (node (lf 13624254603) (lf 7527109330774125920272) (lf 13624254603) (lf 13624254603)) (node (lf 65424767508519) (lf 1157532865501102088) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564384967) (lf 111057922768938) (lf 14564384967) (lf 14564384967)) (lf 9372081034555501134010)) (node (node (lf 97316510998665) (lf 8855419025868775440412) (lf 97316510998665) (lf 97316510998665)) (node (lf 12685058205) (lf 141300532297770) (lf 12685058205) (lf 12685058205)) (lf 6376087631) (lf 3457297)) (node (node (lf 14832345243) (lf 8043699245025388494892) (lf 14832345243) (lf 14832345243)) (node (lf 179225630408775) (lf 17249026170) (lf 179225630408775) (lf 179225630408775)) (lf 128108474212521) (lf 3391829)) (node (node (lf 15637881001) (lf 8855392020763685584954) (lf 15637881001) (lf 15637881001)) (node (lf 112713566560397) (lf 7305793436785970806798) (lf 112713566560397) (lf 112713566560397)) (lf 13724936103172250681396) (lf 981891930814890000))) (node (node (node (lf 112710479093899) (lf 6862891440528599253016) (lf 112710479093899) (lf 112710479093899)) (node (lf 3825639449) (lf 10805673996) (lf 3825639449) (lf 3825639449)) (node (lf 14564384981) (lf 15570108466) (lf 14564384981) (lf 14564384981)) (lf 1153060609606779068)) (node (node (lf 14429708441) (lf 7527091324072197799966) (lf 14429708441) (lf 14429708441)) (node (lf 12819325087) (lf 2105394) (lf 12819325087) (lf 12819325087)) (lf 17114587295) (lf 3227943)) (node (node (lf 122606218076303) (lf 8855274923874838855732) (lf 122606218076303) (lf 122606218076303)) (node (lf 99135164195684672269221896) (lf 91268592222216) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 2056427) (lf 3162467)) (node (node (lf 103365905588364) (lf 9150503904843137646664) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027448523) (lf 891797393312661530) (lf 14027448523) (lf 14027448523)) (lf 69827109511255) (lf 927848737702264884))) (node (node (node (lf 1215997190170869775) (lf 9372026936926361485336) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 33539064487979) (lf 1157552657113350158) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003542139083) (lf 137452107808836) (lf 138003542139083) (lf 138003542139083)) (lf 1056893)) (node (node (lf 14563877001) (lf 9298239963929923944478) (lf 14563877001) (lf 14563877001)) (node (lf 1564861) (lf 909835987185123398) (lf 1564861) (lf 1564861)) (lf 1810593) (lf 3473717)) (node (node (lf 15369412777) (lf 9372026952319524274228) (lf 15369412777) (lf 15369412777)) (node (lf 7969930299079227113608) (lf 639588116256112652) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 139654084772046) (lf 3506545)) (node (node (lf 7583703085) (lf 9372062994310682837068) (lf 7583703085) (lf 7583703085)) (node (lf 5436448841) (lf 9076843004048964386842) (lf 5436448841) (lf 5436448841)) (lf 1144050111280234678) (lf 6346364587667236257808)))) (node (node (node (node (lf 1188989886728962057) (lf 6862963493724590800912) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11289920815357227335731) (lf 9372063014101892137072) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 14564368581) (lf 134148203626538) (lf 14564368581) (lf 14564368581)) (lf 68727731871803)) (node (node (lf 26939175854093) (lf 7600896313666168111132) (lf 26939175854093) (lf 26939175854093)) (node (lf 4094124061) (lf 1157532867514368038) (lf 4094124061) (lf 4094124061)) (node (lf 14832853205) (lf 137454523727976) (lf 14832853205) (lf 14832853205)) (lf 3293449)) (node (node (lf 981871590655615114) (lf 9297969755648862617644) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 46734412161093) (lf 15570575464) (lf 46734412161093) (lf 46734412161093)) (lf 2007269) (lf 3293511)) (node (node (lf 10920940896786848227336) (lf 8043681238323460374586) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 51132458688581) (lf 137448349712396) (lf 51132458688581) (lf 51132458688581)) (lf 8255332403) (lf 3375485))) (node (node (node (lf 909811796654784651) (lf 9150422809263519252496) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 11437512784544570728498) (lf 17248092168) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 16577650887) (lf 16509747242) (lf 16577650887) (lf 16577650887)) (lf 2072701)) (node (node (lf 7674638256168252850312) (lf 9298239962830412316700) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16980091037) (lf 2105386) (lf 16980091037) (lf 16980091037)) (lf 8523604047) (lf 3424537)) (node (node (lf 14832607389) (lf 9150539918246993887276) (lf 14832607389) (lf 14832607389)) (node (lf 963883583378350274) (lf 1157562558757945448) (lf 963883583378350274) (lf 963883583378350274)) (lf 1117024664621449416) (lf 3408215)) (node (node (lf 1342104577880981547) (lf 8855419042361449857082) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 990906280989769924) (lf 111060204470286) (lf 990906280989769924) (lf 990906280989769924)) (lf 139104933028053) (lf 878297595049787416))) (node (node (node (lf 112711552868493) (lf 7895909108658213191704) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120639513) (lf 1157559254048997388) (lf 8120639513) (lf 8120639513)) (node (lf 14564368585) (lf 16778215474) (lf 14564368585) (lf 14564368585)) (lf 115457138711704186634616894)) (node (node (lf 14362591384) (lf 7600896314765679738910) (lf 14362591384) (lf 14362591384)) (node (lf 12819226783) (lf 1157533969039278148) (lf 12819226783) (lf 12819226783)) (lf 761889) (lf 3457321)) (node (node (lf 8191210140627843104910) (lf 7822338320538517733428) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 119310502125765) (lf 1107960283043020808) (lf 119310502125765) (lf 119310502125765)) (lf 68727060930637) (lf 3309923)) (node (node (lf 25841409253391) (lf 9371927884122838220872) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893198023) (lf 7305793443383040573466) (lf 13893198023) (lf 13893198023)) (lf 13798732086666477846614) (lf 1135014320695902262))) (node (node (node (lf 96216999387275) (lf 6862900449926877265948) (lf 96216999387275) (lf 96216999387275)) (node (lf 32439015923739) (lf 1157562552718147598) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003407790235) (lf 9224281872839343685702) (lf 138003407790235) (lf 138003407790235)) (lf 2105597)) (node (node (lf 50029859676187) (lf 8855274917277769089064) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105535) (lf 13288611910) (lf 2105535) (lf 2105535)) (lf 2105553) (lf 3359035)) (node (node (lf 15302230184) (lf 8855274924974350483510) (lf 15302230184) (lf 15302230184)) (node (lf 8560262142083443753096) (lf 91268860657676) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 139653681889454) (lf 3252619)) (node (node (lf 11879702701) (lf 9298276019115222040654) (lf 11879702701) (lf 11879702701)) (node (lf 5436416017) (lf 91266713206822) (lf 5436416017) (lf 5436416017)) (lf 113643749955258445950812216) (lf 6420169578360718196752)))) (node (node (node (node (lf 110512261243017) (lf 7600842263873569800208) (lf 110512261243017) (lf 110512261243017)) (node (lf 1387172460931514421) (lf 141300800765985) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 16443416773) (lf 107759387836458) (lf 16443416773) (lf 16443416773)) (lf 69827243499579)) (node (node (lf 82209907429036952849072140) (lf 9297996768450533867548) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094009373) (lf 17248337958) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 135256305746036) (lf 14832804045) (lf 14832804045)) (lf 3293453)) (node (node (lf 1286173) (lf 7527109346167288709164) (lf 1286173) (lf 1286173)) (node (lf 178126521466949) (lf 16375513121) (lf 178126521466949) (lf 178126521466949)) (lf 66528037642281) (lf 3539273)) (node (node (lf 15637749927) (lf 8043699252721969889338) (lf 15637749927) (lf 15637749927)) (node (lf 59928551710733) (lf 78068681359374) (lf 59928551710733) (lf 59928551710733)) (lf 137455464251635) (lf 3473789))) (node (node (node (lf 42334217707533) (lf 9298113855443775946768) (lf 42334217707533) (lf 42334217707533)) (node (lf 16577454263) (lf 1157509776025010188) (lf 16577454263) (lf 16577454263)) (node (lf 8120901719) (lf 13153894450) (lf 8120901719) (lf 8120901719)) (lf 68727732019261)) (node (node (lf 14295474329) (lf 6862963501421172195358) (lf 14295474329) (lf 14295474329)) (node (lf 4228309039) (lf 141303619682346) (lf 4228309039) (lf 4228309039)) (lf 14967070927) (lf 3391773)) (node (node (lf 52231030431771) (lf 9298276000423524368428) (lf 52231030431771) (lf 52231030431771)) (node (lf 1646665) (lf 141304022384748) (lf 1646665) (lf 1646665)) (lf 1117024664621220008) (lf 3318163)) (node (node (lf 1342130966965370923) (lf 9150666026733141884986) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1695823) (lf 9530343438) (lf 1695823) (lf 1695823)) (lf 134705544077493) (lf 981891931351760920))) (node (node (node (lf 918828891648401546) (lf 6862900447727854010392) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16711622839) (lf 88520215838734) (lf 16711622839) (lf 16711622839)) (node (lf 14564270233) (lf 1126035154961088562) (lf 14564270233) (lf 14564270233)) (lf 17114816735)) (node (node (lf 1253401) (lf 9297996769550045495326) (lf 1253401) (lf 1253401)) (node (lf 516153) (lf 13154394180) (lf 516153) (lf 516153)) (lf 1827037) (lf 3244331)) (node (node (lf 270361) (lf 9371864822732938641460) (lf 270361) (lf 270361)) (node (lf 114912455614601) (lf 108860778528776) (lf 114912455614601) (lf 114912455614601)) (lf 13429788193594314408012) (lf 3309929)) (node (node (lf 11745419407) (lf 9298113888429124780108) (lf 11745419407) (lf 11745419407)) (node (lf 13893165199) (lf 891797395863027738) (lf 13893165199) (lf 13893165199)) (lf 140204444672215) (lf 1135014320964337722))) (node (node (node (lf 113811198713999) (lf 9371657643955939688476) (lf 113811198713999) (lf 113811198713999)) (node (lf 94905178124558541550665754) (lf 891801247240732698) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029609626) (lf 135253218738246) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3219847)) (node (node (lf 3959676955) (lf 9298077839840896450600) (lf 3959676955) (lf 3959676955)) (node (lf 2105533) (lf 1157560357452955718) (lf 2105533) (lf 2105533)) (lf 23757471850) (lf 3506497)) (node (node (lf 30239724216359) (lf 9371864823832450269238) (lf 30239724216359) (lf 30239724216359)) (node (lf 1486246157188956235) (lf 9395650572) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 13577380161131920359472) (lf 3408249)) (node (node (lf 11879686313) (lf 9372026969911710318676) (lf 11879686313) (lf 11879686313)) (node (lf 16174948559) (lf 111061815083046) (lf 16174948559) (lf 16174948559)) (lf 136905775554745) (lf 9371648630159615164432))))) (node (node (node (node (node (lf 22541666230281) (lf 7526983229984559317008) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174686353) (lf 9150666044325327929434) (lf 16174686353) (lf 16174686353)) (node (lf 16174948553) (lf 137450094542886) (lf 16174948553) (lf 16174948553)) (lf 2056315)) (node (node (lf 783713206245908618) (lf 9297933718055750565916) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1126004373065261210) (lf 17248239642) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241869853) (lf 135253487173706) (lf 6241869853) (lf 6241869853)) (lf 3449251)) (node (node (lf 102815008792731) (lf 9372026945722454507560) (lf 102815008792731) (lf 102815008792731)) (node (lf 2105521) (lf 1157552661139882058) (lf 2105521) (lf 2105521)) (lf 1925315) (lf 3227973)) (node (node (lf 100067236446375) (lf 9298113876334496874550) (lf 100067236446375) (lf 100067236446375)) (node (lf 8634058124478226456770) (lf 108861046964236) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 1153054011328954544) (lf 3539321))) (node (node (node (lf 900812294652559497) (lf 9297969740255699828752) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16443220149) (lf 1157502079175065608) (lf 16443220149) (lf 16443220149)) (node (lf 12618104422856315822150) (lf 1126008766681628714) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 140204578791643)) (node (node (lf 114908697059469) (lf 8043708243428550230044) (lf 114908697059469) (lf 114908697059469)) (node (lf 12685107357) (lf 1157562554328760358) (lf 12685107357) (lf 12685107357)) (lf 16980353181) (lf 3375377)) (node (node (lf 10478164998020239958028) (lf 9371783753541599313964) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1026937276964839618) (lf 16509837430) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1621357445551554600) (lf 3342667)) (node (node (lf 11879653513) (lf 8855364999165921312826) (lf 11879653513) (lf 11879653513)) (node (lf 114912724082885) (lf 9529868302) (lf 114912724082885) (lf 114912724082885)) (lf 66528305913909) (lf 3506559))) (node (node (node (lf 95117487743115) (lf 5829873772398985314328) (lf 95117487743115) (lf 95117487743115)) (node (lf 3825655833) (lf 891801246301208588) (lf 3825655833) (lf 3825655833)) (node (lf 8120901705) (lf 13556596786) (lf 8120901705) (lf 8120901705)) (lf 139105067245789)) (node (node (lf 14228553880) (lf 8855247890182446678046) (lf 14228553880) (lf 14228553880)) (node (lf 8523341855) (lf 111061479538738) (lf 8523341855) (lf 8523341855)) (lf 14967038111) (lf 3408159)) (node (node (lf 10671579279) (lf 9372080992216517935150) (lf 10671579279) (lf 10671579279)) (node (lf 44535120437257) (lf 78074452492296) (lf 44535120437257) (lf 44535120437257)) (lf 8255266891) (lf 3490145)) (node (node (lf 11068532865974057410572) (lf 9372080998813587701818) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 12322848423588720623630) (lf 1107963581578444814) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 9298262528114529304756) (lf 981891931754414110))) (node (node (node (lf 43432789811215) (lf 8043618169236979400728) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622825) (lf 10805690382) (lf 16711622825) (lf 16711622825)) (node (lf 67626072629275) (lf 13154222148) (lf 67626072629275) (lf 67626072629275)) (lf 9445881521099733975230)) (node (node (lf 1253513) (lf 9150566932148176764958) (lf 1253513) (lf 1253513)) (node (lf 466977) (lf 1157560357318737988) (lf 466977) (lf 466977)) (lf 1810649) (lf 3375413)) (node (node (lf 1319057) (lf 8855392017465150701620) (lf 1319057) (lf 1319057)) (node (lf 119310502109321) (lf 9127690248) (lf 119310502109321) (lf 119310502109321)) (lf 17114734767) (lf 3408241)) (node (node (lf 3288719377) (lf 9298239989218691383372) (lf 3288719377) (lf 3288719377)) (node (lf 5436465225) (lf 134150754304026) (lf 5436465225) (lf 5436465225)) (lf 1144050661371822262) (lf 1144052856904466556)))) (node (node (node (node (lf 1188972293469110281) (lf 9150296708473952649232) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 3959873587) (lf 9372063002007264231514) (lf 3959873587) (lf 3959873587)) (node (lf 12544308438262711230532) (lf 409642) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 68727732068443)) (node (node (lf 927837191354310794) (lf 7600842270470639566876) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1548349) (lf 1157562553523453978) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 15570141288) (lf 8389369933) (lf 8389369933)) (lf 3383707)) (node (node (lf 102815008776331) (lf 7600869300864496861228) (lf 102815008776331) (lf 102815008776331)) (node (lf 1630403) (lf 1157560357721391178) (lf 1630403) (lf 1630403)) (lf 15638241477) (lf 3211591)) (node (node (lf 1384489) (lf 9298276005921082507318) (lf 1384489) (lf 1384489)) (node (lf 8634058124478159274122) (lf 9396125708) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7852679219) (lf 3244411))) (node (node (node (lf 10403045515) (lf 7600896307069098344464) (lf 10403045515) (lf 10403045515)) (node (lf 65424633258023) (lf 1157533965012746248) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804653068487) (lf 15570108458) (lf 135804653068487) (lf 135804653068487)) (lf 9372081034554964132026)) (node (node (lf 6493974569610265067656) (lf 9150566931048665137180) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16980091061) (lf 111061479538730) (lf 16980091061) (lf 16980091061)) (lf 8523604059) (lf 3490065)) (node (node (lf 103914386186381) (lf 9150503889449974857772) (lf 103914386186381) (lf 103914386186381)) (node (lf 179226167279687) (lf 141302814310504) (lf 179226167279687) (lf 179226167279687)) (lf 136905372803241) (lf 3424597)) (node (node (lf 15637749897) (lf 9150539925943575281722) (lf 15637749897) (lf 15637749897)) (node (lf 121509793849485) (lf 107761669537806) (lf 121509793849485) (lf 121509793849485)) (lf 13724918087124272185396) (lf 878287699444989976))) (node (node (node (lf 112711552835723) (lf 7379400274593406222360) (lf 112711552835723) (lf 112711552835723)) (node (lf 8120639541) (lf 17248124940) (lf 8120639541) (lf 8120639541)) (node (lf 14564384969) (lf 884786) (lf 14564384969) (lf 14564384969)) (lf 1153060609204125884)) (node (node (lf 14429905049) (lf 7822239229252087496734) (lf 14429905049) (lf 14429905049)) (node (lf 12819292335) (lf 141302814277682) (lf 12819292335) (lf 12819292335)) (lf 778329) (lf 3309863)) (node (node (lf 12819095695) (lf 9297996781644673400884) (lf 12819095695) (lf 12819095695)) (node (lf 99135754527527676485877768) (lf 74770146476040) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1925323) (lf 3195235)) (node (node (lf 1433647) (lf 9298077857433082495048) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 10335109146) (lf 14027448519) (lf 14027448519)) (lf 69827109511223) (lf 954870335466537012))) (node (node (node (lf 1216014783430656015) (lf 9372080980121890029592) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 67624059232283) (lf 141296774512654) (lf 67624059232283) (lf 67624059232283)) (node (lf 138003542139035) (lf 1126007667170312260) (lf 138003542139035) (lf 138003542139035)) (lf 1056889)) (node (node (lf 1269787) (lf 9372026940224896368670) (lf 1269787) (lf 1269787)) (node (lf 1564857) (lf 1157536168196784198) (lf 1564857) (lf 1564857)) (lf 1777873) (lf 3506485)) (node (node (lf 15369412781) (lf 9298276004821570879540) (lf 15369412781) (lf 15369412781)) (node (lf 8560226109437932765320) (lf 78074720927756) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 139654084772014) (lf 3539313)) (node (node (lf 3288670225) (lf 9372081008709192351820) (lf 3288670225) (lf 3288670225)) (node (lf 7583965261) (lf 91262820892710) (lf 7583965261) (lf 7583965261)) (lf 2039929) (lf 6420151563962208682000)))) (node (node (node (node (lf 92919001391241) (lf 9150359758868735950864) (lf 92919001391241) (lf 92919001391241)) (node (lf 1482805) (lf 9372081028500401651824) (lf 1482805) (lf 1482805)) (node (lf 16443449557) (lf 137447141163050) (lf 16443449557) (lf 16443449557)) (lf 69827243696219)) (node (node (lf 44531361898509) (lf 8043618171436002656284) (lf 44531361898509) (lf 44531361898509)) (node (lf 8389107771) (lf 891803996489564198) (lf 8389107771) (lf 8389107771)) (node (lf 14832853197) (lf 16375513196) (lf 14832853197) (lf 14832853197)) (lf 3326217)) (node (node (lf 981886983952629915) (lf 7600878308063751618604) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1459212463857270853) (lf 17248878696) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1876165) (lf 3342663)) (node (node (lf 11879653543) (lf 8855337977568157040698) (lf 11879653543) (lf 11879653543)) (node (lf 59928551710789) (lf 1125976880844734476) (lf 59928551710789) (lf 59928551710789)) (lf 16577896691) (lf 3391869))) (node (node (node (lf 1155085) (lf 9297996761853464100880) (lf 1155085) (lf 1155085)) (node (lf 12416639143) (lf 1157552656710696968) (lf 12416639143) (lf 12416639143)) (node (lf 1108007568621101254) (lf 16778215466) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 68727732084845)) (node (node (lf 7674638256168252833928) (lf 9372026939125384740892) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228341815) (lf 141302814277674) (lf 4228341815) (lf 4228341815)) (lf 6375989279) (lf 3473689)) (node (node (lf 8117414157133615939724) (lf 9298113870836938735660) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 113263121064130) (lf 141303619682412) (lf 113263121064130) (lf 113263121064130)) (lf 1117024664621449384) (lf 3424599)) (node (node (lf 10994736881380318609451) (lf 9150566947541339553850) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 8117504253868195217548) (lf 909805197302775822) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104933028021) (lf 878304192119652376))) (node (node (node (lf 112711552966797) (lf 8043483061248158040088) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416639157) (lf 1157560353560641548) (lf 12416639157) (lf 12416639157)) (node (lf 16711885013) (lf 134148204101682) (lf 16711885013) (lf 16711885013)) (lf 14093889002893577273406)) (node (node (lf 117659959279768) (lf 8043618172535514284062) (lf 117659959279768) (lf 117659959279768)) (node (lf 17114325167) (lf 1157536168062566468) (lf 17114325167) (lf 17114325167)) (lf 729169) (lf 3522857)) (node (node (lf 1318945) (lf 8855355988668131672116) (lf 1318945) (lf 1318945)) (node (lf 128106595147973) (lf 9127215112) (lf 128106595147973) (lf 128106595147973)) (lf 68727060930605) (lf 3342691)) (node (node (lf 11879702695) (lf 9298239987019668127816) (lf 11879702695) (lf 11879702695)) (node (lf 14966972619) (lf 107762474844186) (lf 14966972619) (lf 14966972619)) (lf 13798732086666477846582) (lf 1144021519950659638))) (node (node (node (lf 113809185431691) (lf 7600770212876601507868) (lf 113809185431691) (lf 113809185431691)) (node (lf 67623924949035) (lf 747686059164614682) (lf 67623924949035) (lf 67623924949035)) (node (lf 1126021967399051466) (lf 127556637229126) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 2105593)) (node (node (lf 3959660571) (lf 9297996775047603634216) (lf 3959660571) (lf 3959660571)) (node (lf 1548473) (lf 17248600134) (lf 1548473) (lf 1548473)) (lf 1712289) (lf 3350935)) (node (node (lf 15302295720) (lf 9297996782744185028662) (lf 15302295720) (lf 15302295720)) (node (lf 1663051) (lf 76969169731596) (lf 1663051) (lf 1663051)) (lf 1974385) (lf 3277175)) (node (node (lf 11879702697) (lf 9372081009808703979598) (lf 11879702697) (lf 11879702697)) (node (lf 7583965201) (lf 11140481062) (lf 7583965201) (lf 7583965201)) (lf 113643749955258445145505848) (lf 6862891436130552741904)))) (node (node (node (node (lf 92369178460297) (lf 9150368766067990708240) (lf 92369178460297) (lf 92369178460297)) (node (lf 1515701) (lf 141303619682337) (lf 1515701) (lf 1515701)) (node (lf 1098999269854716100) (lf 1126007667169984554) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 114248065300118170422165562)) (node (node (lf 82209907429036952849072136) (lf 9371783744745506291740) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8389107757) (lf 1157552658723962918) (lf 8389107757) (lf 8389107757)) (node (lf 16980353237) (lf 137455329034356) (lf 16980353237) (lf 16980353237)) (lf 3326221)) (node (node (lf 33537051025421) (lf 8043618180232095678508) (lf 33537051025421) (lf 33537051025421)) (node (lf 117111747322053) (lf 16375881844) (lf 117111747322053) (lf 117111747322053)) (lf 62129453998121) (lf 3162443)) (node (node (lf 97318121824393) (lf 8855355991966666555450) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928820162573) (lf 909805195020812302) (lf 59928820162573) (lf 59928820162573)) (lf 2007157) (lf 3506557))) (node (node (node (lf 42334217805837) (lf 9150666003643397701648) (lf 42334217805837) (lf 42334217805837)) (node (lf 16577388711) (lf 747686058225090572) (lf 16577388711) (lf 16577388711)) (node (lf 5973401625) (lf 107759387836466) (lf 5973401625) (lf 5973401625)) (lf 114852675792889672658419772)) (node (node (lf 14295670937) (lf 7527046288075924013086) (lf 14295670937) (lf 14295670937)) (node (lf 4228309023) (lf 141304022384682) (lf 4228309023) (lf 4228309023)) (lf 17114587355) (lf 3440925)) (node (node (lf 10551960966121102983182) (lf 9372080991117006307372) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 48933166964805) (lf 1157560360539963508) (lf 48933166964805) (lf 48933166964805)) (lf 1925227) (lf 3375457)) (node (node (lf 1417261) (lf 9298239979323086733370) (lf 1417261) (lf 1417261)) (node (lf 44535523139655) (lf 134149948997646) (lf 44535523139655) (lf 44535523139655)) (lf 9298276040563618513108) (lf 1135014318682636312))) (node (node (node (lf 918828892453707914) (lf 7600770210677578252312) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12416622761) (lf 141296773971982) (lf 12416622761) (lf 12416622761)) (node (lf 16711884953) (lf 108864805060676) (lf 16711884953) (lf 16711884953)) (lf 17114816703)) (node (node (lf 1261056276323049480) (lf 9371783745845017919518) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 516145) (lf 17248583748) (lf 516145) (lf 516145)) (lf 1827033) (lf 3309867)) (node (node (lf 270353) (lf 7822347327737772490804) (lf 270353) (lf 270353)) (node (lf 128106595147913) (lf 111059801817096) (lf 128106595147913) (lf 128106595147913)) (lf 13429788193594314407980) (lf 3342697)) (node (node (lf 12819226767) (lf 9371900864724097204300) (lf 12819226767) (lf 12819226767)) (node (lf 14966972559) (lf 9224263834251578359834) (lf 14966972559) (lf 14966972559)) (lf 140204444672183) (lf 918844288233209928))) (node (node (node (lf 96217938911371) (lf 6346436651858344083484) (lf 96217938911371) (lf 96217938911371)) (node (lf 138001394393243) (lf 909811792090505242) (lf 138001394393243) (lf 138001394393243)) (node (lf 1810525) (lf 137452242026566) (lf 1810525) (lf 1810525)) (lf 3252619)) (node (node (lf 6107160603) (lf 9371864816135868874792) (lf 6107160603) (lf 6107160603)) (node (lf 1515697) (lf 1157562556476244038) (lf 1515697) (lf 1515697)) (lf 1925349) (lf 3522881)) (node (node (lf 161631296618535) (lf 8855364996966898057270) (lf 161631296618535) (lf 161631296618535)) (node (lf 1486246157188972619) (lf 76973062111244) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 111225898279994892218925104) (lf 3424633)) (node (node (lf 11879686289) (lf 9372081013107238862932) (lf 11879686289) (lf 11879686289)) (node (lf 14027448465) (lf 127554489745446) (lf 14027448465) (lf 14027448465)) (lf 9445854497302812360920) (lf 6346391609265000529936))))))
set_option maxRecDepth 524288 in
private def p24898 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7cc1fb80a10d521a14371886b12ba05a44998557053e071a435c67300c20074435801b107219dc4f6867513de169468240618aa619cc33b89ed0cea27bc45285a50b4625744ef8169018213d4184830700c2017c01480b4914b154c01b86770ce627b433a89ef09ea0c2418388e1107202d40148a1f114a017c24982a102d225741278a8d82b634a250fc5530ce619d44f7867913d2014450f48e18ce619d44f7867913d223840b489330aae08a459b48e18cf219cc4f483f703e6057c2a980370cee27b433a89ef0cd2257414d824f1a0a21ac10e86e90dd61a1434386a90df21afc04e82eb11c2360445248e180c619dc33a8673061204a405e8d670b86238409d8a8c9a0b19dc33989ed0896093c33a89ef0536057c10e86e90d0a361a2a9c30705fa07342a94ca9889603922a9c5530ce619e44f4867513de287e4998557166e1c0e28a8d048aa719cc33b89ed0cf227a42a9851b13a2147447f86cb107219d44f785a50b4625744ef81691266263406088a48d9713d41848307003602da2a9c6770ce627b433a89ef0cf227a42a9895d0e06287c0b486cb126622942ab8b370182168c4ef4a1f962e144418382fd039a05d2381c6730aa608a44ae46cb8ce6154c4ae8b170cea27bc33c89e909ea0c241838169035e24cc05b898d107119f628886790cee067429b4553962e144433b867313da19d44f7867906060bd410b85a50aa62cdc2e08ad10b2e14dc59c819d0cf71b2c55045538cee19cc33a89ef042e2c5c288867913d20c0c17a85530cfa17042c485970a6e14d40ce82410fae13f419e82170cea19dc2e1840d0e9a19ec381831704161074560467d8ce619d44f7867913d2154c33e8ca909f91b2e120822f0fad19f63a7867d0e1e1b2c3a6867b0e0619dc33989ed0cea27bc2d28a1f05362c5c288867913d213d418483070a6e14d40c781af033a0cf405b8aa3107205fc0c081f3063235b4572832f06ae2bea657c4fd195e0dea517c6bd0f321aca4c8c6890ed1263608e81bf0aae00e40308a528e3328bc5168341146d17263b587188b87172428085c292fb0c4c1dd47d78ce619e44c6867513221f5c4be8d998aaa2c6a6cbc513064d1f5e3eb8b1a923700b400147d78cea19cc4c88679131a155c48d87d7060e0bf46c781cc9b2b00cc0014d938142364635586870d6a038a6c7c04f0005363618d8d8b999a1c326c4c4671609361e35980e09b0b0a6c32247978f321e5a6c1ccb303751c2639e87088d1b1a3435d4d818926049a6bfc3191afb13f438187890e9918be2a6862e9af700bc08d4d79825235de0a381149aa319e433b86731aa215b266cc39919b11c5e00986c90d231e2434846d18da21c5c1974d75805e000a6b9c673099213e26b8c49b021a04da6b7c2cd021e05526b4c487095635a26b6c43d0cde092415e85d105d617dc3bf86fa9ad70c3c19d4d699a7a049a6a1c4e30ce6350a6b3c2f509c60552085c10b0005359626d86550f461cfa6aac163093635526b1c6e9043935860b182a705920c2a6afc51102ed3576034806710b5356e0fa81cc9ab300ac0014d55897a13e26a3c30d07f612f46aa8d4709f20e0422a83268b0f19e420385869487290c522830a9aaf19e42c34d55892a125c193486387020f8242fc85f00ca218a6a9c6f905d532c627e8cb10371354628285e49a8f0fec6a384f89a9f072c1854d4d87020ee26a5c30d064935262cb85e69a8f0d541f04d45861e000a6a1c3e10a9e15ba6a0c02b00b134fe346874a8eff1a1c3bf4d3d89b61af43cc87409a771e643714219856e086269cc163094a015c09b4d378f321cb23a3c68b0e8e136a698c4df07c11e8e3d287a284330a44121820905d634c410c4d358f321ba2699c21d05d634c637487990df134be28783249a5b110c2094d2b8a661812694c127043a1afc693c7810dd534962cd850a9a47145c1da4d21898211e2549c65f0add2a465488a930615347e16482829a3b087c0cc81769a3715342854ce386f6335e66b81ba8d4713f4671817e80e301c435187109a331b34351c7750d45345e32d85ec8deb1e9437a4d15861e0cd232cc66b0cb1344e3cc86bc8ecf1e643b34d118eea1e3a687c4db0e721e9439f4d0d8a2a142a399c7a50e65342e3d2872a9a131b643b0c7890ec1341e66b837c9a0b08a40bc4cf18b1a13f238accf106591b7639e87148cff19fc36e4d03839e06f2680c1d503791b8607380c48d071a0c3704cff8dc20c64341870a99fb152c67dc37f19ae06f267cccd3065933de2c98b2899eb1a0c3684cf38da20cc438bc6830e2d1a863c686a099d70f0c6754cf18e2a1cf43674cef867a0d041918ae699db138c23c4ceb8a86336e66d84fc8e471dd43914ce9950e339e05c8acc99cb13f4671c6cb0f1a1d3a34cc7890d3133862a18cdf8d020df2657ccaf0e451b963b286e499bb00a40454cdb8eaa1c941bf4cd986fa333e667831899af1b7c392c73d0e491a0639284fd0d021d5266ac33119a732fc3904cd186fa0c74667c71f199b1e243814ccb8052028c0454cc98db619f4365817e998f141c662c0290005330e1cb831c99831d3c65fc78d0e1d1b7636e81ba997b13f465881bc99771dd436e4cb98cfe32de3a884fc996b07141ce892c996713f4658c6dd195f1dd43a84cad8db632ae3c686ca99532c84653c58f1599) (q (ReplayFast.packedGroup 6 0x1a1435e8675142e0a84249815b012e0c7c030803b19ce049204bc6730cf213d418383091b4202dc42080950d0a1af433a8a170542124c2758097007602661dd8060812f056c09340958ce619e40ad8677142a1acc04a886d0896095407040959b4219cc33c84f506120c1c04a884101ce02da04ac6730cee19e450a84cf140210f43a086c70cea285c249815b1b4219a404a82dd04921f5c06580e711de12cc26d81450136025c51340958efa19cc33c809512da19dc50a84cf140210f404c87410df21b1c33a8a170542124c0ad8da10cd20bf417a82eb1b2e039c2fa85d10fae032c47784b30572136c4e0828301de1afc09f809b144d026633c86730131133e3398679012a25b437c8675142e0a840ad8da10cee285433484f506120c1c06680cf11de1f5c12482bf05d6039c05b8841013307bc0f5890702d224ea04ac6f90d8e1acc33a86730cf2285c150815b1b4219dc50a866909ea0c24183824f1b4e21b434384cf087a280406680cf11de1f5c15f82eb028a018c0598841013219e433982df012a051406688ee813319cc33c8677142a1a1c22389d9087a280426786b31b4e21b412786f90d8e19d450b82a102b6368433480cd019e23bc3eb82bf05d605140f78099120e007451346bf8e821b1c33a86730cf2285c249815b1b4219dc50a866909ea0c2418385d10fae032c47784b309b604fc031809701662102343c6730cee19e450a824f0cea285c2d286690efa17e43598da710da1d0454685190ce619dc33c8a15049e19d450b85a5042e0a84249815b023a368433484f509d6138c184830701ce02dc420803b00c236a44ec83f509b6087437586870d7e1e6c091864101de11945054da989ea13c41ba831f01912a3633986770cf228541278675142e169415084931519369e127815b089603826d2c0f3138136763a18d9c8dab1adc3b586d495fb057457e4d498cee19cc6a446b58f021ad26d1ca1f00051bee37d82ea943f0c240148a1e9b4319e433987e51b42000a505c60708f6282a6d0c02b19d1367e28785348dc71b8c3cc86a89a8719e433984f51a8615ca6cec48f09b520e60ae8d928d1705743c2868b1071366e4fe80c112d91cc634587309b33144429a4d978cea19cc33c8a170cee28542d185a513fa02fc4b646f18f4a1bc269ecd3d0249361e3a486b89b0b00c40014d818cf219cc0ee856e95ab0a8409348ff8b4a361238cc8ff0e322b541a28ae09adb136c04e86890e89359e682873e9ac7136c694c6b50f021d0a344c6890d5934163d286c48d1f136c39f868f0d8a0502677c0e710dd0a7e14f8b398cea19dc11485c295fb039451781268ee71e343b9448786120634069807f090d2b461848d6b01aa0204243c1051acd0a7e03086790cea19cc14f87e51b321f9a14fca2d10d6121c14f85b31267066c573467b8cee19cc499429f853e21ac243806109d60c2417e89ed145a165c2d9867b114a039c06980c30006012c0828136945b19dc33a82290a2a170250fc02b1acd27b633b867306060bd41208597126710d42f2429f90d619dc33a84f509e224cc1b5850d053e165c50f429f8a1a21ac243829f09e2138c18182f5086e09044aec0e701b124ce435848700c219dc33a84f109c60c0c17a82290a2a2b9c2e081af0336165c1208437126619ec3eb895d166633bc57e495d8cf219dc339895c93bf011c001486b861a21aa243c061090e277c4f688ff09e213d41b6893291ff1c641a588fe926724cc58d49ed890e277c27884f506da01845168ad515c20d144998ae293bf13c427a836d0cf219dc2868534926719e433a867313b615544ec4487861e121c4ef89ec914b19e433a8673114a24cc50b4a1f845217024f6c2290a1a0c1c17e89ec93bf01844ef8b1a8cf72b4459c830305ea19ea4efc30713be167c33c86770cea19cc27a8309143e285c50a88b7091e0a84114896d049e2a3401b803b016e210250fc30713be167c33b86750ce613d41848555143222e4248822912e2093c14c8a8d006e00ec05b8844890f018427a84f106ea121c50f4b0f84522b9e28a8176890f0c1c17e89df061e167c33b867509d6138c114851502f2170419c8599019e1f5c0e68d59006e11ec243848f1b3219e433b8673142a22dc4b6824905422a32243c6770cea19cc50c8971142222e41248299090e2a3250fc30f060e0bf4114851513db05e400180c3009607324f4cae7072e2c3a4efc6770cea02f405d85c293a319d43398677143219e450b84f509e20dd44ed851b001228da4aec95d0aaa28542e88a0092bb19dc33a86731432174450249338ab224fa452c6790ce6229247fc34315f1238633c86770a7a19cc50a886d120e2764290800d146d22962aa855b127521ae20e8d9690731ae4070476786d20c8a14fc6790cee069429b40618ce619dc4f6867513de19e44f4806111fe147414f893302ea155c2888b2e8aa7330427e429f8cee19cc4f6867913d2018447f851d162e19dc14f816f0cf2018429b429f8cee19cc4f6867913d2018447f851d0cea27bc4ae81770b4a14542888b3080c3154c01b86730cee27b433a89ef0cf227a4334806113a2111c1f9851b053e24cc0b4895d0b4a0a6c12785f90efa15fe3428d62853f07b42ab829f038e15fc3b386e280c3154c01b86730cea27bc33c89e900c2001400d883902be) (ReplayFast.packedGroup 6 0x7c650f80c501860c7c0b48686824319cc33a84f5060e0c2404d80b5108a057c33b8a190896095407086b90e921db40718007121602541fb81f30cd20c0c0d885190af9038e51a809b8cea19cc33b8a19012a001407181a50136006c00c890b10de1474129812102ba112c36a80e48137038c01c8359072a069400286750ce619dc50c80950cd221140af81f10a3a242c00e886f04aa112c07288390d721d243b6857b006e19d433987e709ea13ac04d83bb117200ec4f741f18ce619d4422815f01c60e540d280050cee286404a86690afa1da43b7876b0e021adc36b8121121600740f8886e8243094c0ca40e3800a00e419486750ce619dc50c80950cd2276c1f9851b088e0d3c38d87490eda038c42281f30af9038e04b86750ce6276c3f3830909ea0c1c05980e30a2e1b0419140e3812a19d433986771432146c14f84f109d62b8420f89ff0cea19cc3f383150d8227ba04bc6790cee366201cc4f5060e00e427882f5012e0dcc33e81e11a85025e04b86730cea13d41838309007202d44228677143202544ed851b01c629b451b809314a1038e07185170cf219dc29a40e38ce619d427a80390cf219dc278836d13b6366438c40978cea19cc3f380971b4623c204bc6750ce61f9c48d86750ce6025c45c8037012a13d41838309007202d442283f703e6138c1f089f719ce048204bc6750ce61f9c07188f1012e000a071c6750ce61f9c6d140978ce619d427a8307061200e405a8845012a138c016804b009a0f8449f89ef13ee156404b40398cea19cc33b8a19012a0014071851b0a3a276c48581a5003a006c437884502ba095422583f71b2619cc33a80950cee2864071851b13b61474485801b108a007427a84f10a320dac0d28005006e02541fb86750ce619dc50c886f089609540ae87e70cd2039435c87490eda15ec04d88b9007200ec49f89ef02d20c7c063409b861213ac17e81370136000a071c6750ce619dc50c80e30d7a038c0d283950ce619d41a8884502be00141f7874909a61dbc38086d70d7219dc50c819512160074654886e89a70254334857c87df038c1ca81a5012a19a43fe435181c6001433a86730cee286418484f5060e02cc00d8019121621bc12986730cea0fbc4f786771432112c01b87e70006011402388b9127e12441a843ef8cea19cc3f386c0872b001433a86730cee286404a830909ea0c1c26b84d307ee0fbc42289ef0166006c00c805500a600dc485886f127e22e41298351853a2bf20f8c2551951069604a86750ce607c40f9890b00362112071c6750ce633bc33a86730cee1f9c33c80dd01c614f40d2886c81c719d43398677143219a412a89db088e00140ae80e30d721d243c285f70b9602541f986bb0e021c741a7874b09e2138c1a884db084a10dc5024351812a19d433989db07e6001433b8a19088e057412a80e30d761c0438e835101ba1f9c18484f5060e008400180b3009200b44f78395160d21b6010800309ea0c1c18480b30cf219cc27182f5005a21061f081e10ae5206e33986790ae51abe3b687490d5d1cae0ae80e28d83012400146bd84a60954485801d10dd0a7e38186c1053e13d427586bd16711b1633a86730fce000a360c29f0cea19cc3f38d8e8d5b165c1e3c50d0a150b6e3d2872b078d050e20e80c48243057c03384b7013a1a9c35687a50ed61b14360814305b604823fec76d0af91a1634280608073025433a86730aae00e445c47e5861e0d6419146c38e921b0a396c5970a151be6289850a8d7f1afc459889f020221f235fc6bf11be03d44dd46eb8a260eea374c031061e13d42758309060e0ee40308687114a02dc03b8b0b14a60cdc1cc835915c51a1e03088a50d0d1b1e04a86770ce6271428e88f88d7f03ec07988ea8d0f19cc18382fd14a6073434387fd007e206a343c03b007a222204ac2fd1b4213ac18486730cf2025445b8687053e04dc3f284f5000600cc1dc468785fa368427583090ce619e404a88b70d0e04dc3f2800301362cda35ec41d07751a1e3398679012a22dc33a8a170cee28542d185a51b351a164528a52899f2a0c1ce8a3c812f019c5374095812e0254342872d0cea19cc33c8a170926368433b8a1509ea13ac26783bb06260c7c4fe85a31a59133e33986790cea285c04a868500c21af4249815b1b420c1c17e8ad5007e073449d4097812a1a1439686750ce619e450b84931b421f9433b8a1509ea13ac4ec8447012e27f42d1813f07760184192c315082504fe28b8324813713d4275830705fa00cc0e683b9114a018204bc097012a1a1437486bd0cea19cc33c8a170542124c0ad8da10fca19dc50a84f506120c1c17e82f515aa048c077812712da026c42080b3000601cc1418da511dd026e33c8673012200e404d893a824f1694127821c813705a404cc0bf004d025e04a86850d7a19d43398679142e124c0ad8da10cee285427a8309060e02dc420809913fa026c2d2896d15aa00e449d8169012e02fc47040978ce619e404a86850132025c4fe409b8cf219cc04a8685013227f435e86730cf213d418383091b4202dc4208675142e124c0ad84eb15aa00ec03083bb083a2c8204cc6730cf213d418383091b4202dc420872d0d7a19d450b849302b619dc50a84eb0b46110c56a841300760c4c04c40978ce619e427a83070612368405b8841012a))) (q (ReplayFast.packedGroup 6 0x1bdc34f469d8e7a1a7234ac73d0d291ca63b587288e6f1e0439b472f8f021cba379c7810de51cee3cc873a8e731e9439c47598eea1d8a34dc7750d351d563c6875a8d271e34349474b8f121dc23a2c7890eb113f63aa84fc89b71d2c26d47438e8a136a3a0c74309b51cfe3a084da8dfb1cfc26d42eb8dfa0baa4b8c6790ce615b24b6c30d198905060ac8140813f057c04f414582b20512452c5511149134e25e84d28a7b059c29e43ef82ce0fba071c31101c5251e1528d5a852b0a6c14a494582c635c249fc1611add24ee1868d2e816f059c05b40b182ce02c2057c167015d02d60b380b486470c3419140b382ce02ca09bc163026d0e2e188838a86430c341904327861a0c9a49cc54b06f90ce61878338866f0c3c19b438786220e1a1c7c311071d0e36188838c8c9f19d432746058cee1812301c6770c05180633b86008bff19dc2ff415582c20552333c6730ccd193633a864c8c9719d43254395861a0e52496c2b11a710cd61878571066a15dc19e85228da71e04369490b8c6a18c2483c577077a15c237fc2eb09b634fc37f470185d61c0437f4905828e0222481c5770add23e61ee876691e3151c2a4854118591d9e017876691df23ac650859518a523ae2c9859118a923861cb83188e9b1d3427e48df9b160cba468c595159922e66c6832c916f362c18c41a58cea19cc0d248b3828e35ea452c6750ce611d42cd862a913f0d0418b4893845610843ab46a58e7a1a92444caad156e0d04554487d91a2019c415486f8be217623bbc19103011d963b287768f231d943c8486d831e1a8a431ccb31a0121161cb8ce0905b362454347d78cee19cc04a8a0f0a3a240a374c6e90c3219d43eb86e90c1a26223a7c6790cea0254504860d13691af627e8ae50e9e0d043c686bc8e2b1c540c1481b99561c1240acd7d06391e3e65c878e8ea31d4467847fd877a073c2b945218cf219dc33a85208c37051c06d46138c26186c01c47538ea613f23f3cce503011da6306860b19f51d9e0a3808e8eaf33cc0c14749953a08bc566471d8eae13f238dc74f09f91c3e21083308a43284c482852113ad1ba633a87d712e6182c4bb46198c3a185401c46118c32184401c46d78722337a36ac67500c2268c305899c8da30e5c53d46bd8e1e0cb235dc54b19c51ae648e888300762052267c591196d0c26305892482430ddc27582fd061204dc09084f5077219e433a84e305ea0a2423e86bd0d761ae4267882d1126267c4c689a2899f0ddc26784670d2d1ae633c86750d711aee35e84f506ee13ac1dc867503661b444a2860d0d751af61bb84eb09c611f433a86bd099e1a5c23386b68d7b0ddc27584e308fa13d41dc86bd0d751b461bb84cf04f61a5a362c34106311b0668381bc8d7b247430e892c8d770ddc27584e308fa13d41dc8a59151e2cf465a81c5123a040445f46b9936a225c4dc898d1061133e2678a8a8d6f247c30689388d2f29641ce8b3c8d0b278c4f08557125915f627e8cc1065903960ad825101c914f60ff80b286e3131421b436f86de13bc1b844d387f2218a243c401092e13e21f9c6710af90fbe20480b2874b341435843958a1e1d9a1c4c4dd09c20ee21a8c44f09860fec27c434f862a0fb41d2433b89b6359c0a2429f85f60be42028053016d0a56336848b0b5219120f8c2550896136c69480e081c700b41c440978152069c0114039812e00e401486c4812f13ac27a809701c60edc01c80310d8906962cd862c81c700e433a86730fce0c24275830705fa27bc0e6893f0d0a00fc45c8d75026d025e339867509d600e4362802f05fa0c24014813709ea0c1c3f380970062038c05b812189ea13ac18382fd039a0ee434340e38a1e0da41dc832281371b440c040978d8a026c01c80630cea19cc33b8a19012a0c2427a84f109d60bf4014802f026e22e40ad80970a3614744ed890b06e6006c00281a5003a211443783f704aa112c6c8809e813700e433a86730fce0c24275830705fa3314001802f026e07343744097959e00e433a867305fa0bd4017828315122adc13a89c6809f19e433b83571b3d00e633a86730cee286404a803913b6025c28d8b16807329ac33c804f0a2219dc01c853706ae07c419e812101ba19d433987e70006038c27a83070612026c05a884505ea024c14a8a1f11e207840328946852b063c14f86750ce619dc50c8a4514aa005434b86f70e160c6418d83910b4e1a140b48970809f07c409086750ce61f9c00180e309ea0c1c184809b016a211433b8a19012a13c418183750362145c485817702ea147405f8a6d064e024c0278a5083e3048433a86730fce000c071809509ea0c1c184809b016a21141fb815f00720a7c33b8a190cd213c427182f50cfa0dd419d8333140a10f41a78155020a043c06581111172271c2f58a11052a07c40498d68869f145c33e81210cea19cc3f3800301c613d41838309013602d4422829f0cee286404a88f101b608fc0f8809300ca251c0c2890b02ee05d428e80bf14a2013c193433b8cfa00e409086730cea13d41838309013602d4422829f0cee28643f389f70676033421a88f100ce07c65388a6d0be229ca090c6750ce61f9c00180e309ea0c1c184809b016a211401c886f0012001c4ed890b024206744e8834f0666206c0c280d3090e07c21a7c4f5060e0c2405a80d515a2) (q (ReplayFast.packedGroup 6 0x15dc5ae834b0a4d240e07781cf0c0e32dc27e87230dba240c53d81d514d233cc1c94add86820d145c18ccb16b50e4e671837b06fe0cc456e8ad907360e4c255842308d1339e27e870918ca2e346e28ce3077a332a534c4fd0e121b7465b872317762ebc5348a65072e338c1a08317067e24e41e083bf090211a6687846894f71c6c3b9875509fa1c242a68a7b19d6285c5008189031e06640cd8d9f1b0237146738dab877a0cac2b885770a4d339e38d87730eaa32dc391854d19c60dfc56d8ce71b5537166328da116c9367e5dd8d9f175d33ae27e870917f2367c5ff4a7b8e361dcc3aa854d00c60f0c6758d4319c6118456d8bf91b56285c1108a7a920732dc65d87230eb2364c38d87730eaa13f438481cf18ee2e1c62f839719c624e41de8461120636d65fd81d51766332c6dd8b5c92072bdc579854d142e240c0c485f1033229ec63d4dad9b6a033465b8cbb0e461d646c98dad0a2e32dc39184fd0dba36646e2896d16e202e45be4dc5973202e45d34dc3837e06ea6e0cb7512da2e6a6d6ccb719761c8c3ac8d930e361dcc3aa830d039e31dc6e08bfb03aa36b26e0c54d12061e342f88c7a9b7f0f0c1bd4db5996e32ec39187591b261c6c3b98755061a073c6da8dc11b7e07546ba8d5916dd37062a6830d12061e342f88d59172136fe6ac8b749b6b35645c648f993b22e1a3b5c0e70041033606683350a9a073c27e87090ed607545738baf187a23e4669c0b917ad1dae65b87590e4632ec2d5851117f20e5c6718907077a06fc2b883370a6205d239dc3fd066d16ae0ce8188866b1a0466940cd839e15344dd871b0eaa1dcc39a817b03aa16ac0668d6717762efc67185f1077a0cd42ba84210ed516ae3a6874b0e361d5428b8db507220c8c6db857107ba2eec2d58bbe8e6b26ec38d87730eaa13f43848cb70eb2153439a8dab072e338c1de83371ad615c42ba833d084215dc32883170baa28042ae85a318051cd64dd874d0e961c6c3b98755196e1c8c2a683290c0e145c6da839107360e4c1918db70ae215bc1de865106fe36f40c68a01045612ac2eb866f087a10a439a87330e761bf423480b9159136f660185ab17fd36ae5fc8c651b5631a26ddc34b11c136e612f81b0819b15341ee83371ad615c42278587080e0dd41028207003e03340464db78a2e161c102820102e936d628b8cb719761c8c3ac837b120e0ef40df83370ae205d410285869b67101429e4db1838a01026d7c511035e0d7c29c48ff838a23fa695cd2b0e4d2b9e5738ce29b5b2ecc4b68b869b5717c44814da9879e34326d3c6330c560aa43274da5855e193a6d1c25d0c0136861a188e09b3f0d044704cd38a1e0d5c66983369b3735ac19c83bd067a0dec2ac85229b330f0c3d24903831206340c7822b1205365e328822b0bad1e963d2832c867f0cfc211832e9b2332ac6c881829b2715340e2839d120d36460e78a109b1b10841974d89872e36224fbc3bd13ed36266718d7189fa0ef438489f6940b0cf45024d6f8ec21d32669c3bd19a535a628783570645359e5fc81d5175d357666683189a7f0cf419b4d39825e044a505c5f1141534be36e832e8343075c0d08188826304540b1813109f10f1e2cc83c69a5b0da449d470b8632010434f870a93b735ac19c83bd067a276a695c683037134a61ac8d4a9a1b0d4c19b4d07845a060a679c3bd0ecd33c665681b8942332fc3b98a11066133be0ea8182845b08c411686fe8aa7154c1974ce788c229ea671c397195d33566be88e099a71e641bd4cc184d6044a65cc30d0a1e142a65ac0e7004932a60c886a2994332dc0ea8cbb037130b61a0832e967307540dc498d931a195a57ec345065d2b9e1de8337067a2382568c517037e2b440c7817495ab08ac0c7818a95a30e442ac8323067a149a2d5c517072225dc191840d067a16aa547c19b02e12a362818d588b5f17c42d74a7b84fe29ca51ec3c319aa0dea13fc27f147929ce2cc854d0c6618c432f864906150886110819915cd29be1de8cae94d7145c0bc4a45873a32ba51ec281061528de22f80c6944f08940bc4a1f8cba15b250cc26b0375285e0eb8197031128561d9832691ff024c02045258baa149432885770ab223fc2b64a01831a062411585db0ca215d42b783fd140128461de85db0ca215d2505c5d90456062c0c785290a4a0cf42ac8a0591fe0cda500c2051aad240e2eb85250ca2240a4ffc4610c611a7634e86de93fb07740c449f7866e0cf418c490783720dec2b081cf120d27be0e785770ae1276e667837a93b300ac4e8c30d00051be618685990df1271e2f8871b0ee617624ddc54d061e1e324cec2a5039915e62bc81c10ac126363a387a6931318d42bb855c92ef145c193490b838a0e742b145ab8be216ac2aa852291ff0ef41bd485f87860cbc669837a8f4b0dec19e879987220c8a3c6c5991a191e26015812902311e061878d588eeb0d640104771873a0dea3b5c6510ba91d8e09480c88eb7118448541f182ba07c214dcd5d10bd039622280e4824f0a6c093434f89120d3a39ec66f11fd1bde33b8d2a8bf319bc2fc45f78cde17da092c15b0249048e0ad81228cab19ac32a46578cd6195a2fac66f0be918fe336863e8143057c050409d82be027206fc15d01bd03860ae80e08c8319b432046458cda1912321c66d0c8515ee338857a8d3f) (ReplayFast.packedGroup 6 0xc1c17a81e107b215b20d2c2fd05ea0694452828296e70d042be4b1d8be21752589c6790ce60f542b64ad38b2a2b4a437c58b10dd2c1e3cb873e95df35f418d4ae78bae1d943a94add8c3206ea436c37b0e4a21b256cc4351ad50e0e1c180029593152c6574a938e361d542944a8599f20dea53dc46104d618ba534c19b0311299604f825508961aac35a872a949f18243058cda94170e446574a01960e2bbc1a08ad68b4332ec2d08cb68c2f1c8c3048cb68c1f183c30b8038920f33c40bf48b7868222da47ccd8b065922de45b832c90db162427e47a580c2182c1be473584ba180a058c0b30162080c012467f826e0ab406345db89420a9c09b4085810a0f02292cd8502a911fe15881cc87830b540aa439388aa113468a4349811e02240fc80b6867f140c00143358cfe1c4214bc2970c821e5c6a941d383aa074a18bc5330b8909b60e28d82846308bc0c0422d83fa07320e8c2a30505070e1de857483832dcc05c8b8083430aac0fa830a812f025c0d083c10342025c43681d1034213f465b8cbb0e461d6404b81bd04d606e40e181c1037e1d343a5871b19561b742a6817502e208b42808515042e08c41cb8ce31272118425686310c6a0abc327855d08fe19c41f4826d07262c7463d833f1a0d09b63388b1307e631dc3b6833f0e8d08c60c1822f187908b64dd81c3038206fc38d87730eaa13f43848cb70eb21c8c2a6817502e2140437c8651045a0e5c6718939077a11842568d6b066e18c4210833d0c6a0abc32785d50bb60c5c2ae847f0cde0924118822f08860fa456486fe845b319463485f11b3610842ea41d18a2e068404b81d28343153404b8377045a09b428883350342067433e81d10b550cd62888bf919c632dc27e83bd19761c240dc81bf02ea06bc5a688e1067a0d0c19b8bfa84db08b42a6809704da063c65b84fd19761c240dc833503360d24292873519c636ec5ae8a01078607746cf473589fa1c2429286dd18be280467383c303ba2eba292cdc518ed0d2638d87730eaa13f43848cb70e4626ec1a48a0b18d236ec5b4434989fa1c245738c64866b1c6c3b9875509fa1c2465b872317fe2fe41cb8ce3077a0cd43628bfa866b15344dd8d6b180610841a4426d845a025c65b8cbb037206f40df826b0e9a1d2c38d87730a9a05d40b885010a2a085c1368a170312062c0ee81db0456095c19a86f90ca214942eb85f118d22efc63d83c319c51be6319862d09323692292c6510ad6176c2108d6a866b319458a8b17072e0c2c67082af13fd09b65ff8c0317f217c41cb85ad0eb63382116c517012e08b465b84fd066a32ec39187590dba06e40de8d93037e1cd40ba8d99033a3702116c097120e071465b8cbb037a08b439a8517196e1c8c3a6874b0e361dcc3aa81bf02ea05e412f826d038a0c342a686f90a4a285c3d245258a2e06fc0ba818f17fe300c6de85f106f6149419585288e6b23e45ed8275188508b665b8cbb037a1d343a5871b0eaa145c0df817502f2097c13681c5061a26ec39a81f7045a1e963d28a4e9417282c2f884211b35293e1128a4d1ab2284413a8acd15960c2a526ca4f149a0c2a508ca87150a0c2a116cdbd0459241e04b8cb08f4b15340ed8a92884b17c429443c18a22074a1cdc1bf10da05d21c9c5f10b59074e43681d2869317c4292426d8a2e36dc102832304a7100c6ab422d8a2e32ec39181b906f606fc1de8179066e097c1ac81b083a705d40df8cb083a3076c0c581d10cfa067428883c7000205dc0ba82210556356c18584ed09ee058c0b383b500b507460bb817504ae0aac18580cd82ca13b40b184f3083e031204bc0cd012e073c116834903a607540e883c10a9a14443038cb709fa32ec39187590e12094c13681af187a36845ab426d8a9a05d40df8907072e30f2129c7530dca1c6c3b98cab09fa1b7465b87590e4632ec11780b9142206041c98423084a063c1de83bf0aea19442eb866f04a605dc0ba8217037e0854483826d07360e5c56c86fe878315341a48511196e13f438d8cbb0e461d6436e8d930f4a0ef42b88583078236441178a68878332dc39184fd0dba1e941de85750ca20efc1e0842314ca29a65d3896d16f929963a986e50e361dcc6558cb70eb21c8c65d822f0bae0604337818f04a605dc0ba8217037e0aac10a8907039a09b41cd86ff12da29921a4c5ab0a220d245cd8a6917f2338c65b84fd077a32ec39187590e12364c5ba8ccb1b422d32534c5ab0a220d245cd8cb719761c8c3ac8d9312da2dd21a4c3c319c62fe41a3ccb709fa1c8c36e8d98845b15340e785ab0a222bd45788bfb03aa07445d98a6918be0e5c6718cb709fa1c6c1de8cbb0e461d643848cab0ae224e44838d930aee06fc0e18b870aba332c242817516ba063c4708349068e0604256822c94d3310c65b8cbb0e461d646c980b911f22f6a481c453086d025e06681cf1b5a32dc27e8cbb0e461d6436e87091b2615344818a6914f633ac0ea8ce9012e0ef46cf8add077a15344708b8319ba029c0528d570ae1025e671837b19ce0cb456d8b83175e0e44051833d0052021c011805d012e053c0d58d4e99d729ec6758a018e361dcc3aa84fd0dba28040c4818f033636ac673cce316b60d141964a7b98ca339c67183c3177529a638d875509fa1c240e78c77170e317c67183bd1b6a06242b8818f0336)))) (q (q (ReplayFast.packedGroup 6 0x18f604a85550071168667b8acc86ff00b41d6838a828315642ab89a2824b002441c405d807e146433c867309ea13c45828b1b0a8604940a0837f00ba16842b9856d039e153431e8391064625b41b986c1157e29d41e1832d0e1a1c443a28cbb15a206e2360c6790ce615cc18382f503c2150c2c686c1078615f2360ca5f15ba06fc480463d8ce619e42b6854d0ae6073c2a1863d0cf6297c3608a748cf70f0c542463d8ce619e4663856c8b430dfc09284f509c620b202ec12506fe050458d8b050a3213d427884e3155a18f41c8832306e619ec1de83e1005216840518aff00ba16340df8adc8cf72ab42a186790ce615b42a6879915fd18f65568141160a2c6c2a186790ce618f42b6854d15fe1634507463d82822c1458d8543077a0dec39185a10ea22bfa2d0c6790ce615342b781cf0cf50dfe0a0812516362c1401f86790ce613d427583b90b420ef431e8aad14920dfc1ce81c50a9a1b443eb463d8a862a1433c8673073a29043fe8a590a9a15bc0e7863c8ffb0e7452085430f3116862a186790ce615cc2b681cf0a9a16841ce869714821e662c6871b15ba1d5456845a18a86146427a84f10a420dcc2d08a4114b21b062c68cb719be32ec30c81bc8b430c1c17e81cd0a8619dc3608637157e071449785a103711b0618382fd039a19e433b867506060bd44f5893113ce14740e28abf120216343518a9086ff0c1c17e81cd0cea2ab45248aff038a0e7431b893082832c1458d854306fe00fc0a0851909ea13c43608373160a0dfc0928b1b0a860e441ce8a55157a2bec33a86730f3232dc38d8cbb0e4632fc6cc8a710052028c02e81bf141a06ec3fe8a7b16811e6627a84e30f3220b64b683e08f3319e4339856d0a9a2b4c5a046c186fe04945828b1b0a8600fc3cc8141957a050455e8afb0d820ef454246c18cf219cc2b9856d039e15345a086110c1e1b020a0c6790ce632dc6578cbb0e460ef467d856d0a9a2d02092cb051636150c1bf803f0a3219dc33984f509e213ac1da836b10be10840928ae5072e01844e685cd167e35442f283bd10d9049627a84eb076a13c428c836b0cee19cc2908397105a2aa409285890b1617944f441258a8619d43398cb7028232ec23081bb04d61864317812490bf00fc58d84f509d60ed41bf885f160920b633c86751059148633c86770cea272c4e789cd0e9e169428e89290a42254242fc4f109ea14641b58543060e0bf44768afb15ca0e5c3ef874f10be24a45388cc5039923b665385430e3632fc1978af686ff2c6c1bf8ab4916b0e5c3a7482d8ab2156c4eb474f8cf219d44e58557139d0dfe5828a2d0a8619e433985050b12166465b8cbb0e4615b42b783bd039e0dfc0de861916591b460e7856e8a4305a447d403f8cf219cc01f854d0ade15b40e783bd160a1484347c909156914862c48521156919ee556863d92121624290455f861e346a290c54b0cea19cc38e84fd0d061c940de8a7b06fd120e2cd867a807f00fc59643ed833600920a0c71d09fa1a0c39287fc824b2c441cb8ae8807f0cf433c84f509d6138c3038521012a23dc2a0803f0c16182431b812502820ed423b89e08283352c20e8cdf1619049601f8521012a182c30386790cee281c01f8521012a182c30384eb09c60bf417a812501de11f4143874e824b0cf42908391007e23dc1918541012a049425a8141012a293c56b414191ee146419e83910646120c1cb83a114021e04525412591ee0cf41c8803f0646120c2af844707da18ec334873f0282344c092455f94360e5c50e44838da22a0a092c4eb0c0e138c19e852111ee025401f860b0c7618f423b83910cf222b4191812507420e7456b414191ee00fc31d84470cd20fb437e8d050e8e0e4431b8521012a182c303833d0cf213ac271848308ee1d3c191810713d22394329814089071e143d380950b9617d416e8658807f23dc2a08521012a181c33c86770cea19a427584e31426111c23b8a090c1e1864257882d0e9a26fc07787610aba157c1f68483007e22d4083868f11d900fe0ad829d007e34f2347c159058e1a3a47bc5210cf219d44e288f7141218644df8b0b8c0e0bf417a828491ef181c47b49c59616148404a89c51575281e27584e308ee281a4e2c6090c1a151c33c8673149e1c741de868319f114864e28520941f13f4392871d0d0633ea4e2c51b138a182c30382fd05ea0a1430384eb09c611dc50749c58c0e13ac27182fd05ea0a1423b89c4941b2b7455e4521960a151c28d8607067a19dc33a84eb09c614846788b1b0ab211dc506860f0e3a32dc3418723156a33ee2a386790ce60dec49c83bd0c3233e6681857299e319dc33a893d19e219dc33a8abb02d22b742c4858d0b822cda678c6770cea151c3038cf10ac61d6465b860f11ee2832678c391072e0c8c56f4add8a8e1c7465b86830e462b743fec6790ce606e43fe837e99d71d2c3a64ce7883a352a66dc277037924262a586750ce62422569c58d15a52426315862d08c209ac67d4521867a19dc33a85210a3e146c4844901833605d247bc4eb09c611da3ebc54b0fad1d7e67a875e8faf34ac1bd46c791ee1b1c30c87d691ef19e433b86751202186430589bf1386147447b49018cea1d3c507851d120218344794a0f8cee19d4506860d136d271633b8673141e18644e24cb1865a2ab2452c6790ce6) (q (ReplayFast.packedGroup 6 0x5e4193814101821a1a0a0c2fd09ea13ac1dc86190c0e0bd430582850cf219d441b89bf007a0504529430385fa1864230860705ea0a1436a42938242183c582854705261a5c507429389ea13ac1da812108c21864582860705120aec36a428980ba0c3c17e82f51ab20a22090c60709d6138c23b8b050a8e19d427a84eb02420ed4149837d00c2185c4f1429382420aec58241218242181c18382fd05ea2c6c149851d0d1e133c0e64293962e0c0c28d831f0525146e0b6803f160a151c02e8675066e274c1de860885272c142a3829319bd133e4ec8288852705b433b867505250c0e0b68b17007e2c142a386770cea19cc03089d5063e337c149c5890b7e2b4a090cb1b160a151c183830305fa0bd41ce8a4d02422344041c083196d0486183830305fa0bd413d89d91421020e6888cbb0376156c30f405d960a05b433c86770ce601741498121156e2be459a854b0106073c2b785730a0a0ef428d87210e4632fc19884210bca133c599451b8cf2020c0e7867302da01740908ab70ae60ef4582854b0a361b041bd4083810605b402e8121160a2adc2a58293166a184434187690b121c72308c16d00ba04845828ab70a960a4c59a81bd0d96184434047698cee19cc36d86831956060c11585e71666164438e46cb960a05b402e8121156e0a4c59a851b0d8233ea090c51b024233a228dc08302f619e433984f509c60c1c17a884085270a4c27a84e307c2217a149cce9024205b402e8b16824300bc0b686790cee13d427885370a6a06bc4e8836c81072c1433c867309ea138c183830305fa0bd414983bd07c2020c2a68d810ade2a440e789090a121da2041c0830d9619f455340838d96181c33e816d0cf219dc36585350a6e13d4271829307c22c14278830706060bf417a8a91035e146c1b6830d12da000c0e68081010600bc0904769960a152c550816d0a9a142c2c4859b012e2a92365c4f509c60a4c1f0816d00ba2a7c55b8b2f03ba1da40e28a6914a225b4365476982da017427a84e307c236042a68b35160a2adc1de86c10d7609dc56746c1965e2c141cb839d0efe2b82149c16d00ba1b0454f87690f320a4c416485f8a9a25c2416c16d00ba2cbc55b8b0509ea13c4275830705fa0ed41b58ae1072e24ac3eb89c9039a073c38c8ccb1a851e660b6805d15f22c1433c8673078615cc0ee8a6c85270c343b4816d00ba2be455b8b05060e0bf43cc890114d207340e7896d1ab229b454483c305251e660b6805d15f22adc58284f509e213ac1b9832307220ee44b68a6d1a860f0c0e787d68ed305b402e8b2f15f22adc58281bf038a294448086cb061a25b46ac8a6d1a862a241e181cf05270a4c4b8854d16691b2e27a84f106e605b402e8b2f160a13ac1da8ae10e3222d2360c67d153919a619e832c8be709dc65e4579805e241228dc4f509e2006c365896d06d912be21a824088fb26e407988b082db1b0458286c109ea13ac691816c8527119c13d8cfc82db146c27f86730cf215b41de85010ade073c484816d0a2e1454288847d05260aee58d839715bd0a4e2a584ff0ce619e42b683bd0a0215bc0e789090cee19a43eb837b00c206fc38f87270ec21a0c0de829305761da459e8a21166a2d042bc851d095e195c3d487010be620b44f2476984d61864347447d8d82140c27584e31ab211f228dc16d151a146a342c5571221146e3428abb0d8213d427584e305fa0bd428d8a79157e11f414484670d1e0ed42898abd0b1a3382347c67500c2278c30686d48d0b2aec1cb8517155105b627f86730cf215b41de85010ade073c347816c8a3713ac33986750a0213fc31586c119d905b60b6851b0a2a1a145458b3d166e151c233858d19bd1a1628d84eb09c61b040b6847d09ea0ee42a18685165a147428d867309fe19e42b683bd0c1e32ba342c5110a2a145c27584e30d8205b423e84f5077213fc33c86730ade05ac4a38b2d0d8e21b228ec6790cea1a1228dc5170d2d05b636084f509d60ee427f86790ce615b41de85170a2a144434b806102da146c59b8b311682150c28e86098c1232ba28dc51b02da1b0427a84eb0772145c34b806109fe19e4339856f039e15b41de851d0f3223c431b876915751e6627f86790ce615bc0e7856d077a2cf455f8a59038a1f5a290c543195d146e28b86970a2219cc27f86790ada0ef45978b350a861634657416d8a2e1a5c28885150d8213d427583b90cea05ac0b68b2f1662294459a86371262071455b416d82da05ac28b86970a221b0427a84eb077213c447688f703360dd428d88f10b1a148234bc30706060bf417a885f073a23ec52145218ce613fc33c8a6f0ad9146e34b8b3d0f32148428d882c91f70e5c42f48f78a0635d418384ff0cf219cc2b782f503c123b60c785150a2e13fc33c86730ade073c2b683bd166e2b942a1839706f61c8438f8cab199a36ec51c819b02fe2a8a436c675165e2cc45708a890c6e0e5c23389e290bf2b8c1cc8a52905b19dc33a89eb0aae24ba3fec399195d1e6633c86770cea279c4f285a512ad1dfe4b68a508ea31dfc3a0451d8cf219dc33a89e711fa14744f5470d805604a402f46d19ade158a360c4ff16262bdc33986790ada2c6c55a8545077a1b0465385170a222b7c5b98b168d83145459043098c0e19d418382fd05ea0e34019802d0512073435b86190611) (ReplayFast.packedGroup 6 0x5940c78007004e289203ec3ff00f91e6612f825703151e4e24a84bb08f11e2e1af83368eff007c01284090a791c2e1cc870a8ed30bfc17b8257039a05c21f9c1f307ee0fca3afc5090a0616fc2e282af04be013a3a7c30f0622130c1f084ef086d1d2625183b48e7709640fb818503611c6622a844d06711bde0e481cb009d0cce1878333036e0c8c24e813e870335ac2b885730a9a0e022c3c5870e76355a379c3371ad6113c1ba46e98a9e0f641c546d584760632365c18b059e095c01c43ed8a2e05da12dc3ed04b6062a1f6c01f07de0fb2363c37506711b0616c84cd02a9184e54782570c2501f60fc807d01651af631786330b32193a35bc56d0d2f15d40fd8d568d1f12ec02e844f089a04fa0dbc1b7098604fc226805c8d0f145c4bb838d0646115425e849507f60172145c4bb05151a161cc83188d03131c1e0467d960e190233cc17904be05d20d5c1ab02ed19de1a583188ceb024c009467383360aaa31ec1dd0319186624e805c855705d415581768c2f10d406c46138336062a308c5e70bda1144302460f8de61bea304c3430631176613280d28aaf155c29445d18566013a145c44f05150ede24b83b68b9f0eac1aa805c854b07f4152804e8b430ccc1f0455f82ce05940cd801e8aaf1b743ae45558986017228ec65b0bc913e61cb837a89eb32ac65f832f0ba20602278c5e11b450e0e2ab838289d7114430144d38a9a0f1a243c2670ded0e1612785a50be90e0e0f6857a8703131416985e30ccd0dae2a281b886a30acc326430b832214a43af81808613113c22e80d8860f14b428542fd878e193a17aca2f01c10a4e0e28db10d3a06e20b9c51102e5068602f805b03fe02d201cc03903410a3601c8a72826300e4098427f807209fa145c039090d06de01c8350834b00e46a3416d8072355204ac0391ac1017601c84f8809f00e4185403f85160bb41464039807200fc2a881a50b422ad433c86750ce62c6c5668545196e32ec2b781cf037a09ac13a862f08ea2a1a01ccab5052619e401c803f0a0a19cc2b7867d114900e601c8b2d04ee184c01f82930a0a19e4339856f114a073c4b883bd162601740b68acf15861c6c65b8cbf19760cb40dc8345037e24045154039965a0c1c2a0805d05fa0bd438d8cb7197e32ec1428b2d060e150401c8095007e0a4c28286790ce615bc45281cf12e22c4c33a89bf0c1626d41c0899f0ab606dc184867d009e2222184c03f052614144b883bd162632c2183c2930a0a19e4339856f039e01741838b2c80730a4c28286790ce615bc0e7805d165a00e4183cabb0a9232f201cc03f0526141433c86730ade229433e8b1302da13d42788039037e155c2ac830706d6134c3a789010e310c1e01f82930a0a19e4339856f114a19f44b88b13062205b427a84f112020dcc1c18322807300e459685410526141401f8675060e0bf417a838509d6013c2308309075a0734142892489d700fc14985050cf219cc2b788a50cfa073c4b883bd1626017459684d30612118430f878b0f2632fc34181b7155a222419644d389e213d401f82930a0a19e4339856f114a19f4589836b02da19d427582fd05ea0eec2698719050a2662269c90103360154011438580722cb42a0803f0526141433c86730ade229433e81cf12e20f64589805d09ea13c417e82f50c16155431b804f06d60e141428cb70a3a32ec26981b71112265228ec2fd05ea0a4c14284f109ea00fc28286790ce615bc452867d16260dac11489330e32264a1c2c2930a0a00fc5898971077a017457d86bd1661013e01f82930a0a25c45968311009e0c241c28002809f00fc149850512e20f645898b2d0cea0c1c17e82f509a60eb40e682850d6d00e65968541007e0a4c28286790ce615bc452867d060e0bf417a8039009e155c28e83ad039a0a14493451d89e213d41498505007e2c4c1b586790ce615bc0e7805d05fa0bd465b82851976266c0db88888a370e441de838a89c711f4474448381ea2272149c03f062205b42a7850a80bb2344596403f80ba00fc596405d80ba2c6c582854302da217c2af829309060ef42c48781148a2c1458d85431482025c52b44cf89720b1c6b2430389720b1c37f42bb923a221407988be852719d433984eb09c60bf417a828308f218ba144c5550aae2432090c68512cd01863aa87730a522b542ec404f8c7a018201fcb1b007e19f41448293009e00fc582859102da19e433b8535067a151c66a404f8b2219dc33c816d007e14dc0c7853500ba013c58285470cea19cc5728a950c6e00e438d86a31956073c0c085730ba6173c0904293807e01740278adf160a00fc28c805d009e05b433c86770a6a14dc0c7833d09ea13ac1da8b1b0526017401f816d0cf219dc29a835f14690a4e1cb854711c21c1438386930e46005400987a50cf219dc33a89e713d6095422583f703e617dc1f989910f050a2658d805d007e19f44f68d4909ea13ac02783b50c0e2c1433a84e308ee0a2415d8b2900c21d24305897a8513017401f867d13da352427a84eb009e0ed45828b0b0d1e1ba41cb89e9152a08bc5604141832205fa090c333140500fe55a8b17160a0484230860f0c3205b401f85470c0e0a4c65b871b19761c8c3aa81bb02820a24363818f0a4e2c6c2ac8cfa8283048427a84eb077201740b687e506060c1c05b82fd039a))) (q (ReplayFast.packedGroup 6 0xe2a278c58b0b5d0a36003828c8973150c485410183e6040224fc2590ed1121e2a68d248907150c27c41958896065223ec493105911ae2898ce688cb153444e4463838a0daa215c59b1a2d0fde2cd851c87e7152c1bd435188b6121a17ec45109e10b862518350853b145c191429989ea14a2137c3ff01650946159849f0c99091e187850a82030fdc04e86af020108d611f818c83e307d40f041ef82ba09346a941e783ee0b3c0c281e0832b09542fb413d9ac61caa09dc02d071901862f88060823f196c31941179956083c0c1410387b222d2080c1f30af503fe242861508d503f60d7817481eb14342fd853481e3150442f400782c2058c08b800705e60bec1808305142103963618122800f0394081800681cb001c0b0816301ca03e443a40e581fe001e0b0816301ea235c00389b501ca0b1c16186bf0ace2502072c16301ea225c0b088d70fb213dc1828007136a355c07e847d0542124c0b2886701ca26dc22582550202059c41880f102ae047c35f84b90cae1e9c3d487470e020fac0f389a50ad2250208fc1671062058446b81570ace15944a089a503ce12dc1f586fe81fb0bec276864d09a6193a003c16501ea219c07289b7089609540808163112e059c418816111ae055c17d84ed03e60fdc09e847d0c9a193c07e819505320a7408f894b123e20e4003816911e503f63ec816510ce059c418816111ae058c163813b05860afc35f8a65128225cc07e8005000e1cec479419583e620da09ec1f3089609541508195027a20da070cd8701c1065624983f703e1039608080f50fb205944338163112e059c418816111ae03c4279830102ae0bec276826f01ca0944123824d11e625cc4a5860d046a26d435f83f7097206543278601090e11f42e5899509261124267419582ca219c0b1889702c2235c0ab859f0b7216dc4d5847d091a111433e410181ea1f640b088d701e2058c17d84f709da0c14338866b0cda288c4da86bf08fa188417e8d5681cb03d41f9826f03de05944338163112e059c418816111ae03c4279830102ae0bac6a986fb1b0e1e5c369810111e6001c07289ab05c2181428c8194820303d41f9826f03de03c408043f38fb2058446b8163058e0afc35f823512e509be0b180f5112e058446b82fb09da0a64150894b04de11f2080c16510ce058c44b81671062058446b84f302ae0bac6a98d870f2e04044ca848705c226ac22280e08203361c224810085c3167c2da847d092619020f7c167106207bc0f988f30c1a26d216ec5dd0c0609ce492860084df16dc327423589e6139418082f30bbe180c4928da28203002439540f581ee03d207ec4e505e61884356892481eb05840b180fd10f103c6272816105e6059430380f10cce03d42ef85dd01ad03ee3a08737085503d607884ed05f6181c326816102c608d407a810101f6185443d40f58c0e139417986670b96059c0b1848304de09cc16e80f50fee0fdc1f588990aca2252139c2730896095427682fb0c0e19341f9866d08ca118c0b3815702c613dc18287510e8e14643c28d570bea18e437f82e101ea1fdc0f9889885c3059c0b0880503e62362137c4ed05f6181c32683f304e6139417986670b960b84137448382c2058c46d80f511350fce0b0816309050b860b3816305ba03d416187f7111a0fdc2b3889885bb059c0b0880507ee0fac46c856511a909ce0b0816302ca213407a885c84df0b7c16e82e108ca118c0b0815702c613dc182844b0ea21d1c28c87850eda355c2fa86370af6236407a8898846b181c27282f301e2199c2e584ed05f619340b384f7060a059411a8d570c3a09bc41889b910ce26dc4da8255089607cc1fb83f30d1a0382137c16702c2055c137827310c203cc47388e9101a178c472461d82ce055c0b18165112e22c445787fb10ae22b413782730bc719b412a844b03e60fdc38083f38f0e1dbc2fa86370af508d630384e505e603c433385cb09da0bec326816102c6146430e827904de09cc31d8235115e03cc473423590c2172c0b3815702c619bc12a844b0bee1dec3c187870de2264438088e30ea20fcc07984b709661fec45388ab046a079c2b585e311150fce0b38161101a0fcc0f388e50ace2302471c16702c224a4079880d07e60fac472856511c524a60b381630ff60fcc1f588ad0aca229a31dc27b09da0bec303864d02c2058c49488b10c762ae2494c0f3092623a2430c16102c6059443080f310ad1d46337825508961d442fb461d82ce05840ab816302ca235c41889b9112e219c4db866d0926095422585f70f061e144c883f3136a15944d284b707d61d1a306c4f7060a138e2978d5681e305840b186bf09da0bec303864d09c624a40b088d702c603c444b44e382c2058c30e860d09c524a60b081630c16120e24188dc8d8f241436345538682154a493c49b026d24962698666923b07fc05b490d9ad60a2c19b4909847e18f2482c33907f635aa47ec53d07fe102c2b948fb871a0fe41c748f7838a0e7442048f186b20ce2476c40d0191238624b813f08021a3a468c5511b4d22fe1aa8d4a916b153c1c7413f861a04fa452c16702c6016a257c30102c20bcc0b280d3095e035244ec65b0ad9222611580d6910b05840b2823f01a521b619e802090bf18dc2c686d0908324e42a58cd6906f038435a86fa905b0a8432047a582ce) (q (ReplayFast.packedGroup 6 0xa253c0ad012a03fc558815d00f201cc24f410b821a02cc2708155020a127a083c0ff094e02b404a804505a22ac40ae8157140e27840278105020e042c0fc85db83ee007a253c095008a03fc17f82f704b2219c0a389e0893f041c085c10b000504363f787ed03661fc2056c095008a03fc1688157093e279204ac0cb01fd011607f80cb02ba057c02280a300521eac001404581fe0b440ab809500a201140568053021a013c09782b502aa130426580e3000605743dc87bd0f661efc3dd855b06f22c22086cab101fe025405689e9008a0144168815d020e000c085823703c1042e3d981b30f69041e3db8002812b03fc1688ab102ba055c0af8a09003e1fb412c81e70fde06cc3f88107012a1b040aa8205099615ca07fc15d01ce056408580ff0056129a085c15d02b2039c24f815f0fd6042c42c81ff02ae0ac402782d30a7a1ec407f8d7511f9042e0ac815d01ce1ec407f8ab10bb6042c42e810d1419176e0df8ab1093e057c0ac815d01ce1fac3d880ff02ae05c4156853d10b606cc085885c821b079c0868d7a8a7b0b3c3b6410d821a000a07fc0e701fe05640ae84a78f62000a07fc4a7156205740ab815f02b200a407f80e70fd602a403a885b03662174153873b0bb503fe2538029156205740af81590a7a1fac3ff82b1125a03fc403453d894e00a4054847f02b20574073885889ab145c0ba44a781ce14f2171c40513a60be405940ff82be05644938137017602f440684a71002202c40880ff1a3e201207fc5a909b2135417382e309a2057c30a86410f2a1e6c39c8d270e5e086c2098275062a28ec38580fe8a7b05740af81590fd6184c15880510a7a13a409b461382be05640ae87eb1562055c42c89e710ba06cc42d82cf03f20784309804f055a2a3a29ec0510a7928360d9885a93a7014c4e94a09803e09644f24a07820e176e2ed80c6940b101402984a50771280e253864e840f102c1034a01834e05d24f2c2b1009e07f44f249ed83fa11fa4f5c1ff02e927a608389e7854e347a4f2c1ff003d1cee12b873a8dab076c36a48d591aa06e24f1c6950e12005418d80dd081a031a3bfc0e70efd278606180c7094204da4ebcb99176a119c5e149d5980e2f2c2338bfc93a7129409b4207840e02ca4e7c2cf03f6013a1fbc3db143d09761fb84870856097428786048d7f153435f49cd892a113425d805c939702e45f749c9946e1712166c285059a045230ccd4b0646113430c49c5847a179a47dc3ad064519ae47d84a507750a4e2a28292899f19ac2674929862224a212dc2ff04b5147628e89769373162c58e45bf8a1a16fa458c03311611fee01987fa879b153c1e649b780662f222d7c45d0b5d26ae0948112934b0c3c66249a3805a18e24cdc54b0a8a31ca4ccc2050b0d26560fe82b30399264e1ea8336931b0f546b545ab8a2216aa4bdc1af02ed25ce1888d8492e308bc6774967871e18942b648b18aa222c23fdc5510ff5255e0bb817903321bda4a8c54f0e5916fe2cb85fb0b7d187e2a0861e929701f401146e38dc6071a4a3c2030169250622b8602926711e4003492f833a05d22dcc5b91852151c61b45b98a92152c644428785e613b417d82870b7124ae2c98c048ce719ac4c6455f8abe19ca492c597124924a62a88d24924b17ec2e249078452241c381491f877a2b62483c177037e063c483490b8bf6179247cc5fb02f21714128c2510b811b2e61b8595181d19ce3398a69033624040c5817703ea0b3c3cc804e8b5716ac0ce81770d9605d2479c7990071098e13184ea8cfb154433e46398a9e18e2474cc350b2230da473cc530b163142472c51118ed238e2c7851518f523862788be891af162c04b48d59a121582460c7090e4a281418c442f885e22e61ed8d6a916311d41c648af856618b23a8c545181919f633e847108da1d42456c33d1ab919f61c7867d071922ae16781e0914f09e4613489d84ba181244dc1590e8d0b6e16d86fc913315dc23248978e5e104244ac1c5037522360e288389117145c5c1487b8a2a325a43cc5150a22324243ac51517211c3e1de870e906f20dc3a6478f8f1e187a433c01f07de0092430c2011aad217e1d086c480e301c419648398a8a06ea41bcccd0d8920c62c78595193d20b62c78bf68ff711d41c747f78d2600523c1c3430f05016605180588fb3066c4fe47a989fe1ada3c1c8f90c111dee5d3859517851dbe1a188b88edb07e4027469789fe196c34b84648bfb17f42f34769825203123a8c02d0b9e01741e5838a8cfb0f4c2e7418783ae061a32bc6570a8619f2181c1590605187e31b861e8d1f1404347473b8592013a2e7c3a90b9d1b0e16486c28e6f150c1a18cd48df7119c66f4555871e23ec2aa45d9846e17640c546c38596063235fc65b0c551abe0b2816301851ab611f818a8d1f196c2f34687883e1164061467d8a962e8a32bcbb70a8a2e7a1e6c02d079a0ea41c5463b81ba005231cc3d5071624341c746218bde0fda30ec4350671183605c8b988bef17bc2f445f587aa2b622f1c22b0855173e1d7805c8b7311ec00345b583f201622d7c4531a2915ee2a581d280c3162c03043038cd60c0a267c159099d14961888524812f150c04b45698a86338a098c02b0261096e0cd825a8a3b0c3447043338a2e0cca289c30d0d1d06de18681b689f30d4c2e744f58d0e) (ReplayFast.packedGroup 6 0x3cc07c836d110a2a6c066830d0d5e050c0068a33050e35d4533806b01f20334357830d036a03cc1b6888502862a6c00682871aea299c519816502c6031419e831f02ce05d40b487111a22001c58f816102c600cc4588113022a2cac13584610c3e2c620b4c16102ca0cbc21080d482cf0c040b3816305f60c14179818f02d235042578a4d00db05fc049871680d70c0417d830d163e059c0b1830505e60a7414d818f02d235045268093095e05fc1bd86cf00d61a9403644af83aa2aca1bdc06f1a3205fa035c16102c60ef41e1806b160605fc01987fb116a1b340898b2b16321184688826b0c3d0a6e1c88175037e121c59580f116310a1e2438286801b059c0b0816501a6035400f822b084206bc00641438a2e033207cc0f3065203e40b0816501a603542f0842104562214079832902c62a6c14d814314650db6079832901f10c2e12080d681f313cc272816102ca10dc06a40f382c2059457980f30456034a079c0f9164a0c3c0da816302ca03cc06680c50d5e16f42d9850b06160db2079c4af01f22c9418781b5060205840b182fb060a0bcc0b280b901aa284421080c500fe000c20e8b03163e2acc07985170a9605d40ce89c716290db6143816102c60bec17984ed050a00cc089430b8aa22c64559809716050a1e2728286836b164c0da8b2514660a6e0b0816501a60354115823f084210d454d8af302ce059400f8021031e0cf404d41b58b1e2c7c2c98b2502c2058c0b280d301aa08ac11f8421086a178454d814382862bcc00284f309ee0db456d8343013614540c781910a762c52098c39d038a03c207cc16102ca10d406a4007800e03cc35f800281ef152c0dc4007800e03ce17d830502620732013c5f1061500361808167060a05940c781b110da026a005ccad19dd001e0b38161000e021c30983bd039e002c257830102c60bec18282f302ca1c2c06980d502260454115842104d6118467e8a910eae2aaa005c007095e2bb454c8aaf037e059c0b080870c26073c1de800d0db605840b181b504d6044c005400d82c2059465f8cab0662060c2108888801703cc5404007895e06fc17981f1004e001c5768a9914c607540068a8100161b6c079c1b504ea2b1a005c1d502ce05840b2800a801b001c5318027153207540df816102c6003466081b4801b001c5318027153207542578aed05e607c40b3816102ca1b6c005ccbf195633bc0bf822b031e03cc51880d708420cbc006800b0fdd03ce0b38165003d001e17d83050ba212bc17981f109ca13dc1f0802701e606fc0038461108209ac07b8a5b04ea298207bc16102c6044a003c16102c6045400382fb05e60a0a079c54b037e059c0b180f307862a5c59c81d50dbe1c9407c87f5053603dc49c429b85f60c142e840f98a962ce436f872503aa0f0c0b0816300ce21cc07b837d072200ec4528a4681ef11840b0816301f2045453e40f38a9606fc0b0816301e61c8414d86bb0fae09ac0ea80f706f50a6e390816502c20a6c0df8391114a00ec51f8a471672075436d8cbf195619a2390c16102c6223c032887681e706fc0b3816102c60bec182881d10121fe40ea80f30ba30e4445281cc81e705840b186bb04d603cc1bdc11314ed009e25784e509ee0f8417981f10602059c0b0816305f60c140b28aaf15222aac52e83c30e721fcc2e8805b15720e442a1867b147a0dec19e84210e4232ac06b822b0302063c006802714511ce60b082fb060a059414d81cd02ce058c0b2805b15720e442a1867b067a00240108a288cd305fc33487a489db139417d84ed05e60a1423b80068e17139417d84ed05e61c2a098c4e509da00ac23c81308e170a0c49946bf89e613940b08165061e034c06a823f086d184e0b381610111176e2cd86be8ba30bec18281cc826313cc272816105f613dc179800702620a0a253c49f142a22fc02e449f882a106402e42578a2225ea10dc267040707f40d841b387da05e40cb85d08217144408541a7820a063416a804e82b7145c0d389eb004d055e1cc8cd0821f116406b410b8216357a086c3ed02170a940bc41078062023a082c18b03ee063207fc203016d03f60b4816b0b8d034628880fc815b0b4406c40a98486082410d409598fe119c5ed407f86223652022c0e7008a01fc0ad815d02b2211c068885505a2057c3f487af0006025442481ff008e02cc13783ef09c210144298d15109e0554428832b00660444575837910ad02560ae815b008a1ebc0ac8847156201fc001815f0fd2025420480a901660be40fc884b036621340878d1e8153056c0ae815f008a1fa43d78159108e01fc00182d11ab20124016815510a21304265885710a60de453f80b9158902560ae815b008a1ebc0ac8847156201fc06888550006057c3f4884f004a080c0f3884b0366213449f84e10982132c059885710a63454024802d065621441bc8aea80ff056c0ae804502be1fa40ac88470f5e01ce0398002808b03fc168804500fe0ab40ab8257009e02b40548107020a14f40ff8ab113d202540ae849e820f055426e8136815b025407f82ad02ba057c55889e905a2055c12b804f0bb62794086407f812a03fc558815d02be02b408382a7021601fc0858107054e129a085c107054e0be40568095008a03fc1688ab102ba057c30981e70215184e04a804510cd01fe3d5810d00fe))))) (q (q (q (ReplayFast.packedGroup 6 0x169412780e3132e111c1fa82b1124207ac050800910d202740af866d05da04ac05e89ad0916055435784a90e8e1cfc3c28d370bf20d2c209415580c60552097c2a701c6265c1fa82b1124207ac050800910d20274031815f056a26fc33682ad129a0bb422f812b026604d405e89ad0882122c2d480f9133e04bc39f8d3708260c4c1dd815589c20fe40aa89a700ce2362097c4a900ba05541fc88d9096e269a07cc3910ab60c541908b8481c70ac41538921056a26fc14782ed02e2267c2ad817309ae038c27083fb0812269c41981eb007a071c354809d00c6019c14588d9136a055409780f88517018c03388d902120552139c2f705da0b720f4c27309d503e64d3899f08c20de45c5854f070d038e1538173087a26cc0b884d701f210e415a89bf056224844cf855b05f20a2c26184bb098a269c4da89c10c5e0de43058c8d01c602dc5cb803d106505ce15382b5137e0ab44a681e902e6269c1fd828b051e117422d8869137a09342d2843f04390a2e09a805c82e707a415382b5137e0ac44908171133e156c247866d055a253417b828f07ca03e414582db052a191439e89ad0b3e26f422a817285b70f943ce879f0d121d1c25884b7096a12b44d988d9138226d4227849b02120174360840900c620cc0f5803d01390a2e15382f902be20cc2048133016d07a615382b5137e05c44cf848f056219b415684a905b61e7c14589b30986131c0f442db89be0a9c15a89bf056224840b8899f0ab6123c156894d05ee0a3c322873d0b3e26f40b9c35102e618120b6c4df09c213740b2816d1382182c4da428b895226fc247866d0f2e0a2c4da84c1097a23644d3815907ca1cfa145c9bf0cda123c3cf828b13821e543d1879709be12a4490855b08c218bc3058b3b0e7e0f944d384cb11b20b1c32a85cb0ba617344ba89bd0e6a14cc0b9428b89be12a427084dd02ca13340f4c9a711b20f9444d4171854e0ad44df866d05622484156894d05ee0a3c252840102e21ca425484df051626d424282db0e7626b40f4840f0d66136430589c102ca13344d388d902b21d0439f86eb07d623d4419824b053e001400c872b10d11366242866883d30b6c15382b5137e1ca414589b5090a137c25481710cda0ac449082ad129a0bdc14784d9087a26cc26384c511b22704163860b0c821e543d087a30caa172c301853311ea092c0f4870085b70a9c4de82db0886112c1c442db854e26f420084a505b61ce44d642db854e0ab44a6824f056a26fc394828b136a05c420082b112420a3c207877d0bf2146416d879b1a4e049a16dc2a7056a26fc242828f05b61902207c48509be12a4252866d0f2e34dc320860b1382059426689a711b21d041dd8313081d1ca620084a5054e0ad44df82ad129a017421c845d08b621a44de824d024e10fe07086ee85170a9c14589b3087a05c425282b5137e19b41588921055a253417b828f0952137c25f84c1097a270446c89a702b20b1c39d89ad09161d0421f89bd0dd623d412581e91a651bae200853306a2180c2cb86eb0b8d10fe21e82a7056a26fc33682b112420ab44a6828f049e17341c287850f0e1d1c38083eb03d220cc47a801b053d05c625282a7056a26fc156894d0b3e16942d489bd135a115c39440f9854e0ab414782b11242267c15a89bf000a03e4419801b02e103e62ad81eb01f1071e69d81c6887b0a9c21e40f9807a03e216dc2a70c1627041588921090a19b423082f705b510f621d843f071326b4171c0bd10d10b6e26688d902b213244d384c51366137c25486630c0626f421e874107120ddc45a810300660b8c419806707d60b6a3a0c159006e014c41981eb00ce0fac6b6473b894a100439cc31f02660eea394c31f083d1c961fc816c85670abc15981788e430a8c165804e8e2f0e6445b438187020632388c18903160fb426a82cf000d1c2e0e284b90c2a06ea37bc54f075a0692374c183195a03da371c45101b11b36394879c8d7f131c06946bb898a15d2357c0eb00b9190e24f8d4a87e30fc4247809d0c861e5c35446a583aa0402056c0ad02a90396072879e8cfb093439546698c82225c3cd4639828e044a30cc8970e81184e002872a8bd70d0c57745e19ad6241425e805c808f039c3bf8047003d012e07380c300960ac44f045d18002346a2e7c5330ad617aa0d1c0e701a9067e0cf81a3009d047e2cd854d023d16f61fc836106450d7e18780d1035e277c011c35f004516ce17b825f13c116ae22684368aab2fac13b8bd28a7b0fec20384648a3b1f7c2854513879a11b402e4007800e23ca27cc0070a7913de0038618893f001c24f41b3800e06ca27ac007139d129e00384a689e7001c2aa44ed800e2732272c0070e750436003810c8217001c08541a7800e069a257c00713c90dee003895686db001c2d54349800e19f219ac0070b9d0cce00389a2860b001c31c4301800e243217dc0070ded0bce003875e8517001c14542a5800e147214dc00706650a1e00382a484ff001c28941b7800e06da0dac00709f1069600384f48073001c01c4169800e09fa0b3c007034905960038d7280bb001c02e404f800e013a081c0310205058e02a891c829b00bc0a6834882c3150427e41438b1a187a07cc6e3014103ce01886e8819b06fc19a406b8a861dc2005c00b1a01001e0038aca801b14444974007836a) (q (ReplayFast.packedGroup 6 0xe441d0831b1712103401581290ec605bc02f41238246320a092c24b024a092c1a085030e3632fc19683c31aea2ef2125c543072e20da102c12702da145428184fb0b1e321443d83971aea19ec5df41ef872e19ea0f4c51509f6164c2c78c8510f632741cb81e5886a276a0e3c39713ee15a20c9c6dd0e120cb428d831882fb217c5a14173877a1fea0b6c5031b2a05b428b8c6082db145c63385150a06145c634858f1aea2ebc0b68c5f0f022e0c0208c1a82db140c0b641718c6e187c10685b0808307141ce85430e9a1c7429086990d060104034836a82db05941ce8d59111505961e1852082c70d0446f86c482bb19fc062415589fa0d146974145828a04944604145824a13f209ec033060904be0bf80690025049e019833e824b152c61841238a8a30a207dcd6b120a059203ec48d00f903e610284e281c7196c2a6856e81c319b415c829681bf0b5c33340bd85e2199a057c2a9009d028618686870191027e133804e813b0d9449d407d85ea048a00cc2f9003202dc66280b480f305641f5806700f101ee25580fa80f312dc19d405388020172022c40502c500de22f82690c01005e2ee8451098a07a2004c2b5055a0ac415382f9129a26fc49080e3132e0024419809d135a00dc00b855b133e101450289730165005e15382ad129a0ad44df82b11242038c4cb8009106602744d680370916110433687db051e0be414a879b0f3e1e843cb86d300a6101414f80b3008a005c4d383e70e8e12dc03988d8802f01f403d894311b20b0c0f2870103de092c434801711e90116002815902ba0b9c174804511b221a44ba8079002e250c47a817d0325014e4df89ad052a1e6c39789970b52122c2208325133d00de01b8053133e156c1a786cd0529027609982a70562248404f81e512860b94174809d001220cc0718997056a26fc33682f905da02f403e8869134e0f9c09280a111b201e405980af080a184c4cf86b51b39028617682a7001220cc1588921013e07944a1807d134e049416f82e9013a0ad44df87db055a253417c80a11366113406f80b300ea000a06fc7db05ee0a3c270840501be267c3d3879f091e156c322873d0b3e26f430082730b9619644e040a185da0a9c00488330562248404f81e5128601f44d3812501c6265c1f380bd10d20b9416f82e9013a0ad44df866d055a253417b828f05f20cac070879f014213bc202899f091e156c37e86450e7a1ccc2cf81731379028605980b700c600140a283a50e55027e25082a7001220cc17c82ed013e12a40998125134e0ffc137805d00f61134093409f8266027425082a7001220cc07189970562248415a89bf055a253405e8869013e236407c80a0813f0be4153800910660ab44a682b5137e0ac449080e3132e128404e80bd10d2027c05987db00e5027e126815d0cda0a3c17c83e3080a037c04f899f0f3e028424788d909b61a3430980af00f2250c15e82c512ea04bc4e040a18f3e0564336828f05f2093417582c7057e0b0c4e08975128601f44d383e7025e02dc00280a0825f0bdc14784e109de10144cf848f0ab6055432289bd0b3e177c30040a1851e02844d9872b06561ac4399842881f3056404e82a7001220cc15a89bf055a253417c8d8701be02dc00280bd0cfa21a206fc66d07c6101407c87468143113402e84ed098613144da89a7138212141f38302813f19b41f1840501f21bfa04ec2a701c6265c22482e280130a9c071899700121104224838880130a9c1588921013a00f44cf84a5006e038c4cb83f503d6057c15a89bf0cda0ab44a682f7051e0bb405089ad02e2002406f84df025e12143a387430f3e1a242e4809f027a269c265816d0992236432089c1099e167c2d285cb0c0226f209ec4e107ea019c46c84c713660cac4be834c825f137c4cf83f5136a12ec39284c11366269c46c832b00ce027c3538d0b0791037e17682a705620ad4156894d01c6265c04e8037124200f44cf84a5014226b44df8171027a269c0f5812f136a0a2c1fa8009013e1aac35a80bd01be21a2004c00905c504be1fa815f0cda1f6c17b828f090a1d1c26d87a70f3e1a340978155137a071c4d982731382182c320859f0c020bf42e58975058219520e3c66d02be0fd424286fd0e661d1c3cf82f7051e0bb419581c70c82167c0b9c1730c01071e303860b1382199c0b9c5cb084d055633687470f3e1e1414782ed049e16941c286ff0c82172c32986070cce2702097c12f135904f61fa815f137e19b41fc805d08b221a4126800902aa26d4242813c82e312942548125134e0fe402e844d136612ac0aa89b4824b12a425884b7095a04944d988d9136a14943c94127936612cc46c40a1851e0a9c15a89bf01c6265c1588921013a00f44cf82ad129a16a40b8886902e6122c3368127137a117c33483f502be181c30c84a50952028402e83f9134d05ce24586ef0e6210420b8c5a9049a0024395857f0d6505561fc8d4c814312a42568125014104be22c8869001219f2092c4b7095a236408489b481f3123c4cf409d813a0a9c071899707ea0ac449081eb056a26fc156894d01f226b405e88690892093409240f98d5234dc220848b0b521042050c47b1369027615380e3132e0fd4158892103d60ad44df80a1001221a409980bd013a26b407c899e813b129415382ad129a0ad44df812f137a) (ReplayFast.packedGroup 6 0x2fa42ff85f1004e207c5e583c103b6347450b80db009e079c15540ab817201845eb804101560c8c1a9849f016710c445c40ab863e0ce4026c43100e60cda024c0b900c22f5c1868041000601245ed80ab0fc9012605c806117ae0c34001841d17ce163c20c806900820ca4024831f06c6127c0598b99009a0ef41e18be10a9e0e1c13f84c10345013619e832900e20cb409c871303461d9402640b382a200c40d18be1179e05940264049817201845eb830d0006039c02083230042056c2028049016600c403a8be100222f3a026c44f0842146426e84e108660dcc5f480e70d7e08ac4378be7083a0c9c062804d0cfd024607380d280e70c8c6a583f9093d005638d869306720cf400a4069817201040308bd700d22f6c048832706460d4c24f843101aa02fc03940d5817201040308bd700d22f6c048832706460d4c24f84310fca073c28c817702f207f407d8be915b208d426581b101d2035207dc0b900c22f5c020806917b602443f28b4b02e20c9c20e8be70b1e0c8c1a9849f086210641aa833d039e17c4013852917961d540c6823b1a3a35ac2f081b30e3603ec08683d30c5e16e2048c0b900c22f5c0348bdb01220c7c083c33706720fe414d40ab863e039c3ba815b080a0124059849f086202aa048c0b9008201845eb806917b6352c45f8d29067a2d2c0488be70b1e041c0e1c92d094a0c340018179009a0a52083c0c501ba05c400a86930d2a1c6c3ae810682e3063c0c887111795041e5f3830d0a5217c45f4843504ba26345f5854717c10246048822901910246496870280e703542658d6a80d302e45e780b900d22e640308bd7061a01cc6c28be080e7073c05c80691732041c0308bd70082152c00885950b26163c5f58be917ce10741938391150a153432d81c28023152c08380b9065201845eb80410e361d3465f86930ee61d2c196832f077a1084048801101ce0d8c1b381a302a2127c02e8327094a0312008c091017201845eb830d169600440a88073017201845eb851919ba2dc40b8849f06e6081627380eb02b905c605c806117ae0c340208401080e0c9c2b9840d083a19445f3817117d217c4278820b0bad05c62438555024e2f92048c0b900c22f5c1868041064611ac6a58be7081a02ac5a5801102a2127c1d88be516e2049c1068555090e2382008c08d01aa024406e80108157039c0d1802102a202ac24f4107817201845eb8041067a0d142358d4b16962f9c073858f00422f3c055849f02a2034c0d1822b084210cc2618be9020e21bc5f081658eca152c3a9406981722f9405c806117ae08e40b88063008205945f0820500d108e60e780b90b262fa411a8bcb03aa2f3a102c33d068a23ec1918b4b074e0812034c171017201845eb82730e361c7465f869f065a0ef4034854f06fe2dc46d88bce82e302e40308bd7061a01041c88323064e0cf4206841d17ce163c134816d17c209cc38d874d196e32fc3aa87730e96344419683bd179e153c0ea838717961184145817117d505b61e185430af901860b6854f017201845ed826f077a0d041968cbf047205b418880411a4a2fa42c9871b179e15145f24295855a04da137c0b902da0c441378d85173109be05c806117b609bc36287050ee61d546558163084208e41a0816d062201041458bcb052a2f3a145c50b0b1216641458be6852b02e40ea89710306178c5f4428b9a4a2fa42f885230a5215dc0c7856d1b2e062a137c0b902da0e441c5802d16e20e845f24239817201840b68beb0b2a2f6c5f5826f077a08e45e78be70aaa152441b8cb7072234441c384610c3e2f92137c341065a32fc38d8549179d08e65f58bcf0aaa08e2030c16d062202e402083d50a9e2b642858bcf0b1201845f585550b3a08e62a48d83037e1c0a030c0b902da0f5456c8be9066e0cf402083110a9e142c4c68431085a10842cc8be700c21c1418c8391070e11b4312805d080e15b20f2c5950be505b605c816d17c101863b980b910de01841178bca82db02e45f280b9072e150c0b685890b2a164c5f58be903ca2f6c0b186c5116e108438383bd0e460df42a6865b0856119423086330c5615d411c82a909e909b618486c682db02e4125824d17b5010605c8515008205b4288826d17ce2f8c2c7826f17b60a2c1268be0851702e4020816d04da14445f1851517ce163c1378bdb067e00b45e78b710a8a0e8427e870906320cf44c942738a8a2f3a137c24b17c20cfc0168bcf16e215141d0883684db0104134c0b917c907a61d0881482db010405c816c82e3163c0b8416d8a2e2f5a0a2c5950b1e3292013c22f004d049e2a2826c824b150c618405f8a862d9a020c12702da010443c858f024a017c47285030a22323c6ba8bbb078615a2092c5111901017e020812502da0e6402f41258a221e045c6405f808221e42c7816d0a22323c2a189db196630bc21a81c5192620e404b827719290106093816d00be01040f488e28083049402f816d00820e5c1cc8c790f022e3a020c16d024a017c0a28041049a2a345c3424d8a8636220a2c14518f1071e6b88cae8083150c6be8041038e308a020c33f005e071c0208bb2824b017c093816d0a0631c43c08d7519062e241d08c29024a0c6419e834b066e2d7c1e7820581ce02c401041258a8a35f202fc12702da0d0410281251906048c3a68837199a))) (q (ReplayFast.packedGroup 6 0x188c1c480790142140c16b856703ba12fc30381f7009e0a3c07580a901b60f041728301003205ac19c807d0b4623244b5882505be256203ec8c5024220844aa806703d501e62b38623076625a44b7818503ee0b5c027828f0c4607744a4824900fa18a44a782b70886028428184bf0ad603ac05480db0782232c17283010032256c413848900f102a60d88111000501f606988650362042444880ef00f902860ee8627097e06142858247078206c4084846f0152167c05042b18c0200dc37140a983ba061425f8627048e142c1e081b1021203bc31486230c0e02a43e280e50fb902a60fb82d7009e188c0c284bf0c4e091c28581dd0ace0c44303856b056202a41d243c181a6240c06d43a5819204d4095847881530c4424a85ab08f2036c077810901521f5407287c285630c443e683a50fa21f4c15884950b5611e406d80ef021203943e042b18fa60a3c3e7848b0c821e744c883830f920ac406443b38ce219b43378a12874b0fa41f383eb12a6006c411410f889a043a1c4c38912be258c2d1896487130e941c489f0874b169c2d489f4871316944f943858b3219242e0409f83fa027a1bcc5290bde36342f44075877a01d2106c58d0a921d320fcc0c701861c641064075839e1d9a00fc025003e01d40fc83ee86d7151438d43698a92218a1b2c549045e09dc005435780822dfa057c2cb015d097e12f872086a301546d9419f833e06221a7cce519dd0d3601589aa86930d2c33a433f8be2162c573433b883a031a19cc339067624d42d4893c8677169c2d289368673245448985a312210c6662a8467188d0ad615a8a0280a307fc028847e81eb0e5c6618319081a0cf407a40ad886a2b640d180e7099602b214cc34503221d5414c432b8b0614da0f5c1eb007a0fc2192c4c30b4103860ac80e080f710ec03d43218a8a2352150c417139108ce15b823280fb111403e41e58a9207920a6c4e10299039615080e4809b0d64026431d88e2144a18ac31112a10c4e20187488613165c48541458b260512181c54d07ed0bf6286892485eb0f7419b415d892e0572175c515120d0ba62a789668037102400d894685cf2d645d58093170108ce104823285cb0cdc21b42e389861aea16fc06702010b7626184c50ad90b6e1fe8574858f196c30842c587fe1daa148c44f0812017213ec45301a501ee240807a84ab0f643fd419584aa0652080c03d0ab20402054c291056e02a410486e70dea09f2072c47d09260392141c2cb021a0a0a161c631097e18b201cc2cb00710b06000808f011207e43904195832a112c34540f58b7e262407a409986d234b412b81af01310af630e8ad9086a08fc11a85cf0d590ae6018830483eb141435b857504ae03440fa82a9844a0732153c32706460fec24f429389c2153c14942a383aa332459c40ff808a03fc2048322853f0cfc0bc429b8252350214bc6470771056e1e983cb093e01cc0da8326823b0d5c0ad40438d323334021831d023a23b214ac295052e122c24688a2852f0a54450849313b90a56244848f092222a20a9c00107be054c0ef808e85270f5c35b428b874e0172143c38709da35aa137c3cb1a19086e1148703161e086c2e2410585461b0c082826e84ff04a406142738b1633ac278426f8f32013a0adc50f06720cdc2de850f02b509760c783ec84b300b437b404d809a23c211cc49d00b9083e0ce8b0e841b128420f420b855607320fdc54d08ca15d40fd88aa80bf017c5a8854516c105862c6816082270b24168811283df150c0f742058ece1c3c30d41e7835205d20e1cbe917ce2f9446b8be0836713bc69841b189820f020b8c029028e05c402781691a7105c601481d9014a021a0b6c02d0691059615184e482bb12f41fc805c8033102400c415b898613da0a8c2c902f205dc12c8286821b0bb417c81e081f70c4448d40dd8a8216343c740d583ee078417781b08167162c2f88a928157151c37d4069845e1dda030c65b0a9a119435b858504a501262c9858f1939005613281b0802302e4020806117ae0c3428c80690022352c193840100922f8405583b317ca150c059805d0386363c062870309aa03740738be7031e2d2c1b9858f08620052059c32701d6070c06240ab8022081405c806117ae01a400880411a960c9c0248be1067a02ac25280c9018a2f9411480dd01ce150c5f38b4b0b1e05c43fb871a815702e428c806117ae00440208d4b064e10040ae805d01ce02cc1b9404987220c341d583ad17ca2dc40ae80e701562d2a008c069017201040308bd7061a01245a580d506460e440088be111f62f945b880ab800600c45e78b9901260a4a008c0b9008201845eb80ab17b601245a58345083a2f9c2c780d506460e4403480fb0e3619ec6558b99179e004465e81dd041e060c5e540fb8a862f9206ac0b900922d2c0558bdb068a01845eb841d17ce163c20a841900820c3428c831f06e613841fd840701f6035421085ab065e32fc38d853f021a2f842a3848717d504361c3846508f503ee05c806113a22f5a06ac0ab009202e40308bd716962f6c1a2841d17ce163c03480d517c203ec5cc8bcf0022152c0ee871b197a045c5e540fb82da2f9206ac0ab009202e40308bd7082a14641b9840907f6138418f8b4b17b60d1420e8be7083201a4020830d006200b45cc8b710126153c1c3847b04ba) (q (ReplayFast.packedGroup 6 0xc3c17042198172086217cc02f13a10b9e2c98c7c85cb093461842e18082121a16fc30f1ae9045e38d81171979012602488e685bb09ac3ad42db80861b6216bc58f18650afe0b4814906990aee2c98c34856f102c02d42b18a9a166c32d88af052906f62a581bc855f153432d82db01c50a962fd83091126179a14ac65b0b36153408f862d0932193a07ac54301e90a462a68cb883e7150c0f9428f8e9e15d2145cc0f002230ba144c0b9188d0a1e01a800284f30c446ac426f800e308a134c55106220f1a0afc22f02bd04ee01685510622121c215868f08a20c7409d83af09e501be1de806e84c70d0c0c9425390c2038a127c58f177d0926310852882730f3434b40d78272035a123c0f307b20182122c6a50025059e1d6837f0276143c0b3832284870cf421242398172310a09ac593045e0d3a042c235047e2b6409a84cb010908ce1a189e2843b0ef42b4417f995632fc32d854d030205fc11581cf08561c3c2ba421980222f8a104cbeb0b2a2f4a103c22b0e2908060c887e683e70e5c6df41ef908a1b4430a8d8283db08bc3f34107820e0a7206cc0d9031e18ea0f5c22908d6007419d41e78a2e165c114841d05fa086a040c517009901de0408d44804706bc3c5835f1b5e008c03b820683c710d430b86c708be17a20e8c19b161d02b60c78b0e804b009401b853a810310d456c80ad0102068a0d5c21f035507061a081ee818b0ef406241b58a861d4a050c367014103e61fe80f883630fe411c419984ee360a0b6c2770b2a0da20b5c46717a5057e2a2834e82b31e4c24a8d2101b504de2f2889d0bd904d621a80da826714142b8412185c219341578a6a8223044460588a717990446090811104f63112090cbd104ee2f7a088c27904ea309a087c1fd133902f61d8829c81430d8c02e405387560a2a003c3d5017a22d419b898d0a9e0e1c200802d000e17d421880a100a6043c295810482032fdc05c8bca817b001c1828033131a12ec23d84e907aa0cdc016854f020217d408781050a221ea405e8586821f14c44cc410582ea0aac03c400987420022080c5f5014103961348c4e81c330dc31b8c3281bf037c64d85491861037e2a08545186d03160a089ef015102fe40d86768143001c1ea854f0ae215b405080de80a71adc06f86670ae20bc4129403b8ee61d542f889b90a4619442bb856c801333fc231400787aa014c15c854f07160cdc1c3846d08e22634227805d080e15b432f857100120d6c29e87fb0d0218a418886250a16188c00380c503c20bfc0f1802d021a25141ae80d50ca2073c131842105220cf4303824101a602fc14a878d00760384072804117ed0396072804118a503960728041189903962c589b90ef21dcc67a836b02822d9a070cbf316a630d46078027185d00ee0e0803b01c2328c0088c5681c307140208c148077040435c80e100760aec072893081c3205c3ff881310320924070410191062204438888710fe091407040c583ae1764112804e800f001c0f840a98322149a029c0a900120f543fd854f05720cdc6b58431085a014c1998301080204040da84a509460314067810f0c5e15d40828282821f031413083371ad610b41ba865f021e18c4280822500f2079c027410f8cbe0742054c3d506660cdc4c6844f08020d6408080a900ba129437040a989ba0eea004c3d501520bb417c82f7021e031c06485af026a0024029c3371ad610c4029400987aa16bc2a782b9070e11c419b898d00ba101c29e85710ada033c0f086250012062a087c3d50a9e0c441c9816d066e04041c38287092a0d4c0874101866e0c7c08040a981520f542a78337022209bc18f8286822302a41ea839302da153c1888101070e1254087c78d083d042605c8bce82030cdc200849d077502a61ea87fb0a9e031c06485af02da04dc49384a5070d02862a782dd131901f605c8bea80f3356c0e682010ae100f60ea81408037065c0cc804e8033065c0cc851506f6089c0274017872e158a004c0a10a060774054801b00fa0064050850305ae159c0ee8629097e188c0c2860703ee013c147856b02f6034c06d83c1002e0ca419b83010b8614b400e82a5019205ac37983a502660f8c1bb8009007a040403c896482030404320863f09160482080c7950f3a342c4c88111121e0e0c4b0403d9196231c40088c311760a2401e835680130ecc1478101049e087437386ed1a6a349c68586f113221e6c084810f0012056411988d3119a233c244864082b3237446c838311790026147811102b208cc15f800903e6354a0acc91713060e0c4bf410f821e04444148233105d044625b83c4821f20141198802821305640af84d1078a2022080c101101e0564084410185ce043c1048981123225e443e81011315043e46d80091352268416f89228213205c4158835107e07b410c407d8142077425f818502120f044dd807c8033028428181dd097e06142cf8019015201f624a80db021e0f042768da9083d00660c2859f05620b5c2b386290c4607dc027828f02f6006403e801b830a12fc2b581dd00360cdc1e080a10213140c054407d8766042408885a9135e26144fc807d107504461d9898f1426270c421807d848601f2084c5a70b4a093c41e89b1130e27ec03ec23302be07cc15b860e8033028428181dd030a006405480d2803306142cf82b10ad6) (ReplayFast.packedGroup 6 0x35d4662806880fb2f0c62a8d7500f9026613b812680d332dc688806300d22f3c5bc8c29073a02aa034ccb7197609dc05c888d16e1018e6078c51188e2f4c13d816b028501361d78ba1174e2f0c5df8277024e037405889d6801f02640268063080e003c034812f0a8230da097c8e90a2e1c6c6558c0f186a08c40c78175018b03ec3bf4069880e23a428b85b9072a30a2007c00f0132013420388e901be1c6c65f8693195630bc611806905322d4a034c12f16a9013628b8007009a16e403440158e062c3c19181fd002901a60078407013223a438d8cab185e303c61a806916a502660078099080e051428b80c518520a4c050c161053a0c9c20c80a082c30eac1d380a10c8503160bd81e7075e0d442a084070e361d546558cbf028a05842a78c2f184603145a941618e361d546558cbf185630845a8819104020d1457e80c50a5208ac21085050bed05160bd81e7075e101c28b85430729026604c8407000e30a204cc54302f6079c1d7851715b210bc1de8a0b054d003e0078407081e0264614859d0a9e32e204cc40f028a101c28b85430821003e203840f075e0d442098c0f0a82172c03180990a32145c6148c3316a603840b0874d0d2a1d2c12c854f16f2024c05c800f179e06fc01980f107220692007c17902ea085c0c785ad032a003a209c351081e0ebc20385410a2e104608e8395868e308a1a8c407186d02661ca80d106a20262207c41d08d62c3c4358229024314cc09085c2880f101c47785450817145c0e944078a2e05ec0f383af073707542a2839b19410dde0ea851705d60dda200c5170af50dde1d7857a867706fc0c782a286431514190415d89de057200bc543002d042e0d6810a864708a419d402386ee008a0d6c1ad06450fee1de8b7287f3075418242a58b32196c2fd82a50bce0ef40fd42938cc60a4a04ec3a70756127c04e805c87ef0d1401343f58a9e064a1f8c34718510e3e2608476871b180c1c24335866a15242a28c6e866b30742a08c1e863b163c5c8402d805a154418e838d071e0f5c19a43ef812e2ef21f5c58f18d10fa620686e087cb0f0c3fe4123874203c2077c0ef02450d6e1ad8c190a8a318a00fc0e7003d0f1e1e3875118910f8e6278545181d0cbe2a780df03250366197842101b1059e2a8816687ab163c5b443d396960d0c5eb43cf8b262f02190c8950d3a23fa126c3bd11320c8200ec01d04990f2e2c78c7a87931d8c22c827e8233154423a88b1006619ac08c4243831e090a1e3c543189d0f1605c8bda857b00cc10c424d857a09321e0cd7d0ced0ece2a5854519150bfe1a182fe86bf08ec06d4325864a0d7c606414d897a05321d7c83118aa163462843ad989a30f4627885f16f90e2662688371879064e1a18192870f073c0de40d9847e036435643838ff622c41de83910f050576202815d0af103161a280c4825f0d140c8812f06590316062832c86ff0d142be4193832613f2136c03313a1093630e8435047e09b2104c397180102c64ec82f916dd01de0588c470047020410480b100ee0c3c001802317a630f46268d59005e2df46078ba70732152c62781d5038a0024190851f0545082604080b100ee0c3c5e98bf7187a29a40e78d59189e2df41bf824d181d02c60408209070e01dc5f08c29061e000c0178bb503aa31846ac8b8901620cf41c140b181ce1dac0588336870f082403b8be1061e35641c38c2881630ffc058438798c22ff45c4837f14d20cf40e783838012320a104c209008201321a7c229069d08261c48387070601dc1878003075a0ebc1d9830f0006152c1c985950412002c0178bc287672dc45ca802f02da2dba1d7c3af061e000c2a583930b1e0ecc017800b13762efa005c2130422002a1d9c9bb17cd0ebe18780030a962dc40178b6f026a0b845c943ad80460c3c1d2cd5904310e261878387074a35641c48b790b721b2c19943898712008c61743a5804608621c4c38700220c3c6ac8b79071203bc19943898b1e26ec619438787060e1c1c48c1b18da05ec1878d751ace07921c4c04118360e1c1c1830f0712121c1b34389861e15ec6ba8bae870f01dc5eb438380820e0c1c3838b07120e9418c8c070b2a0c3c6ac8b7507270e641c943a5861e35645ba839912560e4e2a584fd15921c241de8d3f0d090e2e1c18bf287130e0c03b8bca870f2fe41c1c0410abd0dfe1bf8336803b1874356823f003a185a1bfca690336252a18cc30f090d01de144808100ed093619e8008824b23bc4dd804881df152c0924077817230f403b8c4f18a603bc4dd8049049903be4758319108901de077807686f702e45fb43758576303a1b4c92b17ed0d9e635859318790d8e135888c817f02fc3bb435f8a96152462540c181820ce21aec0b917c103566ad80d509a902f61a980bc86b7150c2a58c1c86b308bc100420382ee080c0bc434f8672032212ec21704b90ce60bb89ed02f10c8e10f8d5e83af152c2a38c1e828b0514191419f809e075c0cf43338732071a192c54b0a8e305a191c3230b1a162c62e432398b2164462d431f808e05d2011c30f0046000a0fdc65b03f5086e2cb821a84cb09942d941e783d6079a090c4a302410c162a48cda83d707ac587430187f60c9212fc1f704bd09162a3870a8437144447c41418a2a086a054c191069636ec0a0824501510bfe66783f285fb)))) (q (q (ReplayFast.packedGroup 6 0x3c01b802701e6040c085c22f01de1f9a081c3b305462d245dc8737178d03ce5d7835b054500de2a6859902f6196c2fd82a50612179c0e782e303f60abc1f04027804e30a2012c1ad0a22003c2a68037004a0c4401880f307b2040c285846d0c4a0ba42ba85830b02077c1dd804f05f6289a012c0250216308c6388c7d012e31e2085c1ad0a2201cc01c80e30b0605a41e240378a2200dc49480251766308c63e815f18f100de0128bb3184631c42a58135022a31f2012c0250216056c4b9854d035a144407780b9196e1d4c27e871d02661c6c65d87230dca1b7467a8171032208bc118818f02ee05d41558217042a09ac0c983bd07be0cb419e85390a76160c2b280370c02115c0e684e70ed211e435e41938a9a01e42ba865f05f5064664c8c8717d233cc24141718a2201cc0bf826b031e370c0ba415b821600942a6815b062205c42a280b91b2a2f920b8c5110172074c5cc8033018a064c5a3416b97820e6c64c415b804a144408a814581de074c5de8bb5012e2f02099c1cf03be0764351804f031e0aaa062c0d1035e031208ac54d035a144432d8073028600e407182af0aea160c1f081690986347c215410b804a06b4288800f0216319c2a280b917ae0954630809701ae31ac5c18073050205c2085c511175e042c630892918d625c4655836b18cd042e288857a804b01340858973001e0454614851101de30c4013874d072e06bc4568024822b30a42a685110cb601cc6188039043a15d2085c10b062202e46ca8bce821701345d08c29078615a461840738cb6166c2a686f9056205e201cc1ad0a220b2c085825f007205d2035c00f18bd01360078c1a8097306c5d081f31861009e60d8c310e6e2d4a007c115001d004e1e58c42801f003c0038132801f004c0b5814502f6003c013804d188636a41ee82f50a2e15346db83030ae2129c0ec81051b72012a026c0771885004e0ad800f034a01dc0a28517078e01cc00980bd094e15340db4013996e1c8c38d8693009a2e745bb8c13169e024c03583bd169e30440c88d3f0025013602681d301ae2db20adc11d034901ce0398ba4828b04cc0a2811d061a06d20a2c133001e145c0b5814502b61fec10c41b787b6197435b4145836e05ac0a280ef026601dc28b81c303a62d1a0e1c3590a2e074c5dd4145836e051428b83b303a62f020dbc14502d604cc03b80ef186a08bc5a98201185d05ae08e813382660c34662816a836b35d410c416b82660c346c2816a8267009c28b81331846151463c41a5804e145c0cac13f026505ae013813f1846009c007816798e22e1c06b8c78827f266c6128543184104ce61181d31765009e0138115801e0c340bd851700a601f205dc54b01ad009e013830d198a003c05d8027061a2df46278c0f07c6035c6c28c4681af1c74341888d04d6118c0e7854d196e1d640e2839d19be2b2425c856108c20ef431a8577026618c205dc00f02f6014c18680271aea009c1868d85028a003c08480b90385009e007830d02f6145c029807d004d01b61278ba6804f01b44ec80268143072415f82fa804f05ec0078053004e2e9c036826d001e05ec02980270142100460740a18a2e01ce1e381d31819014e2cc81670369009e05d8517028a009c5d08bbb00a62ed42a58195178208bc3f3818f00e31dfc0ba405384da01b2013c06d001e145c01381d5014222c41d387fb07560ef40db83d700a601cc22e833d0e2a01c411580d681430694013c145017601b40078517185e04fc3fd80a107ae01cc19e8c351866009c5a940bb801e01b40bd8145017605ac28b86570a9a2dbc5da8bbd17820e741178caf0fce0ef40c78104817706b428b8475006602743fd84c30996046c08a8281067202ec18541a58a2e03bc0e9413f81de04fa036c00f0a2e0c340bd806d0b12069403e81b5883a07ac0a041a580da1624148800e82cf145c0d2406d80da059c5d381b50a2e074c60741b584b20f1a0b3c1670431069620e846b161e08a418b4167801e01b40b3860d02d7145c077840b07e101f6243804880db003c0d280a102d601f46078ba7189a07545ab8b7d03220d1403640a1814211c427084dd03d60f5c32e81f511a106565a381951781028628b80a0834b0c34143419587ee2efa0b5c07d043104fe6148517068d01f6007807d027e0d840a2816b0b12012420e8703161e21ac14b80fc82d701f40b581950a960a245f0419582d606542058ba6832b05ac205860c82d701f4077851707e22e820b0c2d7181d04fe09f8419082a0a74235807d035a145c1dc8403028a180429a4145861a003c28b848682870bb4112810a80fb05ec007855100fa06b428b830d1a4a027426f860108e2050c23884dd0aa2051433086bd05060f5c2ba4145809e06a4195414385da0894159810b0cba18ba03ec30d0b3211ac1838b0e801f003c03e40e5998a2de2034c14f0121012e28b8179061a000c6ba804b00d101f661880e512e605ec03e83af0a2e2ef406f81d2813b027414e897706c2127a072c143061a35d40724143986216e46418377177901a628b8068809b074c5d4400f82f60c34007807d009a36140a1406980d20fb20a1c17b00fa01341d78bc317422e9c13b80b9024e2e6413c8b6e825f09dc446407d83d6103c00a406984ca080a031cc4700c61e440da404d8b720c341d7807d009a) (q (ReplayFast.packedGroup 6 0x1242c78c91004b00b40c7817702ea087c0e4807302ca0092066c01702c201242c484fb035a153432d807304d6050c01c80e30aea160c1de804f0592179c2f6852f084205d4066833081cb32040168c868017039400b858900161c0c5878229031e07f40878119026a07344ca82f7070a25042e34135805a3132085c01709f6003c1b3810b1811043e0058b0f031e1c0c0df80e5002e162427d8593023204cc2a68135190e324c5c98341021e26544ff8cd8826b13ec0bf86db042606ea099cc2f005a0aea08cc00b0e06039408ac01709f6003c1b38c1b021704dc175400b81ca005c007804902c202a40058c47189a00b40c7817702ea087c0df8025045604dc374400b801e02a427d858f063a321464883990016084410c816300da02fc0a3842103460f52072c00f002e0ca406b81ad0b1213ec0bd80e50e062c3c11481a901e6042c6238c0f0136153408a846104520a845878703021e07344ca82ed0b8e0b0c120840d086e05640ab861b16d90456087828c821703940798b0f035208a400b81ad09f6164c15d809b01720f3c08a8be881cb005c02481ad002e162432d8073028600e4071858302d2073468f81750a5e179a06bc36701e602a61f58c3c80e306bc038404b986230bc6148c2310be03940254017802e035c28880a9001e0f8c27e8709000e310c07ec0fb0759035e05483111b0a005c5d38c0f07c6074a054c00f002e30f462380a90a0614446278c4d072e150c65b84fd0e461c2433b8b5700ee310c0f983ad198a2e9a054c017188e003c61e8c0f078e02a4621857b174e26941c98b7c8153003c00b8c3d01ae31341a08b730af61c6c27e83bd174e1a4c65587550e121a145be80fd01522d5a06bc017001e30f40d6810b189e1cdc2b480d702662d5c1de8ccb16f9042e2bd8ba68087010c3a64105809e05a4081c14b069903f60d581331995026e0bb833b02f1005e00b809b020603f44d282e5008215ec05c8781173103f6081801701360c3c07e8d75020a02e41c98b70820b005c07e830f1aea042207ec0170136040c07e82e5008205ac2bd83ee820703f404d800f183631ac00780170a960c3c05c8bd71aea04d45d7409b802e0c3c04d8103057235d41ae4103808202e408181d3000e2ed2081cc29027a2f3a07ec2fd002d026e00380ee80d730a40e98bb480a30e5c1cc8356806f0bec0ba402d8b36026a012c59b058d005e01280510b3214543818b0f045207f401b8017027e0c54150802c802f01443818b0f03fa08a428a8599004a040c1508017005b00b40e682f70719005e028851504521c0c0df803718462c3c0c7806b01721c74341854d196e1d642cc819518e2005c0dd80fd17b9005e00b884505ba20e2081cb0f031e1c0c09b86a2813f0e5c09b824d0fad01ae00782a301721c745d68bd50d062864081403780a22c3c11487030a2a1664012800f006e01ac2a280ef054202e40168be5021e0462035c00f00a216641148025006e01ac587818f0a2a027c61780ef186a30c411886cf0e120a8442f802d16f1027e2cc809f01370d0432d809b045610ac2f384210bde155c616409b8302026c36484210e8a092204fc315013d00de587818f0e0606fc114810502160a8c01b87e70e3613f435180b9045608bc65f81cf028a0d042a989e3084225745b54145978a08145f64137839e0182085c7e70e3613f4115822f02fe30bc1a0855313c610844ae8b54820b2c3c0c78703037e003c02682a3006e07b45d887e70e361a8c05c822b197e073c1028bd8806f2c3c0c7803680c3038c157886080a301840288c2318fa31e405c8bdb00fe025c63840fd84d6040a030c02500c203bc03dc07f043101ae60d854518cd0186012806b01fa01ac012805100c21c6c655810500f608bc0c181cf02162dcc1de87670431042e6478097190101ee3a68ccd0e3632fc6438c9316463264593839700f62dca082cc291862092c617406b804a0144030871b195601ac082813712e202e45dd810b173104de020816a820b1d346668c31185e217c07d8b7880d701440078cb70e4601ac020814480d7012c6144061801e306c030806b01fb095410c406b801e057c6354061801e1c6c60d8cab18d625c45d74051804a03f40288061048e04fa030c05101fa00942a6865b048e308c0358167005231c463c8397108a32bc23083bd0bb6018423286b7056a0ada028c0fd004a014412380ee80a303f401281050082014403941058e3605fc0c7854d008204140ba82ab07a2356c129410b82e62dca03dc845185a0efc03d889e81fb03f418882e081fb00940bd854d01fa043408582951ab60b2c0f081f7008205d2085c10d052a0a0c165802b025207c42da81e081fb196c2cd82af0aea06cc1f084c3026d027e61585431871014638d817f031e05dc0ba821f039205a410c403782fe1c6a012c037004a2c3c0c780f304d2014409f81ed01e631f2028cb0f035e063c007802702b60144085840d035e0ecc0b88c990e6e2daa028c2290b3214442698001161e1c0c07e85c50192192404f8051034b077c0a7808682e317ac5b1415b801e2c3c0d7802702b6057e630809718cd056e0078c6a822b05a4081c02f028e18e41a68338806f00941348511006e0652079cb0f035208a42cc81ad0a2217ec1c2865b138a013a01bc025161e06bc0c78703037e) (ReplayFast.packedGroup 6 0x98c0198b98805b002406f81d5022d009e5a98c23001602e45e7803300120cba00bc229161e1c0c28a8597043600ba005c0270012002c38185b9037e003c00b8c47187a3154627839703dd005e013800900161c0c00b85b90a2a00940df822901721c7434181bb04d600b42aa40279852003c60d800b002e30c41cb8009186e08a40558bcf04fe1e040738027184500be101814104ce0942016c76300720d3420d838e802f00242dc801700162c3c0c78703037e08a4007803d005a0a8c01f8b7d187a2e9c1cc802f17a60b7c621838904ae2d5c39b8c4e807f002c00485b90e0606fc0168199007900b600485b9002e002c38181bf0452003c5bc802d183500f600485b9002e002c38181bf0452003c636802d1729005e0058703037e002461485b9188e0664644400b807a002400580170b72010c281800f0e3a00fc341804b0082018c627404b98aa2fac13a8d01198a2f0a021c041188d00fe01f822502de015201fc76304fe116420f8495093a00e40e5870c807b002400b85b90a22140c0078c29183630c46178cb709fa1c8c384804b1b7601dc5a94017807a01440058017001231440128c97017221140268be6807b00fc00b8051007a002c0128009189e21140268062807f010c028803d001609dc2a48025001202e438e857b0d0606ec0df80550c9600fa02ac0390e1a118436b403f807e2f945cc86370fba3312028c043007a15240058c47004a002403580b909fa00a45f086dd02520b7c31c805118e100f6021800b001216e4644800918aa009405c857b09fa2fac5e186dd025200ac01e863900a30a1416482cb0409010e00b8c331852010c0058009186203841cb8c31185200242dc800f0e9a03c4055874b037e2f3c0bc81290f02085c61185b107d2009a026c4610071010e0048c36807304a401582cd0f11009611281cb02f1005e00b804d00160094007800903ae319c0078c69187a003c0e98baf005209dc05c80dd17ae11846bc4025801e00246364017801e3182005c009001e005c27f85b9004a002c01c805100860d5c43a8b950c6e32dc5648cbb0eb20ef42ae85770ae2073c1828b7c808714440048043196e13f466f8cbb0eb21c241228685191e0d041c98c788087326c64a824b072631fa01ccb89001232246428c83038a048a012c5b90a22306c5bc8c29186230bc1258024805f09ec2338840805b0e640214017802e002c00483250e3a1d343418761181e311c62a8b7d0732337c1228c4e802f002c00b802d001216e40178b87172a02e45b882df16de32cc1fc402f8016005c0168039005e002405c803d073216e402a82df196604bc5f24055801200f45ed81e500ea2b2201ecc7f05be2faa01cc0090b7200e4659812f07f22ef201cc1d3178500be00485b9191231c45c4827700ee2d7c05c8be105be2ed40ea83651a02024c64386db15b21a84037402d801216e45bc8c29004b0ccc6114017805a002c00485b903a602e465b8cbb005e00e45b88b9516de005c1828025039e2e341fd8766807313f438480b903a6003c1cc8685022e2b2441b8343039e0ef401c833d0ece2f8c1e981af196900e65dd8071168d00be00485b9196e32ec6448b89025e320a016c00b001200b461b85b916f230a41cc8cdf106e02ac2308c2f179e0094459402d801216e45bc8ba107ca30a2012c147005e050c01c8285011e021c17882c907fe024405b4017916600bc0a38639025a11dc25d81a30299002e0078c690012003c0058c09187e2dec62081311875002e0078b83001e306c633800f00120cd438e8683025e31b2004c0250016144428a801702c200b4024800f01520104626834112e601b40ea8c4f00122df409c813b077a081a016c0070025009602a8061005a002c2888515002e022c6078013189a009403b89a516ae01b401e86cf0e1236ec627408b80aa0184016800b0a22145400b800f0b12004c6268049004a01dc0288b57017e08ac0f140738a223132030c00b0a2a005c024806100aa00b40398c4f002e002c28a8511189a140c0e08cc500d901ce0168c4f001601540308051002e1454288802d189a13ec0b086c50e0e32ec391837d08c22df41b1811e80c3005c0058515004901560058515002e003c054402d8082002e0058311002e13ec016807d0452303c04d8d85174d00b60058311002e13ec03e8229005a0aec04d8d85079d00b6494800b80aa00b400589bb18850156005801700aa0494173405580c201540168703037e002c4dd8c2318f203cc04f4061805a002c00789bb18bd0156016800b137631c2016c00b002e012418c8012804b311c2c78c848017005c2c484fb001e0ca400580250e0608a4016806100e6311c607809b05d6073c2a68c4d0682313c5d3839700522a141de8ccb01160dbc02a851c80e7042c3814061805a0094587818f00161c0c114801709f6164c03980e50266026c17581cf00c2326464983cf072e0d0454283bd19962dac10880be80e70454381402d804a2c3c0058703039608a400b858909f6003c0d680d701e606bc17d802d181e026c17581cf0a9a134c32f8193054215bc1de80f90b0217042e28647081a01743b78153168900b627d85930576321c64c8b6b01360e5c30483cf0e0e02e40ef8723032100960058017001e012405480cd005a0094626402d819a003c00b80a90016))) (q (q (ReplayFast.packedGroup 6 0x306c1ba8161009600e4059408380122fcc60d85170abd01860598050808b041c1a98355047e021456c843501b6132c012403980360142009cc791886011401c8013184602d457a8af1170e317c0e2839d011621142b4808300c200b424084ad04ea0f9c2208468808b02ac6384039815631c401c80b7016a2e1a01cc0b5170e310c0098c23015600e404c8c748073308c6218517061a02540228d7500722d740cd831f00050256088809511ed00e61ce8c2318fe00e45d940b7802602ec61140138012310c5fd801305ce14542af8b5d016a2e1c0558c71184631e41ce80b712122eca05bc213064102d66218029078902ce191886b08d607ac22e83b106e502ae11c807f17b502a60048b570fb22fda053c4d507da0964154404f83b6013a046c22502560322015c02b16e901764fe81dd0c7a145c029822514d60ce406180ff01921164065808d07be06c415340518a2e10741a7403984ee0c82012c05d093e04b402880c88037145c0128711017a006c253803908620d7a027c01b030e013a052c05102f1028e0b2815080a708dc11d804e802b014c00a40a180522dd203ec07d075d002e28a800a80871454021403985de00e204fc00917f9027608680d4801f06bc28885390b06003a02dccbf0eaa0de2022c00917f5010e1138384807f02445af403985da0b440d3402b820200a6094802b005235dc07d8029007200fc26e84c1097a0d34021870d1a4605e433c82c11989010e01f84c1069a12ec2398029025200ac0e582850226186a01fc0fb0052009c4d28009008a1c340e5803f092a1da43b1897704c235d4021814705f60b0436183bd17fa2fe45fd8bf3169a008417f403f808a1c34014803f014a00e407d847700ba0f2410f816902060bea022c029007e029401c80fb004e125c691804508ee009433c8104807f00e407d81290056016c24b80a3076900e601481290056029c0ae805a805304a4015809f0052350402d81cb007200fc24b84e1075211da01fc02b025200a402d809f1a82072c01c849713b203ec1da402981f600a404f803f092e10144ec83b48053027c386809d039600e401480b509d213841e68476813f00a405480a10536027c4a38a8d02e902a6074821f04fd028e01581290146127c02e80eb0ed1028e1d8805b08120a72021c09d005204a4015834d0c7205240d0804f09d213bc07482230085027e14d84050e190276094802b00b607fc386403f805600e417b82ed05f6089414f400d801a00fa04dc00d02a9024e00683c0805b00340164091801a0d1a047c00d06fd022e00681e8811300341394087801a0cfa041c00d1b0501ee00680b280f300340e34077801a337a03ac00d195d01ce0068d9880e3003438e406f801a1d32036c00d196d019e006837c80cb00340dc405580fe2f2a029c51100a60152014c0171ab1009e00b8cc4804308245fe40178a0606ac2818077002e00a401082d505a20b644ae8507051d008600b830f00e6009c010809105da141c27c8574804f005c014874f034500860048069002e00a45cd8509061e000428383110042036c16782d30592009c2b783fd07c212f403687cb0f8e01943d640278a0e15d2010c017004e03b42278020804f1d3c00480691736142418780010a0e0c441b884370976019c036802705c501b6319811b13a9019e3f187c700ce1eb2014c0a3029e01b406d827d00dd005e00080710146069428182fb002e00a40bc407180ea140c038807785f6289c00b40718a12141c11e86650bda01c42ba407580d2140c086801705aa01d2013c50300d204340134075847a0242039c2d300e6036c076837080e70b6416980d280e30c3c188843306020b141f0406f861e000404480db098610da014c2ad005101b600082cf05a2021a035cbf917f60d045ff40698a06157a031c00d09f9006636a801880c300346bf405f820e090c3884059801a1c6a02acb0f04521074193812108d501461128036809b009401b404b833a1ab201bca170daa013c11b86d50036062a006c009009603bc0068545189e0db403d400d806e0144077804d01be00341378c0f18360e0c084405181de01fc145403780122fca00cc5150442006401b404d801201345a9854516cd0136028804b00aa03ec12d804c80ab25cc028c04b00be157c02083c6809b29a40ed819b0fb2067c1128a8f05f61dfa025c04b009a0c444e589b7000501365f8854317e9003628b82590a9e067400682ab00f20f5c04e401583d60052025c5451801010e20f8768807f119c13d8083015500f63b080f4806706fc53540318a063312014c02900b100be5bc8399185100b61ce874d196e337c3b08cbb0489009e1658017809e0bec500400f835e082c068400b835e03442fd82ab06560732004c00900160ebc11484fb0d96145404d870311de1dec00781ab01ce030c257823d00d1003e00483af11de05ec00b400b8016003c0138c1b062236140078c3d001231b40b68bae804f002c003800b12e6009c607800918aa1524621800b001e2e9c0ea82eb18a208340e98ccd0a2203f2013c00b12e6009c0058311018a0af40014027801600240138c0f18aa310c5ab802d174e00c42a483f4805b002462a854903aa074c6548072804f002c1888d85004e00240168c7f02da2eca016c027001600240168b471786152427e80b90a9e) (ReplayFast.packedGroup 5 0x12c4211839f074609c4339400b841e0182000c00b001e0002001c00314d1003e00780fb00520db410c8c4f189a311c1cb804d0a2a00c45d381c1002600740248078801f00441b6801f039e000c00b8013003a00840368cbb00ca06fc00780410149003e0078010802f007c0e7836d006e00441128017008205e415581bf031e019436f87090045005e627801716f9007e1b6823514d200840378ccd0056004c1d6801f04320d0c18d840d011a00da015ca6903120634015819700a608940fc80c701861454060402b81d6033c36340238466007e5b3817d16c9000e0cd8069003e000a010c589009223bc28a8b0f0e0608a411082a1045a180c021401780220e840e282db08c5003e0328c4f038a2df2005c0010022002c61e800f0b120fac1b38b0f0e06012c0c7819b037e31945ad801d046a08fc00981cf068a03dc02d86da801f0044633800b19a600a45c1802d017631b2005cc61187a01fc669400180122fe40178009180e00e4004802100220024007882d18062fdc4958bfd00561c1c0008023123e2d3460083f30cee1c7c01e8bfe800300245fe800f17ee24ac4168c030a2a004c00083bd0f062d342a6872d002e2dd4005871717fd00060048bfd001e2fdc495882d180614542c480010f062d342a6872d08ca1f8400b831308060edc2ed40018022145400483c317361534396865b000215d40e781df03b2011423080670e4e1a0c0de80f704d606fc316829f02ea16ec2db82f2808b145432d811f0bb6028c2fe80ae8057004465d872312720fcc23083bd0a9a196c08f857504d60e1a007c00917fa003c03c80090041009e3c08bca801f0024009806d00c61c8c384802b169a009c5ba8685067a003c0354027802600240138b9b03e63002015c0630e1200241a18685005500e6004805500120dea017c011001200640368cbb17ee09dc01780a1111a3002017c00902010066004859517ed004600c8b53007200440b08c0f00122fcc05c8bcf00c60db403f80290e1230bc01786768033303c004838a802300245f981d100122fcc008820f185d0046607801900fe004200cc04517422d4c01c8019005e00245f9809312120dd2022cb5300720d2c614801916f21a143828693015a0d2200cc00900322fca01ccc1b007201140288160808b00245f9804506da30ba022c08316a600245f9805f186a01bc02c8691197e0114009834501b101160048bf3008a306a02fc0391836017c0288c3280bf01bc3a2808316a600245f98c1b0a2e17c402f8013068a14a40c782ab006d00e66078039183625b45d08517010a004c04882591851021660d830d023a0e9201cc00917e6)) (q (ReplayFast.packedGroup 4 0x4c0038001000600540008003001e004c0048c03000a0a744bb8d69067a10340048003180a2ffc044825d00f5001600089d107220004001809f000a005c1de8074802f00040078013000a005c2828337067a35ac210811d0012000c6018059180a00ec5ff40178002003c009811d072200240018c03013e00140408017084230145ff805900ee17c43b985d50ca2047428b800900060cdc2e88db713aa15cc16f89d90139005e0078d6b0025003e002800100220024001800b18020dac65f806d0e46145c0048003061a35d45cd807300fe027a005c00900060402002c001000600241b44003800621ac20e87030452014402b80c88007145c186807d00e21a0c00885171a3a000c0c681cf009e019411280328007000c1868cc5001602a40028a1700b9002e18680031aea0db410c40038016006c001400b80060db438881970b0e35140038035030a041c1a9835507020f6c01240038a2e000c4e8819b008e2402001c003002608fc1b68061174e012428b8091188e31345ab834518a6314403d8a17031e029a001c01300160db41158517043200a411f807f0092000c0368cbb002e02440078c80802f00445de80b117822ed409780971785003e008804900da32ec34d8517012200fc6428c83190e2c045c4809b11fe023c0938087025e) (ReplayFast.packedGroup 2 0x12000400180050026002c04f8517002a300c5fb882d012202e45cd82f91795001600480010006001428b830d1802121c6038011000e002400080030016027c016800d004e2dd2005c00104da002c00040078002000c00c4005801e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24898 : (runProg 6 (evenMask 217) (s24898,get4 s24898 0) p24898).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h41 h50 h51 h66 h67 h74 h75 h82 h85 h89 h105 h115 h118 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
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
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s24898 := ⟨⟨⟨⟨⟨⟨(R u65 Z30 65),Z4771,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1242 96),Z5859,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2067 112),(R (R (R Z7613 u41 41) u105 105) u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3101⟩,⟨⟨Z341,Z5090,Z341,Z341⟩,⟨Z1508,Z6318,Z1508,Z1508⟩,⟨(R u48 Z2349 48),(R (R Z7797 u41 41) u105 105),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3326⟩,⟨⟨Z634,Z5410,Z634,Z634⟩,⟨(R u96 Z1653 96),(R (R Z6601 u41 41) u105 105),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u113 Z2508 113),Z3620⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5684,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1899,(R Z6989 u89 89),Z1899,Z1899⟩,(R u119 Z2872 119),Z3861⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4831,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u82 Z1348 82),Z5950,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2189,(R Z7652 u85 85),Z2189,Z2189⟩,Z3133⟩,⟨⟨Z379,Z5158,Z379,Z379⟩,⟨(R u32 Z1535 32),(R Z6432 u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2387 112),(R (R Z7832 u41 41) u105 105),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3384⟩,⟨⟨(R Z692 u10 10),Z5460,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R Z1760 u66 66),(R (R Z6644 u41 41) u105 105),(R Z1760 u66 66),(R Z1760 u66 66)⟩,Z2648,Z3663⟩,⟨⟨Z1022,Z5722,Z1022,Z1022⟩,⟨Z1943,(R (R (R Z7111 u41 41) u85 85) u105 105),Z1943,Z1943⟩,Z2947,Z3879⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4900,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1408 u89 89),(R Z6056 u85 85),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2253 48),(R Z7696 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3181⟩,⟨⟨(R u74 Z504 74),Z5230,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1579 32),(R Z6496 u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2431 112),Z3455⟩,⟨⟨(R Z747 u11 11),Z5537,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1821,Z6708,Z1821,Z1821⟩,(R u49 Z2686 49),Z3759⟩,⟨⟨Z1099,Z5749,Z1099,Z1099⟩,⟨Z1988,(R (R Z7156 u41 41) u105 105),Z1988,Z1988⟩,Z2994,Z4140⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4932,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1451 96),(R Z6126 u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2295,(R (R Z7741 u41 41) u105 105),Z2295,Z2295⟩,Z3253⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5284,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1631 32),Z6548,(R u32 Z1631 32),(R u32 Z1631 32)⟩,(R u112 Z2474 112),Z3525⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5628,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1856,(R Z6858 u118 118),Z1856,Z1856⟩,(R Z2757 u50 50),Z3810⟩,⟨⟨(R Z1195 u85 85),Z5807,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2025,(R (R Z7461 u41 41) u105 105),Z2025,Z2025⟩,Z3035,Z4592⟩⟩⟩,⟨⟨⟨⟨Z159,Z4776,Z159,Z159⟩,⟨Z1255,Z5864,Z1255,Z1255⟩,⟨(R u112 Z2074 112),(R (R Z7633 u85 85) u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3106⟩,⟨⟨(R Z348 u67 67),Z5101,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R Z1516 u85 85),Z6328,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2359 48),(R (R Z7802 u41 41) u105 105),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3335⟩,⟨⟨Z648,Z5415,Z648,Z648⟩,⟨(R u96 Z1657 96),(R Z6609 u118 118),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u113 Z2518 113),Z3639⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5700,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1919,(R (R Z7009 u41 41) u105 105),Z1919,Z1919⟩,Z2893,Z3866⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4841,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u82 (R u74 Z1353 74) 82),(R Z5982 u85 85),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R (R Z2211 u11 11) u41 41),(R (R (R Z7660 u41 41) u85 85) u105 105),(R (R Z2211 u11 11) u41 41),(R (R Z2211 u11 11) u41 41)⟩,Z3147⟩,⟨⟨Z385,Z5176,Z385,Z385⟩,⟨(R u96 Z1549 96),(R Z6456 u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2401,Z3393⟩,⟨⟨(R u74 Z702 74),Z5464,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1765,(R (R Z6648 u41 41) u105 105),Z1765,Z1765⟩,(R (R Z2652 u50 50) u51 51),Z3675⟩,⟨⟨(R u82 Z1028 82),Z5729,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1954,(R (R Z7123 u89 89) u118 118),Z1954,Z1954⟩,Z2965,Z3886⟩⟩,⟨⟨⟨Z277,Z4906,Z277,Z277⟩,⟨(R u32 Z1420 32),Z6068,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2260 48),(R (R Z7707 u89 89) u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3191⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5244,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1599 96),(R (R (R Z6505 u41 41) u89 89) u105 105),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2435 112),Z3498⟩,⟨⟨(R u75 Z762 75),Z5596,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1833,Z6746,Z1833,Z1833⟩,(R u49 Z2699 49),Z3763⟩,⟨⟨(R u82 Z1133 82),Z5753,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R Z2002 u55 55),(R Z7411 u85 85),(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z2998,Z4320⟩⟩,⟨⟨⟨Z310,Z5008,Z310,Z310⟩,⟨(R u96 Z1458 96),(R (R Z6143 u41 41) u105 105),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2318 u41 41),(R (R Z7751 u41 41) u105 105),(R Z2318 u41 41),(R Z2318 u41 41)⟩,Z3264⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z5305,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u32 Z1639 32),Z6568,(R u32 Z1639 32),(R u32 Z1639 32)⟩,(R u112 Z2478 112),Z3564⟩,⟨⟨(R u82 Z920 82),Z5636,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1860,(R (R Z6866 u41 41) u105 105),Z1860,Z1860⟩,(R u119 Z2823 119),Z3829⟩,⟨⟨(R u32 Z1212 32),Z5813,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2038 48),(R (R Z7472 u41 41) u105 105),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z3049 u115 115),Z4733⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4782,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u9 Z1270 9),Z5868,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨(R (R Z2159 u10 10) u41 41),(R (R Z7637 u85 85) u89 89),(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,Z3112⟩,⟨⟨Z353,Z5125,Z353,Z353⟩,⟨(R u32 Z1520 32),(R Z6402 u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2363 48),(R (R Z7820 u41 41) u105 105),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3351⟩,⟨⟨Z659,Z5436,Z659,Z659⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6628,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 (R u82 Z2552 82) 113),Z3645⟩,⟨⟨Z999,Z5707,Z999,Z999⟩,⟨Z1924,(R (R Z7019 u41 41) u105 105),Z1924,Z1924⟩,(R u49 Z2904 49),Z3870⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4854,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1378,Z5998,Z1378,Z1378⟩,⟨(R u75 Z2233 75),(R (R (R (R Z7668 u41 41) u85 85) u105 105) u118 118),(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3156⟩,⟨⟨Z401,Z5185,Z401,Z401⟩,⟨(R u96 Z1559 96),(R (R (R Z6465 u41 41) u85 85) u105 105),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u48 Z2406 48),Z3432⟩,⟨⟨Z706,Z5479,Z706,Z706⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6664,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2673,Z3713⟩,⟨⟨Z1040,Z5736,Z1040,Z1040⟩,⟨Z1963,Z7135,Z1963,Z1963⟩,(R Z2971 u50 50),Z4056⟩⟩,⟨⟨⟨Z287,Z4912,Z287,Z287⟩,⟨(R u32 Z1430 32),Z6080,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2274 112),(R (R (R Z7715 u41 41) u89 89) u105 105),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3211⟩,⟨⟨(R u75 Z557 75),Z5255,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1604 96),(R (R Z6516 u89 89) u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u48 Z2460 48),Z3506⟩,⟨⟨(R u75 Z768 75),Z5608,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1844,(R Z6821 u85 85),Z1844,Z1844⟩,(R u113 Z2724 113),Z3769⟩,⟨⟨Z1149,Z5760,Z1149,Z1149⟩,⟨(R u119 Z2013 119),(R Z7435 u89 89),(R u119 Z2013 119),(R u119 Z2013 119)⟩,Z3009,Z4456⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5058,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1477,Z6160,Z1477,Z1477⟩,⟨Z2335,(R (R Z7769 u41 41) u105 105),Z2335,Z2335⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u9 Z619 9),Z5312,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1645 96),(R (R Z6573 u41 41) u105 105),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2482 112),Z3572⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z5652,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1868,(R (R Z6939 u41 41) u105 105),Z1868,Z1868⟩,(R u119 (R Z2836 u115 115) 119),Z3842⟩,⟨⟨(R u32 Z1219 32),Z5820,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2045 48),(R Z7570 u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3054,Z4740⟩⟩⟩,⟨⟨⟨⟨Z185,Z4811,Z185,Z185⟩,⟨(R (R Z1328 u10 10) u18 18),Z5872,(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨(R u74 Z2180 74),(R Z7644 u85 85),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3118⟩,⟨⟨Z359,Z5144,Z359,Z359⟩,⟨(R u32 Z1531 32),Z6418,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2377 112),(R (R (R Z7825 u41 41) u105 105) u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3372⟩,⟨⟨(R Z669 u73 73),Z5451,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z6634 u41 41) u105 105) u118 118),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z2628,Z3656⟩,⟨⟨(R u82 Z1017 82),Z5715,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1931,(R (R Z7075 u41 41) u105 105),Z1931,Z1931⟩,(R u113 Z2924 113),Z3875⟩⟩,⟨⟨⟨Z261,Z4875,Z261,Z261⟩,⟨(R u75 Z1396 75),Z6020,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2242,(R (R Z7673 u85 85) u118 118),Z2242,Z2242⟩,Z3165⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z5192,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u32 Z1575 32),(R (R Z6474 u85 85) u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u48 Z2411 48),Z3437⟩,⟨⟨Z724,Z5501,Z724,Z724⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6684 u118 118),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R Z2677 u115 115),Z3733⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5745,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R Z1974 u118 118),Z7150,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z2988,Z4088⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4922,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1444 96),Z6100,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2281 112),(R Z7730 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R Z3236 u55 55)⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5264,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1608 96),(R (R Z6541 u41 41) u105 105),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u48 Z2467 48),Z3517⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5622,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1848,(R Z6836 u89 89),Z1848,Z1848⟩,Z2750,Z3793⟩,⟨⟨(R u119 Z1184 119),Z5785,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u119 Z2019 119),Z7451,(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R Z3023 u51 51),Z4536⟩⟩,⟨⟨⟨Z334,Z5068,Z334,Z334⟩,⟨Z1485,(R Z6304 u85 85),Z1485,Z1485⟩,⟨(R Z2343 u105 105),(R (R (R Z7777 u41 41) u105 105) u118 118),(R Z2343 u105 105),(R Z2343 u105 105)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u9 Z625 9),Z5372,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1649 96),Z6580,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2487 112),Z3615⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),Z5677,(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨Z1873,(R (R (R Z6975 u41 41) u85 85) u105 105),Z1873,Z1873⟩,Z2853,Z3857⟩,⟨⟨(R u96 Z1235 96),Z5847,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2058 112),(R (R Z7590 u41 41) u105 105),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3078,Z4760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z4772,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R u96 Z1244 96),Z5860,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2070 112),(R (R Z7615 u41 41) u105 105),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3103⟩,⟨⟨Z342,Z5091,Z342,Z342⟩,⟨(R (R Z1513 u85 85) u89 89),Z6320,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2350 48),(R (R (R Z7798 u41 41) u105 105) u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3328⟩,⟨⟨(R u9 Z637 9),Z5411,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1654 96),(R (R Z6602 u41 41) u105 105),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u113 Z2509 113),Z3632⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5685,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1901,(R (R Z6994 u41 41) u105 105),Z1901,Z1901⟩,(R u119 Z2873 119),Z3862⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4834,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u74 Z1349 74),Z5951,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2197,(R (R (R Z7653 u41 41) u85 85) u105 105),Z2197,Z2197⟩,Z3134⟩,⟨⟨Z380,Z5163,Z380,Z380⟩,⟨(R u96 Z1546 96),Z6440,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2388 112),(R Z7834 u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3385⟩,⟨⟨(R Z694 u10 10),Z5461,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1761 u66 66),(R (R Z6645 u41 41) u105 105),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R (R Z2649 u50 50) u51 51),Z3665⟩,⟨⟨Z1023,Z5723,Z1023,Z1023⟩,⟨Z1944,(R (R Z7113 u85 85) u118 118),Z1944,Z1944⟩,Z2958,Z3880⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4901,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1414 32),Z6062,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2254 48),(R (R (R Z7698 u41 41) u89 89) u105 105),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3182⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5238,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1580 32),(R Z6500 u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2432 112),Z3456⟩,⟨⟨Z748,Z5538,Z748,Z748⟩,⟨Z1822,(R (R Z6724 u41 41) u105 105),Z1822,Z1822⟩,(R u49 Z2687 49),Z3760⟩,⟨⟨Z1104,Z5750,Z1104,Z1104⟩,⟨Z1990,(R (R Z7157 u41 41) u105 105),Z1990,Z1990⟩,Z2995,Z4144⟩⟩,⟨⟨⟨Z300,Z4971,Z300,Z300⟩,⟨(R u96 Z1452 96),Z6138,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2305,(R Z7743 u118 118),Z2305,Z2305⟩,(R u119 Z3254 119)⟩,⟨⟨(R Z590 u11 11),Z5287,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1634 32),(R Z6552 u118 118),(R u32 Z1634 32),(R u32 Z1634 32)⟩,(R u112 Z2475 112),Z3528⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5629,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1857,Z6861,Z1857,Z1857⟩,(R Z2759 u50 50),Z3813⟩,⟨⟨Z1201,Z5809,Z1201,Z1201⟩,⟨Z2030,(R (R Z7468 u41 41) u105 105),Z2030,Z2030⟩,Z3044,Z4632⟩⟩⟩,⟨⟨⟨⟨Z160,Z4777,Z160,Z160⟩,⟨(R u9 Z1257 9),Z5865,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u112 Z2076 112),(R (R Z7634 u85 85) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3108⟩,⟨⟨(R Z349 u67 67),Z5103,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z6332 u118 118),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2360 48),(R Z7810 u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3337⟩,⟨⟨Z652,Z5417,Z652,Z652⟩,⟨(R u96 Z1658 96),(R Z6612 u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R (R u113 (R Z2521 u81 81) 113) u115 115),Z3641⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5702,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1920,(R Z7011 u118 118),Z1920,Z1920⟩,(R u49 Z2895 49),Z3867⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4846,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1360,(R Z5988 u89 89),Z1360,Z1360⟩,⟨(R (R Z2212 u11 11) u41 41),(R Z7661 u85 85),(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,Z3152⟩,⟨⟨Z386,Z5178,Z386,Z386⟩,⟨(R u96 Z1556 96),(R Z6458 u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2402 48),Z3394⟩,⟨⟨(R u74 Z703 74),Z5473,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1770,(R (R Z6650 u41 41) u105 105),Z1770,Z1770⟩,Z2666,Z3680⟩,⟨⟨(R u82 Z1029 82),Z5733,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1955,(R Z7125 u89 89),Z1955,Z1955⟩,(R Z2967 u50 50),Z3976⟩⟩,⟨⟨⟨Z281,Z4907,Z281,Z281⟩,⟨(R u32 Z1424 32),Z6072,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2261 48),(R Z7711 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R Z3206 u118 118)⟩,⟨⟨(R u75 Z544 75),Z5245,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1600 96),(R (R (R Z6506 u41 41) u89 89) u105 105),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2436 112),Z3500⟩,⟨⟨Z764,Z5603,Z764,Z764⟩,⟨Z1834,(R (R Z6786 u41 41) u105 105),Z1834,Z1834⟩,(R u49 Z2700 49),Z3764⟩,⟨⟨(R u82 Z1138 82),Z5757,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z2004,(R (R Z7416 u41 41) u105 105),Z2004,Z2004⟩,Z2999,Z4404⟩⟩,⟨⟨⟨Z320,Z5028,Z320,Z320⟩,⟨Z1466,(R (R Z6144 u41 41) u105 105),Z1466,Z1466⟩,⟨Z2319,(R (R Z7752 u41 41) u105 105),Z2319,Z2319⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z5306,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u32 Z1642 32),Z6569,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2479 112),Z3566⟩,⟨⟨(R u82 Z922 82),Z5647,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1865,(R (R Z6867 u41 41) u105 105),Z1865,Z1865⟩,(R u119 Z2833 119),Z3830⟩,⟨⟨(R u32 Z1215 32),Z5814,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2039 48),(R (R Z7473 u41 41) u105 105),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z3050 u115 115),Z4734⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4801,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u9 Z1273 9),Z5869,(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨(R Z2162 u10 10),(R (R (R Z7638 u85 85) u89 89) u118 118),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3114⟩,⟨⟨Z354,Z5139,Z354,Z354⟩,⟨(R u32 Z1521 32),(R Z6404 u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2364 48),(R (R Z7821 u41 41) u105 105),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3352⟩,⟨⟨(R Z665 u73 73),Z5440,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1712,(R (R Z6629 u41 41) u105 105),Z1712,Z1712⟩,(R u113 Z2556 113),Z3647⟩,⟨⟨(R Z1010 u18 18),Z5708,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1927,(R (R Z7020 u41 41) u105 105),Z1927,Z1927⟩,(R u49 Z2908 49),Z3872⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4855,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1381 u11 11),(R (R Z6002 u41 41) u105 105),(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R u75 Z2234 75),(R (R (R Z7670 u41 41) u85 85) u105 105),(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3157⟩,⟨⟨Z403,Z5186,Z403,Z403⟩,⟨(R u96 Z1560 96),(R (R (R Z6466 u41 41) u85 85) u105 105),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u48 Z2408 48),Z3433⟩,⟨⟨(R u74 Z714 74),Z5480,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1796,Z6668,Z1796,Z1796⟩,Z2674,Z3716⟩,⟨⟨Z1044,Z5739,Z1044,Z1044⟩,⟨Z1968,(R (R Z7138 u41 41) u105 105),Z1968,Z1968⟩,Z2982,Z4064⟩⟩,⟨⟨⟨Z288,Z4913,Z288,Z288⟩,⟨(R u32 Z1431 32),(R Z6084 u118 118),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2275 112),(R (R (R Z7716 u41 41) u89 89) u105 105),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3224⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5256,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1605 96),(R Z6524 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u48 Z2462 48),Z3510⟩,⟨⟨Z770,Z5613,Z770,Z770⟩,⟨Z1845,(R (R (R Z6822 u41 41) u85 85) u105 105),Z1845,Z1845⟩,Z2736,Z3771⟩,⟨⟨Z1159,Z5781,Z1159,Z1159⟩,⟨Z2014,(R (R (R Z7437 u41 41) u89 89) u105 105),Z2014,Z2014⟩,Z3018,Z4464⟩⟩,⟨⟨⟨Z328,Z5059,Z328,Z328⟩,⟨Z1482,Z6164,Z1482,Z1482⟩,⟨Z2337,(R Z7771 u118 118),Z2337,Z2337⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z621,Z5368,Z621,Z621⟩,⟨(R u96 Z1646 96),(R (R Z6574 u41 41) u105 105),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u112 Z2483 112),Z3575⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z5658,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨Z1869,Z6943,Z1869,Z1869⟩,(R u119 (R Z2838 u115 115) 119),Z3852⟩,⟨⟨(R u32 Z1221 32),Z5821,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2047 48),(R (R (R Z7571 u41 41) u85 85) u105 105),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3067,Z4743⟩⟩⟩,⟨⟨⟨⟨Z186,Z4812,Z186,Z186⟩,⟨(R Z1330 u10 10),Z5914,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u74 Z2181 74),(R (R (R Z7645 u41 41) u85 85) u105 105),(R u74 Z2181 74),(R u74 Z2181 74)⟩,Z3120⟩,⟨⟨Z360,Z5145,Z360,Z360⟩,⟨(R u32 Z1532 32),(R (R Z6422 u41 41) u105 105),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2378 112),(R (R (R Z7826 u41 41) u105 105) u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3375⟩,⟨⟨(R Z670 u73 73),Z5453,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z6636 u41 41) u105 105) u118 118),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z2645,Z3658⟩,⟨⟨(R u82 Z1018 82),Z5716,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1932,(R (R Z7100 u41 41) u105 105),Z1932,Z1932⟩,(R u113 Z2930 113),Z3876⟩⟩,⟨⟨⟨Z262,Z4886,Z262,Z262⟩,⟨(R u75 Z1403 75),Z6041,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u48 Z2243 48),(R Z7689 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3166⟩,⟨⟨(R u74 Z497 74),Z5209,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1576 32),(R (R Z6476 u85 85) u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2428 112),Z3439⟩,⟨⟨Z738,Z5505,Z738,Z738⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6685 u118 118),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R Z2678 u115 115),Z3735⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5746,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R Z1976 u118 118),(R (R Z7152 u41 41) u105 105),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z2991,Z4092⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4923,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1445 96),Z6110,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2285 112),(R Z7731 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u119 Z3248 119)⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5265,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1627 32),(R (R Z6542 u41 41) u105 105),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u48 Z2471 48),Z3519⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5623,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1850,(R (R Z6841 u41 41) u105 105),Z1850,Z1850⟩,Z2754,Z3794⟩,⟨⟨(R u119 Z1192 119),Z5788,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u119 Z2020 119),(R (R Z7454 u41 41) u105 105),(R u119 Z2020 119),(R u119 Z2020 119)⟩,(R Z3025 u51 51),Z4540⟩⟩,⟨⟨⟨Z335,Z5071,Z335,Z335⟩,⟨Z1486,Z6312,Z1486,Z1486⟩,⟨(R Z2344 u105 105),(R (R Z7779 u41 41) u105 105),(R Z2344 u105 105),(R Z2344 u105 105)⟩,Z3318⟩,⟨⟨Z628,Z5373,Z628,Z628⟩,⟨(R u96 Z1650 96),Z6592,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u49 Z2499 49),Z3616⟩,⟨⟨Z936,Z5678,Z936,Z936⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6982 u89 89),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R Z2864 u55 55),Z3858⟩,⟨⟨(R u96 Z1236 96),Z5848,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2061 112),(R (R Z7598 u41 41) u105 105),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3080,Z4763⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z4773,Z141,Z141⟩,⟨(R u96 Z1245 96),Z5862,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2071 112),(R (R Z7616 u41 41) u105 105),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3104⟩,⟨⟨Z346,Z5093,Z346,Z346⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z6322 u41 41) u105 105),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2351 48),(R (R Z7800 u41 41) u105 105),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3331⟩,⟨⟨Z646,Z5413,Z646,Z646⟩,⟨(R u96 Z1655 96),(R (R Z6604 u41 41) u105 105),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u113 Z2515 113),Z3633⟩,⟨⟨Z967,Z5690,Z967,Z967⟩,⟨Z1912,(R Z6996 u118 118),Z1912,Z1912⟩,(R u119 Z2876 119),Z3863⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4835,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u82 (R u74 Z1350 74) 82),Z5954,(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨Z2206,(R (R Z7655 u85 85) u118 118),Z2206,Z2206⟩,Z3143⟩,⟨⟨Z382,Z5164,Z382,Z382⟩,⟨(R u96 Z1547 96),Z6444,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2389 112),Z7852,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3388⟩,⟨⟨Z695,Z5462,Z695,Z695⟩,⟨(R Z1762 u66 66),(R (R Z6646 u41 41) u105 105),(R Z1762 u66 66),(R Z1762 u66 66)⟩,(R (R Z2650 u50 50) u51 51),Z3668⟩,⟨⟨Z1025,Z5727,Z1025,Z1025⟩,⟨Z1950,(R Z7120 u89 89),Z1950,Z1950⟩,Z2959,Z3881⟩⟩,⟨⟨⟨Z275,Z4903,Z275,Z275⟩,⟨(R u32 Z1418 32),Z6064,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2255 48),(R Z7704 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3184⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5240,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1581 32),(R Z6501 u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2433 112),Z3460⟩,⟨⟨(R Z749 u11 11),Z5557,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1828,(R Z6737 u89 89),Z1828,Z1828⟩,(R u49 Z2688 49),Z3761⟩,⟨⟨Z1105,Z5751,Z1105,Z1105⟩,⟨(R Z1998 u55 55),Z7161,(R Z1998 u55 55),(R Z1998 u55 55)⟩,Z2996,Z4148⟩⟩,⟨⟨⟨Z308,Z4989,Z308,Z308⟩,⟨(R u96 Z1456 96),(R (R Z6141 u41 41) u105 105),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2311,(R (R Z7748 u41 41) u105 105),Z2311,Z2311⟩,(R u119 Z3255 119)⟩,⟨⟨(R Z591 u10 10),Z5303,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1636 32),Z6560,(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u112 Z2476 112),Z3559⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5630,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1858,(R (R Z6863 u41 41) u105 105),Z1858,Z1858⟩,(R u119 Z2821 119),Z3823⟩,⟨⟨(R u32 Z1203 32),Z5811,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2032 48),(R (R (R Z7469 u41 41) u105 105) u118 118),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z3046 u115 115),Z4720⟩⟩⟩,⟨⟨⟨⟨Z161,Z4779,Z161,Z161⟩,⟨(R u9 Z1260 9),Z5866,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨Z2136,(R (R Z7635 u85 85) u89 89),Z2136,Z2136⟩,Z3109⟩,⟨⟨(R Z351 u67 67),Z5104,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R Z1518 u85 85) u89 89),Z6340,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2361 48),(R Z7811 u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3339⟩,⟨⟨Z653,Z5434,Z653,Z653⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6620,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2550 113),Z3642⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5704,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1922,(R (R Z7016 u41 41) u105 105),Z1922,Z1922⟩,(R u49 Z2898 49),Z3868⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4850,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1369,Z5992,Z1369,Z1369⟩,⟨(R u75 Z2224 75),(R (R Z7662 u85 85) u118 118),(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3153⟩,⟨⟨Z391,Z5183,Z391,Z391⟩,⟨(R u96 Z1557 96),(R Z6460 u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u48 Z2403 48),Z3395⟩,⟨⟨(R u74 Z704 74),Z5476,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6652 u41 41) u105 105),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2670,Z3708⟩,⟨⟨(R u82 Z1030 82),Z5734,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1957,Z7128,Z1957,Z1957⟩,(R Z2968 u50 50),Z4032⟩⟩,⟨⟨⟨Z282,Z4910,Z282,Z282⟩,⟨(R u32 Z1425 32),(R (R Z6074 u41 41) u105 105),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2269 112),(R (R (R Z7712 u41 41) u89 89) u105 105),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R Z3208 u118 118)⟩,⟨⟨(R u75 Z545 75),Z5249,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1601 96),(R (R (R Z6508 u41 41) u89 89) u105 105),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2437 112),Z3501⟩,⟨⟨Z765,Z5604,Z765,Z765⟩,⟨Z1840,(R (R Z6811 u41 41) u105 105),Z1840,Z1840⟩,(R u119 (R u113 Z2718 113) 119),Z3765⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5758,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u119 Z2006 119),(R Z7425 u85 85),(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z3005,Z4440⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5053,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1471,Z6148,Z1471,Z1471⟩,⟨Z2329,(R (R Z7753 u41 41) u105 105),Z2329,Z2329⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u75 Z600 75),Z5308,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1643 96),Z6570,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2480 112),Z3568⟩,⟨⟨(R u82 Z924 82),Z5649,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1866,(R Z6890 u89 89),Z1866,Z1866⟩,(R u119 (R Z2834 u115 115) 119),Z3831⟩,⟨⟨(R u32 Z1216 32),Z5815,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2041 48),Z7477,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z3051 u115 115),Z4736⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4802,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1276 u17 17),Z5870,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R u74 Z2177 74),(R (R Z7640 u85 85) u89 89),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3115⟩,⟨⟨Z356,Z5140,Z356,Z356⟩,⟨(R u32 Z1522 32),Z6412,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2375 112),(R (R Z7822 u41 41) u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3357⟩,⟨⟨(R Z666 u73 73),Z5441,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1723,(R (R Z6630 u41 41) u105 105),Z1723,Z1723⟩,(R u113 (R u82 Z2557 82) 113),Z3649⟩,⟨⟨(R Z1015 u18 18),Z5712,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1929,(R (R Z7021 u41 41) u105 105),Z1929,Z1929⟩,(R u49 Z2911 49),Z3873⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4856,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R Z1383 u11 11),(R (R Z6004 u41 41) u105 105),(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u75 Z2235 75),(R (R (R Z7671 u41 41) u85 85) u105 105),(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3158⟩,⟨⟨Z404,Z5188,Z404,Z404⟩,⟨(R u96 Z1561 96),(R (R (R Z6468 u41 41) u85 85) u105 105),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u48 Z2409 48),Z3434⟩,⟨⟨(R u74 Z716 74),Z5491,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R Z1812 u115 115),Z6672,(R Z1812 u115 115),(R Z1812 u115 115)⟩,(R Z2675 u115 115),Z3718⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5743,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R Z1971 u118 118),(R (R Z7145 u41 41) u105 105),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z2984,Z4068⟩⟩,⟨⟨⟨Z289,Z4915,Z289,Z289⟩,⟨(R u32 Z1432 32),Z6092,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2279 112),(R (R (R Z7717 u41 41) u89 89) u105 105),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3234⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5260,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1606 96),Z6536,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u48 Z2464 48),Z3512⟩,⟨⟨Z774,Z5618,Z774,Z774⟩,⟨Z1846,(R Z6827 u85 85),Z1846,Z1846⟩,Z2748,Z3773⟩,⟨⟨Z1160,Z5782,Z1160,Z1160⟩,⟨(R u119 Z2015 119),Z7444,(R u119 Z2015 119),(R u119 Z2015 119)⟩,(R Z3020 u51 51),Z4508⟩⟩,⟨⟨⟨Z329,Z5062,Z329,Z329⟩,⟨Z1483,Z6168,Z1483,Z1483⟩,⟨Z2341,Z7775,Z2341,Z2341⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z622,Z5369,Z622,Z622⟩,⟨(R u96 Z1647 96),(R (R Z6575 u41 41) u105 105),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u112 Z2484 112),Z3589⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),Z5659,(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨Z1870,(R (R Z6964 u41 41) u105 105),Z1870,Z1870⟩,(R u119 (R Z2839 u115 115) 119),Z3854⟩,⟨⟨(R u96 Z1229 96),Z5835,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2048 48),(R (R Z7573 u85 85) u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3075,Z4754⟩⟩⟩,⟨⟨⟨⟨Z187,Z4818,Z187,Z187⟩,⟨(R (R Z1333 u10 10) u18 18),Z5922,(R (R Z1333 u10 10) u18 18),(R (R Z1333 u10 10) u18 18)⟩,⟨(R u74 Z2182 74),(R (R Z7647 u85 85) u118 118),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3121⟩,⟨⟨Z377,Z5146,Z377,Z377⟩,⟨(R u32 Z1533 32),(R (R Z6424 u41 41) u105 105),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2385 112),(R (R Z7830 u41 41) u105 105),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3378⟩,⟨⟨Z671,Z5455,Z671,Z671⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z6641 u41 41) u105 105),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z2646,Z3660⟩,⟨⟨(R u82 Z1019 82),Z5720,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1934,(R (R Z7107 u85 85) u89 89),Z1934,Z1934⟩,(R (R Z2942 u89 89) u105 105),Z3877⟩⟩,⟨⟨⟨Z263,Z4887,Z263,Z263⟩,⟨(R u75 Z1405 75),Z6044,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u48 Z2248 48),(R (R (R Z7690 u41 41) u89 89) u105 105),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3167⟩,⟨⟨(R u74 Z498 74),Z5211,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1577 32),(R Z6484 u85 85),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2429 112),Z3452⟩,⟨⟨Z740,Z5506,Z740,Z740⟩,⟨Z1818,(R Z6688 u118 118),Z1818,Z1818⟩,(R Z2679 u115 115),Z3756⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5747,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1977,(R (R (R Z7153 u41 41) u105 105) u118 118),Z1977,Z1977⟩,Z2992,Z4104⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4926,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1446 96),(R Z6122 u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2286 112),(R Z7732 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u119 Z3251 119)⟩,⟨⟨Z565,Z5266,Z565,Z565⟩,⟨(R u32 Z1628 32),(R (R Z6543 u41 41) u105 105),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2472 112),Z3521⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5624,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1851,(R (R Z6849 u41 41) u105 105),Z1851,Z1851⟩,(R Z2755 u50 50),Z3799⟩,⟨⟨(R u119 Z1193 119),Z5800,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u119 Z2022 119),(R Z7456 u118 118),(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z3031,Z4548⟩⟩,⟨⟨⟨Z336,Z5072,Z336,Z336⟩,⟨Z1489,Z6314,Z1489,Z1489⟩,⟨Z2345,(R (R Z7780 u41 41) u105 105),Z2345,Z2345⟩,Z3320⟩,⟨⟨(R u9 Z630 9),Z5388,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1651 96),Z6596,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z3618⟩,⟨⟨Z941,Z5679,Z941,Z941⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R (R Z6985 u41 41) u89 89) u105 105),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R Z2865 u55 55),Z3859⟩,⟨⟨(R u96 Z1238 96),Z5849,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2064 112),(R (R Z7605 u41 41) u105 105),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3082,Z4767⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z4775,Z158,Z158⟩,⟨(R u96 Z1247 96),Z5863,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2073 112),(R (R Z7617 u41 41) u105 105),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3105⟩,⟨⟨(R Z347 u67 67),Z5100,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R Z1515 u89 89),(R (R Z6324 u41 41) u105 105),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2352 48),(R (R Z7801 u41 41) u105 105),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3333⟩,⟨⟨Z647,Z5414,Z647,Z647⟩,⟨(R u96 Z1656 96),Z6608,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u113 Z2516 113),Z3635⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5691,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1918,(R (R Z7002 u41 41) u105 105),Z1918,Z1918⟩,(R Z2892 u118 118),Z3864⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4836,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u82 Z1351 82),Z5956,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R Z2210 u41 41),(R Z7659 u85 85),(R Z2210 u41 41),(R Z2210 u41 41)⟩,Z3145⟩,⟨⟨Z383,Z5167,Z383,Z383⟩,⟨(R u96 Z1548 96),Z6448,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2390 112),Z3392⟩,⟨⟨(R Z697 u10 10),Z5463,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R Z1763 u66 66),(R (R Z6647 u41 41) u105 105),(R Z1763 u66 66),(R Z1763 u66 66)⟩,(R (R Z2651 u50 50) u51 51),Z3670⟩,⟨⟨(R u82 Z1027 82),Z5728,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1951,(R (R (R Z7121 u41 41) u89 89) u105 105),Z1951,Z1951⟩,Z2962,Z3885⟩⟩,⟨⟨⟨Z276,Z4904,Z276,Z276⟩,⟨(R u32 Z1419 32),Z6066,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2259 48),(R (R (R Z7705 u41 41) u89 89) u105 105),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3190⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5243,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1582 32),(R Z6502 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2434 112),Z3462⟩,⟨⟨(R u75 Z761 75),Z5586,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1831,(R (R Z6741 u41 41) u105 105),Z1831,Z1831⟩,(R u49 Z2698 49),Z3762⟩,⟨⟨(R Z1121 u18 18),Z5752,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R Z2001 u55 55),(R Z7165 u118 118),(R Z2001 u55 55),(R Z2001 u55 55)⟩,Z2997,Z4236⟩⟩,⟨⟨⟨Z309,Z5007,Z309,Z309⟩,⟨(R u96 Z1457 96),(R (R Z6142 u41 41) u105 105),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2315,(R (R (R Z7749 u41 41) u105 105) u118 118),Z2315,Z2315⟩,Z3260⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z5304,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u32 Z1637 32),Z6564,(R u32 Z1637 32),(R u32 Z1637 32)⟩,(R u112 Z2477 112),Z3563⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5634,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1859,(R (R (R Z6864 u41 41) u105 105) u118 118),Z1859,Z1859⟩,(R u119 Z2822 119),Z3827⟩,⟨⟨(R u32 Z1209 32),Z5812,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2035 48),(R (R Z7471 u41 41) u105 105),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z3047 u115 115),Z4732⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4781,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u9 Z1266 9),Z5867,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R Z2157 u41 41),(R (R (R (R Z7636 u41 41) u85 85) u89 89) u105 105),(R Z2157 u41 41),(R Z2157 u41 41)⟩,Z3111⟩,⟨⟨(R Z352 u67 67),Z5107,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1519,Z6348,Z1519,Z1519⟩,⟨(R u48 Z2362 48),(R (R (R Z7818 u41 41) u105 105) u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3341⟩,⟨⟨Z658,Z5435,Z658,Z658⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6624,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2551 113),Z3644⟩,⟨⟨Z989,Z5705,Z989,Z989⟩,⟨Z1923,(R (R (R Z7017 u41 41) u105 105) u118 118),Z1923,Z1923⟩,(R u49 Z2902 49),Z3869⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4851,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1375,Z5996,Z1375,Z1375⟩,⟨Z2232,(R (R (R Z7667 u41 41) u85 85) u105 105),Z2232,Z2232⟩,Z3155⟩,⟨⟨Z400,Z5184,Z400,Z400⟩,⟨(R u96 Z1558 96),(R Z6462 u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u48 Z2404 48),Z3397⟩,⟨⟨Z705,Z5478,Z705,Z705⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6656 u118 118),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2672,Z3710⟩,⟨⟨(R u82 Z1031 82),Z5735,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1959,(R (R Z7130 u41 41) u105 105),Z1959,Z1959⟩,(R Z2970 u50 50),Z4052⟩⟩,⟨⟨⟨Z283,Z4911,Z283,Z283⟩,⟨(R u32 Z1426 32),(R (R Z6076 u41 41) u105 105),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2273 112),(R (R (R (R Z7713 u41 41) u89 89) u105 105) u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R Z3210 u118 118)⟩,⟨⟨(R u75 Z548 75),Z5251,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1603 96),(R Z6512 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u48 Z2457 48),Z3505⟩,⟨⟨(R u75 Z767 75),Z5606,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1843,(R (R Z6818 u85 85) u89 89),Z1843,Z1843⟩,(R u119 (R u113 Z2719 113) 119),Z3767⟩,⟨⟨Z1148,Z5759,Z1148,Z1148⟩,⟨(R u119 Z2009 119),(R (R (R Z7427 u41 41) u85 85) u105 105),(R u119 Z2009 119),(R u119 Z2009 119)⟩,Z3006,Z4444⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5056,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1476,(R Z6152 u118 118),Z1476,Z1476⟩,⟨Z2331,(R Z7762 u118 118),Z2331,Z2331⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z618,Z5309,Z618,Z618⟩,⟨(R u96 Z1644 96),Z6572,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2481 112),Z3569⟩,⟨⟨(R u82 Z927 82),Z5650,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1867,(R (R Z6894 u41 41) u105 105),Z1867,Z1867⟩,(R u119 (R Z2835 u115 115) 119),Z3832⟩,⟨⟨(R u32 Z1218 32),Z5816,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2044 48),(R (R Z7567 u85 85) u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3052,Z4737⟩⟩⟩,⟨⟨⟨⟨Z184,Z4810,Z184,Z184⟩,⟨Z1307,Z5871,Z1307,Z1307⟩,⟨(R u74 Z2178 74),(R (R Z7642 u85 85) u89 89),(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3117⟩,⟨⟨Z357,Z5143,Z357,Z357⟩,⟨(R u32 Z1523 32),Z6414,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2376 112),(R (R (R Z7824 u41 41) u105 105) u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3359⟩,⟨⟨(R Z667 u73 73),Z5446,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6632 u41 41) u105 105),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u113 (R u82 Z2558 82) 113),Z3651⟩,⟨⟨(R u82 Z1016 82),Z5713,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1930,(R Z7030 u118 118),Z1930,Z1930⟩,(R u113 Z2921 113),Z3874⟩⟩,⟨⟨⟨Z247,Z4857,Z247,Z247⟩,⟨(R u75 Z1394 75),Z6008,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R Z2236 u105 105),(R (R (R Z7672 u41 41) u85 85) u105 105),(R Z2236 u105 105),(R Z2236 u105 105)⟩,Z3163⟩,⟨⟨Z405,Z5189,Z405,Z405⟩,⟨(R u32 Z1573 32),(R Z6472 u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u48 Z2410 48),Z3436⟩,⟨⟨Z721,Z5492,Z721,Z721⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6680 u118 118),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R Z2676 u115 115),Z3719⟩,⟨⟨(R Z1064 u17 17),Z5744,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1972,(R Z7147 u118 118),Z1972,Z1972⟩,Z2985,Z4080⟩⟩,⟨⟨⟨Z293,Z4916,Z293,Z293⟩,⟨(R u96 Z1440 96),Z6096,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2280 112),(R (R Z7724 u89 89) u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R Z3235 u55 55)⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5263,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1607 96),Z6540,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u48 Z2465 48),Z3515⟩,⟨⟨Z777,Z5621,Z777,Z777⟩,⟨Z1847,(R (R (R Z6832 u41 41) u89 89) u105 105),Z1847,Z1847⟩,Z2749,Z3774⟩,⟨⟨(R u119 Z1181 119),Z5784,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u119 Z2017 119),(R (R Z7446 u41 41) u105 105),(R u119 Z2017 119),(R u119 Z2017 119)⟩,(R Z3021 u51 51),Z4512⟩⟩,⟨⟨⟨Z330,Z5065,Z330,Z330⟩,⟨Z1484,Z6298,Z1484,Z1484⟩,⟨(R Z2342 u105 105),(R (R Z7776 u41 41) u105 105),(R Z2342 u105 105),(R Z2342 u105 105)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u9 Z624 9),Z5371,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1648 96),(R (R Z6576 u41 41) u105 105),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 Z2485 112),Z3613⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z5661,(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨Z1871,(R (R Z6971 u85 85) u89 89),Z1871,Z1871⟩,Z2840,Z3855⟩,⟨⟨(R u96 Z1232 96),Z5837,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2050 48),(R (R (R Z7581 u41 41) u89 89) u105 105),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3077,Z4757⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4823,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u82 (R u74 Z1347 74) 82),Z5942,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R Z2183 u105 105),(R Z7651 u85 85),(R Z2183 u105 105),(R Z2183 u105 105)⟩,Z3130⟩,⟨⟨Z378,Z5147,Z378,Z378⟩,⟨(R u32 Z1534 32),Z6428,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2386 112),(R (R Z7831 u41 41) u105 105),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3380⟩,⟨⟨Z679,Z5459,Z679,Z679⟩,⟨Z1749,(R (R Z6642 u41 41) u105 105),Z1749,Z1749⟩,Z2647,Z3661⟩,⟨⟨Z1021,Z5721,Z1021,Z1021⟩,⟨Z1940,(R Z7110 u85 85),Z1940,Z1940⟩,Z2946,Z3878⟩⟩,⟨⟨⟨Z267,Z4898,Z267,Z267⟩,⟨(R u75 Z1406 75),Z6050,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u48 Z2249 48),(R (R Z7692 u89 89) u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3180⟩,⟨⟨(R u74 Z501 74),Z5213,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1578 32),(R Z6492 u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2430 112),Z3454⟩,⟨⟨(R Z746 u11 11),Z5508,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1820,Z6704,Z1820,Z1820⟩,Z2681,Z3758⟩,⟨⟨Z1095,Z5748,Z1095,Z1095⟩,⟨Z1978,(R (R Z7155 u41 41) u105 105),Z1978,Z1978⟩,Z2993,Z4116⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4929,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1450 96),(R Z6124 u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2287 112),(R (R Z7734 u41 41) u105 105),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u119 Z3252 119)⟩,⟨⟨(R (R Z587 u10 10) u11 11),Z5267,(R (R Z587 u10 10) u11 11),(R (R Z587 u10 10) u11 11)⟩,⟨(R u32 Z1629 32),(R (R Z6544 u41 41) u105 105),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2473 112),Z3524⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5625,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1854,(R (R Z6856 u41 41) u105 105),Z1854,Z1854⟩,(R Z2756 u50 50),Z3800⟩,⟨⟨(R u119 Z1194 119),Z5801,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u119 Z2023 119),Z7460,(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z3032,Z4556⟩⟩,⟨⟨⟨Z340,Z5073,Z340,Z340⟩,⟨Z1502,Z6317,Z1502,Z1502⟩,⟨Z2348,(R (R Z7781 u41 41) u105 105),Z2348,Z2348⟩,Z3322⟩,⟨⟨(R u9 Z631 9),Z5389,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1652 96),Z6600,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2507 113),Z3619⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5683,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z6987 u89 89) u118 118),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z2866,Z3860⟩,⟨⟨(R u96 Z1241 96),Z5852,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2065 112),(R (R Z7612 u41 41) u105 105),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3099,Z4769⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24898 ok24898)
