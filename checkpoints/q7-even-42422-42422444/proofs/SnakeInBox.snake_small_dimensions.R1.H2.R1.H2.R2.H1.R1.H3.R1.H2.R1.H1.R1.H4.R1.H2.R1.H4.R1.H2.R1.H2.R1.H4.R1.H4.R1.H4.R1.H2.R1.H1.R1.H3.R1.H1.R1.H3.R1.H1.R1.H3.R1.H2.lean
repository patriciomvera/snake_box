import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s22456 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9297996769550045495326) (lf 57349) (lf 57349)) (node (lf 135802505322663) (lf 17248993322) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564270233) (lf 129755928952906) (lf 14564270233) (lf 14564270233)) (lf 3326229)) (node (node (lf 9961593097067841052678) (lf 9371864822732938641460) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 499761) (lf 747672307484508168) (lf 499761) (lf 499761)) (lf 1810641) (lf 3539273)) (node (node (lf 51129237069837) (lf 10805641224) (lf 51129237069837) (lf 51129237069837)) (node (lf 1663051) (lf 11140382740) (lf 1663051) (lf 1663051)) (lf 9298240007368016167116) (lf 6862891436130552741904)) (node (node (lf 163831125213227) (lf 17247272982) (lf 163831125213227) (lf 163831125213227)) (node (lf 131405532684431) (lf 1044943972181000218) (lf 131405532684431) (lf 131405532684431)) (lf 1144052860663447770) (lf 6862963500321660567580))) (node (node (node (lf 1543626759) (lf 9298239963929923944478) (lf 1543626759) (lf 1543626759)) (node (lf 16711622809) (lf 17248927854) (lf 16711622809) (lf 16711622809)) (lf 6241869853) (lf 3408159)) (node (node (lf 79724190736521) (lf 9298140900131284402234) (lf 79724190736521) (lf 79724190736521)) (node (lf 9445588753034933305504) (lf 78074720927756) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 66528037642281) (lf 3408225)) (node (node (lf 104464343359630) (lf 88520081489932) (lf 104464343359630) (lf 104464343359630)) (node (lf 59928820162635) (lf 108856348983318) (lf 59928820162635) (lf 59928820162635)) (lf 140203907735727) (lf 7527055287578597376016)) (node (node (lf 1062952877965025420) (lf 130849265950746) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7583965201) (lf 2015268) (lf 7583965201) (lf 7583965201)) (lf 1720445434923302974) (lf 7600896313666168111132))) (node (node (node (lf 79791760605869319544422404) (lf 9297942734051098345516) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8389107757) (lf 1157555959406379078) (lf 8389107757) (lf 8389107757)) (lf 16980353181) (lf 3162411)) (node (node (lf 30238650343447) (lf 9298239989218691383372) (lf 30238650343447) (lf 30238650343447)) (node (lf 1468220762757857351) (lf 130851279847436) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 1117024664621220008) (lf 3309935)) (node (node (lf 1315079681179164676) (lf 135250735890444) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 130305886871693) (lf 15570108438) (lf 130305886871693) (lf 130305886871693)) (lf 132507192107241) (lf 6641584554839210524696)) (node (node (lf 8781505959783715618958) (lf 141300532297764) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6241820741) (lf 16778575910) (lf 6241820741) (lf 6241820741)) (lf 2105585) (lf 9150566931048665137180))) (node (node (node (lf 9887797121271134789636) (lf 9298140892434703007788) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 4228243487) (lf 137454792482924) (lf 4228243487) (lf 4228243487)) (lf 14966972575) (lf 3473729)) (node (node (lf 101165808427144) (lf 88520082333708) (lf 101165808427144) (lf 101165808427144)) (node (lf 114912455614661) (lf 108861181181966) (lf 114912455614661) (lf 114912455614661)) (lf 1639378441399271468) (lf 3391869)) (node (node (lf 57728185999397) (lf 135250735906830) (lf 57728185999397) (lf 57728185999397)) (node (lf 61028197556239) (lf 108856349114394) (lf 61028197556239) (lf 61028197556239)) (lf 140204444672215) (lf 6641539521041959993372)) (node (node (lf 16174686377) (lf 1157552658723962918) (lf 16174686377) (lf 16174686377)) (node (lf 1108007568621101254) (lf 137454792048682) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3178765) (lf 9297942726354516951070)))) (node (node (node (node (lf 2483101701) (lf 8043699237328807100446) (lf 2483101701) (lf 2483101701)) (node (lf 3825655833) (lf 13288874054) (lf 3825655833) (lf 3825655833)) (node (lf 52232909840411) (lf 129757942218856) (lf 52232909840411) (lf 52232909840411)) (lf 3424537)) (node (node (lf 113811198713999) (lf 9372026952319524274228) (lf 113811198713999) (lf 113811198713999)) (node (lf 1564849) (lf 9127100424) (lf 1564849) (lf 1564849)) (lf 1777825) (lf 3293515)) (node (node (lf 103364831715468) (lf 1157536164036034568) (lf 103364831715468) (lf 103364831715468)) (node (lf 181425459019851) (lf 13153894420) (lf 181425459019851) (lf 181425459019851)) (lf 9298240007367613317292) (lf 6346391609265000529936)) (node (node (lf 59926403964965) (lf 129753177489430) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092566125297806) (lf 1071984262045827098) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1144052309766652090) (lf 9297933718055750565916))) (node (node (node (lf 4764917767) (lf 8855247895680004816936) (lf 4764917767) (lf 4764917767)) (node (lf 1414164371881811994) (lf 1157533969039278148) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 8389369933) (lf 3195173)) (node (node (lf 7674638256168252850316) (lf 9298077857433082495048) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1459212463588810756) (lf 9395453964) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 1621361843598065704) (lf 3514795)) (node (node (lf 999903581619609742) (lf 88520081621004) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 59929625469003) (lf 111055640756246) (lf 59929625469003) (lf 59929625469003)) (lf 131407411798191) (lf 5829873772398985314328)) (node (node (lf 25841409253391) (lf 16778534938) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027448465) (lf 137452241600548) (lf 14027448465) (lf 14027448465)) (lf 140204578824415) (lf 8855274910680699322396))) (node (node (node (lf 109961364504713) (lf 8043618180232095678508) (lf 109961364504713) (lf 109961364504713)) (node (lf 16980091067) (lf 1044946175029739594) (lf 16980091067) (lf 16980091067)) (lf 6376087583) (lf 3326251)) (node (node (lf 30238650327047) (lf 9298239990318203011150) (lf 30238650327047) (lf 30238650327047)) (node (lf 118211393167559) (lf 8707773006888699510796) (lf 118211393167559) (lf 118211393167559)) (lf 16846282987) (lf 3457393)) (node (node (lf 10846928735012546469894) (lf 141296773791758) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 130305886822541) (lf 2048022) (lf 130305886822541) (lf 130305886822541)) (lf 9445818464107209818288) (lf 7527046284777389129752)) (node (node (lf 3288719377) (lf 141302814277668) (lf 3288719377) (lf 3288719377)) (node (lf 14832804037) (lf 8781713119864653971494) (lf 14832804037) (lf 14832804037)) (lf 3227907) (lf 6715371534432717832222))) (node (node (node (lf 94568470151309) (lf 8043618181331607306286) (lf 94568470151309) (lf 94568470151309)) (node (lf 12819325103) (lf 141304023335022) (lf 12819325103) (lf 12819325103)) (lf 778321) (lf 3178821)) (node (node (lf 972878685320454280) (lf 16778535041) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 128107668906183) (lf 130851414065166) (lf 128107668906183) (lf 128107668906183)) (lf 139104127639725) (lf 3506557)) (node (node (lf 89464347826477860678565896) (lf 10804822036) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 100949364644900102929432590) (lf 13153894426) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139654621749462) (lf 7526983236581629083676)) (node (node (lf 3557072917) (lf 1318954) (lf 3557072917) (lf 3557072917)) (node (lf 5973385289) (lf 127556503011396) (lf 5973385289) (lf 5973385289)) (lf 3211535) (lf 8855247890182446678046)))) (node (node (node (node (lf 4630618117) (lf 8855364983772758523934) (lf 4630618117) (lf 4630618117)) (node (lf 8120639513) (lf 15570108449) (lf 8120639513) (lf 8120639513)) (node (lf 16846135515) (lf 130857722298476) (lf 16846135515) (lf 16846135515)) (lf 3277083)) (node (node (lf 927837191354318991) (lf 8043681238323460374586) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1548465) (lf 107761266884616) (lf 1548465) (lf 1548465)) (lf 1925349) (lf 3539277)) (node (node (lf 34636696870935) (lf 1071945231127920648) (lf 34636696870935) (lf 34636696870935)) (node (lf 129207314800843) (lf 15838576660) (lf 129207314800843) (lf 129207314800843)) (lf 62129856700463) (lf 8855148803294062952464)) (node (node (lf 90673421238059478307602444) (lf 10804871194) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436465225) (lf 1062940778772611108) (lf 5436465225) (lf 5436465225)) (lf 14020102025498287898684) (lf 8043564128240474112028))) (node (node (node (lf 13745036271621) (lf 8855364989270316662824) (lf 13745036271621) (lf 13745036271621)) (node (lf 137451705696443) (lf 1157554859760517188) (lf 137451705696443) (lf 137451705696443)) (lf 14832853197) (lf 3326245)) (node (node (lf 29139004497941) (lf 9150666034429723279432) (lf 29139004497941) (lf 29139004497941)) (node (lf 125908377215173) (lf 91268860657676) (lf 125908377215173) (lf 125908377215173)) (lf 136905372803273) (lf 3342697)) (node (node (lf 270361) (lf 1157532865769537548) (lf 270361) (lf 270361)) (node (lf 100344827939109294114947084) (lf 909818389160312854) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1080995317913600174) (lf 7526974227183351070744)) (node (node (lf 61026049777679) (lf 10804871204) (lf 61026049777679) (lf 61026049777679)) (node (lf 14698602709) (lf 882796790993469478) (lf 14698602709) (lf 14698602709)) (lf 2105473) (lf 8043681221830785957916))) (node (node (node (lf 1155085) (lf 8855355984270085161004) (lf 1155085) (lf 1155085)) (node (lf 16980091037) (lf 141303754604618) (lf 16980091037) (lf 16980091037)) (lf 8523603999) (lf 3522861)) (node (node (lf 10256777044239291965446) (lf 9372081013107238862932) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1646665) (lf 909805195020648462) (lf 1646665) (lf 1646665)) (lf 1941613) (lf 3252619)) (node (node (lf 100617059377319) (lf 9529729038) (lf 100617059377319) (lf 100617059377319)) (node (lf 8707854109071898132620) (lf 2818867226) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 991317) (lf 7527091320773662916632)) (node (node (lf 7583703081) (lf 16778534948) (lf 7583703081) (lf 7583703081)) (node (lf 52232641372183) (lf 15570108458) (lf 52232641372183) (lf 52232641372183)) (lf 3318163) (lf 6862963501421172195358))) (node (node (node (lf 918828892453732493) (lf 9298086850338686091310) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12819292319) (lf 639585915353808904) (lf 12819292319) (lf 12819292319)) (lf 1056849) (lf 3162439)) (node (node (lf 50031738740763) (lf 88519813005320) (lf 50031738740763) (lf 50031738740763)) (node (lf 114912455598217) (lf 8707773007988211138574) (lf 114912455598217) (lf 114912455598217)) (lf 132507057823917) (lf 3473791)) (node (node (lf 128104447402121) (lf 2105364) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912858267791) (lf 15838576666) (lf 114912858267791) (lf 114912858267791)) (lf 8121032793) (lf 8043492070646436053020)) (node (node (lf 1507509) (lf 108862456250410) (lf 1507509) (lf 1507509)) (node (lf 8120901657) (lf 16778821700) (lf 8120901657) (lf 8120901657)) (lf 3375377) (lf 7379535385880762466334)))) (node (node (node (node (lf 1006706695) (lf 8855419026968287068190) (lf 1006706695) (lf 1006706695)) (node (lf 12416622761) (lf 15839010924) (lf 12416622761) (lf 12416622761)) (node (lf 1126021967399051466) (lf 16779165806) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3473693)) (node (node (lf 82208726765350394861289480) (lf 8043708259921224646714) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 2105529) (lf 129751499767816) (lf 2105529) (lf 2105529)) (lf 15906676933) (lf 3391835)) (node (node (lf 52231030431771) (lf 141304022499336) (lf 52231030431771) (lf 52231030431771)) (node (lf 128657491853515) (lf 909834881834975252) (lf 128657491853515) (lf 128657491853515)) (lf 13503584177088541343790) (lf 6862963493724590800912)) (node (node (lf 129754989985965) (lf 108860308766746) (lf 129754989985965) (lf 129754989985965)) (node (lf 7583965261) (lf 13556596772) (lf 7583965261) (lf 7583965261)) (lf 9445872513899808129212) (lf 7896026204447548293148))) (node (node (node (lf 40134926082057) (lf 9372080988917983051816) (lf 40134926082057) (lf 40134926082057)) (node (lf 4094124061) (lf 1157536168196784198) (lf 4094124061) (lf 4094124061)) (lf 16980353237) (lf 3309863)) (node (node (lf 10182836931263069331460) (lf 9298086866831360507980) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 125358554284229) (lf 108861046964236) (lf 125358554284229) (lf 125358554284229)) (lf 1117024664621449416) (lf 3162479)) (node (node (lf 1319065) (lf 1044923633632083980) (lf 1319065) (lf 1319065)) (node (lf 121509793849541) (lf 344086) (lf 121509793849541) (lf 121509793849541)) (lf 62129856946281) (lf 6862900447727854010392)) (node (node (lf 131403384938639) (lf 1056804) (lf 131403384938639) (lf 131403384938639)) (node (lf 14631485652) (lf 111061815083046) (lf 14631485652) (lf 14631485652)) (lf 1056881) (lf 8043708243428550230044))) (node (node (node (lf 42334217707533) (lf 9150512896649229615148) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228341791) (lf 137454524047464) (lf 4228341791) (lf 4228341791)) (lf 14967038159) (lf 3350935)) (node (node (lf 84626873552489231146975240) (lf 9372063014101892137072) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 57729259986953) (lf 7231871352502177021966) (lf 57729259986953) (lf 57729259986953)) (lf 68726792233005) (lf 3506553)) (node (node (lf 1384489) (lf 1157536164438687758) (lf 1384489) (lf 1384489)) (node (lf 52232104534087) (lf 130849265975322) (lf 52232104534087) (lf 52232104534087)) (lf 696373) (lf 9372080980121890029592)) (node (node (lf 16174686383) (lf 11141390374) (lf 16174686383) (lf 16174686383)) (node (lf 14967038151) (lf 2048042) (lf 14967038151) (lf 14967038151)) (lf 3514795) (lf 9297933719155262193694))) (node (node (node (lf 43432789811215) (lf 9372080992216517935150) (lf 43432789811215) (lf 43432789811215)) (node (lf 516157) (lf 74769206771720) (lf 516157) (lf 516157)) (lf 1827025) (lf 3342663)) (node (node (lf 15944730714125) (lf 88519813136392) (lf 15944730714125) (lf 15944730714125)) (node (lf 8560262142083443769540) (lf 294932) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 139104127590605) (lf 7526956208386795044880)) (node (node (lf 1044936280432255112) (lf 141302814277652) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 122609439694991) (lf 891820483057057818) (lf 122609439694991) (lf 122609439694991)) (lf 1153058409375531192) (lf 9371657643955939688476)) (node (node (lf 31339772698647) (lf 141302814277674) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384921) (lf 130855172161606) (lf 14564384921) (lf 14564384921)) (lf 3522833) (lf 7896044219945569435678))))) (node (node (node (node (node (lf 17314136068) (lf 9371783745845017919518) (lf 17314136068) (lf 17314136068)) (node (lf 104465954168998) (lf 17249026090) (lf 104465954168998) (lf 104465954168998)) (node (lf 16711884953) (lf 130855440597066) (lf 16711884953) (lf 16711884953)) (lf 3211543)) (node (node (lf 9961593105863934074886) (lf 9298086853637220974644) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 96718788214909369626001440) (lf 9126985736) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 2105565) (lf 3162443)) (node (node (lf 85837127663781805736280084) (lf 1157532865501102088) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 50033081294923) (lf 882796790993436692) (lf 50033081294923) (lf 50033081294923)) (lf 8855504637150434525356) (lf 7600761199080276983824)) (node (node (lf 163831125229611) (lf 1318934) (lf 163831125229611) (lf 163831125229611)) (node (lf 8781650092566125297862) (lf 1062958370958917658) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1144052860663447738) (lf 7527046286976412385308))) (node (node (node (lf 2617368583) (lf 9372026940224896368670) (lf 2617368583) (lf 2617368583)) (node (lf 1531963) (lf 2105590) (lf 1531963) (lf 1531963)) (lf 6241820749) (lf 3473695)) (node (node (lf 97316511015053) (lf 9371927876426256826426) (lf 97316511015053) (lf 97316511015053)) (node (lf 1613893) (lf 9395404812) (lf 1613893) (lf 1613893)) (lf 62129453998121) (lf 3440993)) (node (node (lf 122056529404046) (lf 88520081571852) (lf 122056529404046) (lf 122056529404046)) (node (lf 51132458688581) (lf 127550328356886) (lf 51132458688581) (lf 51132458688581)) (lf 132507191861423) (lf 8043618164838932889616)) (node (node (lf 1433647) (lf 130852689133594) (lf 1433647) (lf 1433647)) (node (lf 14027448525) (lf 2048036) (lf 14027448525) (lf 14027448525)) (lf 14093889002892771967038) (lf 7822257242551085383708))) (node (node (node (lf 110512261177481) (lf 9371729710346070769708) (lf 110512261177481) (lf 110512261177481)) (node (lf 8389107741) (lf 141303754571846) (lf 8389107741) (lf 8389107741)) (lf 6376087639) (lf 3195179)) (node (node (lf 47830836387863) (lf 9372062994310682837068) (lf 47830836387863) (lf 47830836387863)) (node (lf 1468216364308684806) (lf 16509927436) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 16040960235) (lf 3342703)) (node (node (lf 1315079681447600132) (lf 137449759145996) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 130306155323589) (lf 15838576662) (lf 130306155323589) (lf 130306155323589)) (lf 132507057856721) (lf 6715371531134182948888)) (node (node (lf 1071961176664227982) (lf 111061479538724) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241820693) (lf 8707745999584586399782) (lf 6241820693) (lf 6241820693)) (lf 3162371) (lf 9298140883638609985564))) (node (node (node (lf 112710479126669) (lf 9150666019036560490540) (lf 112710479126669) (lf 112710479126669)) (node (lf 8523341871) (lf 141304023318636) (lf 8523341871) (lf 8523341871)) (lf 17114587295) (lf 3506497)) (node (node (lf 118757994471560) (lf 88520216551438) (lf 118757994471560) (lf 118757994471560)) (node (lf 119310502125765) (lf 111060204470286) (lf 119310502125765) (lf 119310502125765)) (lf 132507057873101) (lf 3416479)) (node (node (lf 57727112224777) (lf 141303754113038) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028197523471) (lf 127550328487962) (lf 61028197523471) (lf 61028197523471)) (lf 140204444672183) (lf 6715326497336932417564)) (node (node (lf 16174686353) (lf 1157554857747251238) (lf 16174686353) (lf 16174686353)) (node (lf 5973401673) (lf 16779231274) (lf 5973401673) (lf 5973401673)) (lf 3244301) (lf 6862999530218191224862)))) (node (node (node (node (lf 4630585349) (lf 8855355976573503766558) (lf 4630585349) (lf 4630585349)) (node (lf 3825639465) (lf 17248600134) (lf 3825639465) (lf 3825639465)) (node (lf 1558297154291458074) (lf 130857453863016) (lf 1558297154291458074) (lf 1558297154291458074)) (lf 3490073)) (node (node (lf 95668115996815) (lf 9372080995515052818484) (lf 95668115996815) (lf 95668115996815)) (node (lf 1564833) (lf 882780298319003656) (lf 1564833) (lf 1564833)) (lf 2105553) (lf 3342667)) (node (node (lf 120958896832669) (lf 1044923633363648520) (lf 120958896832669) (lf 120958896832669)) (node (lf 120410416455883) (lf 13288128532) (lf 120410416455883) (lf 120410416455883)) (lf 1957999) (lf 6862900443329807499280)) (node (node (lf 59926403964941) (lf 17248993302) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092566125265038) (lf 1071986461069115418) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2072701) (lf 6862972507520915324956))) (node (node (node (lf 4765048839) (lf 7896026211044618059816) (lf 4765048839) (lf 4765048839)) (node (lf 12752224443) (lf 909834887673495620) (lf 12752224443) (lf 12752224443)) (lf 6241755165) (lf 3227941)) (node (node (lf 7674638256168252850312) (lf 8855365006862502707272) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1459212463857246212) (lf 9395535884) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 13282196226605859799080) (lf 3539297)) (node (node (lf 1318945) (lf 141296639754252) (lf 1318945) (lf 1318945)) (node (lf 59928551710733) (lf 130849265975318) (lf 59928551710733) (lf 59928551710733)) (lf 140203773255855) (lf 6346382606463792283672)) (node (node (lf 61026049810471) (lf 17249026074) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027432137) (lf 1062960569982205988) (lf 14027432137) (lf 14027432137)) (lf 9445881521099733975230) (lf 9150422815860589019164))) (node (node (node (lf 109962438246537) (lf 7527172396562072010796) (lf 109962438246537) (lf 109962438246537)) (node (lf 12685058221) (lf 1157552661139882058) (lf 12685058221) (lf 12685058221)) (lf 8523604055) (lf 3391789)) (node (node (lf 47832447049751) (lf 9372062995410194464846) (lf 47832447049751) (lf 47832447049751)) (node (lf 13826064583) (lf 9529622542) (lf 13826064583) (lf 13826064583)) (lf 16040943819) (lf 3482023)) (node (node (lf 1324083581899038726) (lf 88520215707662) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 130306960629901) (lf 909834881834975254) (lf 130306960629901) (lf 130306960629901)) (lf 9445818464106941382832) (lf 8043555118842196099096)) (node (node (lf 3288703017) (lf 141303082745892) (lf 3288703017) (lf 3288703017)) (node (lf 120960776315076) (lf 13153894442) (lf 120960776315076) (lf 120960776315076)) (lf 3252619) (lf 6862945487022662680606))) (node (node (node (lf 112160656195725) (lf 9298077843139431333934) (lf 112160656195725) (lf 112160656195725)) (node (lf 12819325087) (lf 16779231393) (lf 12819325087) (lf 12819325087)) (lf 761945) (lf 3227973)) (node (node (lf 32437673631771) (lf 725156514947497992) (lf 32437673631771) (lf 32437673631771)) (node (lf 119310502125705) (lf 16509943822) (lf 119310502125705) (lf 119310502125705)) (lf 130307900154029) (lf 3539325)) (node (node (lf 97318121824393) (lf 270356) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912858300615) (lf 13288128538) (lf 114912858300615) (lf 114912858300615)) (lf 139654621749430) (lf 7600770212876601507868)) (node (node (lf 12617973941) (lf 1056810) (lf 12617973941) (lf 12617973941)) (node (lf 5973385241) (lf 129755526299716) (lf 5973385241) (lf 5973385241)) (lf 3244303) (lf 6863008537417445982238)))) (node (node (node (node (lf 2483200005) (lf 9298086841542593069086) (lf 2483200005) (lf 2483200005)) (node (lf 12416639145) (lf 15570575464) (lf 12416639145) (lf 12416639145)) (node (lf 14967070923) (lf 16510713964) (lf 14967070923) (lf 14967070923)) (lf 3375389)) (node (node (lf 113261375897743) (lf 8043699252721969889338) (lf 113261375897743) (lf 113261375897743)) (node (lf 1548449) (lf 108860778528776) (lf 1548449) (lf 1548449)) (lf 1917156) (lf 3359055)) (node (node (lf 52228882915351) (lf 1157555955245629448) (lf 52228882915351) (lf 52228882915351)) (node (lf 1053962173398221003) (lf 15972810772) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 69826438094895) (lf 9297870661063897497616)) (node (node (lf 130304007577741) (lf 1318938) (lf 130304007577741) (lf 130304007577741)) (node (lf 7583965263) (lf 344100) (lf 7583965263) (lf 7583965263)) (lf 139105067180253) (lf 6862999529118679597084))) (node (node (node (lf 22541666230281) (lf 9150512894450206359592) (lf 22541666230281) (lf 22541666230281)) (node (lf 16778756283) (lf 1157555959272161348) (lf 16778756283) (lf 16778756283)) (lf 16980353243) (lf 3162407)) (node (node (lf 46731190542357) (lf 9372062992111659581512) (lf 46731190542357) (lf 46731190542357)) (node (lf 1026937276964864197) (lf 7231871351402665394188) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 136905372803241) (lf 3178861)) (node (node (lf 270353) (lf 891801246301208588) (lf 270353) (lf 270353)) (node (lf 100344827939109294114897932) (lf 1044926379994693654) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1144046262788145326) (lf 7895909108658213191704)) (node (node (lf 91277957943850287122137102) (lf 17247322148) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1761493) (lf 1062940778772643878) (lf 1761493) (lf 1761493)) (lf 1056895) (lf 8043699236229295472668))) (node (node (node (lf 15944059559941) (lf 9150503889449974857772) (lf 15944059559941) (lf 15944059559941)) (node (lf 9298010295745849426076) (lf 141304023040074) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 14967070935) (lf 3457327)) (node (node (lf 1253401) (lf 9372081014206750490710) (lf 1253401) (lf 1253401)) (node (lf 57729259987013) (lf 9529671694) (lf 57729259987013) (lf 57729259987013)) (lf 68727060930637) (lf 3424633)) (node (node (lf 11678318759) (lf 10805690382) (lf 11678318759) (lf 11678318759)) (node (lf 8707854109071898083468) (lf 294938) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 991285) (lf 8043618169236979400728)) (node (node (lf 7583703057) (lf 17249026084) (lf 7583703057) (lf 7583703057)) (node (lf 14564384967) (lf 15838576682) (lf 14564384967) (lf 14564384967)) (lf 3326211) (lf 7527046288075924013086))) (node (node (node (lf 1171471) (lf 9150666020136072118318) (lf 1171471) (lf 1171471)) (node (lf 17114325175) (lf 6124958618387998687240) (lf 17114325175) (lf 17114325175)) (lf 106390194915959185433296928) (lf 3211591)) (node (node (lf 1270046982769180699) (lf 141296371138568) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 128107668906181) (lf 180244) (lf 128107668906181) (lf 128107668906181)) (lf 139104396091597) (lf 3506559)) (node (node (lf 828759099802173576) (lf 141300532297748) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 122609439695047) (lf 15972810778) (lf 122609439695047) (lf 122609439695047)) (lf 13872528070709319761976) (lf 8855148809891132719132)) (node (node (lf 1540277) (lf 141300532297770) (lf 1540277) (lf 1540277)) (node (lf 14564384981) (lf 111063962566726) (lf 14564384981) (lf 14564384981)) (lf 3440913) (lf 7527109338470707314718)))) (node (node (node (node (lf 1543577607) (lf 9150566932148176764958) (lf 1543577607) (lf 1543577607)) (node (lf 16711622837) (lf 15838748780) (lf 16711622837) (lf 16711622837)) (node (lf 6241869909) (lf 2048246) (lf 6241869909) (lf 6241869909)) (lf 3490077)) (node (node (lf 82209907429036952849072140) (lf 8043735281518988918842) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1450145) (lf 130851011411976) (lf 1450145) (lf 1450145)) (lf 129757943210180) (lf 3539291)) (node (node (lf 52228882882575) (lf 725157614727577612) (lf 52228882882575) (lf 52228882882575)) (node (lf 128657491869899) (lf 909835981346619412) (lf 128657491869899) (lf 128657491869899)) (lf 1648386740299874350) (lf 7527046280379342618640)) (node (node (lf 129754184654988) (lf 111061479538714) (lf 129754184654988) (lf 129754184654988)) (node (lf 5436448785) (lf 15570108452) (lf 5436448785) (lf 5436448785)) (lf 1153060608667254972) (lf 8043600157037493141532))) (node (node (node (lf 79790579942186610048679940) (lf 7527055302971760164908) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8389107771) (lf 1044943976006484038) (lf 8389107771) (lf 8389107771)) (lf 14832803997) (lf 3424553)) (node (node (lf 10182981059645284720644) (lf 8855419052257054507084) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 125358554316997) (lf 111060070252556) (lf 125358554316997) (lf 125358554316997)) (lf 1117024664621449384) (lf 3211631)) (node (node (lf 1319057) (lf 1157552656979132428) (lf 1319057) (lf 1319057)) (node (lf 130305886871749) (lf 13153894422) (lf 130305886871749) (lf 130305886871749)) (lf 111225898279995991998988336) (lf 7526983234382605828120)) (node (node (lf 1071961176731410598) (lf 107762944606244) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1744981) (lf 129753513033766) (lf 1744981) (lf 1744981)) (lf 2105599) (lf 8043735265026314502172))) (node (node (node (lf 42334217805837) (lf 9298086849239174463532) (lf 42334217805837) (lf 42334217805837)) (node (lf 8523341883) (lf 141304023285864) (lf 8523341883) (lf 8523341883)) (lf 17114587351) (lf 3375425)) (node (node (lf 84628054252200188107210772) (lf 9372081028500401651824) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 57729259970569) (lf 8707610878401625505806) (lf 57729259970569) (lf 57729259970569)) (lf 1639378441600868428) (lf 3187075)) (node (node (lf 22542605918217) (lf 1044923633766301710) (lf 22542605918217) (lf 22542605918217)) (node (lf 61028197556295) (lf 11140382746) (lf 61028197556295) (lf 61028197556295)) (lf 8389599317) (lf 6198817663272125448220)) (node (node (lf 11879686289) (lf 1157532867514368038) (lf 11879686289) (lf 11879686289)) (node (lf 16577716439) (lf 909834881834975274) (lf 16577716439) (lf 16577716439)) (lf 3547567) (lf 6862972508620426952734))) (node (node (node (lf 43433863553039) (lf 8043618184630142189620) (lf 43433863553039) (lf 43433863553039)) (node (lf 516153) (lf 9126969352) (lf 516153) (lf 516153)) (lf 2105567) (lf 3424585)) (node (node (lf 33537051025429) (lf 141296371269640) (lf 33537051025429) (lf 33537051025429)) (node (lf 7969930299079227113608) (lf 107756703219732) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 139104127590573) (lf 5829873768000938803216)) (node (node (lf 32438747504683) (lf 141303216979988) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532717199) (lf 1044942872669356058) (lf 131405532717199) (lf 131405532717199)) (lf 140204713140459) (lf 6641584557038233780252)) (node (node (lf 34638307581975) (lf 129753177489450) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564368585) (lf 16510402630) (lf 14564368585) (lf 14564368585)) (lf 3178773) (lf 8043618172535514284062))))) (node (node (node (node (node (lf 872488965) (lf 8043681222930297585694) (lf 872488965) (lf 872488965)) (node (lf 135252682408119) (lf 13154656324) (lf 135252682408119) (lf 135252682408119)) (node (lf 1794139) (lf 16510435402) (lf 1794139) (lf 1794139)) (lf 3277079)) (node (node (lf 9961593105864873598982) (lf 9298113875234985246772) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1564861) (lf 9127018504) (lf 1564861) (lf 1564861)) (lf 1810593) (lf 3195211)) (node (node (lf 85837127663781805736280076) (lf 891801246032773128) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 181424653697099) (lf 1044926379994693652) (lf 181424653697099) (lf 181424653697099)) (lf 9298240007368015970476) (lf 7822122127965194256400)) (node (node (lf 1417261) (lf 127554154201110) (lf 1417261) (lf 1417261)) (node (lf 8191291231262545068174) (lf 1071965570347876378) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1144052860663316666) (lf 7822194192156302082076))) (node (node (node (lf 4764852231) (lf 9372080983420424912926) (lf 4764852231) (lf 4764852231)) (node (lf 33539064422427) (lf 2048161) (lf 33539064422427) (lf 33539064422427)) (lf 8389369941) (lf 3490079)) (node (node (lf 114908697059469) (lf 7600977402648716738632) (lf 114908697059469) (lf 114908697059469)) (node (lf 46734412161093) (lf 882782497342128140) (lf 46734412161093) (lf 46734412161093)) (lf 66527500509225) (lf 3473761)) (node (node (lf 122058542678175) (lf 141296639705100) (lf 122058542678175) (lf 122058542678175)) (node (lf 59928551710789) (lf 129749620047894) (lf 59928551710789) (lf 59928551710789)) (lf 140203773485263) (lf 7600977371862391160848)) (node (node (lf 26941189349391) (lf 130850541649946) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027448521) (lf 909834881834975268) (lf 14027448521) (lf 14027448521)) (lf 140204578889967) (lf 7896044218846057807900))) (node (node (node (lf 110512261243017) (lf 9297969755648862617644) (lf 110512261243017) (lf 110512261243017)) (node (lf 12685107373) (lf 137452242346054) (lf 12685107373) (lf 12685107373)) (lf 6376087631) (lf 3244331)) (node (node (lf 30238247673863) (lf 9372081008709192351820) (lf 30238247673863) (lf 30238247673863)) (node (lf 1468220762355195910) (lf 16778362892) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 16846266603) (lf 3375473)) (node (node (lf 1368103) (lf 141304022532108) (lf 1368103) (lf 1368103)) (node (lf 130306155323533) (lf 15972810774) (lf 130306155323533) (lf 130306155323533)) (lf 9445818464107210014928) (lf 7895963151853741735960)) (node (node (lf 3288719405) (lf 141300800765988) (lf 3288719405) (lf 3288719405)) (node (lf 5704818709) (lf 8781532975879558823974) (lf 5704818709) (lf 5704818709)) (lf 3187075) (lf 9371927859933582409756))) (node (node (node (lf 112711552868493) (lf 9298239971626505338924) (lf 112711552868493) (lf 112711552868493)) (node (lf 8523341855) (lf 141303754899566) (lf 8523341855) (lf 8523341855)) (lf 778333) (lf 3522881)) (node (node (lf 118759605141657) (lf 10805583898) (lf 118759605141657) (lf 118759605141657)) (node (lf 128106595147973) (lf 127552879132686) (lf 128106595147973) (lf 128106595147973)) (lf 132507057873069) (lf 3441021)) (node (node (lf 57727649128457) (lf 137449759162382) (lf 57727649128457) (lf 57727649128457)) (node (lf 61029271330831) (lf 129749620178970) (lf 61029271330831) (lf 61029271330831)) (lf 136905775308983) (lf 6862900449926877265948)) (node (node (lf 33538661720085) (lf 141303754309670) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120901719) (lf 108864805060676) (lf 8120901719) (lf 8120901719)) (lf 3293453) (lf 7527082316872943042590)))) (node (node (node (node (lf 1409392645) (lf 9298077834343338311710) (lf 1409392645) (lf 1409392645)) (node (lf 3825639449) (lf 13557309514) (lf 3825639449) (lf 3825639449)) (node (lf 12765570287955624935450) (lf 16510681192) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3522841)) (node (node (lf 113260302041231) (lf 8043618185729653817398) (lf 113260302041231) (lf 113260302041231)) (node (lf 2105535) (lf 91268592222216) (lf 2105535) (lf 2105535)) (lf 1712289) (lf 3457357)) (node (node (lf 990895282853224588) (lf 1157552656710696968) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 129206509478091) (lf 13556596756) (lf 129206509478091) (lf 129206509478091)) (lf 69826572574799) (lf 7526983229984559317008)) (node (node (lf 59926403915789) (lf 16778534934) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092016033906830) (lf 11140382756) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8389501021) (lf 7527055294175667142684))) (node (node (node (lf 1122313) (lf 8043618178033072422952) (lf 1122313) (lf 1122313)) (node (lf 137451705696443) (lf 1157536168062566468) (lf 137451705696443) (lf 137451705696443)) (lf 8389369885) (lf 3260709)) (node (node (lf 7674638256168252833928) (lf 9150512912042392404040) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 117111747322053) (lf 882782497342259212) (lf 117111747322053) (lf 117111747322053)) (lf 136904835899593) (lf 3211625)) (node (node (lf 270367) (lf 10805673996) (lf 270367) (lf 270367)) (node (lf 59928551661581) (lf 11140382742) (lf 59928551661581) (lf 59928551661581)) (lf 1144046262788374734) (lf 6715317487938654404632)) (node (node (lf 34637770743823) (lf 91270269943844) (lf 34637770743823) (lf 34637770743823)) (node (lf 16174948553) (lf 135253486813220) (lf 16174948553) (lf 16174948553)) (lf 9445881521099197104318) (lf 9297996768450533867548))) (node (node (node (lf 109962438312073) (lf 7600977387255553949740) (lf 109962438312073) (lf 109962438312073)) (node (lf 12684992669) (lf 1157554860163170378) (lf 12684992669) (lf 12684992669)) (lf 8523604047) (lf 3457325)) (node (node (lf 10256632915856673923078) (lf 9372081009808703979598) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 14362935495) (lf 747675606019391502) (lf 14362935495) (lf 14362935495)) (lf 16846250187) (lf 3506545)) (node (node (lf 1324087979945549830) (lf 88520215789582) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 8707854109071898132676) (lf 137452107366422) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9445818463007429755056) (lf 7600869289869380583448)) (node (node (lf 3288702993) (lf 141303216980004) (lf 3288702993) (lf 3288702993)) (node (lf 1761367) (lf 13288128554) (lf 1761367) (lf 1761367)) (lf 3260675) (lf 7895963155152276619294))) (node (node (node (lf 112161729937549) (lf 8855364992568851546158) (lf 112161729937549) (lf 112161729937549)) (node (lf 17114325179) (lf 17249026294) (lf 17114325179) (lf 17114325179)) (lf 761937) (lf 3293509)) (node (node (lf 50029859676187) (lf 725157614459142152) (lf 50029859676187) (lf 50029859676187)) (node (lf 128106595147913) (lf 16778379278) (lf 128106595147913) (lf 128106595147913)) (lf 139104396091621) (lf 3359103)) (node (node (lf 101716168335497) (lf 1318932) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912858300559) (lf 13556596762) (lf 114912858300559) (lf 114912858300559)) (lf 136356019486902) (lf 7822131141761518780444)) (node (node (lf 12617973941) (lf 2105386) (lf 12617973941) (lf 12617973941)) (node (lf 8120901705) (lf 130855037943876) (lf 8120901705) (lf 8120901705)) (lf 3260687) (lf 7527091324072197799966)))) (node (node (node (node (lf 4630683653) (lf 8043735266125826129950) (lf 4630683653) (lf 4630683653)) (node (lf 12416639129) (lf 17248878696) (lf 12416639129) (lf 12416639129)) (node (lf 16846151899) (lf 16779149420) (lf 16846151899) (lf 16846151899)) (lf 3391773)) (node (node (lf 1187857) (lf 8855355991966666555450) (lf 1187857) (lf 1187857)) (node (lf 2105533) (lf 111059801817096) (lf 2105533) (lf 2105533)) (lf 15906709733) (lf 3457359)) (node (node (lf 34636696870927) (lf 141303754063880) (lf 34636696870927) (lf 34636696870927)) (node (lf 119860593524939) (lf 2015252) (lf 119860593524939) (lf 119860593524939)) (lf 1648386740367253582) (lf 6420241635954756255760)) (node (node (lf 130304812884109) (lf 2105370) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436465169) (lf 13153894436) (lf 5436465169) (lf 5436465169)) (lf 139105067049149) (lf 8043591149838238384156))) (node (node (node (lf 40133852274697) (lf 9150666016837537234984) (lf 40133852274697) (lf 40133852274697)) (node (lf 16778772667) (lf 141303754555460) (lf 16778772667) (lf 16778772667)) (lf 14832853149) (lf 3211559)) (node (node (lf 46732801155093) (lf 9372081006510169096264) (lf 46732801155093) (lf 46732801155093)) (node (lf 116561924391109) (lf 9395585036) (lf 116561924391109) (lf 116561924391109)) (lf 132506789159081) (lf 3244397)) (node (node (lf 1319071) (lf 1157533965281181708) (lf 1319071) (lf 1319071)) (node (lf 114912724082885) (lf 1062940778772611094) (lf 114912724082885) (lf 114912724082885)) (lf 1144045712696787118) (lf 8043483061248158040088)) (node (node (lf 97318524477583) (lf 294945) (lf 97318524477583) (lf 97318524477583)) (node (lf 1794261) (lf 107763280150566) (lf 1794261) (lf 1794261)) (lf 1056893) (lf 8855355975473992138780))) (node (node (node (lf 24740957921293) (lf 9298077842039919706156) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228341815) (lf 1157554862176436328) (lf 4228341815) (lf 4228341815)) (lf 14967070927) (lf 3359031)) (node (node (lf 13745439023113) (lf 9298239996915272777818) (lf 13745439023113) (lf 13745439023113)) (node (lf 40136939708425) (lf 9529753614) (lf 40136939708425) (lf 40136939708425)) (lf 68727060930605) (lf 3449251)) (node (node (lf 12215189671) (lf 9530515470) (lf 12215189671) (lf 12215189671)) (node (lf 1695823) (lf 108856349065242) (lf 1695823) (lf 1695823)) (lf 1024085) (lf 8855355973274968883224)) (node (node (lf 11879702701) (lf 91270269976614) (lf 11879702701) (lf 11879702701)) (node (lf 16577667287) (lf 15972810794) (lf 16577667287) (lf 16577667287)) (lf 3350935) (lf 7600833264370896437278))) (node (node (node (lf 17043571204103) (lf 9298239972726016966702) (lf 17043571204103) (lf 17043571204103)) (node (lf 12819226783) (lf 78074452492296) (lf 12819226783) (lf 12819226783)) (lf 1827037) (lf 3227975)) (node (node (lf 1270064574955225115) (lf 88519813021704) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 119310502109321) (lf 213012) (lf 119310502109321) (lf 119310502109321)) (lf 139104396091565) (lf 3539327)) (node (node (lf 1044936280432255142) (lf 111061479538708) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 131405532717255) (lf 2015258) (lf 131405532717255) (lf 131405532717255)) (lf 136905775456441) (lf 9150296715071022415900)) (node (node (lf 12617973941) (lf 111061479538730) (lf 12617973941) (lf 12617973941)) (node (lf 14564384969) (lf 127556637229126) (lf 14564384969) (lf 14564384969)) (lf 3457297) (lf 7600896314765679738910)))) (node (node (node (node (lf 2617319431) (lf 9298140884738121613342) (lf 2617319431) (lf 2617319431)) (node (lf 12416524441) (lf 17248911468) (lf 12416524441) (lf 12416524441)) (node (lf 6241869901) (lf 8781560013969997512772) (lf 6241869901) (lf 6241869901)) (lf 3522845)) (node (node (lf 82209907429036952849072136) (lf 8855419042361449857082) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 2105521) (lf 16509894664) (lf 2105521) (lf 2105521)) (lf 1908841) (lf 3318163)) (node (node (lf 86441664369572614550798350) (lf 88520081440780) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1679437) (lf 213014) (lf 1679437) (lf 1679437)) (lf 132507192090799) (lf 7600833256674315042832)) (node (node (lf 1062952877965025420) (lf 127554154201114) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7583965257) (lf 15838576676) (lf 7583965257) (lf 7583965257)) (lf 2089087) (lf 7379535384781250838556))) (node (node (node (lf 79791760533807327459983364) (lf 7600842279266732589100) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4094074909) (lf 1157552660871446598) (lf 4094074909) (lf 4094074909)) (lf 16980353229) (lf 3506473)) (node (node (lf 10182981059645553156100) (lf 9298140910026889052236) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1630279) (lf 127552744914956) (lf 1630279) (lf 1630279)) (lf 1080992018976014504) (lf 3244399)) (node (node (lf 29140078370853) (lf 1157554856002420748) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713566560397) (lf 13288128534) (lf 112713566560397) (lf 112713566560397)) (lf 111225898279995991730552880) (lf 8043492068447412797464)) (node (node (lf 1071953480082833550) (lf 141300398063652) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5973385285) (lf 130853024677926) (lf 5973385285) (lf 5973385285)) (lf 2105597) (lf 8043744272225569259548))) (node (node (node (lf 9887652997286160605188) (lf 9371873825534146887724) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 4228309023) (lf 1157555961956515948) (lf 4228309023) (lf 4228309023)) (lf 14967038111) (lf 3408193)) (node (node (lf 84628054252200188107210760) (lf 9372081032898448162936) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 99135754527527676485877768) (lf 9529802766) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1639378441600868396) (lf 3219847)) (node (node (lf 57727112241189) (lf 1157552657113350158) (lf 57727112241189) (lf 57727112241189)) (node (lf 43435743043599) (lf 344090) (lf 43435743043599) (lf 43435743043599)) (lf 8389599285) (lf 6346391615862070296604)) (node (node (lf 16174686381) (lf 1157536166049300518) (lf 16174686381) (lf 16174686381)) (node (lf 16577650887) (lf 137452107366442) (lf 16577650887) (lf 16577650887)) (lf 3178761) (lf 8043564129339985739806))) (node (node (node (lf 43433863536647) (lf 8855355988668131672116) (lf 43433863536647) (lf 43433863536647)) (node (lf 516145) (lf 882780298318872584) (lf 516145) (lf 516145)) (lf 1826977) (lf 3457353)) (node (node (lf 51129237069845) (lf 747686057956655112) (lf 51129237069845) (lf 51129237069845)) (node (lf 8560262142083443769480) (lf 111055640756244) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 130307497500845) (lf 6346382602065745772560)) (node (node (lf 1342104577880981547) (lf 16510099476) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 131406606491847) (lf 1062957271447273498) (lf 131406606491847) (lf 131406606491847)) (lf 140204578791643) (lf 6862945485923151052828)) (node (node (lf 1396149973103861782) (lf 141303082745898) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 14564368537) (lf 16778838086) (lf 14564368537) (lf 14564368537)) (lf 3277077) (lf 8855274911780210950174))))) (node (node (node (node (node (lf 1409359877) (lf 7600977379558972555294) (lf 1409359877) (lf 1409359877)) (node (lf 3825655849) (lf 17248583748) (lf 3825655849) (lf 3825655849)) (node (lf 51133398212635) (lf 16778870858) (lf 51133398212635) (lf 51133398212635)) (lf 3408153)) (node (node (lf 113810124972175) (lf 9298140896832749518900) (lf 113810124972175) (lf 113810124972175)) (node (lf 1564857) (lf 1062924286098096136) (lf 1564857) (lf 1564857)) (lf 2105561) (lf 3244363)) (node (node (lf 85837127663781805736230924) (lf 1157533965012746248) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 181425459003467) (lf 344084) (lf 181425459003467) (lf 181425459003467)) (lf 9298226494919463764140) (lf 8043483056850111528976)) (node (node (lf 24741897609229) (lf 141302814277654) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781587041621250719886) (lf 1062977062656868378) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1135045110511911098) (lf 8043555121041219354652))) (node (node (node (lf 2617434119) (lf 7822230227550390878248) (lf 2617434119) (lf 2617434119)) (node (lf 34638576050203) (lf 2105594) (lf 34638576050203) (lf 34638576050203)) (lf 6241820701) (lf 3178789)) (node (node (lf 114908697043081) (lf 8855355999663247949896) (lf 114908697043081) (lf 114908697043081)) (node (lf 1459208065542299652) (lf 9395421196) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 1621361844068098120) (lf 3490145)) (node (node (lf 999903581619609742) (lf 747686058225090572) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 42336231399437) (lf 294934) (lf 42336231399437) (lf 42336231399437)) (lf 140203773485231) (lf 9372080975723843518480)) (node (node (lf 61026184060971) (lf 16510099482) (lf 61026184060971) (lf 61026184060971)) (node (lf 16174948559) (lf 1062957271447273508) (lf 16174948559) (lf 16174948559)) (lf 140204578889951) (lf 8043618171436002656284))) (node (node (node (lf 92369178460297) (lf 7527109346167288709164) (lf 92369178460297) (lf 92369178460297)) (node (lf 12685107357) (lf 141304023007302) (lf 12685107357) (lf 12685107357)) (lf 8523604059) (lf 3309867)) (node (node (lf 47832447000599) (lf 9150666037728258162766) (lf 47832447000599) (lf 47832447000599)) (node (lf 1468220762757849094) (lf 7453367388276404027404) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 15906726091) (lf 3408241)) (node (node (lf 25841275035655) (lf 88520215658510) (lf 25841275035655) (lf 25841275035655)) (node (lf 121509793800333) (lf 2015254) (lf 121509793800333) (lf 121509793800333)) (lf 9445818464107210014896) (lf 6862963498122637312024)) (node (node (lf 3288719401) (lf 127554154201124) (lf 3288719401) (lf 3288719401)) (node (lf 14564368581) (lf 1107996570148225062) (lf 14564368581) (lf 14564368581)) (lf 3195139) (lf 9372080982320913285148))) (node (node (node (lf 112711552966797) (lf 7600869301964008489006) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819325111) (lf 137454926700654) (lf 12819325111) (lf 12819325111)) (lf 778329) (lf 3547567)) (node (node (lf 972878685320454280) (lf 141303216980001) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 110514274869385) (lf 129751902421006) (lf 110514274869385) (lf 110514274869385)) (lf 139104127639757) (lf 3473789)) (node (node (lf 89464347826477860678582280) (lf 17247158292) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 100948774286038799349235726) (lf 130849266024474) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 140204310192311) (lf 7379409283991684235292)) (node (node (lf 4094074917) (lf 137450094862374) (lf 4094074917) (lf 4094074917)) (node (lf 5973401625) (lf 111063828348996) (lf 5973401625) (lf 5973401625)) (lf 3326221) (lf 8043591150937750011934)))) (node (node (node (node (lf 2483134469) (lf 8043708244528061857822) (lf 2483134469) (lf 2483134469)) (node (lf 3825541145) (lf 17248632906) (lf 3825541145) (lf 3825541145)) (node (lf 14832853195) (lf 16779116648) (lf 14832853195) (lf 14832853195)) (lf 3244315)) (node (node (lf 113261375783055) (lf 9372080996614564446262) (lf 113261375783055) (lf 113261375783055)) (node (lf 1548473) (lf 9127149576) (lf 1548473) (lf 1548473)) (lf 9445732885817342951584) (lf 3490125)) (node (node (lf 17044242358287) (lf 1157554855733985288) (lf 17044242358287) (lf 17044242358287)) (node (lf 129207314784459) (lf 15570108436) (lf 129207314784459) (lf 129207314784459)) (lf 69826572574767) (lf 8043492064049366286352)) (node (node (lf 90673421238059478307651596) (lf 10804822042) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436465229) (lf 882796790993436708) (lf 5436465229) (lf 5436465229)) (lf 8389500989) (lf 7600842270470639566876))) (node (node (node (lf 13745036271623) (lf 7600959370658021179432) (lf 13745036271623) (lf 13745036271623)) (node (lf 137451705696443) (lf 1157552660737228868) (lf 137451705696443) (lf 137451705696443)) (lf 14832853205) (lf 3309861)) (node (node (lf 15944596496389) (lf 9298086864632337252424) (lf 15944596496389) (lf 15944596496389)) (node (lf 125907840344261) (lf 909804095509135372) (lf 125907840344261) (lf 125907840344261)) (lf 128108474212521) (lf 3309929)) (node (node (lf 270365) (lf 882794047046451212) (lf 270365) (lf 270365)) (node (lf 100344237589254090412032012) (lf 882796790993436694) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1144046262788374702) (lf 6862891440528599253016)) (node (node (lf 61026049810447) (lf 141298384551972) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027399313) (lf 11140415526) (lf 14027399313) (lf 14027399313)) (lf 9445881518900173848766) (lf 9371783744745506291740))) (node (node (node (lf 900812294652559497) (lf 8043699245025388494892) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16980091053) (lf 1157555959674814538) (lf 16980091053) (lf 16980091053)) (lf 6375989279) (lf 3506477)) (node (node (lf 10256777031044749778950) (lf 9150666041026793046100) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 14362984647) (lf 9529638926) (lf 14362984647) (lf 14362984647)) (lf 1126030764565946570) (lf 3539313)) (node (node (lf 1324087980348203014) (lf 141296773922830) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 8117504253868195217548) (lf 1062960569982205974) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1024121) (lf 9297969744653746339864)) (node (node (lf 3288670225) (lf 16510099492) (lf 3288670225) (lf 3288670225)) (node (lf 48934106488855) (lf 13556596778) (lf 48934106488855) (lf 48934106488855)) (lf 3293443) (lf 8043537107742221467678))) (node (node (node (lf 112161730035853) (lf 9150512897748741242926) (lf 112161730035853) (lf 112161730035853)) (node (lf 12819292335) (lf 76974940848136) (lf 12819292335) (lf 12819292335)) (lf 1056857) (lf 3342661)) (node (node (lf 50031738724379) (lf 1157503178686709768) (lf 50031738724379) (lf 50031738724379)) (node (lf 128107132035269) (lf 7453367389375915655182) (lf 128107132035269) (lf 128107132035269)) (lf 132507057823949) (lf 3383707)) (node (node (lf 128105521160359) (lf 1056788) (lf 128105521160359) (lf 128105521160359)) (node (lf 131405666967751) (lf 15570108442) (lf 131405666967751) (lf 131405666967751)) (lf 139654554370230) (lf 7895918118056491204636)) (node (node (lf 12617973941) (lf 141300398063658) (lf 12617973941) (lf 12617973941)) (node (lf 5973286937) (lf 16510386244) (lf 5973286937) (lf 5973286937)) (lf 3293455) (lf 8043600158137004769310)))) (node (node (node (node (lf 4630814725) (lf 8043744273325080887326) (lf 4630814725) (lf 4630814725)) (node (lf 16711622839) (lf 15838576673) (lf 16711622839) (lf 16711622839)) (node (lf 16846119115) (lf 16510730350) (lf 16846119115) (lf 16846119115)) (lf 3440925)) (node (node (lf 9346855575561) (lf 9298077849736501100602) (lf 9346855575561) (lf 9346855575561)) (node (lf 1515681) (lf 127552476479496) (lf 1515681) (lf 1515681)) (lf 15638241477) (lf 3359067)) (node (node (lf 52228882915343) (lf 137449759113224) (lf 52228882915343) (lf 52228882915343)) (node (lf 128656686547147) (lf 2048020) (lf 128656686547147) (lf 128656686547147)) (lf 1648379043718479918) (lf 6641602564839673528336)) (node (node (lf 103365905588364) (lf 108856349040666) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436448841) (lf 13288128548) (lf 5436448841) (lf 5436448841)) (lf 1153060609606779068) (lf 6863008536317934354460))) (node (node (node (lf 40134926016521) (lf 9298239969427482083368) (lf 40134926016521) (lf 40134926016521)) (node (lf 4094124077) (lf 137452108128324) (lf 4094124077) (lf 4094124077)) (lf 14832804045) (lf 3227943)) (node (node (lf 46732801187861) (lf 8855365009061525962828) (lf 46732801187861) (lf 46732801187861)) (node (lf 125358017413317) (lf 107761535320076) (lf 125358017413317) (lf 125358017413317)) (lf 136904835670185) (lf 3342701)) (node (node (lf 1319069) (lf 909815644810723340) (lf 1319069) (lf 1319069)) (node (lf 114912724082829) (lf 137450093854742) (lf 114912724082829) (lf 114912724082829)) (lf 1974385) (lf 6198817661073102192664)) (node (node (lf 105015105872015) (lf 1318948) (lf 105015105872015) (lf 105015105872015)) (node (lf 1794263) (lf 108862791794726) (lf 1794263) (lf 1794263)) (lf 1056889) (lf 9298077833243826683932))) (node (node (node (lf 42333143965709) (lf 8855364991469339918380) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228341807) (lf 1157555961688080488) (lf 4228341807) (lf 4228341807)) (lf 14967070879) (lf 3359035)) (node (node (lf 48929945329673) (lf 9372081016405773746266) (lf 48929945329673) (lf 48929945329673)) (node (lf 57729796874311) (lf 91268994875406) (lf 57729796874311) (lf 57729796874311)) (lf 62129722466349) (lf 3473785)) (node (node (lf 12215238823) (lf 909815644944941070) (lf 12215238823) (lf 12215238823)) (node (lf 44535523139655) (lf 129749620129818) (lf 44535523139655) (lf 44535523139655)) (lf 1024053) (lf 8855392002071987912728)) (node (node (lf 11879702697) (lf 141298384584742) (lf 11879702697) (lf 11879702697)) (node (lf 135804250415303) (lf 2015274) (lf 135804250415303) (lf 135804250415303)) (lf 3482023) (lf 8043555122140730982430))) (node (node (node (lf 25840603766799) (lf 9372062977818008420398) (lf 25840603766799) (lf 25840603766799)) (node (lf 17114325151) (lf 7231763262812585050120) (lf 17114325151) (lf 17114325151)) (lf 1827033) (lf 3293511)) (node (node (lf 1286173) (lf 88519813054472) (lf 1286173) (lf 1286173)) (node (lf 128106595131529) (lf 91262015537172) (lf 128106595131529) (lf 128106595131529)) (lf 132507057627309) (lf 6346364587667236257808)) (node (node (lf 8560118009301034123400) (lf 127554154201108) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 113813078204559) (lf 2048026) (lf 113813078204559) (lf 113813078204559)) (lf 1153058410315055288) (lf 9297870667660967264284)) (node (node (lf 1499191) (lf 141300800765994) (lf 1499191) (lf 1499191)) (node (lf 16711885015) (lf 129755660517446) (lf 16711885015) (lf 16711885015)) (lf 3490065) (lf 7822257243650597011486)))) (node (node (node (node (lf 4764803079) (lf 9371927861033094037534) (lf 4764803079) (lf 4764803079)) (node (lf 16711622825) (lf 15973228654) (lf 16711622825) (lf 16711622825)) (node (lf 8389369947) (lf 8781713139655863271498) (lf 8389369947) (lf 8389369947)) (lf 3359007)) (node (node (lf 82209907429036952849055752) (lf 9150566947541339553850) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 2105505) (lf 16778330120) (lf 2105505) (lf 2105505)) (lf 66528037642313) (lf 3375457)) (node (node (lf 86441664369572614550765582) (lf 141296639574028) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 44535388921925) (lf 107756703137814) (lf 44535388921925) (lf 44535388921925)) (lf 140203907735759) (lf 8043555114444149587984)) (node (node (lf 129754989961356) (lf 129753177489434) (lf 129754989961356) (lf 129754989961356)) (node (lf 5436416017) (lf 15972810788) (lf 5436416017) (lf 5436416017)) (lf 1720445434923434078) (lf 7527109337371195686940))) (node (node (node (lf 79791760605864921497911300) (lf 8855220876281263800364) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4094009373) (lf 1157554859894734918) (lf 4094009373) (lf 4094009373)) (lf 14832738461) (lf 3522857)) (node (node (lf 17044108140551) (lf 9150666036628746534988) (lf 17044108140551) (lf 17044108140551)) (node (lf 43435608825863) (lf 129751768203276) (lf 43435608825863) (lf 43435608825863)) (lf 1117020815994978472) (lf 3285391)) (node (node (lf 1315075283132653572) (lf 1157555955514064908) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 121509793849485) (lf 13556596758) (lf 121509793849485) (lf 121509793849485)) (lf 111225898279994892218925104) (lf 8855148807692109463576)) (node (node (lf 1071961176731410574) (lf 108862456250404) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5973385237) (lf 16510140454) (lf 5973385237) (lf 5973385237)) (lf 2105593) (lf 8855419025868775440412))) (node (node (node (lf 9887797121270329483268) (lf 8855419034664868462636) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8523341879) (lf 141303754883180) (lf 8523341879) (lf 8523341879)) (lf 17114587343) (lf 3440961)) (node (node (lf 84628054252200188107194376) (lf 88519813898248) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 99135754527527676485861384) (lf 107761669537806) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1639371844329504812) (lf 3375485)) (node (node (lf 57727112241161) (lf 1157554856136638478) (lf 57727112241161) (lf 57727112241161)) (node (lf 52232104534031) (lf 107756703268890) (lf 52232104534031) (lf 52232104534031)) (lf 8120868917) (lf 6420178592157042720796)) (node (node (lf 11879653521) (lf 1044926383820439590) (lf 11879653521) (lf 11879653521)) (node (lf 135804653068487) (lf 1062960569982205994) (lf 135804653068487) (lf 135804653068487)) (lf 3211529) (lf 8855220868584682405918))) (node (node (node (lf 43433863667727) (lf 9298077846437966217268) (lf 43433863667727) (lf 43433863667727)) (node (lf 499769) (lf 74769206788104) (lf 499769) (lf 499769)) (lf 1810649) (lf 3490121)) (node (node (lf 33537051025421) (lf 88519813185544) (lf 33537051025421) (lf 33537051025421)) (node (lf 8560262142083443753096) (lf 16777510932) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 139104127393965) (lf 6420169578360718196752)) (node (node (lf 163830319906859) (lf 17249026068) (lf 163830319906859) (lf 163830319906859)) (node (lf 122609439662223) (lf 1071964470836232218) (lf 122609439662223) (lf 122609439662223)) (lf 140204578791611) (lf 8043537106642709839900)) (node (node (lf 135802102669479) (lf 141303216980010) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885001) (lf 127556905664586) (lf 16711885001) (lf 16711885001)) (lf 3293461) (lf 9150422816960100646942))))))
set_option maxRecDepth 524288 in
private def p22456 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x127c25088b510720fb402280430eb21c9c10883f107421b2466f810b072716f42dd8299052a0e4a36bc0b10da707d444546c980a222242dd85bd0b7e237408d849f116a128441c80450eb225c42de85bb053e120c14c8295021a0e4e0fa87c70162222a08dc11b07260bdc1ce467d9976222a2b9c0b3084e181a1c9c11b07da22242de85bb0b620a7c245848708f60a744ae82f9147a0f0c2b9853d07420e4c1cc8727119a2314054833d070915ce2de85bb0d921b2c2b98cc70eb1182e4bc81f503d2222a2b9c6d70b7a16ec2df88dd0b6208441f8857287db22242de85bb03a2074c41c80430e4d0f0e2de85bb091611ec2858363071623321cec5bd0b7616fc46e848709060a6414a81f50796222c2af88d0823716ec2de8cc70eb222d401685bd0b7611ec146829f0252209465d888b073a260408d894e873b16f42dd847b051a0a7c094882503d2259c4a4811b823604b42de85bb0b7e23741f68889093e0e742d88487090608442b986d30dae1b6436a86cb0d521a8c33e860b08e60b7c06f83c305460f2c46845f78d5217da40fc1d30742026a3e2c5bd0b760a6414687c4865f107419747c5840a1f144474803831227223e2c5bd0b761f14469461b8d52186a3e2c0c713151ebe26283508ef3200c3e287af01e21de2401c81f100603b44514ceb855a0d4a641cc830a7d207e07780eb103d236e2e085bb0a5923661738048911316f42dd85c111b616fc46c8cbb0aba2222674c131085a02c466746078262181a673c28301ba197c304c6d50c11339632f828299c711ec14f828d02493386241829f052a042a651c5c10b76122c651853299bf04c406f809f19bb182436a85f28cab1bbc32a4cdb8d52182a66cc5c10b7606e4297490985b20d6c4844cd7947a292c1ad8a56999f090c0834903999e240c51482d9145d3356239809b0bae1a92669c4730beb182436a86a28baf175c2fa461f8dde187a303c0df0c0e041a667c90305b6333a668ca35064a2942667c2d5147933362e085bf0916121c17d84b899970bdc15b4cbd8556243665e8140918717042df81710975176e2ed85f88c2b0a9c65e813e8c0f18543718606910316fc2dd88c30b7a23142ae8cbb110114262eb86c88a0b142424885049207241c48182d31219332616f82a3079518fe2ed863e998f121c14f829901c933161548cc38cd219c2660c1d3074214fa370c6e30dc10196245829f053a01940564cbf8c66053265ec62f0cdb1a74336460d8bb6183265dc299052a07b265cc9fd127a061c4e54cb793fa29740d589e294d3291c1ad8a688db716fc2dd85688bbb1b6c2ee4c3383d230ca65ac5bb08be123a3c4c4b30af10906120823b046e1e22120c78104821eb21f2c5b707ca110c2394ca9875632a2651c47b0b76328a27cc4f9092532ce23985a10dda1a7a4e9c5bf13a5327e1378c9e9963126415c4ca9855a0bea652c3a508aa32a4652848f061624c61fd82ba8a9b17041d6854c925f24bc49882a0995f0ab421b834e995b12bc2494cab8b821532654c42f08620aea32ec65d0505329e29c8516994b0e94652848e937b26f41414ca585c60e12651c3850716132c2974ca18bb61aaa64fc1510405192e371864a8d4f132c24945d98bb21a9c2394c9d848210a426c81910666193c347c6a90d1d26f632d86ed8dde1bb2301c6dd0c05183e368860e937726f44dd82a09937125c15c49d3896e15e2491c92512460a824e8c9d113a60a8264cc4c504d5325e2628c95892a124a125c24b03d9038609c80e099270ab417f4c91898a124a39bc13502721cda4f6c9ed13d20a824ebc9d513ae0a82133c267045510f62c385bd087a166a628c30518a20602135c4990925039e09c80e6824304d413581208bd317a436e8684991f18dc646c6d10bd5322e2d2856e8caf1bbc32b4c898992124a197c303065d321e3718614990b16e429e8c8385061b243658660990316d42dc84dc98ff11cc34b86ef0d3d1a4e37786928d671b6c3594c7d98ae190a2e2c17f0c82171435984e098f7171435984da8c0b1afc302486b8b8216f42dd88cd0a1e2322420c5bd108221aa33bc69d0ced31e662d83088b931724001464982960504319c6270c6517562ea864898ef191c2e8c0030b9f17442e74c75861231ce628818298c305146308a2298e31b742f4468785a20b4c15b8a348c8b1b4434345cb8c8a04fc2e5862a8c6317543184c6f867a0aea636c5c10b7a0a7414a833d0a0206640374c6b8286189c3204c6981f200340304c3b800630ec0a145fb8db617ea633c1ab02fd053e01181b1029d3196532835b1485318e16982c298c316fc2dd8299051a080c2b54c5f9862160a62ec0f9001a02f2313c6db0c4d178636d85e098b7000c3438c598da2172262bc6350295315600b813e9883153c46448418b8216f4620884098a7311c1534c518c8e1a2634e8688989f23042a788be989b0d6c1848c4b858e30b43424c49860e0aac623c6830cd31b6c3344c458b7e16ec1ee8568988702840474c418b8216f426b84d910e9210642084d3107d30fe0a08c3d800630ee31386db0b8530e6009818d065630de07c8060986b0c941554c338026050a618c295051a08aa617c647030530b636e867298571b443224c2989ae136446a4c278c8618d636e8634984b0d6c1634c238356060a610c02b029d) (ReplayFast.packedGroup 6 0x331e4bd82aa998b0b4436a4415882210542474cc180262c0a65dc97b054d32be00d80070b9917be2f7864698a70b3c166835505a2314c1824ca98baa05fa650c2e10595327e0ad88d698db06bc0bf4c5980122312625c625050528d617282cc9317125c2494981988e0c124bdc669000525e60d4817e92e700941ae8c4b060925c600c85d08b5316a42964347868e0aea4b3c0070ba12526192800b054d247e0c488dc91e70e9c47946d58daa0b2a479c1e1195523760b188d7801204fa469c1f702ad23461e68355059d23360ac8152919710142c348c58036174245ec1b902a51f1e0ab8155034605643e348bb86aa0b2a3e3c5cb02fd025e1dd82b4800b006404b80050b92178c02f47898ba218bc323813f0ddf05fc371c1590346054a36ec5090a75194e2ec86f2836706cc32985c28dab0d5418246d1860a1b2e168831d056d0b162e38c2d05891afe19583048d6b14d4356c4050f8d1aae29d86a98a121a82305c39f0c150436098810c8d3b084c64f457387d615ca33ec3eb0cf90bee21182fa87db16d41f6467f825e333a333c5bf0f1104160978104820704bc0814107825e041a2d0c5b30b41168e2d985a28b3f16cc2cf40998266026204fc133013d026e099809a8a7f16e429f40df8262037a06dc13101b5036609880d881bb04c406e45918b6a164229dc5b90a75194633386508c3b199c30e46598d5219fa312c6a90c49174e32c85d28c03196430045e78cb2179a2ffc69d0bfd179634e85e48d2b1b2c34a468d8d961a32329c6cb0ca51936365864c8cf71b5433d46998dc61a6234bc6ef0d2d184635f86108bfb1afc2fe46a58da21ad22f1c6d10bc51a8e36e86ac8bbf1b742ef44738d5611ca350c6a508e51a7e35184728cc71a8423946618d3e11ca141c6630505170e33082828007170c00145d38ba6000a2e3c5c700050476096811c813b04cc04e411f825a047a2afc5bd0abd02a609d80a8903f04cc40f486b8b7233021d5c3fb1951092e1d58cae8433086412546658a2221aa056c13b015902ae09d80aa821704dc0854109826e0422092c1350249152e2e0854a8a9317042a445478b82151a2a2c5c10a89038e09c80e281cb04e4072459b8b7a166a2bcc5bf0af116be2dd85ae8aef16fc2bb4123826a048a093c135024d16b62dd85ac8b5716ec2d545998b7a16622cbc5bd0b2d03a609c80e88cbf059c141865f0c771b5431d465b8b16161a32bc28308e632843324229850608a432b865a916b196c14148ad8506199c33248ab87020b3a1c6c0a100d90e1e000813e83870e3423c8386837b06f414481c29147230c66645cd8b9a000a447ccc50585222e2de85bb0b0517be34e85ee911327cc4fc82d313dd21e62de85bb18bd209619e8316894b290429c8a3e8947170441284a3094a128445544a38b8216fc46384a3115905360af814c90df16f42dd84170b0120fe00b82aa904b17042df8824907b30b432146bd8da21af241cc0f900b9173e00185cf0c7120ce007813e9063232c437850f118d20be5258cd718e90b1e1638673800619cc36e85c6904b20c4419849f105d1aee36e86ba8f8f0d5418447c594ba0d6c51f4759907e143441e4727927e0cac52e4725928a0cac53145118a261444444472185fa0ada36dc7210e4a01fc38646d980f201ec3ee46d7917a22ec26a884e8da722042e085bd116e1b26286884d09aa22e2340c10f004217ae042800318b217aa33ec12f0166083c06f460b806a073402a8cde8bf3145c18286890d8117d61d58431091d14f62dc853c81530ebc054455f8872165a294c1db03390fb6121859087cb125c66540e9842a03a21e1c499056d0e7624c82ba87330fd422c83a5091d0bee152839706650a7e097823f00aa041a08dc1e91615043610883f108e617d406d40e987f20392022c5bd0b760a7c2418295008a042c3e34045808a16f42dd848709060a6414a83cb11a225c405b86d2808b01142de85bb0b7e237414f848705320a5408682f701d21d6408d83b30db61f12086c045092e0f0a022c5bb0b7a011446885bf11ba157c33e40458a52043402280730b7a16ec2df88dd1112122c243849f094222d441c82fd055a010c01683ed118a1c9c1cc8133013a17e433386ab07660ed446988d7083a0f92086c8890b7a16ec2df88dd021a22d424f8528821b0b9c2de85bb0b7e2374444829d053205e441c84a10a51011608682fb008a0b941ce404585f604342de85bb0b7e2374444848709060a7414c829503ea14a444584a1107205e4173804512e20f2c3ac80b511a10bee2de85bb0b7e237444488b5093e0bec294c9c90b7a16ec14c82950c150bee2df85c10972125c1ce4129988a28d208dc8d10abe1b4a086c5bd0b760a7c245848709060a7414c8295023602ac393812901d204343ac87c70dae0bea1e1c5c10b7e12e217dc91f11e6025c4a441298b7a16ec14f847b051a0bec094882487270cf403542fb8b7a16ec67087c700a2122c14e829f023602ac39385bf11ba2224243847b053203a43ac82fb05461a0445a82fd092e0e4c4a4897300ee01e41e18879119a25ec1c2852918d91a061f883a103a604cc24f8035013e0b7c2fc86670d010bee2dd85bd053e0a6424380e90eb2122c24182fb079622d44688035016623ca08dc5bd0b7616fc46e8889053e120c14a802d0236)) (q (ReplayFast.packedGroup 6 0x50a2c6ca210946222c431882f118e13640c48295053a066402285c10b7e125c66b85390b1916c614a829d1116066443184d9105e0624022835b060e134c2d8482f93ee0d6c4f944d9938a0d6c4e044a3852a0a74445819910c6122c23d8383118e28842e085bd0906128c42d88c90a72135c45c834d092e200a251c295053a222c0cc8863091611ec1c188c71442120c41784d90da60d3415784970946200e40189f8905f16ec2de849110ca160c1118581080a0a5414e888b0332218c245847b0706231c51085c10906217442b853909a61b4c1a68497105e27e2432c86310ca294a022c5c10b7a0112432ca6912110116022850d10c9242614a829d11160664431848b08f60e0c510890912be2172484c295053a222c0cc8863091611ec1c188c70b8216f44af8a0310b6215c2698ca8918f222c4318491149a258c3e289fd118e239e6988a62918f222c0d18153196d22a66228a509007222c4018a5490eb01142e085bd10ea21c2453c19900e1225e3fc87eb018e1ce2431c49110de289a42cc4d709aa225a425c88b147e28c416a890e8e4f011c25780488d0f066403445718a7215c41ad85b193e6222c2e085bf0b7a0a7414a8199138206242cfc8650b1b153c43145718a160c04245847b070614e446343598b7e16f442c854f10b503a62c680e90b76170429684c9144d03a62b883590b1a212c50780e9093a122c23d8355070a16c418e859e8b63222c2458487053a0a5415b88a705f915c62c685c10b7615c429684c9148d15c62c68a0f06aa291c2e085bb099214bc0d1868686b316344548a0f01d2222c2e085bb0916120c23d835106b20d541c2857113e624d4523832b031613244848ca88ae315c42cfc5bf0b760c143428c2d05820b0c1e6802b0ad229b44f284c919b115c62e085bb065624ac4b9894486b3222c2e085bb0a5a13243928945053a0a54445819d0b7e0d64501818b094b153c4294359853a0a54445819d0b7a21540c58a0286af0d5c252832b12690d5e46a829d052a222c0ce85bf0b7a16c449f872713fe239c4e4818b11020d5c1ac88550ae2214a2c6c48b08f60e0c50789dd115115c62c685710ca6167a252c88b0b8216fc2de84a5189d27764ee8a0a918f17042df88c693bb235451049c98b7e16ec182868514ca30b42b483cd058123562e085bf0a720d6c463c8d5118d229e050819900d9212e07488a90916120c445834d090e127417c8a0f10960c94503484b91160a7414a88a70332212a454c88b1439229e2e085bd114e13544544973899234c4484c1a30a5d20c666c883081d3289c0748879899221e2418cc6113b91a1e69889f281d325cc34382d10b7e16ec245847b053a0a341c18a21106206ec4e4856b02a2128c074835b141503a64b9847b139216ec2df8569053a0a34343848b0706288441881bb0ad60b440a884a314722424074804c939325cc343848b08f60e0c5108a5118ca27224f6c4d902fd272644585c10b7e231c29c8a5e93670a7414c8295051a27b24b9cc451445258e4458d3492bf222c14e8299052a0a3453189d10312280a343c687080a257a492ccb912c626cc0c5892492c706240c6892a92bf0a542de85bb051a08ac2c28a26922b08ac2c248d58b8216f462048898bb2098c37985a08d0f127c445848b090611ec4b9888914da29445008a4305b22454249868709920c741a88a65070631942fc81a3035e310c4b1488992e6127424f85bb0b7e15a44af85c10b7a22242a788d491130b4444585c10b7a0a7414a83b1057222240cc89c90312153c4324973893e257c1688c4512e617042de854f11aa0ec41664973911617042de848b09060ae41a68cd10a9e23024afc88b0b7e16ec52f856b0ad231141e6888b149a0b442458483147e0b6469b890f063a0d444b9895f014203a40244d3785a2222c16982b7146134d66228a5e84d7130c1354d318b7a16ec6984c7398e60c12699c15d029534c62c08583080a088c63a4d2f863a32a2618c1e90281261651e829d05320a5414682c30052261230ac0170c29222e6188d2f1116289a697c4c5144d34b62618492995332a41824d2b94ae0b4c5204d29821e0212693c1b10046052a43bcc4514d921ce3708662906321cc2e085bf0b7620c243ac50d10e91d662e085bb0eb121ce28885c10b7e16ec439850d10ed210e317855902851d6642e87591085272614e8299052a0a344e489bb05a6270242ec5110b8216ec42b850f10b934962638341062d348e00f8d1e99870b4c1538cc3058534862638316901b07642a447b7901a03ac3db4d1f8ce60b0a68ec59d0a29346e16884bc91a7068c4694d1986b60c124c3c2d1059926164c389850541345e370865c9a2b31dc0c049678036259a689c3bb077134460108a8a9a1f173430880f49a1b31dc0bf4d0b86560c9455b4ab386560c945594d0987fa0392683cadf05aa29d263fcc7f081534162c7841f0cad1b4601286d09a070e9c1654d01937a168a67fc015078a30d2654cca90d1533f618284d70a2d33ee2ea86c299f30bdc64d4cf78016006c2e44a8b8b9232ec3228cc494f329e4005800715f529e6545801514f133d61b78ca099e730f409f4cf18b121604124859a99df106c1554ced801205443e34ccf842e15da368c35d0da20b0a666c01515f1075603581d5049a0662665c0f10109) (q (ReplayFast.packedGroup 6 0x1ecc40480eb112501166708ce301d2338467184bb053a0a54445819d0916120c1a88173141e011414683b504560aec09484b9132912ee2de85bb052a0a3448a44b98b8216f411884b910b2225225cc5c10b7a1edc26a880b01d61ed2118c8470f0603ac3e940e9928a222c5078725090611ec20c89ab09160d440b9829d052a0a340ce8a03046203a40c584af01e2211a257c75d0fae03bc3e8448780f201dc6544357814201220e2c87700c905d6082881f0bae18620b9c88b14be311403240e98b8216f4074884f10c2134c42f40e9830a17042de8c2902e9019663080e9141e0a7414c8295051a05cc0e285bf0b82011407484bb02b2122c23d8065070a0e0c14e8299052a0a344618cd90992291c48c89d1003e12ba0e2c065038a122c23d8383070a3364264895e838b03a4507829d05320a54146817281d3019402280e913c20114074848b08f60e0c1c28cd90992296a032c04501d2283c0e289e113f212e426c85110aae15c452b835700ca068c0bf8ca90c860c7461682b705a22612032c0451116122c2438295011e1d6429480a100ca1c821abca57111629544fc829d051a25740df81af06ad15c626488da8aaf01140748a5a8a23222c02280e914aa27e450785c10916121c241829d052a0d3417c8a2f064a22044268ca9116e22940ce81a30a1e34ac4818c431945136602280e9147a283c2e085bb19ae0d7429981b912b912e602280e910050716507829d05320a5414681c502e7275c44589e3008a17042df84b905a212ec0ac829d053226bc0b9818905ee15c44ed41c5808a17042df84bb0b76230c0e2853311b613240d181b902a2280c4af8295053a222c0cc8a0f0a221364477835d120d144644585c10b7a32a442b885b09a6298a26cca0f09b227041ae894e89b300243e341c5852a0a744458199008a230c2e085bf0976283c4d981c50f8a144426c835b0312241c67687588a2307144458a0f0f8a01142e085bf118626cc25d81591482244c4e6801f031212be0048cf2838b01142e085bf118626cc5078295053a222c0cc84bb02b216f40e2891314ba27340c4800910ae216c09f84d30d91071650780450b8216fc25c82d1118626cc44581c51396243c51f80091a45071602288a30546230c2df85c1097605640e286750c5612bc48389c10312235a257c045118617042df84b905a212ec0ac82c30002007c47d8189027d071614a829d111606642de85bb18561914182830906560c8420281c5044616144af885d02fd07160c18181038a19940c48c9c894b1f2441580c30e850d6616882c286af17042de88711952134c436417d914203ac3e1404582fa1244022886306ae20c44ac435782fa218c24585bb09221704022852d08f601cc454838482fb05f424885bb0b82011429683550a5e068c698829d05320a5414689d112be05fc3208627186625fa0bec557140505d62e085bd0dad04a614e8299052a0a34094832b125e0c94094c88b14620c9c49e404582520114257858d11160a7414c829502f2010c0cc817500da24920bac129008a12bc4318295053a222c0cc829902f216340ba838d094a28820bac48b02520114257817d10c611ec1c18295053a222c0cc829902ea163416885bf0b760d5c3ac81510ad6144452687c506b114461ab848b08f60e0c14a829d111606642888a51065624ec46a893486af122c23d83831116293c52e835714ad05f614e888b0252011414c84af02fa05e22b8c3250c2905f6173849a8253222c14e82950332218c09489f71116218c0948a4d138a062452785c10b7e16f40be8a4b0a72167a252c48b08f60a741468389037e1d620bec88b10c604a452689c5031201140ac8497145a31543158c2b1152218c52784910b7a16ec245847b070621740be82230b06294a094c04502b2218c445848b090615c424b834d109604a414a829d111606642df85bd139a28cc4ff83250312215443e8852825315c414a829d11160664425848b10c6120c24b834d02520c9428884a505951b2618286890c5d12961928295053a222c0cc848b10c6120c24b834d094a122c431847b0712120c4458497069a220414a829d03322494432850f09aa2104044806c8a2322042e085bd091611ec1c186d30d921364288882e825315c414a829d11160664425848b10c6125c23d8299051a26ec4f7818902520e0c514835b06b1219624588630906222c24b834d05320a540fa8864909701142b888b31116297424b88630b7a122c23d829d051a22c44b18383115e1994425887502e206ea459c88b06aa0b2c3e248b1911629744fe80450ae2125c45888b90b7e16ec45f8cb702e2153c4598963109522fe44589fd0922239a458c04502b2218c2458483111615c424b834d14ba272c51889fd117e17042df84870a9e22c415283cb119d22fe2e085bf0b7a220445c88c110fa22fa45cc4911116143c28688e690fb005c2ae855b197912962df85bd094a2152432c5c10b7e16f446088bf0aba21f22b8ca151442222c5118a1d188a15c2428c013186116c637685a08b1b218c445848b09060abc1a64045808a21dc2abc5bb0b7a124462f451183122142251c017054d0116463888b10c6288424885bd0b760a7414a819910ca16042c184050446128c28884d9105e0624022817d0c8e190434486270b62163451680170aae) (ReplayFast.packedGroup 6 0x73c0e9882d11e622720fec13b026a04ac09b873d03fa03ac11c870f0432119c23783e707de0fc440b88051036238c2b0877911e2249445681cf03a61f3c49d8818924b122409a820f043e1f3a478c6f50b41158624482970ac215da471c135026e095412d87ef0db3153c3bc4219826a07f4075813b0e1e08e439e8297026e0a4c10c87cf0066073c10789250ef21b6440c83a111c6337c05881f50fcd238e09a813705260a6c0288055034212ba431c20f039e00cc14188630bee24aa36cc13b026a1c3c095848d0536152428f844d101e02443ee83950db2095c47188f0924b1cf4107813b026a03ac38781cf006608e4095848d053616cc12d8863115a0a0c07c86f50bee027c23483a10b4620642858548843304d40fe80eb02761c3c39e812b026e0a4c2428925043209ec10482110fde206c47988190742153c3bc85630aca205c22585a10de617642cd88fa8ac71224667454f8912158c667421983fa03ac09a81370432095c12a825b0fba1fbc3bc81510a3a207432985270a9e16ae23e828b0b0e16aa2a7c1350ac6153c40d465385360a2c0dd451d852612142cd444d891a0a6c2908548843307f40758925027604d4387812b026e0a4c2468485053608640e681c903a612bc3ee88190a3a152449d850b0a461484402880f0ef216241cf844d0b32168c47d8652843307f40758925027604d438782390e7a12240958ce5050618242fb8935100a086410f881a843307f407581350e7a04ec387812b124a08e46728609050617dc49a88051276206445686eb052612142cd81fd01d604d409b88fb103a0fb42ae84d50fce0864257493b891a0a6c25a8caa926b00d41cf892f81be24ae07c809e924b04d42dc85b7103223cc40d47c3899a124a0fec137052612140fe859b0f85218e01981cf10c6037a3e0c02d05f907f609b81fd0a9e1f020fec58b0e7a122414b81fd0b0a15e409b813b0e0e246448b803500661ec425b877e923304ec09c8915096e011a48ac13b02720122489c04f0066245a0fec58b08fa0a2c0fe85af0b561956264858683fb08ec2da8135026e1dc412c813b0e0e1cf4095848d0536158c3cd80c1041226342d285490f7e074c45a865503f9243e09d81350e16074c3fe490d826a04dc3ff80ed0f550a7609a81370539242609d81350e160e841ca87fd0a3e1fd2397c135026e04e439780ed0e71241e40f80f901b5240e3e080eb103523ee075842d10391cf609a813702721cf4075873491e7123414d84b3195523c604e85d70b8523be06082091896047a14ec29d1001239e4cd89210656267a46dc8b9005619e4161458d82e2055402684bf042a163246bc855046902de00a80b705551a1e14d8293026e04ec34348d5886a042a467c4350b8123260c3813e905722dc415412d825e04b468748c7835e145a461c00f002e0cca460c45d0249086e10d8578917f0cec18c48b98056174a45bc2cd074a0b3a459cc6b03010fe61fc83fd077122c62628588915f0c641d1831a886310c41a848a9874e152a452c2e705991ede00587b691470cf418a4895899a33c2445c3c7193518b60c38c5d028617f431648818806115418c487d831a20ca43cc5a50a5921de24684851316124c24a835290eb04ec09a808c86b319dc1ac4871827604e4023486f827604d41bb808c90db105c4d448658c6604fa431c60919c921862ee800290bf0a5c14981ea816b19a431382a9016a0502146c0b301620a3242ec2db05a624120cfc2ed0595066e0cd8291033d216e012835d058d21661b18c6290af08441f880dd19ba02720bbc21303ae05440bb412788c6049a42ac3fb07e60b32429c1b7011609c40ab453386ee0c5a298c2cf0a6214cc264845a909b0eb4681854a909715346818caa90830b2c16783f505fd20c61e282a9017620be300866e8a8b0e9c2a2482b85fe0b32413c82710560d841b18bf29057300c1ae8bf8904f2ba4570835b15c5123e16582cf08a7114c247480b8a72137a1d6c3ad0a95200e1ff85788faf06e40ab47d197ea0b545f447c9886e08d23e2c45f0b591ede16a82a68f6b035402047b382e2054a3bdc40f0469123e1fa848e8eb30d841844743842e15e23a0c33905c608d229ac46108c614d2399c3c505511cb607c88f08e4b0c740354721874e148c0ec854a8daf0eb42a246d388ba048a364c459046919d62d285688a5f14bc29a88f302a5199619283048beb02841c6806b0b83093408545bf899a0c622dec217192e15e22ddc565199d087e10f89d28b3f10b4370859088b7116c13985670b55100e19d8d2081cf100c11080e68b1b100c072451d89ca14742a44571880615e22abc741104e02cc3bd4529882e0c62288c349056d076e037806b03b602aa26cc5410a0510560108c710c06021446880d082df05bc0ff8154808b011420a448f808a17d21ccc04507310a860228ca4846b01142474233808a0a820f9c233050a08d20f8c1f3051e07c225dc97b055101160228a27099a21ba25cc0250585122e18e848386aa0c5a23dc17d10390a7607687ac8533189c09f4295802e0a3648682a8838b0cf41f2406588a20994659404580ca283c245847b05320a346708045038a31141028879097631841db82cf06aa0e244f28157034602240358069063a06146548a0082e71dbc060873282531d8c061872c81d3)))) (q (q (ReplayFast.packedGroup 6 0x7f412d85990b461ddc37886ed083e1424330853d07e212742bc8774861b05f409b8065016603c409d813501de1bec0a48773074216e409c872905261234242859b0eee107c12e87790b0a096c5308a6709a6143429c87690ed6296416083eb07de0fc43b687670eea0ab4256834d061a124a160c12b1965097609b8065016603c409a80ef090a0a4c2cd87770476107c0be813b0df605243b983a10b7204ac14d81a10cc61b8412e8590834304dc09a81390e520f9c1f8876f0ac21dd20bec065016603c409b813501de11f414984850516110c22384450ede1de43b581a1026e019405980ef01e204d4149848502fa08ec2cd877682fb02cc03280f101de04d409b84470ef211143b5852b0ebe095c292850b02721ca4221876f0ac21dd4108846702761bec0a487730742074c2dc8489025612346428283093a127c2fb8cdb0ece0b2417e8119005a116c522809f01be055c160800d13ce22e433c414980ca02cc07780f1026a04dc246829b0a92052422384450ef2147c3b5414980ca02cc07880ef0a4e052409a8137091a0a6c2a48cab0a3a1ddc20f85b5093a04ec37d81390e52122414b812b0d3e19ec0be8767006a0b7c151855b0eea23cc2bb804f122e16942c2455b826a04dc24484850ab60f2c3b6417d826a04dc28e8777052e0a4c0be87750aba07ae0f587608a4f04d409c81370e520fbc1f8876702fa1dd20a4c0b3026a019407880ef026e123414d85490a3a1ddc11d85b50a1604ec37d81390e5204ac2348395073e1dac3b381490a4605f43bc875f0eea096c0e482111a01143e130844f805a05e2130c60d0bb624ba12ec4d5033212ba10cc13505920dd43f8849f149104661498485023106862d785ad0342083623e848d07ba0e0a0d0c4cd0233166c2c340b3823204d403280b3121a147414e855d10be1f8a0a4c48d0536147c2a440b3829204d408c8065026e068410680b30886111c3fc85610ef1052609a8119052612142da8148841b04d408c813700ca1cbc244829707d60f9c1f787f70ff21fc42b08779041a15e40be890f026a1ff40d0813b0e160a6c145849d096e1f2c019820f013e17cc2fb863b0d9a059c29e81450a16143c0dd87da841b04d409d870b026e1d94246848500a2015c67587f282fb123414d817c834304d409d870b091a0a6c1d0839f0ffa1fc40bec4b1195502ce0328135026e04643b2842102761c2c397812b091a0a6c2ec866308e61ba464385db0c1a02cc3fe8cab11e612c43e587f1039e083c49a40b380ca04d409b81190eca108409d870b0e5e0a4c246848503a6166c14e83ed09a613543f984af01661fdc42f87e3041a33a449a805119d61fc2059c135026e1d94149829b0166068433f41498b36200208cc293090a166c10c813b026e0194076870102fa1ea41d081d3026a05243bc85b302321124397812b053a161420f8a6114ce14e452c825d121a08441f8858f0cad097609d81370e02246448b803500661e7425b877c843304ec09b806501da1c040be87a90742074c09a81490ef216cc08c84490e5e122414b812b0526121428585a30de21bcc284853d093a07f42cc829d083e17641f88579121907f6264858882fb04d409b81490ef216cc08c813b00ca03b438084490e5e123414d81390a9232ac285851d0b460a742c286f30dea107c530817d121a23cc25889130ef905f609d81370e0204ac10883f10bb2163c1ca88ad0f420724291878a829304ec09b806501da1c0409a848d053605243d48549089a147c3c5809100ee25942d289608293046403280ed026e0a4c242817d121a0524032872f07e2084409d813701da1c041d081d30b720464224812b0526121414d86570b360664120417d827604dc07687010742074c2dc84490e5e04ac14984850a9e15843cb87a5018208244c483e70b36341414e4149883e166c3d64119827604dc03280ed0e021cbc09a827d04ca0454088826104ba1de43c58797089a153c3d4890d0742215c0178033006217443be86390a3a05440a4865313ce149c2d285aa80cb04d409b81fd0ff6046444e806504ca09843bc844d10d1019609b81fd0f4e04d43fd848d0536046444e85490a3a05f4121842d0a1604e43a98065113e0fc4108892b02761c8c09582190ef211442d186f30dea176445683950392226429188688433123414d854902761c8c09a87fb0256113428f88691132072422783950cad046609c81fd0ea6019444f892b026e1e9c09d8723026a1fec0958293090a24ec086c1d307e20844121810d0232045c08982830bee336c483410d848610b41d081d307e2084432b8473022a04442ed881f01f20432032c92b03fa04e43a981370f4e04ec39181350ff612240958293090a08641078209105a2234479854f113a1de41d0859b043e05f4448842d07de0192495c1fd026a1fec09b8293090a16d449d421983fa24fc49e821902721d4c09b87a702761c8c09a87fb09120a5c0958293090a0a6c141865d0bee206c3708891125620b4019859b0af205f4258842d07da22741d084d5013e21240d0c051034124ae0fe893f127a0864495493f826a1fec09b826504ba1de42a7888c927b04dc0fe87a7026a1fec1498485048624ee2cd817c925704e43a981370f4e04ec391848902560a0c40d821f1121206e66d85f707de24d210cc13b0e46) (ReplayFast.packedGroup 6 0x24fc14140db80a60a4c24281071142165c262813b0e4603fc4248055039a04e43a98993091204d409b848d0c16224406d846d0856109c66f80e9113600b401982ad105a32b417f40db82761c8c09c875301fe2124305889100aa073407d81350ff6264c244812b053e181c30b861b0066182441680db043e04440a485b70505041e08381490aba217c43d410782761c8c07f8849039a041c44e85b501f604e43a9899309120a5c0958579127e199c258882d1122083c40d828281ff04ec3918489052e0a4c07f81fd03de073c0e9882d113a199c0a4855d021907be07f81fd085a04ec39181350ff6014c268847d091a041c44e84f711260e6c02b81ef0bae1a3404d833100e601dc03c830110d22264291838883df04ec391805301fe07f4083889d09ee224c02b81390ea60a5c149861919d204360f7887a820f10b42da80fb02761c8c09c8753026a1fec4c9805309a2122414b812b026e04341d081490af224fc24e886b0d9a1b3c28485f7115a0974104882d0232087c2a788910ef20fbc22886a081ff03ec09d872302721d4c02984f509fe22744498057085603fc30c810710be02c443d40ff82761c8c1d081d300a6134423e848d0bae1a34284881f066214ec03983610602142c1c4889881f7264c029827f050208fc07f823d01f6090c424887b114213d444e845b02761c8c1d081390ea6014c2688489013e337c2fb83f10d9a052429f849d0435116e424805309d204ec39181390ea60a5c14d802d006600d44168891089b32b40bc440d83a60e84641440b87421aa4435430d826a04dc3df80eb10310976019820f013e03fc45641499326052444f41fd932604d409b847a82fb096c2d0417b98ba17ec001417581d61e520a4c135026e240a08cc993026a04dc44687eb01da1e5a082c053098a161c081c4c509f1035e2618c948167074c29d409183a60e843554065898e0d0418c405380a601944cf80b31321014e149829b0332035c028805300ca04dc048813b0e321c7c37e8449084208e408286130d2e102a06bc05300ca26444cf813b05261234242829b124206740c580d706a2239c38d40d7826e0194029829b052606744cf89911242062c09d87190e3e1bf411c84210122112409c86f7052e0c04206869b0c3a040c05881ef0e2d014e032805301ae266c18e811881af0c7409d813705260a6c18088a711cd014e032899f1322014c059c189131d014e03281351322024409d80531336121c226405385360a4c0cc80b3026e01944cf899101221234242811d12420d4c0a480d703021e04323805302ea252c03a85d082eb060432086b30c8e04e40bd87468293264408e8921026e1e1c029814902ea05fc32386410d6604e43a5817b82f623dc01785d082f704ec09c887500920dec26f82f7134614e44ce4149826e1e1c0298991129601dc03a8d0c823b04ec09b806881af02442248259060201944cf899101ae252c08e86210d3205242e28175827604d412e4149883e103206bc065132202444cf807702fe190435984e101ae13344d440d78cb626a2059c065026e2644048899f05260a6c09c80b3124206743c18749109e211c02984210892096411c80d7133604662df89a881af23940958487023a1884311861f190e175c0818119072a0524330817f01ae190404e86b303a6137a08cc30519521a0c34581c90d66174c26f802f07420272059c13b026e0a4c14d88a681231214149859b0166046411c817d012204d4032899f027607f44d18587099a266c4c8817b02ea134c186844d929621d41aa825d19510c361b081af195105d623e813b026a0a4c246829b103a1c4c3ec8421033a01440ba807306c20e24409417b847204ec09a829b051613540bd818b103a1c4c3f0842102ea01cc0df41fd8caa05f208cc293090a166c0be8655016604d43fd842102761c2c0fe817d012201944cf848d090a268c08c84cd0af6266c4c888010486134c26a87f318a20d441b0805102e907f60be851d0b0905f603289a88293068c09d813506aa0522048c065135202cc09a8065133e02440fe859d02fa068c22688110a56268c186858b0a32161c36086c3099a1a242ea899b132227b4182417d83fa024409a8293090a12b40be845b026a147c28e8812895b07f404880b300ca04d423e813b091a0a6c2a48811061a162c2c384cd01160e22186c99f134604d409d848d05361524388859d026e145435c86b309b6137418e8057030a01c449041fd812201942c48585099a162c4cd899f027604dc0fe831d00d6239a0fec30518f61a0a048c065026a123414d828b06aa0c3404881fd0a92268c41185130fbe21d40df409186aa04ec09a84ad089a02444a5851d0e2601ec3f0414981220522256c485052604d422dc59b10410c361aa80650b1605f44d18587099a116c4cd417d8b161952059c065026a04dc09d848d05361bec05987730a9214744d48585089a147c0be40b3826a04dc032899f0166268c28e877709a613544d48587099a266c4c8830d06aa116e1b0887512950c3623e813b026a04dc246876b19520e2412ec1a3011502ce09b8135016614743bb417d8ebe02443b5814980f6252a059c0650b1619544d4406589120a5c09d8135025604dc14984850272019405980f101de1ca437d81490ee616e40e983a102fa0c34285825d0ef2)) (q (ReplayFast.packedGroup 6 0x27416e8073057a0d8c1c5876a813304d409c8137132600bc078872902761bec01981cf041e014c268812b0b720e8443586c50d9a1b3c37685f70c7e027404f816902ce003c01185cd0b9217f42f18099034205f43bc4099801e336c10785d901be107420d8c5d027a018203ac993005e03a414b84890af2127402984d10132087c07d813b026a04ac09b872f0e021d943d4879d089216e40e983a110d60fbc01a86cd0bee19642ec809d013e0b7c20e841b00ea004466340fb852e12240178579093a264c02984d1027604d40958137027203c437d87290ee61d9c2dc81d3074221ac1f780350d9a14242fb8659013a027c16e82df004a00442e9866f01d61a8420e8cee81d700bc4c98135026e111c22187790ac21dba074c135026e243407887748133122414b81370132199c3d54099805e264c2448297026a04dc07886670ee900be0298099005e264c09b87a702761c1c0e9830d039a041c3c34031821e045c66980dc805f04dc04c802f006201cc09a877102761c1c03b879100f21ee405780fe81870fc41088ce6815f0a6c145852b037d00c609c813701321cd4017813b0e0e00c4019877f006a1ec40168053052e0a6c04d84c50899026e14984850b2d00c62448297006203ec09b813b01321c1c05781350ee204e439a82970516215c06082050f3500c609b813b01321c1c057809d0be21bb42fb87a7026a1dc412c81390e6a264c018814910ae030406181130f361ef42d085670ef100c6017813701321e9c09a877104b2014c095803101360a0c11b8787016313a427d8492813704dc04c87a71326014c2dc88e9061a13142768492806304e409b80990e6a08243cd854f01fd00be057813701321e9c4c981350ee2096409d870703fa02c42328429084a03a43dd809b0ef21614075802f013a16c42f8402f827204dc39a813b0e0e00d4018802f0f6232ec1568a3681f715dc0a440eb8136161409a8137132602643b8810f1319026e09b8135132607f4058842901d202643b8813b0e0e11f4145809b0f7203ac03b87910a5604142d640eb813204dc04d87b903fa02c421287bb026a264c21480e908ca1e9c11d85b5015e1dc412c81390e6a04ec383812b11de1e6c2a781490422170c14185d70c4a027408f802d006a030c3d887bd05920eaa04dc137013207f405884250f7604d44c9842901d211943d3823b0b6a02bc3b8825902721cd409d8707025601e4477879b0a9e052410885c30bae1a5404e809b005a00d402887b104960eac18082bd06cd02c60fe813701321e9c11d85b5026a1dc412c81390e6a264c02984d10256164436f86eb0dda22b410482110f3605242a7877908a21682057c13701321e9c09a877104b204e439a813b0e0e264c02984d1091204ac238846d07360e84074830d09ee13cc0fe82410b221bac456820f041208443bf879b029212cc3a140999326014c268813b026a02c439e80eb0e1e04340f780fb04f6095c471814907e2086c0fe88fb07da1b9437386eb0c12175c0bb80df04c2037407c80af072a1a0404c4177932602c4075813502761c3c39e810d03de03ec13d805309a2086c47d81fd07da1ba440d88050dce142412b87dd04aa1fbc01680330f9e05dc24e84b510d60c3210dc99301621cf4075810d03de03ec471814907e204d409b825b0ef2095c3ee82550fde089c09d870f0472014c268847d0256123410d830d074208f425784ff1012015c215825d0d9a17dc34785d901360cc41af80730602203c295838884bb04ec09a870f07420a6c145853f0166128428587cf048705440dd423d874201540c7864f0c9617dc363809f0a7e00b4019849d02ee1f3a10dc13502761c3c09b84f309ea20240388057125107be09d8135132602c4075870f00a604dc2dc85b5061a207427984f5101201c402b88e0832314842c385ac821b04ec09a8993016203ac38781d3061a014c09b81cd095e041e27884e5092503ee09a8993016203ac11c873d025604dc07d846707ce0fc41f78817029220142b089250ef2040645688f081f704d44c980b101d61cf402984d1026e03ec10482110fde05242a7877901fe07f447d83ed0dbe1bb42d0844b102e15942b140ff80a60a4c24280fd9162165a07dc13b026a264c05880eb0e1e08e439e805309a212240958137091a170c456865d0506193434685090dd6321c66d881b100a03fc43180fb0202195c47d842b01fa109c07480df102a13cc01682ad061a0bfc24e840c8203264c05880eb026a201411c805309a21194083853b061a040409d8135132602c4075870f04721cf402984d1026e13d427984af101201540c8829f0666230c146410788ca01cc09a8993016203ac09d870f00a6134423e8137091a0a2c2858365101e0e241c58301098e0b2440b844b0ef216b42c381031012015c19840fb825602c411c865d01fe22b437585c30bae04ec09a899301d61c3c02984d1026e03ec04d846500aa015c25780e909fe04062c881fc81ff04ec09a8993016203ac387823900a6134409b839b074203a418684f30b3e07f207dc5c30cae175c080809a81b7325c2d640b182721d4c02984890526121408388a10b2e02c41048211023216f40a440b1852604e43a9829701b602c408640db82761c8c07f8849039a03ec09c8753132604ac06d846f08d60fc414f81490c36) (q (ReplayFast.packedGroup 6 0x1ca4108809f095e014c04e80b10eed027e11b81cd1159027603a8993005e00c40778135027204dc078872904220fc409d86fb0b6e014c268812b0476164445686e903a607342ec8773095e0e6c27b8768806b01d44c9802f006203bc09a8139026e03c4394821107e204ec37d85b700a61344095844704b600d43bb841f0476164437486eb0bb222b41cd83a1039a1da43b984f7095d00d6018825b005e111c03a899301de04d409c813701e21ca4108813b0df616dc029812b006a10743b484f309fe1dcc25781d3046e040201ac053132600bc01880ef01e200cc12d844700ea04d409c81370e520fc42db82c0806704dc09d81350df60e6c1d0876909e61dca018c13b026e00bc4c980d901da1c0439780530062107c20e841b053a1e7c3d184e7013a00cc01a877c813b014c4c9802f0062107c14e80d901da04dc20e879f09ce0a4c242859708361e8c09d8701013e1ea403a84d1013a01cc03b80790f161e840578588806b04dc3cf813b0e0200d406e8cad0f39027609d81370e020e840e98489090a02742fb86cd10d6127c1e582ad0f39037609d81370e021224246802d006a324c3ce4031827604dc017899301b203b4380809f0f520e840e9844900ea1cbc10883f10b6e014c268829702560a6c075840b08e61df424e85db089e00c404e409f826e00bc4c980d901da112403a872f07e216dc02984d1025603f406e877d01be11cc35085d90bb61a3437480fb0f02027c074879e81f704dc14b829309ea0a742ae80fa813f04ec09b8701091212340e68059013e0ccc016803505461e7425a82fe81d303f4268813709ee13cc12085910539037e017899301b203b409b80dd0efa04ec38080750e5e08442db8053026a0e6c1ca839f0f3e1e843ce84f7096a1e0406f81cd0ef2099407440dd80a6264c01780750e5e08441f885b701da04dc09d870102561cbc22480fd01d60e6c3cf84f3053a13dc1208033039e1344074859102221b9430480dc81fb04dc20f841d053a13cc3cf40eb8066073c01884730bb60272074c13b026e1c04268812b08da0e6c3cf84f709e6090414e88ad0dd6164206cc075132600bc397821100a6122409d8135026e1214385876501b21f2c01980e901fa0e6c1d087f30ffa13dc27984af0b0a08fc02a89430ae60d241e587f681d304d406c87cb02761c2c03a802f1326014c23e828b01d20e6c1d089090fe61ff42d684e309e6161a074c72f026a04ec3858033039e04dc3b2842104220fc42db84d102560a4c24282610dd61b3c239844507da1fd414e859701b61ff464b80de81b7128443540d9826a04ec385899300a604dc246829b01b2243c0e681c9095e1f6c27b87f3073603f406d85210a9503660178135026e1d94210813b0e1601d44c9872f04220fc42db805309a204ac06c8779088e03a43f880eb01fa0e6c1d083950fe61ff43fa84f709e61c84257829d0fb608fc2c882631a2d03f64c9802f026a04dc3bc84470eca108403a872f07e216dc02984d102560a4c24285d90dd20fb407e829c81d704d409d870b0256127425a80ea81d300d41cf826108e503660178135026e1d94210813b0e1601d44c9872f04220fc42db805309a204ac06c80e9093a036c075c40b0ff9036e23e828b01b503a609a81370eca04ec38584890256123414d80e90ffa152c06f850b121214843fa866108e61f6c34985db0c1a098403d8369126a00b415e82fd0fe103a614b812b05360e84287847281b304d44c9802f0e5e01d402984d108fa0a2c2348409088a110c3fa87f901b2037c3fe80e90b5e16b410684c50b0e040c2df40e9826a04dc3b2813b0e1608441f88489091a142c10c80b30d9a1b3c40d82610f821fc206fc48d0536147c2a540d9826a11a4268847d0516127406c853f0ffa036e2a080da81b304d409b87650842134414984850d8e1b841f6829d0133325c2cb4075805e264c02984d109120a5c09d8135025604dc09c807501da1084077870b0e721ffc06c821f0af2199c3f8849d01321ff448783ef0b7221ac366881b0bb2082422386d902310366017899300ea03b409a80ef0f96264c017807501de04e409a80ed0e7204ec3858033039e1ffc02984d109120a5c09b85790132036404f805100aa015c25787f309d621da06cc13502761c2c14b84890af2026424e81390e7200cc0e784850be617dc304867b0d9a19f429f87f70ffa12c43f883ef199102661d0839f0ffa12c43f84075805e264c02984d109120a5c09d813701d215e403a80990e5e1c0406c80df07420e7c3d484b10f39037e09d81370e021df401981cf01be027206cc13b026e1c043be8033039e083c09a8765052e12242bc849d09a204ac149810f022a03ac3d485b910d6103436686cf19b618fc06c816903ca03ee0fa879281d704ec09c84b1009e23d206fc13b026e1c043be8033039e04d43b28449052e12242bc849d0256121409c85f30bee176c33d86cd0a7e1ea4258804f0f3a237c1f782df08e60a8c20d83cb0f45026614b8489005e15e424e899300a604ec09a8137052604e407886fb0e5203ac3ad820f039e00cc04c877309621504027876712220fbc1cf80fb0c7a05a40b380ff013a17cc30480df03d207aa07fc145026a04dc14d828b00e606c40e0875e81f704dc09d81350df60e7c09c872907de11f424685f70cb2) (ReplayFast.packedGroup 6 0x2e3400a83ee87f3005c00a8af687ef0b4c00a8cba87e30c7408643ef878a0d9c66385cd0c5e0c742fe810c84d30024134432f803e0cba1f6cb071672098c54743e7803e32ea1cac0b3082e0e521eac159012a012a1d5c1890c5e191c1d4c6ef18a90e86169802509220ccc1cfccbb0cf20c7424182c2872b0c7418d8cc706aa0e3e1dd82c7079a0ee21c1c2d30cf219bc161848b00a50da6323897886cf00942e8436583d230ea1afcb95069b0624619421382ae084c0a9433f8b3a146a186c10f06190cde0508046866700942e9430d98e2180c04288d301a10bfe0ac804684bb054c0ab821302f107360e6827905fe0c34198833309220c5c1aa8319076a019c04a808904ba0b4416c82b517d10976004801f058619c42ee8627007e00f412e815902c6054c58280d516650cce24b80b317e10cc60598ba2865f00a454142ff89220c5c1aa82ff002e0c3400f82d5058619c42ee862704ba007c248831706aa0b5416186710cd217740338095011200fc0ac815305ba2c02186c0b3153d0bfe54482d509220c5c1aa801f0016223c17ec3c515f10a7e06a829e84bb056c64f825d007d0b0600f82c0847708ec26f4063862e019c1d480ab03b60a44031406780da01ac126806684f3073424880a104f2096c393813905fa0c6c1bc83f902310bf618582748437209419e831908aa086a0e6caed039a2baa10dc40f076a086c11a82df85ea0ad213cc0a1063209e42fa42dd800e0b5439942c584aa11d423c84770bea01d415782f9092a0d3203ac0a100e90b0616a82c2853f0b54418429d850a0a24146c19904950a0e23b838280eb0d5c03a804a83ab02840ea838c850311d4240838284ff004c0f483c5017620bc41f427d81c2011a13dc1e9048100d628b80351a6509e621a806a84eb028412a8457011909a600d8c3d123d0986013826084cb00240098a7c84c700a400982d902c61ed2130c1ab1a1909760c2809500d9096e19e8341093504360f4810c84b3024400d897a84ab0284621808d01cb09d409240678216019c07240638216018c072c4350631038607080e50802012a125c06900da10fc08541e5869608d204dc19f02e2054c0aa809b03c9090e1928a8a8483062461d423f83121f1a11ec0290ba108ee352862a814f0d14053806c84731254248818f06823494032840f06d60dcc11a83b7059a0bac0ed810b04a209341488237909a1412110c0290589087e16a8cba82330cdc08c421d82e2055210dc337062e0ea403585c100d908661db83d506320cfc10c4175843605d43b080ef0fcd05d6078817484371e4c43d80ed0fc5086618d88af0d910846133822b04d2055a107c47508ee0f2a106c5a50b010826248852d09da16020fec66f055107d622b812283df01ac126806c83cb0b240f282c909820e9c291854883d70f4c17482cc83cb076426041d38922166c1338582839f06540c98232839b049c0b441c983d22b2a0e0c5a50ad5068609e82ed033e05c41b5815302aa203404d84c0832305c4026418f86ea05f618d848f062d05de0d58d3282d3124408a8417063622bc22f838a82cf10bc21b8318829319bc4c382a8827b0bb4166412b82ba0b4c14a41278b4a045208fc15b0529046619f8234822f114c18d4115882e02cc032833f112904460c4862f1865043605e8c3301ee06140374107863a0b4465d41058b72102a061c1310185040e006862c816b005c05a410185c21d0207fc00f119103f619d888081f7009442c40eb871e0cba074c4c7117d037e264887881bb0bcc44540db842a039206cc18b02fd02ce2668528816300ac0a540af84e2230204fc277024d0276110857081370fdc2dd409989321442048c00b05b60aa203ac21d01c9014e16984a2806b1af431b40338866165a018c0990b3500be23e8135026e0a2c02984d1132600bc01880ef01e200d43bc803308ca11a4222876b00ea1ddc11d85910dce142404885ad098a161a048c137027604d437d850b0a3e02cc3b94075826a04dc4c9802f006203c4077805300661024234846500ea04e4394821102761bec2db84d10256026c262810309261da427d84af00e2016419886911252089c04f4033826a04dc4c980350ef201d4017803101de04e4078872907e204ec37d85b700a6134423e812b0516027413c82570ebe037401987770b221ba42ec839b07421da43b984e3032100ce02980750b6e264c017803101de03c409a8139026e1ca41f8809d04f209543b182570ebe03740588651044e09f409d86fb09a204ac14d828b00661a8428480d90ed2037c25784f50ee6024406d80ae81bf01640c740d98066134409a813709e603643b940dd826a04dc1498485083e10743bb87690206165a06cc137027604d437d829b0516036c29d80af8eb6142c121409d826a04dc4c980350ef201d4017803101de04e4078872907e204ec37d85b700a6134423e828b013a1b3c05784af046e0734058846d083e10743bb876909e61dcc29d850b020616b2058c6eb09a204d4095813708e616440198776815f04dc09d81350df604ac057847307360e843b484f70ee502be09a8137015d027603a8993005e00c40778135027204dc0788729042204ec37d85b700a604ac04f84af013a02be20f841d0eee13fc3b4409d932604dc09a802f006203c409580750b6e03bc09d86fb0272))))) (q (q (q (ReplayFast.packedGroup 6 0xc6638221157909261e2801716e204642e68003198e2afc110c5fd0c4e0fc2096c01700522bd44b785d30cf219bc3588b11092a2c3c169805304420b0c1548323063e0f441e7835b0606154409684a709521a840e886dc83c32da424c8b7083a72c4424c8b088383125c24c8c0881bf027406f806316da00a415e8c0109322f9c58681e9002e0b4c1e2829f0552223c08c8a950cde0d5455d8333058a2b8a06fc06301b3300424a8bfe813b0364593806301b22e6426882bd00522be41338b9b053a2e5406f800d000e2aac54481c115aa0b145d18ba1013a0a0a0e0c0d915f2037c0038a8900c62e640148b5304ce2e6c14e8b9509a20af4039835d021e2e8c5d0809f013a2e6c2688b9f038614e440885470dae078c0f0804a81bf03640318b9900522be45a9826717360a745ca89b5137213442e9868b174609245d08b9f0b4a070420283b7076a104418383091916074c18e835505220ad42a680de853b0c941fb4267892e2e541928121802a0fba06cc12104ce2c7424b806315e62cfc14e8b39058e06245538c3301b230e2163caf303d2018c59f8013057a2b3c5a48b47167206241208c3311660cbc314862f04460b1435d86890d5a2d040318b3f09a212440e08b4506b614e468e8588853b07a4009802506ba0d9c1998003187618bc33c868b0bf606341618305154e0b4418e80970219099e2688063057a0b5c1f6800f002600241638aa314f62b2c16280a106aa2c1c0c48443053a099a221c1a31a5e075221fc56f0e8615a2163c121092e0fb40098b0f00120b5c16384d100c60af4039835d021e29ec58b8b15013e2c1c04e81891626070c29c88110faa07742a3409f8922027a1f6c2c705ae048424b802909a2000c2ee85fb087e110c0f48241025e27ac5eb83ed17b2092404e8bd48887048424b82c705ae10fc268896f12d62c5c58a824916262c1c04e826914f510fe0148b0f03d209045e842d78052018c586801303d209045e742c780522bd400982d6824304841638b3a885f057467942c7858e005c57983c5186a19bc3188c3303122ce2163c063167d048609080291796106c12081e9161104861638017064a00a42e985d1198e1a2c35b88430aaa0c1468c818909b60d545ea8bd902422f5a16bcaf503d209045ae42c780c6005c0148bcf031230ec0f48b0c85070a042fa82af07460a0c03a409d892e12442d281c1076e104433a8c8b013a074c10b82850af2080c17a852f0d3a0132133c063057a0b1405083d5011509261ad80290ba60b1c34583d1079e0c2420382d68383169424885890b0209242cd822b04ce11fc143857903810b5e29c86790d860b0c653851505ae2222216c31d071910ae34686a0884f028413e41f586ba1a02090c53701bd027e0fa8121013e1622097c12f026202e2212c0250ba60d74210c68b06090e863458d188707317441782aa8663005c0088aae81b3179431740b780de03dc07a406380c6036405b8aab172a2be45a98b270932003407c8029173a000c2f08b930316018418e833084b7086c55640d980c603640b4c011002a2a8a06cc0b700c62aac593802904b62e6c24a8b9d05fa049a05bc06302d202dc553800f030e2c74579817b01f218bc2f28061063a02cc5a440b782d2018c01480b706ca003c1cf83a10ba207a4317864701fe05640ae8b09160212640a980d916210d9655b8499157e2a8c1abc189067f004c1b240b7805205a40318491002e0cfc0c3839f0ba607a405b8356867f005c2e985d10b9a19bc31785fd15460f1416e81e9186202ec1548a6f02b2034c1c140b7802e17242f185d10c5e174c337833f065a02dc030439f801e061c61d425b85a60e7a0b4cb39005205a4007825b0932000c3138bd308030454583425b84b62f2a1fec40105f10e8600783fd092e126458783a118110ff60078be9161212540018beb0c4e04521d0c1e907410f5623081248743063461d425b8052005c1d085d104b50e8600b802900c612445518ac5078a07a414f80b3082e29bc18e831b04fe32f41aa80d302b2223c1c1c2d100990d7e2e9838284b7005c3178b5d04b6005c2e98491067e0d5e588849507062c3a19fc017000619a42e485e3065a063465d87b700be20cc16883d514f5096e1e28118843f16942c4421b801e003457d421982ba219469940d9834603620e6c33f0add05ee0c38c3282d3018c55a4127865a331a08cc1e902f504560c68c328153011c054804c80cf1bbc07f40638922019c24b8499067a1a1c0e680730436018a033c2bd0922087c0338a051612001c5488bf1022a2fba033c21f167600a45e58b690b8e31c42e8862f161212441af8beb092a0d0469281cd00ce0d5421041158432049c08a80b3082e05a42d383b902320fec1fe8356839b0af412d81cc843f102c1d082bd04f20734197831d043e0fbe1e28cc6843f087c53d43a18816009421285d30cde0fbc24e82d30e660e821f7c0250b9a17f42e8862f084e12541f783c5198e0c74059810d17450fbe01285d10c8e18bc57c8b11031225e409f817f0dc60fba213cb0f1736096c1e2810c884b009458383c506ce331c2e6862f063a17f40868b9288430254087808084eb09d418d439f8922174c1cf441f834610761aa868088372e540098b0887430e84587440d86c606c4340440b802e33321f7c0251602) (ReplayFast.packedGroup 6 0x2e3404d801501ea01345a98b9d05fa08e456a8021025a171c337814905520f3416888bb061908e6026849517360bf412c8a89136e08e418e83271556036c1b7423998a608de1ee8ba0813701345c6804d01ea068400a832518a61344151849b01362a22104c2db003632ea0f0c3dd18a503d607a804d00c612441048b9703c22b52104c04d173107962e881af185d07562488cc705520c741688319076e0b3207ac04d1732124402681d515f200545a989b7031e03d45cf41d5809a018c5cb41cf809a2e4a0d0c00b0036090a088c0a104aa214c1aa8365034617e207ac1af083a05f2034c01700d1029e2248110813b0d140f2409188920eaa034c1e9078a0682033c18902fd013614a8067004e0134033802701ea029c00b8acb0492174c2e8866f0c5e2a2c18e8327064a2a8c5888495161e05741418141030a15641c6809114f5019e07a80a7052a005c04e806703d20f14026801b0342073c10481d515622a340508069063a17d4035847508fe10d421d825500ea0b241dc41d5802e07a41e281a1015e091c18e832503aa125411c892d14de2b0c11b8ac484730f1400b8239153a0f740a486010c620432123c017197a0aac1f78c4902b219bc32381530c02068c05e80ef030508e600b80db01421f1c0348211830a10b2104c2a312a62b5c53a8aeb15da0f740fa88b7027a011424d82090772083c10841cf85462b744f48baf151e2ad406d80a102aa214c034817102da0c7424d81cf00d90686193838280d30f140f4801704fe32f406982fe80cf027407a80a7160e2b2c58081a1003629ec0348067154501a64b680170922036c05081550f8e214c0ac816d02d60614119838d00d2091c128831d07de18bc0a08559162e232c62441a1802e0a8c3c48a8b030a061c0c4831d15462c44036838d092a028c052825d0112210204ec0f5014e0a5400b82a3049207a41e2804d003602745718bb9152a2f3c0818abb01b605543e38159030a10b465e409d89220b1c04e895315ba29d40c78103154208e40d0849a809b0f1400b8119078a07a400b85d10ba6000c663862f0cde17ec18e8c31055202ec086815905a2034c06a804c84932b2c1638b0c81eb029c14a8017004204b433785d10c72092413c80f507da2c4424a8b0f1a6606a45834279802e000c2fd85d10c5e07a41e281191862331c15480bb02b2056c18e82d101a60434026c04d14dd092600b8021052a17243078c8d0ba218bc2e3810f014e09e4580824902b231540c282c5160e03fc55180811a210b1613c80f5814e0a5400b849101e909e60108017052a000c2fd85d10c5e171c096866f021e029c0f483c518620aa405d815905a2034c06a8249009a2a3207ac96d160e2c340c7817d089e2c4a053c29500c62c2c07a806316160f1408d8295002e0a8c010801b15c22a4c5e68103157209e405082c517e60d541758bf7092a029c31785ff0cda02f441f80f70e49029e6198c31030a0564053804b07fa011a175c665188e30d207ac3c5002e018c08c8cc70ba2000c55c831d0c5e17ec0864067830e0c9c1f7862f0c8e019a040c31d00da01bc04a80f701020c0c07a429580c62bd40f483c516d60bac14a845187ba2dd214ac2cd05a20a540ad815d150a04f45b742eb80c62dac57a82a305d6008400d8451092a2d6c5428ad3132602bc5ba823716ed11460318b6b09362d6c1338a8485d70f140f480170ba2000c61d8cc70c5e17ec18e80bd021a016c55441d59532075455f40db8142214c1b281510096011c17580da86cb0284621808b06fe0492196c4d1063a0cb41b28aba889f0d54226c1af0d0108de0fa83dd07be084645b8491046a01142c983b90b0e10dc1088291048a08da224c32507dd111e1ee8c8a88870c74251442f87ba07d43bd83b8849305540a981f7049110562e78d2688230dfc1b8823487bf0f7c1bf82ce87ef260425143ef8cda1a2466284a287db005c1928d1087af00842e843cf88ba02321b7c0a1071a0554429816d039d07560ea838d0bea028423a806b01160934092828903310da60d48d3286cb02840ea885301160f54621420989221694104858106fa0dbc2c98234863f06241d442d78ba20da2163c49103c1027624889d9013a2b5a14fc18904e50a76050806a8507009c2174273804206bc6864267813604f2131c021197509260d1841484430d5404241f587ae0bac16641e190de0272057c8ab03721f5c1c080af0125074e34383528383062400b8021000617243138c2b0751037e24880de825b00842e9412b8ada09cc3e2411787ae0b3206fc16711ad027629983770596045c167406380c62c9c0148063013a2e7424c8495172a2e6c57c83c505a6005425d4063813a037c0318b3f168612545a0812b09322cea095caf303d22c7400983c505a604ac15482950cd619bc0ac86450c0218c41998c5d154e043418e8d19168a2cb445e8ace81bf027406f812d0052074c00981e90382126424a8be903c2174c0018c3b0d161774313818504c62144548815902ba2ed40a981a303ea2b7c45e8bcb04422fb20e0c1d303d2004c0148beb038207842e9800318761a2c2ee8627030a098c4288a9902b205745dd8153034607d457388bd17a63044110c39f06ca10b468c412d802e037c014809d025a088416983c50975088600b83c5049212545b781190b9a)) (q (ReplayFast.packedGroup 6 0x260c01085cd0c22016a027ca05009e00440a8404f944a02cc0a8804f13060a4c145819700ae08c402a80bf0ba61a2c4cd80c5060d015e02c805680ab04dc09c8731027604e43a480550df1016e08780f307da032202cc13b026a04dc02c876900aa1c3202cc13b026a04dc02d80590df5013e0cb8151009e09e42448485079604ec09b897500fe03e41e284790e0909e613c868b05260a2c062848a84630c9c5064151827604dc0cb80711259013e512813b026e065c0388151009e24b41118135026e0c9c1188457136206344fd84c507e5115e1118135026e0c9c238823082a304ec09b819700e2260c09c89f5126e270c0c38057017e123a027c13b026e065c0388983004e013c49389d5064e121c0c389ac809f04ec22b813505260a2c045808d03460d54027832708d631d4062c40508d9013e0d18983003604ec09a8139018a31cc47f89b1060a1a0c33484a305a2013c0a887ed017e1d4222bc9830042255c4c1802108ae246c4a68069128d128600d802111d9127e00d8c3a88d704ec09b846b1251123e24786f680af04ec09a81370fa61d7402b8708890f260c09a813903021d243e984870c8d123e09b81390e56015c3a4418398ee060a245c327060d0326010810f1a1d03164c1813502720314064873a890f02fc2e84483830e05fa23dc00f187511e602c8784886b0fbc08e415f87ba0b32058c861007d01ee01585cf016101e603c843513bd01e60ad815f138d01de09d8135026e01e436d8077107601543c6407780ee01ec40344778932141a239c13b026e04741f7806a88e3061c4db446f85260a2c20b846d845600ba235c19700e111a619d83c288cf00240ad8c3e82430b9464d407f92ea04845154079827604d4233807908d2016c384807f0e2911a609d8135026e1bfc03f86fa80f304d409b805900f2015c3ae446788d2015c2334469827604dc38e805b0e05119e09a81370f1e01dc3b544658ce612e222ec2b705a2236a22dc3dd059d065e149829b032e0fbc22bc13b026e01aa224c019187a237210cc1a9043108b623e8485083208b2221c1e902c6155a14ac01d052910d60b1815f135910be0178293051608aa20ec01119750ff600a8011123908b60178293051608b21f9c04d09250fc642e890b05aa28ea1f7c2930536066427584fd09250fb62028223005d0f5662d8304870706ac1ad8ca88703125c25f437d82aa075c0ab437782d606d40a94375873a0be21b7c43b0b810d9600b82d311b5052e0d5814a866f18cc058432d81160f5404740b5802a17740ad80b500810c361be85a88177035400380ba8607140c280824f0abd085e33a8c891916085c24b8578841b132410642ff85b2348a17ec8af196a0c6a175c2b9056e0fcc3e442d7867a0ada099c1a903622f52082c1330209086e008821a81fb131c07e42c58142012a155c2d10885017e01b805e81bf057406f42a386ea0b3a14acc3d193d06861bb82ce829f053c0d0427f81a60cda0d0c02b185a18d416181a1016106de10081b702ad0386070833684f300442e942498c72349a123cc570b8d07560ea84c5098e301a0eacc15099a3002055c1df015507062a084bc8343056468d414f8a6e145a0a6c5cf029d051e00e814c8223002c46240df997e04fa053c0df014e013424984cd02222f5c0c484cb182e005c5a4829f04c22bb45e0837705460b2c167866f03a90446053804d092613340f980df002e0f7413f8295059e22dc337837706e60c4409183b9005e215411a843b03e22bb40ba812d015f07a457940a7815e029c06f8bcf167e005c0268189180e098406dcc89180502be05380df002e2c345b68b3f17722f3c0c481c105561f1c1d58ae3152a036c2f2832d186e2aea053c0a701be005c0578247167102be19280df002e1124545862f0c8e051a053c32501be005c02682c504f2029c5ae81e103fa06841ec85e7175e2c1c56e8a8f187202bc1248ab517aa04445e840a781be02440538b00858b2ce406f8091165908ee11d813e828f062409f814702fd044629c811083ab0b441db81d5054d0aae5e7896707550a8e2ea8631063d07f6337868b03f90a5658e80df002e0f7413f82cf0cde0ddc0968ad284ff037c00b804d07ba0b3c166849305a20c4468982a884f30c9406f80171a210346010810f01a21732095c12b0ad1034630280d084b3133418d42558ade149416741d5863a0c5206fcaf9009a095406f86a71656037c12a8015182e01341ee81d5092507f619281fc84ab037c12a804d0f862dda12ac0df002a2e4c5938ba107ba0b3c1aa8377089a2b52124c2ed0b19091e013824284730e040dc85310fad063e265818e83ab132c0ea41fd998a0a9a0f0c32518a5075616682cf05a20ddc1888ae9077204b41dd81fc81bf2e6419280df1741073e1b0844c81bf00540f0404d80c6037c0268b3c81bf0134579804d01be2c720bec15d004610520a4c02305ad037e11c8017009a12444c183c502922cfc1638acf039e0064541817d06e60dac06f842f168d052611c804d00d22a9c1e28239002e01340ea814918a6180431883f08473013459341d587ba2d1a0e7c0030cd2075207ac1b1010901360e7804d01e9026e29c85f8809b01340318b97002a026c013804d0ba60bf411b81488413002c104409b813603d60268af8813701340318b97009a) (q (ReplayFast.packedGroup 6 0x9fc026806317ca106c1e58c7884ff01345ca81ed156e2c2420d81e90ba2000c0c183170c5e17ec0778851028202e40ac827f152102de20d81ce810b018c0268be5018a0324163835517da2b7c0d7810f010a17b463886110c86019c6368beb030a061c55b80650682101405b43cb86aa116c5f743af821e033c06683cd03ee0b3c20f8156862f0c5c0268b3a862f01345ca83af05421254133804d062e004c5f58bcb152206240f4849e875f01340318be4862f013458441cd83ee07320c6c18d08f502ee65785fd01750c3622f843e854301345f440c585961244167831b018a0c5a145c2cf079e0232138c40f00ed095e13881248283058c0048140806310cc01841278036095a008c011024d097e005828a8433008c10c40b5803a02d211ac25f0469011e24c804682331324186410d801a0462055c0130219010e1d780430155095e00a80d5054108a600b81890c5e191c62a8143030205fc10581c703ce095c114425b8026005412d411b82362e5a0e9c1d315550ede1ae8d1e825310a42dc84d310e61642065c35d05fd031e0ee854a8093012409480cb018e1ca21dac20103fe016a1d8c33b093224c4234439986c2332c3ac402f805e0b321c9c04507710e1600f82d506b6347a172c3f919822e3a090c0a1065903960d48979004631f202fc00700bd023e1728120811b0234072808e869f06bc6368cfb194d0c460048970861f058c0cb42fb88460fa4350868d05f50c2e5648189155d0bf619a807685f30dac65042ef87b20f2403b42eb80d6233c03642db8d160a9e01385d285470db418b4121892e0b341658121092e00ba150c86100790a6e21b8076852f0d8c22642938cee1a24368428b85aa0f9a017c459005d057e172815e84f30b442c6405985ee016467c4277864e0fda131c0150e6509466368363107a12e2115c277045508d622585a084670a1414881be846311541c4422f87920aec1e483b9056a0b24240847f08ea124424c849700c60c641f08281070a08bc5db8b0b172e2cf45fa80130236009c0ae8c3e845f1f5c0dc85670a5d08b61fa80768457118c092421f871a0934035421788061264074807f08d108561ad81ab18e9070624a81c0841b1f4416c82db17c907462dc81d1116908260c48ca880f7056c004807a83db061c0078d0c83a707a4551419d802e30d20cbc1e9161d06460f48b10831f15042804179831230520b9cbeb064e30020b6cba7064e2eaa0b5c063092505460b5816d00b504ee2208251021504e6544813783d229ea09ac4c9043d04861d182ef056d047622c82b7074600ba088c5cb0301012e176804a805f00bc1754101805e0bf204ec02f013903ce0178410819300bc0c740c5805e114a060c02f020101160178044817f00bc1cc407f805e0a8203cc02f196901de017823480b700bc1194059843a064410a8d0880ab0094232404982e61e62017c049005e29aa024c46f08e60122027c35d0609012601789a713060164014802f00920eec4a0804f12fa04644e74049805e122423e805507c201241dc405980aa2822024c0550092018c50440498092123424280570f5e124a02ac293051611b4145802f052e081409c80490276236414d807902f2055403b80550762016202ac05500b501e60248a350762048202ac055130501de03c890b11f2057447e405b930604d409c84a480ab015406580c70e6d01564c1813502721d1406087cc808f0cec2638500805f0124244847d090a0154023802f00c60edc10b841905462822017c0470526121402480550932166c145802f041a08ba02cc297053605e414981ed026e04e448089b71426110c4b6404780aa0a6c24680490932125c6558293090a166c24482970af207b409d813900b2011c48089b71426286450f81630a7220a441b855d106901660318049092e0a5c09d829b027205e446c8a0880ab0124249813b026e0a4c14d828b045600bc02a8393098e0c3c2658311033a21d40df892d00ee254a02bc3b5057501560248493045a13140cb8293051608ac017848d076a047421882ba809f11cc027800f00262472027c29705260a6c1458923001a25a2024c055009201640278293051608ac165830b005d015602c804f017e0d0402a80c5009221bc502831d05a20bb402d8cba80ab01fc02c804f017e0d04024886f140a015c49c895b0022015407c897680af260c03f8059009e02fc1a0804910de281418e820900ae0b4448a88eb11da0044396805481531a0446980d080af015c4c18a05009e0c741048059017e0d04024886f11d6016c20e40579306016405f804f068201244378a05063a0a6c09c80a902b20ff413182a7128e19bc318885100ad02fe242848d03a6013a024c04f07de12342428049023a0d4a02fc0d5195e17f405c4049817e26fc4c18059009e0d040248159140a24cc008831d13e2061c4388905003633dc65d85e300bd012650289331306013c18e813b027227c407f81870c5e185408882d10092241205fc0bf00b2131c027834110ed03161fe8a04817f01640278341140a0ff44c18029009e281418e8cbb140a0fc4246848905f2245203fc04f091a121405f835300b2131c03f831b10da016205fc435009d01fe0278059061610ba02dc4a1130501660278485091a11cc1a74057940a013c18e898312d2253400a826280ab) (ReplayFast.packedGroup 6 0x93c01940cd812e0332097c8a90806151a096c40f045e0c52093c001056d03e61e382de819b04b417c8127019a0dcc07c412d8212124415d83c707920b34170807706e60b3a017c3a307720004156802e82530f1c066410982520f641e9810906d60b2417782b4825332841ec83d30212033418a412785f20334189411387920d1a072c18901c9042e178807682130ce417e40f9845e01da07bc34305e20f0a069c2d1013102f645b80bd0599033e0048294819b104c13840c5803207b2061c30f026d02f617480768173061c31885d5075102de050821e813f154c2544085804a0eda038cc8f0231017e00d831d002e30ec05d805f030a0a9407b8127012a01c2040c289010901f6261849509b101760d48246809b00a41698d1e8083000463782d7104a059c1fd800586f201da000c001009a2c9a000c04d15f200040268b52800301f40268001000a2a2411b88a4800b01f402e804d0002125c24c80411096027c144829103c607740ec80c904960cb45cc8aab15aa2e4c195818b0009010600380d50036000424b804d173601f402e80410a722e7c2e3863501022e340a381f71742111c5d14081809a01f42e3860304720ebc56a4041800201f404b800701aa006c0268041010208ac2e38603019a033c0fb83cd0ade2e82020c02d000201f404b80e301aa001c00d804d136a125c5cd89b900ba043c0898ad5058e2e642e980030d16177405b82d1055e0ac4020803d0eaa1d5c0b2839b06520cac1df8cd4816f000416682cb07660d5415a831d0609025e17183d30599020601680d501c61cfa03ec063009a2e5a02ec00109322e74026c04d00c62c2c03e804d000212640318bf7031201740098c330c5e0f5c59e405d80ba0134031808115c22edc585807d009a000424c806317ee0624619862b185618bc2f2801316d62cf40bf81a304d22a4c5fd81b7065a048404a883915710206040801300fa0134000849900c62fdc0c4828316790206031804d161501f60268063179901760318001009a125c5fa404d80021264026805d16e101ce2f7808280bb01740268001150a1144452405d809a2d740268001092e2dbc48f862f009a316458e404d80ba02040c48073009a000424b807d14ea29ec54b8c33002618ac6158a8300ce0a0c0d18097151901f6040805d0002125c05b807d161d02de040805d009a000424b80b715ca09a456740b78012017404081890002125c05b801b04d2065c61d40b78012017404080730002125c5a0891f03d218ac1208c2b003a019c0d18001092e2cb404bc23f02a609740848201010b077c196408180e6000424b84991812064454c8085168501f61348af280e70004452849907ba304c00088a507ba01345758001114a0f741638c0500020b9c1658355005a01740628189002607a4619862f0c5617fc3448c2b06120c140c080ef063a025c05e405d8002017454788a507ba2f5a02ec0011672125c5e8808503d22c1a026c04d1672042c000804d03d2017424c8bd3092e2f440098021021e04b404285c70b9230ec0c6868b151e31c4307818501f22ad2026c10b0026017400084970932013460481911686008408780850b8e172461d839f153231c43078185157e0b9c04082cb06aa0f52026c05d0002042c0f8801300e6125c026818903d204ec619824119ea18a4317862b0032008435185e50bfe1a2461586a5168230e409780670302320455381ad034a01f41128309060a102420380ef063a0c8405e80b907760efc06980c3056a195c16882e702c212ac0ed8129016d042e0858b070002125c5798b0f04d20316098800080bb0174583805d0216000424b8b0d161e03240628355013a2c4a102c0670bde04660108d2880bb000424c801300ba30045e980c9018a30441aa81af000212643408b4280bb004c02e8bcf031230cc59f83d70c5d01760f4800103e201cc24b84990192027c09d8bd117aa14e459c811900b904ee0098189186618bc3158c2b18da0f5c5a2413194f622941ee8b1481f30b9c04086d481d703e401380ea81f303e4566801d14e103e6011802101f1048e013802315a1045e171811682331b4c0918461059d042e0008499162104260ab821304ba0a2410240f980322a02075c021003629ca05bc5b90276221443f874f09ae108c09883eb108a0934085810911aa014411788871106111421580ea813f1b5c2a282ca80bb043c3f44001809a2cec0008adf0042017204ec189069d02160a08c590c5d00060268001176a2cec013805d96d202145e54001809a2da40268b3b009a2f2c5ca8b09062e00040d1805d156e061c24186410c4e30ca02ec49d009a021400d8a9100c62f94050828b06fe0dc45f8849b014201340318be517de0f740fa8045013a0ee41c6836f00d500060268bcb010a006c5488001156e048405088528003054c0ac804d179602140008b95030e03e4419862f0bca017404a832d036e2fba042c09f009a2e540428be7009a106c2e8862f16122e5413f81e910a22ed4120815d17d61254150409f809a2e540428be715be043c05b8bed009a2b7c584841b17e2027c2e486450b8e31c42e686110ba218bc0268b9500c62f940f48c3302f607c41208185156e2fac04083050fca0d541a284ef06960b3c1658119045909fe0268b9504fe068c0a981591612106c61e885084ff)))) (q (q (ReplayFast.packedGroup 6 0x2bcc009822f005622e433c868b046e2cec108826199122d1211bcaf3002608bc45c866f00562c740f48069078a0b74541819f154d08be59e8221811e2cec0538c97168508461ad8d1903c60b0a06ccbdb014e2f7a008c001045a00440478b0d17e6004c0158bcf092607a412081d480230004025822d161a091c0fe82bd005632245e78be703d20f1406c819f002107f65f98c9703b730040538be681b702ec5a240d9961a2fcc54a8c03005607a40d5822e802312745f38b3f1576009c0c3801104c2036406d41c1864e2a2a0cbcc3f032e347a0cfcc3b0422331a0cbc159032d053e2e9866f1876070461f413395262f340ed8bf8819f2a6c64c80cf1821048e64b8a98809708b4025804c8233003c041c013154501c626485a50d6a04d2025c22d00960464000808300262c345658b0f15e60574038810199122c4a041c02b0002020c080812315c9040601585d10c72000408081051a66322409941058002041208cc04b000208b408c80170026002420d8a7b023a2c2a08cc00102322b9456780270247322456e820115d1046600080230ba218e413f810119120a2a082cc89181501c61b081b100e2349a080c17d06c206c43408b40810709fc571404b800208b464481010096020c00b801300120af420d882715962bcc5898a7b05ee049c0d8831d023217a468c408380960404116802b0b8e0af40008c89104e020c574814f15b9020e24e80f117aa22e434586790002103408286d11675012e080804b002e004c20d808f1615012e0258ae1159e023c64b80270ba62b7c0fe8ae68097008c2e980011912012c5fc808f192e2fb40fe8c108097008c2e48c8d03620d8411b84150232020c0ac8a83167a02540254101845a04040098b0c820308b40808ae30002322459f840d180504060918ae30202005c0098b1b011e2c62080c001191217246468bf302022cfc0cf8c02820b021442d83e306ba00ac2e48c8d0ba61a2c2e886c10209067e0cf810f03620882145c023051504060808a94852b325c5f5428b826634cc605427f8046171c31a827e84e3000464440f1804606a4138818301e231e2082c1b104261d6428b808306460c942048104851313244c541c182b20702141c499056509fe5ff8369179d09e61cb82fa820308dc60140bf882e133400080b30636040419c83b9017e0ae203fc07f05ad08ee11d889484e3008c0d485ea84db150c1c5426582b60cdc64f425d802e0992127c4cd0729040619a84370676105c080410d87760432126c38f198d0926266816a8433062410c4041867a0a8c020405d80460172123c017083508fe1ed820f841e0ee211dc5af050a09b421e423982ca0f841c9423782b60c44124422f8012056c324422d80021f0a0f1c31d05a2049a04fcc59013d01360268b76834b13240b5404d96ba01345ba8c9916a605045b58b1d16e200a40c4833f15e906760db81208283057c01740bb83d202ea04bc185034605fa029c0530cd6191468c404d96ee2da401a8b5302822db400b819d012e0004644804d170e2c8c5b1823d0755013600b8b6d009a0c94029866b0cde30ac3228631060a2db41ad831f16cd01365c58b2506b6013204bc09716d5067604b84c502d62daa04bc0011922025a0a0c03516a62db40a08c97002e000464481a5064a06745ae83ab0cda1a242e884a3057e0c120cec999132e06745b041a580022e0c5928b8b00520d6c1c28d1f04f22a1a0a0cc9703c5027e0b1862f0d5e027c0a0409796e202445ae4079802608f201acb5b16ee069401a8c9916a600046448b6f16e22d741148b72805f0f7404b82cd116e0b3c21f8045005e08bc03c4229831206b210fc01d08cd069601a8b7516ee2db464c821f02be06945ae8af500261744317834d16e1087e64c849719122d445ac8b5702be06ac5aa802b029e0d6c3218685060a319c18e8cfd056e0d643604035806a2dda109c8b9074102d616a80b48403173c0bb41ad82ba06ac63386430c8218d431383871a65053e0d5835b029d00d65b681ad16a608040008034834b009c0158b20806b322424984c5034a2df45bc8b7b16fe00d45af41a5802e084c19281a502ba087c0c4861504760b4c29c8b84843f2d845b3802b06b6330a0d2cb63171206945c04213970e2e2c5c1835b06c908060d68b530002322424984c503c62df45af8b7b163e2dfc0c4802702ee309c63341e3814e2dc20cec325045219b4344819d0946199418383bd07820e442228c7e835b2db45a98213000232240f18201002e0c945ae8189043e2e144d089a5035a08a210fc38316d5078e64b8c8903c5084e64b8b71014e2da2067c189019d078e5be8b8317162d9400b81e284032d7c5bf8b7903560d6c033814f0c85078e01581df86b606ac2e3814f8d76053a0eec31d07c9047645282e7023a0b2a01ac02b0a720d6c0d5803483b700740ad85cf029507060c281c1055601f2027c325009d06b601585d0834b06241c1419785a20b120c6c17105da07020a6c0230299062e2be856882cf066c129410b85ea042a080c35306a20f1c2668101112905961d1829a82c306240c38abe82230d242fa40618656062c419800f0c5e04442f2868900c203bc1834147898e11da09dc3a7080500ce24c84c7008e03a40198502826312640984079874a01e2098c4c7060500161b680048067) (q (ReplayFast.packedGroup 6 0x48a05dc45b06aa174c0c1868b17a6342c18240b7801200641ee81a1009a01d40f583df116e07c40af8c97027a041422d839302ca02f421d83bb008a0b34168806b00de025404380a30112066412281750272088400d85d3000602c433785dd02b20aa401e815301aa2c0a03ac00900320f7416688ab08b60f7c03a80b702560ffc00a40b78002124c1ee82cd005e20ac42a83ff03160ee203ac0190012116c1ee88ab07be07d403a812b002b10fc00a857880eb006405b81f50002124c1ee843f0afe08ac004801908b607d407983dd116e0e4c21d83df02ca0a7402280010926131403a8355034201340f880f502ea074c05d801101820b6c59340c18d7e05b418240bb8002124c2628075176a029c5dd40b78012116c0fa80f30002124c1ee88b711560f7c0db8377016e0a3c05d8579025502ee26283930b2a10ec0b281f1087e0a742bf8166816f0ed40a88154810306d404081528153007453f408f878a02ea00ccb47183600640478c9917ae01d46068c13153a09a45d040198032306a048c0b702a1010e54f8ac50036070200cc001092613145f780a71825005614385ac8013005400c8009002a024460240198212033416682cf06e6030200ac009002a03245f380c9014e00046968c00802b0054004800117e2029c0ea8492802b08b400a80090002006424984c50152034408b80d9004209cc0d7830b03da2e6200cc331158e003c5d24015801208b40268043002a043c571801907ba012c16780d1089e0362087cb2900222cc200cc00900310056172801115fa00545d24043845a013400080090926131406c80a901a2045c0878042822f2bbc0538af08087010c468844c81a330740538c1e81532d2c0538b4e8087034405481f706aa0df40aa81570596010c119828c821f091c5cc4019978e00445d640098032043c003c00714f6002457c40078026001a087c0750032102c20d801881230f740af8001022e22dc1678493012210fa082c25d14f103d610d825b02d22a9203ac0010239006600c807500222b5400c8023020a01d4008814107ba03d459585d306c206c40a686c3039903d6180804d0046004408785c9191a2e7c011836101e9050600c807500222e82082c27100e9037e59d80a7168501d657680750032041406f80eb800234b203acc1b01be1254696830102be0f7416788b700e9037e5a4801901d6037c57681059746303c0be8c1881bf306c1ee80010926037c0fb825481bf03ac00c8027020a2b945738ad515ba062406f4105981e30545d1821917b103ae60d815f07ba006401382cf059a0d5416882a718f219bc20283b907760aa45f84035864a2fba00cc301003203ac1ee81410002322401a40eb80322bac1388b470602305c02681cf17ad00d616788b7071208c41074019806a00641808c1b07ba116c00082cd116e124c048856f0ad207fc401409188be14941c4403580322f045df8035005e2b6402580a715b500d65e08bbf006a0064048802f17690246121804b177500d61ee8021006a07840258b34806b008407588a5165d006624e8019006a0244082808f014e2e52082cc97173902461108c9704ce023c0828091014e2f2a082c105192e2b9c64b8301009a073c099c2711821024604881310ba231640108a7682630624096c62f0c8e04fc3718066820b325c5e94035965a127400c8c97011e04c4180849d0032023c64b812d006a041409980a715b20a7c5e241339792073c56d41319722029c5c7412d9766029c5d84105893a09c400c403b803600ea080c33b026100ce19d80328103075c04040dd80021632067c33b028d025e19c812c80af000402b404b80023242005c00b0709006600c808f06022f8c1ee845b116e012c03ac231047e0e22025c0d717ba029c5f0401997460c04026801915da073c5a44019978201d400c809715ca012c57440978042303c0258b4480eb2f04607808f181e30645f88091182a2c5c0f4814e8033006453a80211505006600c801b159d012e0c68266800f001c5444011809600440098b068023012c0088bd1009601d40678b0680970004008804b012e003c0098009048e2c3c5518a7b022617d41a48b110452040204bc075004e004402580dd161e174431786390c8e04140ac815b152e025c0bd8abc812f028413e8287051e0cb404b824a820b009c0a5810481bb000403a80270ba218e40bb810100ea033e01385d102ba18bc428403b81aa00ea03ac011009600045a0826116722bcc00981450a1608040d6801d030a061c5418aa70142092c142829103760482034c6770d120842008c011009608bc09980690002322406e80cf001e004c0048aa300ea29ea067c0270ba6000c33c868b0c4e08445ea8b1310a205ec0678159046e2b02034c133045a012c0088247009a08bc01380010ba6000c3378627191201a40b98bed16260b740bd81e9078a2a6c0cf8ac082e7009c0ef406997962f5458382dd06b607a40348a8f032e2ad2099c04b002208bc0138133011e2f3406e811b043e0e7c5498ab900eb0bdc03a4133848e012c008822f004e04cc5848bcb03d2325c1208bea8267091c116804b002208bc01380030c4e17ec09980a7192e2a2c0b98b11063a2afc1e280aa82670004008804b045e009c644824702362c2c5e68133073e0f140cf8ab8846f0bdc162422f8002) (ReplayFast.packedGroup 6 0xee0008825067a01fc18c402f82c602c200ac03b045a0694006801517aa2f3c0258b0716722f4c00980490052018c3458bcb064a346200ac02d0076069400681b7007e0004025801500a2014c1238013000e020c0898b13162200bc09085f506b62c3c0d1806a80a700a402485d1000619e4345862f026217ec6088abf142e286c588835b184a346468f83d1063a09e40554051836e2d145798b43154e0d6c009818902621f1c34485d103fe0c141978427063a024200ac187002a0144014833e80a32c4c05d8b10802b2d141ad8051002a014c64c8b42807f00ec0d2800d045a012c59f8b0d180200a41ab403b97b200b400081b700be00fc0dc88bd1a5a0cb40ac80951746016c090832f000e17442e381310bbe2d0c588803b1531016e5538abf005201d201fc05f005a05ac006803f0602133c02d8247158a2d24024868b17e230640058d19013610b454f405b801a000402d811302220cbc00380a280b72b04553805b154500fe006805f02d600fc03081d502d501861238b49005202a45f8403f80c20284014806f007e133c5868349002601e41ce80030c5e0eec2fd80aa80df2aec2638abe80c31344267803f1589017e000800900a2018407a806f1a5a017c5d1406f80a205ac006808701160752030c05100020204180804d015a22f46968159174601840378b48815b00340078b490052028e0318c188103028c0408c06814705ac04381d481432cfc2638b42810f00340078087169102360758abe811702e41ad8c1880a72d1459d8053154d01d608c808a80df2afc03a8b1080bf3054056813080a70d6c051403580be097a016c00917f6306c0008c89001a00b40098b14805b306c0008c8900de0034057802d192e030401a8c1700520d6c68f8c0d05a62fba01ac30100122d145a08b3b00a60c9c18e8aa70bea028423a8281011900b60378c1b0002322400680af06020134060802d00921a2c60b8d19006a304a016cb4516862ce459d83250059030660d8001191202bc5a38029018101be60d8001191202bc19780070b8e30b40628c1706b601ba062c32f00023224060c063182d00b60c4802d028a0d6c68c8c5119521a0c11382250346069c31386b30f6604fc0a1880b1902082c508865e817b007c10682c281770d6c00a40b9958a028c5f840af815e301460d8417008202cc0328259063a03d41aa800917f62fbc5a38029049902be0578c04816f00345cb40af8012020460d84cd082e02cc18d88af06f208e423f823a815b2ff411e8b48815317441d540a78052018a051c0b9064e108204dc185032606541da87c6802b003c00a4093899216944c5852e811f199434483aa811717440984089819e031c023405b80260d6c014805a810f00a411e81ed0c5e068c466887c810306e43eb837b0996024c29a825680eb01e431780fe80df2a741608bee80d70c7404d406980122e5a020c4cd008202fa024c0290ba500f620180fd006604ec1c5400d974600345cf8001164e102c01482490ba62e64345835b0cca32445ce402f814205c40b780e0801b00345ca401d804a00ba006cb9f172600740008b27173226d45a98af900520d6c02d8069000e003431c86470d822aac0248b8d00d606ac01e814b1846102428d851703f207ec11285a10dda0742024c6c106b6000402c8b9b17422e8c0258b9d0a72329c02481a3033a2b52035c35b13722e3401581ab042a00f40a58c67189a146c1128227040e072c4de823480c7174c33c868b0421016e1ea86cb1a3d01261ad82930d82231a022c33b0165010e19d805701d100fe19e806300ae049c0898c6f11460fec002403d83563082017c3631a3d00761168ba2803306bc062401582621a2435f4009801200641ee81a1003a2cfc00c800908b60f74455802f02560f7c16683ff0342005409e815f003a2e645f38a95011e2c32017c01907ba00240d0801d057a00bc0af81fc805f00641ee80090002124c26281a1003a00bc0ed401d80ea00641ee82cd08b600740af82d106aa00f401f8aa7169a09dc593403f807a00641ee8075027a057c082801d00862fc201ec00900320f740d08075027a057c166845b1156007409584b70aea000424984cf07be02f4168834b008a00f459b8b2716762bcc54183c5015e047a01ec0090032116c03a83dd115600740958575059a12dc0d080010926133c1ef80bd0696011402681f1027a057c08281f305a20d54024802718f2000c20285dd077210ec0358095010e05d409c803f007a056c06a8afe809300641ee8075027a057c5da8b01171a023c5464045836e02040a9805b011207ba00ec01907ba002445b807503d60e4c1dd8c97027a057c16682d108b60d540d081050116004400e80450ba60a9c05440458d1619bc06082a9155900760458145001200641ee81a1009a01d40f583df116e07c409e815f020a116c1c98165017a10ec0228c9701c60d54035806f010e028c0cc8245050a0a3c0ba820302720884024801d18f203b407788968117006403a815f192e037c05b801907ba01d40af8c9703d622dc09e810507260eec16682d108b60d5404580a700362a32053c5d307aa19bc55982a91785022e03a8c970336002400c83dd03d60f7c45b81f102be04f408280bd072610e421d81b7010205bc092805b015a094c0458223034602ec00d8a91014e))) (q (ReplayFast.packedGroup 6 0x2b1407281c502ba303a013c007000a007c01384990352007c008814503e2301c1ae8d2d037a070c58b81e910cd009e0d48011182a301c0c480e506ba09940ae8209153e07746074007800a007c0088aec800b001c002822d17e10016018822d0002009c0028ac5016e08b40244007800e004413880b6800f2fc401f8047093201341a481130bea01340238349073a0eec24c80b7009e001c603802d17f9013e54d80db16250136562804b816e009c024c1ed03563062023c4cf131602dc60a8c0f0452306201fc03f004e2e8c022cc1503120cfc58b403f84d62fc201ec4cb06f609d201cc50b00c9001663783c7012e0cf400288a302520294175403797ee33fc5f2402f863a31a2016c35b04260c7422e40278056009c59e400f801e0eb41488596802b00540054025805a002a010c017033d007e00480b7003b09c40048ba9034a2e8a00cc0090079003e023813b0111002e007800b1745003e010800b034a0032005c01900262b2c00c8013002e2c2400c8013001e002c0108aa3006e0134586835d00b22c3c58b8b1519322bcc5838b11040a02740d180931625006600c801d15d90066138801d0042006456f824915c60af44138add011e012c573401d8042007c00e84c302d5007601f801f0042002c15e8045104e01340128171043a1ecc64b849504de06fc0ec84bd05a2007460c4025804a171c63885d30d1619e4017805505a6302c01c8bfe808b131c0b5403f80322fb4010801916d20d8c5e5844d167500c600086a6803f00840128019001600c42e985c70d1631c400f8bd31802013460a8133007306bc1cc81e4803f00942e9868b003e013c0548bce806300c45f580390092304201cc0250ba619e41b180fb00aa302416880dc8063007c012824f004a02a45ec402f97aa03ec5e8401f80b62f2a00cc019003e12646488aec803f008400c8ae7159e00a42e8813115b9006600c826b0042002c00c8025057a007c02688271a3e034c012802f1a3e2c3455d82d1021a32c200fc0f700b2007a00cc021003200c41b38647005e30045e78067180a068c0498c068063008400c800b00b20af4413802f0061006601080490042002c00c803780b20cf400080f9056e0aec02b80b30226042c1d988a3061a306a00cc3670c8e18bc012801902c230ec636819103a60454589403197fe3004601809d179d00be21281e30109007e022846907620cec04483750872165c0808291025d00665e984011569002e003805300162a145698021004a174c337801916d20b7457a401995a600840268b77009201145b9803716e1002e0298021003200bc5718a75003e05142e9866f159e00c46838adf1292027c0058ae715ca035c57440318b9230ac001862712a225540318ae900c209ac573402f8032014c010802f06660d9c3378031007200fc5f882dd162d00fe1ae82ff0cf2014401f81a500bd01461ae86470d16062401b80670302199402f81a3044601c45f7403980620ccc3378be705ba2c32018c3330d162a54548835d0cca2a7c0258a98805f0064029802106660d9c345862f005e00e40188051182a1264032cd2d183101460c4806e806318bc028803100d63044144806480d7126404c8c8905a2021460140659802032c6044031804a01b46198c3b027e00c406140518c8e18bc0c4891f00ce060461981a3044600c46068bff00e2302a018c289162500be0128a9f026e32641208a988033014c010801914ea00bc56f825f063a02cc576402f803e00bc10b8ae6805f0724120401980a60084017806b00a2009415e83330cf219bc00c803f00e601d403c84c7092a3494032834108aa01f40ca8031031e306203ec4950a0601f4136407997d60b7458840758cf20af403a8d2506aa02f203acbeb18223024265835e80e7105c00080651912304201fc2bd06c600fc05e829517e100661b3862f066619e400c824900de01b60c380788033006401f8ab680d70084029805b83120d9c096405180b62a640128051030e29bc0328417153d016e0c4802506ce3454323822318da2a7454f8a9b082e04d2017c021004a014c017806a806f0624636825100b6190401b8298805f01cc01784970f8601b2037cc33162d01b610b8c14805f01cc1b38647005e1124636806e805f00940c2818700ea01e410b833d00da302404a82d9005d01e60468ac080eb0d8c00e82ff05a2302404c8abc80e70d9c323862f0312247c6368c3300de125c3e18b1680df0124605406b80a2062410b8a9880c30624120818102fe04fc10581e7044e071c0d9405b804a0d8c0d7807318d9014e56e8021151e016c0298021151e2f3c1ae82ff00722f445ea849719122f6202fc66f17da302c16a82dd1292325c588403980420d9c3178025057a142c1b1801d03860bfc0f8806305a22ffc58681e910a2056401c838101ce1d32029ca8f0042014c02dcbcb05aa0ccc3378263160d014e02984cd17b1014e547802100a601245ea405386c60bfc4c58bd080a304dc61d4049899605aa01fc363058100860048bfd00d209c4004803f15c200845f2804917e6005c5fc8b6b039e2cf2024c00900422b8401f804917ee105c0328ab904e2061c5f2801717f209cc59e404997ca005c0008b3d19120a7c5fc40218012008464c8bf68043002401f8ae11616046c009824100422cf201fc0091799) (q (ReplayFast.packedGroup 4 0x2ef414b8ad7003e00d454640078012000c5f2801500462ed2001c0130006001c00a80170a16006c008800b001e0064603401b9776010c00c8bb8802f001c00a8001002e2eec6968bbc802f000400880650017004460a400780122fdc004800119222ff2001c00900260074000800316d6046c0038bb7001600945e681b70312090400b87c700362ae40ff8a93084e1a7409040038006005400e8029002609ec5d740038012000c010c01117b10066053801c801f0064007401d803a002459e401d803a0054596401d801a2ce2002c0051725006602084cd007602fa007c019098e0cec04b82a301fa00cc03b801d05e6003a00ec33b078e0a0a00bc1870286040c31783bb0bca00bc15d400d801200160018007172e000e0108005001a00740088301002e2c5c0018aed029201740c4815d02f2303c0ea8c948007004400b802b0ba2000c31c8647016a2a7c01e8c190296009c6334021801a00446038005002e00ac5bb801d005a2bb445c866f162e0b740f483c500422a7a016c35d01e10076006801100562b1402580010a160194022400d803a0032013c18502b2007e00b82c5020e0e32002c005003e008e0088bf0800b007c002800780222ff2002c007000a009c00f80110046126401c8018804706a4011801f00f607b40088c15153e) (ReplayFast.packedGroup 2 0x4006800900420012000c00100d200545c64001801600540048b0b000e000c5fe8009002a2c2c0008c910f862fdc5e68bf3075619b401b400b9602001c5d781e9003a00245db80291602004c5ad800104820e7c61d8c3f17762ac40c281591a5a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22456 : (runProg 6 (evenMask 217) (s22456,get4 s22456 0) p22456).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6513 := (m.poolC false [24, 53] [15] 0 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6515 := (m.poolC false [24, 53] [63] 0 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  intro h5 h9 h50 h57 h58 h67 h73 h82 h85 h89 h105 h115 h122
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u74 := (R u105 (R u73 (R u65 Z441 65) 73) 105)
  have u75 := (R u105 (R u73 (R u65 Z447 65) 73) 105)
  have u77 := (R u105 (R u73 (R u65 Z450 65) 73) 105)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u59 := (R u58 (R u57 (R u49 Z2895 49) 57) 58)
  have u61 := (R u58 (R u57 (R u49 Z2898 49) 57) 58)
  have u25 := (R u58 (R u57 (R u49 Z2902 49) 57) 58)
  have good : Claims4 f s22456 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5266,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1404,(R (R Z6488 u59 59) u85 85),Z1404,Z1404⟩,⟨(R u112 Z2286 112),(R (R Z7707 u25 25) u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3420⟩,⟨⟨(R Z322 u5 5),Z5624,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u32 Z1633 32),(R Z6766 u75 75),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u112 Z2478 112),Z3660⟩,⟨⟨Z680,(R (R Z5986 u25 25) u89 89),Z680,Z680⟩,⟨Z1871,(R (R (R Z7216 u25 25) u74 74) u89 89),Z1871,Z1871⟩,Z2781,Z4757⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R Z6240 u75 75) u82 82),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z2022,(R Z7455 u77 77),Z2022,Z2022⟩,(R Z3152 u121 121),Z5091⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5308,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u96 Z1458 96),(R (R Z6520 u25 25) u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2352 48),Z3462⟩,⟨⟨Z380,Z5745,Z380,Z380⟩,⟨(R u96 Z1658 96),(R (R Z6890 u25 25) u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2646,Z3759⟩,⟨⟨(R (R Z771 u75 75) u77 77),(R Z6042 u77 77),(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨Z1927,(R (R Z7298 u75 75) u77 77),Z1927,Z1927⟩,Z2822,Z4817⟩,⟨⟨(R Z1147 u82 82),(R Z6333 u77 77),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u48 Z2050 48),(R (R (R (R Z7520 u25 25) u59 59) u82 82) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z3234 u59 59) u61 61),Z5140⟩⟩,⟨⟨⟨Z165,Z5429,Z165,Z165⟩,⟨(R u32 Z1534 32),Z6588,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2390 112),Z3517⟩,⟨⟨Z518,Z5812,Z518,Z518⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z6988 u25 25) u89 89),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R Z2679 u115 115),Z3824⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z6094 u59 59),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1960,(R (R (R Z7347 u25 25) u75 75) u89 89),Z1960,Z1960⟩,Z2867,Z4939⟩,⟨⟨Z1199,(R Z6368 u82 82),Z1199,Z1199⟩,⟨(R u58 Z2153 58),(R (R (R Z7587 u25 25) u61 61) u89 89),(R u58 Z2153 58),(R u58 Z2153 58)⟩,(R u112 (R u96 Z3310 96) 112),Z5184⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5501,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u32 Z1580 32),(R Z6686 u61 61),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2436 112),Z3617⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5879,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨Z1845,(R (R Z7119 u25 25) u89 89),Z1845,Z1845⟩,(R (R Z2759 u50 50) u53 53),Z3874⟩,⟨⟨Z1004,(R Z6162 u59 59),Z1004,Z1004⟩,⟨Z1993,(R (R Z7425 u77 77) u85 85),Z1993,Z1993⟩,Z3031,Z5060⟩,⟨⟨(R u96 Z1245 96),Z6428,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2240 u75 75),(R (R Z7681 u61 61) u85 85),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3372,Z5233⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5280,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1419 32),(R (R Z6498 u25 25) u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2310,(R (R Z7718 u25 25) u89 89),Z2310,Z2310⟩,Z3434⟩,⟨⟨Z336,Z5649,Z336,Z336⟩,⟨(R u96 Z1645 96),(R (R (R Z6795 u25 25) u82 82) u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2483 112),Z3668⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z6000,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z7238 u25 25) u74 74) u89 89),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z2786,Z4769⟩,⟨⟨Z1102,(R Z6274 u75 75),Z1102,Z1102⟩,⟨Z2027,(R Z7475 u77 77),Z2027,Z2027⟩,(R Z3157 u121 121),Z5100⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5348,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1489 u25 25) u61 61),Z6536,(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,(R u48 Z2362 48),Z3489⟩,⟨⟨Z403,Z5759,Z403,Z403⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R (R Z6935 u25 25) u77 77) u89 89),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,(R (R Z2652 u50 50) u51 51),Z3763⟩,⟨⟨(R Z775 u75 75),(R Z6054 u85 85),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1932,(R (R Z7312 u75 75) u82 82),Z1932,Z1932⟩,Z2829,Z4904⟩,⟨⟨Z1160,(R (R Z6346 u61 61) u77 77),Z1160,Z1160⟩,⟨(R u112 Z2065 112),(R (R Z7538 u61 61) u82 82),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3251,Z5144⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5459,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1549 96),Z6606,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u48 Z2405 48),Z3525⟩,⟨⟨Z529,Z5833,Z529,Z529⟩,⟨Z1796,Z7011,Z1796,Z1796⟩,(R u113 Z2718 113),Z3829⟩,⟨⟨(R Z957 u17 17),(R Z6104 u74 74),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1969,(R (R (R (R Z7352 u25 25) u61 61) u75 75) u89 89),Z1969,Z1969⟩,Z2890,Z4957⟩,⟨⟨(R u32 Z1209 32),(R Z6380 u82 82),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u105 Z2167 105),Z7623,(R u105 Z2167 105),(R u105 Z2167 105)⟩,Z3321,Z5196⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5537,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1600 96),(R Z6700 u61 61),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u48 Z2458 48),Z3632⟩,⟨⟨(R Z617 u74 74),(R Z5951 u61 61),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1852,(R (R Z7124 u25 25) u89 89),Z1852,Z1852⟩,Z2769,Z3878⟩,⟨⟨Z1015,(R (R Z6178 u74 74) u82 82),Z1015,Z1015⟩,⟨Z2002,(R (R (R Z7434 u25 25) u77 77) u89 89),Z2002,Z2002⟩,(R (R Z3046 u115 115) u121 121),Z5064⟩,⟨⟨(R u58 Z1327 58),(R (R (R Z6450 u25 25) u85 85) u89 89),(R u58 Z1327 58),(R u58 Z1327 58)⟩,⟨(R u48 Z2253 48),(R (R Z7691 u25 25) u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3384,Z5243⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5288,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1432 32),(R (R Z6509 u25 25) u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u105 Z2327 105),(R (R Z7723 u25 25) u89 89),(R u105 Z2327 105),(R u105 Z2327 105)⟩,Z3446⟩,⟨⟨(R Z351 u67 67),Z5712,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1649 96),(R (R Z6829 u25 25) u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2507 113),Z3679⟩,⟨⟨Z736,Z6014,Z736,Z736⟩,⟨Z1911,(R (R (R Z7243 u25 25) u74 74) u89 89),Z1911,Z1911⟩,Z2797,Z4780⟩,⟨⟨Z1121,(R (R Z6302 u77 77) u85 85),Z1121,Z1121⟩,⟨(R u48 Z2035 48),(R Z7496 u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z3182 u61 61),Z5110⟩⟩,⟨⟨⟨Z152,Z5393,Z152,Z152⟩,⟨(R (R Z1516 u77 77) u85 85),Z6552,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,(R u112 Z2376 112),Z3496⟩,⟨⟨Z471,Z5783,Z471,Z471⟩,⟨Z1752,(R (R Z6960 u25 25) u89 89),Z1752,Z1752⟩,Z2671,Z3800⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6064,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1948,(R Z7324 u75 75),Z1948,Z1948⟩,(R Z2836 u115 115),Z4912⟩,⟨⟨Z1167,(R (R Z6354 u82 82) u85 85),Z1167,Z1167⟩,⟨(R u105 Z2110 105),(R Z7568 u85 85),(R u105 Z2110 105),(R u105 Z2110 105)⟩,Z3264,Z5152⟩⟩,⟨⟨⟨Z247,Z5477,Z247,Z247⟩,⟨(R u96 Z1561 96),(R Z6624 u59 59),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u48 Z2411 48),Z3534⟩,⟨⟨(R Z538 u9 9),Z5852,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1818,(R Z7060 u75 75),Z1818,Z1818⟩,Z2734,Z3854⟩,⟨⟨Z967,(R (R Z6125 u25 25) u89 89),Z967,Z967⟩,⟨Z1974,(R (R (R Z7399 u77 77) u82 82) u85 85),Z1974,Z1974⟩,(R u58 (R u57 Z2949 57) 58),Z4993⟩,⟨⟨(R u32 Z1219 32),(R (R Z6398 u61 61) u82 82),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2207,(R (R (R Z7637 u25 25) u85 85) u89 89),Z2207,Z2207⟩,Z3326,Z5211⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5564,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1604 96),(R Z6732 u75 75),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u48 Z2468 48),Z3642⟩,⟨⟨Z634,(R Z5962 u74 74),Z634,Z634⟩,⟨Z1857,Z7147,Z1857,Z1857⟩,Z2773,Z3884⟩,⟨⟨Z1025,(R (R (R Z6192 u25 25) u74 74) u89 89),Z1025,Z1025⟩,⟨Z2010,(R (R (R Z7439 u25 25) u77 77) u89 89),Z2010,Z2010⟩,(R u58 Z3066 58),Z5068⟩,⟨⟨(R (R (R (R Z1357 u74 74) u82 82) u89 89) u122 122),(R Z6458 u85 85),(R (R (R (R Z1357 u74 74) u82 82) u89 89) u122 122),(R (R (R (R Z1357 u74 74) u82 82) u89 89) u122 122)⟩,⟨(R u48 Z2261 48),(R (R (R Z7696 u25 25) u61 61) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3392,Z5258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5303,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u96 Z1450 96),(R (R Z6514 u25 25) u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2345 u77 77),(R (R (R Z7729 u25 25) u61 61) u89 89),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3455⟩,⟨⟨Z374,Z5727,Z374,Z374⟩,⟨(R u96 Z1654 96),(R (R Z6834 u25 25) u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u113 Z2554 113),Z3735⟩,⟨⟨Z740,(R Z6028 u61 61),Z740,Z740⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z7249 u74 74),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R Z2811 u53 53),Z4802⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z6315 u77 77),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u48 Z2044 48),(R (R (R Z7514 u25 25) u82 82) u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3208,Z5132⟩⟩,⟨⟨⟨Z161,Z5417,Z161,Z161⟩,⟨(R u32 Z1522 32),Z6572,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2386 112),Z3505⟩,⟨⟨(R Z480 u9 9),Z5794,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z6983 u25 25) u89 89),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,(R Z2675 u115 115),Z3818⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6078,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1955,(R (R (R (R Z7332 u25 25) u75 75) u85 85) u89 89),Z1955,Z1955⟩,Z2841,Z4926⟩,⟨⟨Z1193,(R (R (R Z6359 u25 25) u82 82) u89 89),Z1193,Z1193⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R Z7580 u25 25) u89 89),(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,(R u48 (R u32 Z3284 32) 48),Z5167⟩⟩,⟨⟨⟨Z263,Z5485,Z263,Z263⟩,⟨(R u32 Z1575 32),(R Z6670 u61 61),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2432 112),Z3613⟩,⟨⟨Z586,Z5870,Z586,Z586⟩,⟨Z1828,Z7097,Z1828,Z1828⟩,Z2754,Z3863⟩,⟨⟨Z989,Z6140,Z989,Z989⟩,⟨Z1988,(R (R Z7407 u77 77) u82 82),Z1988,Z1988⟩,(R u58 (R u57 Z2956 57) 58),Z5056⟩,⟨⟨(R u96 Z1236 96),(R (R Z6406 u25 25) u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u105 Z2226 105),(R (R (R (R Z7642 u25 25) u61 61) u85 85) u89 89),(R u105 Z2226 105),(R u105 Z2226 105)⟩,Z3337,Z5220⟩⟩,⟨⟨⟨Z309,Z5586,Z309,Z309⟩,⟨(R u32 Z1627 32),(R (R Z6750 u74 74) u82 82),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u112 Z2474 112),Z3651⟩,⟨⟨Z676,(R Z5974 u82 82),Z676,Z676⟩,⟨Z1865,(R (R (R (R Z7204 u25 25) u74 74) u82 82) u89 89),Z1865,Z1865⟩,Z2777,Z4742⟩,⟨⟨(R Z1041 u82 82),(R Z6212 u74 74),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z2018,(R Z7444 u77 77),Z2018,Z2018⟩,(R Z3104 u122 122),Z5072⟩,⟨⟨Z1368,(R Z6472 u85 85),Z1368,Z1368⟩,⟨(R u112 Z2275 112),(R (R Z7701 u25 25) u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3399,Z5262⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z5267,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R Z1407 u75 75) u89 89),(R (R Z6492 u61 61) u85 85),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u112 Z2287 112),(R (R Z7708 u25 25) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3424⟩,⟨⟨(R Z323 u5 5),Z5630,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u32 Z1642 32),(R (R (R Z6768 u25 25) u75 75) u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2479 112),Z3661⟩,⟨⟨Z694,Z5992,Z694,Z694⟩,⟨Z1873,(R Z7217 u74 74),Z1873,Z1873⟩,Z2783,Z4760⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z6250 u25 25) u75 75) u89 89),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z2024,(R Z7456 u77 77),Z2024,Z2024⟩,(R Z3153 u121 121),Z5093⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5309,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1466,(R (R (R Z6528 u25 25) u59 59) u89 89),Z1466,Z1466⟩,(R u48 Z2359 48),Z3464⟩,⟨⟨Z382,Z5746,Z382,Z382⟩,⟨Z1712,(R (R (R Z6906 u25 25) u74 74) u89 89),Z1712,Z1712⟩,Z2647,Z3760⟩,⟨⟨(R (R Z772 u75 75) u77 77),(R Z6046 u82 82),(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨Z1929,(R (R Z7301 u75 75) u77 77),Z1929,Z1929⟩,Z2823,Z4854⟩,⟨⟨Z1148,(R Z6334 u77 77),Z1148,Z1148⟩,⟨(R u112 Z2058 112),(R (R (R (R Z7521 u25 25) u61 61) u82 82) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z3235 u61 61),Z5141⟩⟩,⟨⟨⟨Z186,Z5430,Z186,Z186⟩,⟨(R u32 Z1535 32),(R Z6596 u59 59),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2402 48),Z3519⟩,⟨⟨Z519,Z5815,Z519,Z519⟩,⟨(R (R Z1788 u33 33) u51 51),(R (R (R Z6990 u25 25) u59 59) u89 89),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,(R u113 Z2708 113),Z3825⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z6098 u61 61),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1962,(R (R (R Z7348 u25 25) u75 75) u89 89),Z1962,Z1962⟩,Z2878,Z4940⟩,⟨⟨(R Z1200 u85 85),(R Z6370 u82 82),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u58 Z2155 58),Z7592,(R u58 Z2155 58),(R u58 Z2155 58)⟩,Z3317,Z5185⟩⟩,⟨⟨⟨Z288,Z5503,Z288,Z288⟩,⟨(R u32 Z1581 32),(R Z6688 u61 61),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2437 112),Z3618⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z5883,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨Z1846,(R (R Z7120 u25 25) u89 89),Z1846,Z1846⟩,Z2763,Z3875⟩,⟨⟨Z1005,(R Z6164 u59 59),Z1005,Z1005⟩,⟨Z1996,(R (R Z7428 u77 77) u85 85),Z1996,Z1996⟩,Z3032,Z5061⟩,⟨⟨(R u96 Z1247 96),Z6432,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2247 48),(R (R (R Z7687 u59 59) u61 61) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3375,Z5236⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5281,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z1424 32),(R (R Z6500 u25 25) u89 89),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R Z2318 u41 41) u61 61),(R (R Z7719 u25 25) u89 89),(R (R Z2318 u41 41) u61 61),(R (R Z2318 u41 41) u61 61)⟩,Z3437⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z5652,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1646 96),(R Z6796 u82 82),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u112 Z2484 112),Z3670⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z6006,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨Z1899,(R (R (R Z7239 u25 25) u74 74) u89 89),Z1899,Z1899⟩,Z2787,Z4773⟩,⟨⟨Z1105,(R (R Z6288 u59 59) u75 75),Z1105,Z1105⟩,⟨Z2028,(R Z7479 u77 77),Z2028,Z2028⟩,Z3158,Z5104⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5357,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z6538,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,(R u48 Z2363 48),Z3491⟩,⟨⟨Z404,Z5764,Z404,Z404⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R (R Z6948 u25 25) u82 82) u89 89),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,(R Z2654 u50 50),Z3764⟩,⟨⟨Z777,(R Z6056 u85 85),Z777,Z777⟩,⟨Z1934,(R (R Z7316 u75 75) u82 82),Z1934,Z1934⟩,Z2833,Z4906⟩,⟨⟨Z1161,(R (R Z6348 u61 61) u77 77),Z1161,Z1161⟩,⟨(R u112 Z2067 112),(R Z7541 u82 82),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3260,Z5145⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5464,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1556 96),Z6608,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2407 48),Z3528⟩,⟨⟨Z531,Z5836,Z531,Z531⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z7042 u25 25) u74 74) u89 89),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,(R u113 Z2719 113),Z3830⟩,⟨⟨(R (R Z959 u17 17) u51 51),(R Z6110 u77 77),(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1970,(R Z7354 u75 75),Z1970,Z1970⟩,Z2891,Z4961⟩,⟨⟨(R u32 Z1212 32),(R Z6384 u82 82),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2188 u74 74) u122 122),(R (R (R Z7633 u25 25) u85 85) u89 89),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,Z3322,Z5197⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5557,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1601 96),(R (R Z6710 u59 59) u61 61),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u48 Z2461 48),Z3635⟩,⟨⟨Z621,Z5954,Z621,Z621⟩,⟨Z1853,(R (R (R Z7126 u25 25) u59 59) u89 89),Z1853,Z1853⟩,Z2770,Z3879⟩,⟨⟨Z1021,(R (R (R Z6189 u25 25) u74 74) u89 89),Z1021,Z1021⟩,⟨Z2004,(R (R (R Z7435 u25 25) u77 77) u89 89),Z2004,Z2004⟩,(R (R Z3047 u115 115) u121 121),Z5065⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z6451 u25 25) u85 85) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2255 48),(R (R Z7692 u25 25) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3385,Z5247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5290,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u96 Z1444 96),(R (R Z6510 u25 25) u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u105 Z2332 105),(R (R (R Z7725 u25 25) u59 59) u89 89),(R u105 Z2332 105),(R u105 Z2332 105)⟩,Z3451⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5720,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1650 96),(R (R Z6830 u25 25) u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),Z3680⟩,⟨⟨Z737,Z6016,Z737,Z737⟩,⟨(R Z1918 u97 97),(R (R (R Z7244 u25 25) u74 74) u89 89),(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z2807,Z4782⟩,⟨⟨Z1137,(R (R (R Z6306 u25 25) u77 77) u89 89),Z1137,Z1137⟩,⟨(R u48 Z2038 48),(R (R (R (R Z7501 u25 25) u82 82) u85 85) u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3192,Z5116⟩⟩,⟨⟨⟨Z158,Z5394,Z158,Z158⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z6556,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,(R u112 Z2377 112),Z3498⟩,⟨⟨Z472,Z5787,Z472,Z472⟩,⟨(R Z1759 u97 97),Z6961,(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2672,Z3810⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6066,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1950,(R Z7326 u75 75),Z1950,Z1950⟩,(R Z2838 u115 115),Z4915⟩,⟨⟨Z1173,(R (R Z6356 u82 82) u85 85),Z1173,Z1173⟩,⟨(R u105 (R u73 Z2113 73) 105),(R Z7573 u85 85),(R u105 (R u73 Z2113 73) 105),(R u105 (R u73 Z2113 73) 105)⟩,(R u48 (R u32 Z3274 32) 48),Z5160⟩⟩,⟨⟨⟨Z258,Z5478,Z258,Z258⟩,⟨Z1570,(R Z6628 u61 61),Z1570,Z1570⟩,(R u112 Z2428 112),Z3540⟩,⟨⟨Z565,Z5862,Z565,Z565⟩,⟨Z1821,(R (R (R Z7071 u25 25) u77 77) u89 89),Z1821,Z1821⟩,Z2748,Z3860⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z6126 u25 25) u89 89),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1976,(R (R (R (R Z7400 u25 25) u77 77) u82 82) u89 89),Z1976,Z1976⟩,(R u58 (R u57 Z2950 57) 58),Z5007⟩,⟨⟨(R u32 Z1221 32),(R (R Z6400 u61 61) u82 82),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u105 Z2217 105),(R (R (R Z7638 u25 25) u85 85) u89 89),(R u105 Z2217 105),(R u105 Z2217 105)⟩,Z3327,Z5213⟩⟩,⟨⟨⟨Z300,Z5581,Z300,Z300⟩,⟨(R u96 Z1605 96),Z6735,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u48 Z2471 48),Z3644⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z5964 u74 74),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1858,(R (R (R (R Z7177 u25 25) u74 74) u75 75) u89 89),Z1858,Z1858⟩,Z2774,Z3885⟩,⟨⟨(R Z1036 u82 82),(R Z6200 u74 74),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z2014,(R (R (R Z7440 u25 25) u77 77) u89 89),Z2014,Z2014⟩,(R Z3077 u59 59),Z5069⟩,⟨⟨(R (R (R (R Z1358 u74 74) u82 82) u89 89) u122 122),(R Z6460 u85 85),(R (R (R (R Z1358 u74 74) u82 82) u89 89) u122 122),(R (R (R (R Z1358 u74 74) u82 82) u89 89) u122 122)⟩,⟨(R u112 Z2269 112),(R (R Z7697 u25 25) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3394,Z5259⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z5304,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u96 Z1452 96),(R (R Z6515 u25 25) u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2349 48),(R (R (R (R Z7732 u25 25) u59 59) u61 61) u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3456⟩,⟨⟨Z377,Z5733,Z377,Z377⟩,⟨(R u96 Z1655 96),(R (R Z6835 u25 25) u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R (R Z2574 u82 82) u122 122),Z3741⟩,⟨⟨Z742,Z6030,Z742,Z742⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z7257 u74 74),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R (R Z2813 u51 51) u53 53),Z4804⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R Z6318 u77 77),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u48 Z2045 48),(R (R (R Z7516 u25 25) u82 82) u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z3210 u122 122),Z5133⟩⟩,⟨⟨⟨Z162,Z5422,Z162,Z162⟩,⟨(R u32 Z1523 32),Z6578,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2387 112),Z3510⟩,⟨⟨(R Z483 u9 9),Z5807,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z6984 u25 25) u89 89),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R Z2676 u115 115),Z3820⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6080,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1956,(R (R (R Z7343 u25 25) u75 75) u89 89),Z1956,Z1956⟩,Z2864,Z4928⟩,⟨⟨(R Z1196 u85 85),(R Z6362 u82 82),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2136,(R (R Z7583 u25 25) u89 89),Z2136,Z2136⟩,(R u112 (R u96 Z3300 96) 112),Z5173⟩⟩,⟨⟨⟨Z267,Z5486,Z267,Z267⟩,⟨(R u32 Z1576 32),(R Z6672 u61 61),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2433 112),Z3614⟩,⟨⟨Z588,Z5871,Z588,Z588⟩,⟨Z1834,Z7102,Z1834,Z1834⟩,(R (R Z2755 u50 50) u53 53),Z3866⟩,⟨⟨Z992,Z6146,Z992,Z992⟩,⟨Z1989,(R (R (R Z7412 u25 25) u77 77) u89 89),Z1989,Z1989⟩,(R u58 Z2958 58),Z5057⟩,⟨⟨(R u96 Z1241 96),Z6412,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u105 Z2227 105),(R Z7644 u85 85),(R u105 Z2227 105),(R u105 Z2227 105)⟩,Z3339,Z5224⟩⟩,⟨⟨⟨Z310,Z5603,Z310,Z310⟩,⟨(R u32 Z1628 32),(R (R (R Z6753 u25 25) u74 74) u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2475 112),Z3654⟩,⟨⟨Z677,(R Z5976 u82 82),Z677,Z677⟩,⟨Z1866,(R (R Z7205 u74 74) u82 82),Z1866,Z1866⟩,Z2778,Z4751⟩,⟨⟨Z1044,(R Z6220 u74 74),Z1044,Z1044⟩,⟨Z2019,(R Z7447 u77 77),Z2019,Z2019⟩,Z3133,Z5075⟩,⟨⟨Z1377,(R Z6474 u85 85),Z1377,Z1377⟩,⟨(R u112 Z2279 112),(R (R (R Z7703 u25 25) u59 59) u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3412,Z5263⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z5272,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1409 u75 75) u89 89),(R (R Z6494 u25 25) u89 89),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2295,(R (R (R Z7710 u25 25) u59 59) u89 89),Z2295,Z2295⟩,Z3427⟩,⟨⟨(R Z326 u5 5),Z5636,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u96 Z1643 96),(R (R (R Z6782 u25 25) u77 77) u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2480 112),Z3663⟩,⟨⟨Z695,Z5994,Z695,Z695⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z7221 u74 74),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z2784,Z4761⟩,⟨⟨Z1095,(R Z6270 u75 75),Z1095,Z1095⟩,⟨Z2025,(R Z7457 u77 77),Z2025,Z2025⟩,(R Z3154 u121 121),Z5095⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5312,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1474,(R (R (R Z6530 u25 25) u61 61) u89 89),Z1474,Z1474⟩,(R u48 Z2360 48),Z3465⟩,⟨⟨Z383,Z5753,Z383,Z383⟩,⟨Z1723,(R Z6907 u74 74),Z1723,Z1723⟩,Z2648,Z3761⟩,⟨⟨(R (R Z773 u75 75) u77 77),(R Z6048 u82 82),(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨Z1930,(R (R Z7302 u75 75) u77 77),Z1930,Z1930⟩,Z2827,Z4868⟩,⟨⟨Z1151,(R Z6335 u77 77),Z1151,Z1151⟩,⟨(R u112 Z2061 112),(R Z7523 u82 82),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3248,Z5142⟩⟩,⟨⟨⟨Z187,Z5441,Z187,Z187⟩,⟨(R u96 Z1547 96),(R Z6598 u61 61),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u48 Z2403 48),Z3521⟩,⟨⟨Z520,Z5816,Z520,Z520⟩,⟨(R (R Z1789 u33 33) u51 51),(R (R (R Z6991 u25 25) u61 61) u89 89),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,(R u113 Z2712 113),Z3826⟩,⟨⟨Z936,(R Z6100 u61 61),Z936,Z936⟩,⟨Z1966,(R (R (R Z7349 u25 25) u75 75) u89 89),Z1966,Z1966⟩,Z2887,Z4946⟩,⟨⟨(R u32 Z1203 32),(R Z6372 u82 82),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u58 Z2156 58),Z7593,(R u58 Z2156 58),(R u58 Z2156 58)⟩,Z3318,Z5186⟩⟩,⟨⟨⟨Z289,Z5504,Z289,Z289⟩,⟨(R u32 Z1582 32),(R Z6696 u59 59),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u48 Z2456 48),Z3619⟩,⟨⟨(R (R Z614 u74 74) u75 75),(R Z5895 u77 77),(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨Z1847,(R (R Z7122 u25 25) u89 89),Z1847,Z1847⟩,Z2764,Z3876⟩,⟨⟨Z1008,(R Z6166 u61 61),Z1008,Z1008⟩,⟨Z1997,(R (R Z7429 u77 77) u85 85),Z1997,Z1997⟩,Z3035,Z5062⟩,⟨⟨Z1324,(R Z6444 u59 59),Z1324,Z1324⟩,⟨(R u48 Z2248 48),(R (R Z7688 u25 25) u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3378,Z5238⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5283,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u32 Z1425 32),(R (R Z6502 u25 25) u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2319 u61 61),(R (R (R Z7721 u25 25) u59 59) u89 89),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3439⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z5658,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1647 96),(R (R Z6807 u25 25) u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u112 Z2485 112),Z3675⟩,⟨⟨(R Z723 u74 74),Z6008,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1900,(R (R (R Z7240 u25 25) u74 74) u89 89),Z1900,Z1900⟩,Z2795,Z4775⟩,⟨⟨Z1114,(R (R Z6290 u61 61) u75 75),Z1114,Z1114⟩,⟨Z2029,(R (R (R Z7490 u25 25) u82 82) u89 89),Z2029,Z2029⟩,(R u58 Z3175 58),Z5106⟩⟩,⟨⟨⟨Z141,Z5368,Z141,Z141⟩,⟨(R (R Z1514 u85 85) u89 89),Z6540,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u48 Z2364 48),Z3493⟩,⟨⟨Z405,Z5765,Z405,Z405⟩,⟨Z1749,(R Z6949 u82 82),Z1749,Z1749⟩,Z2668,Z3794⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6058 u25 25) u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1943,(R (R (R Z7321 u25 25) u75 75) u89 89),Z1943,Z1943⟩,(R Z2834 u115 115),Z4909⟩,⟨⟨Z1162,(R Z6350 u82 82),Z1162,Z1162⟩,⟨(R u112 Z2073 112),(R (R Z7544 u59 59) u82 82),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3261,Z5146⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5473,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1559 96),Z6612,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u48 Z2409 48),Z3531⟩,⟨⟨(R Z533 u9 9),Z5837,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z7055 u75 75),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,(R u113 Z2724 113),Z3831⟩,⟨⟨(R (R Z960 u17 17) u51 51),(R Z6114 u82 82),(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1971,(R (R Z7361 u61 61) u75 75),Z1971,Z1971⟩,Z2892,Z4983⟩,⟨⟨(R u32 Z1215 32),(R Z6388 u82 82),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2189,(R (R (R Z7634 u25 25) u85 85) u89 89),Z2189,Z2189⟩,Z3323,Z5202⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5562,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1602 96),(R (R Z6712 u59 59) u61 61),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u48 Z2462 48),Z3639⟩,⟨⟨Z622,Z5958,Z622,Z622⟩,⟨Z1854,(R (R (R Z7127 u25 25) u61 61) u89 89),Z1854,Z1854⟩,Z2771,Z3880⟩,⟨⟨Z1023,(R (R (R Z6190 u25 25) u74 74) u89 89),Z1023,Z1023⟩,⟨Z2007,(R (R (R Z7436 u25 25) u77 77) u89 89),Z2007,Z2007⟩,(R (R Z3049 u115 115) u121 121),Z5066⟩,⟨⟨(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z6452 u25 25) u85 85) u89 89),(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122)⟩,⟨(R u48 Z2259 48),(R (R Z7693 u25 25) u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3386,Z5249⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5293,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u96 Z1445 96),(R (R Z6512 u25 25) u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u105 Z2333 105),(R (R (R Z7726 u25 25) u61 61) u89 89),(R u105 Z2333 105),(R u105 Z2333 105)⟩,Z3452⟩,⟨⟨Z353,Z5721,Z353,Z353⟩,⟨(R u96 Z1651 96),(R (R Z6831 u25 25) u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u113 Z2549 113),Z3684⟩,⟨⟨Z738,(R Z6024 u59 59),Z738,Z738⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R (R (R Z7246 u25 25) u59 59) u74 74) u89 89),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R (R Z2808 u51 51) u53 53),Z4799⟩,⟨⟨Z1141,(R (R (R Z6308 u25 25) u77 77) u89 89),Z1141,Z1141⟩,⟨(R u48 Z2039 48),(R (R (R Z7512 u25 25) u82 82) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3194,Z5122⟩⟩,⟨⟨⟨Z159,Z5412,Z159,Z159⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R Z6564 u59 59),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,(R u112 Z2378 112),Z3500⟩,⟨⟨Z475,Z5788,Z475,Z475⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R (R Z6971 u25 25) u85 85) u89 89),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,Z2673,Z3813⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6068,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1951,(R Z7327 u75 75),Z1951,Z1951⟩,(R Z2839 u115 115),Z4916⟩,⟨⟨Z1180,(R (R (R Z6357 u25 25) u82 82) u89 89),Z1180,Z1180⟩,⟨(R u105 (R u73 Z2116 73) 105),(R (R Z7578 u25 25) u89 89),(R u105 (R u73 Z2116 73) 105),(R u105 (R u73 Z2116 73) 105)⟩,(R u48 (R u32 Z3280 32) 48),Z5161⟩⟩,⟨⟨⟨Z261,Z5479,Z261,Z261⟩,⟨(R u32 Z1573 32),Z6656,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2429 112),Z3572⟩,⟨⟨Z567,Z5864,Z567,Z567⟩,⟨Z1822,(R (R (R Z7084 u25 25) u82 82) u89 89),Z1822,Z1822⟩,Z2749,Z3861⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R Z6127 u25 25) u89 89),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1977,(R (R Z7402 u77 77) u82 82),Z1977,Z1977⟩,(R u58 (R u57 Z2952 57) 58),Z5025⟩,⟨⟨(R u96 Z1229 96),(R Z6402 u85 85),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u105 Z2218 105),(R (R (R Z7639 u25 25) u85 85) u89 89),(R u105 Z2218 105),(R u105 Z2218 105)⟩,Z3328,Z5214⟩⟩,⟨⟨⟨Z305,Z5582,Z305,Z305⟩,⟨(R u96 Z1606 96),(R (R Z6737 u25 25) u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2472 112),Z3645⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R Z5966 u75 75),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1859,(R (R (R (R Z7191 u25 25) u74 74) u77 77) u89 89),Z1859,Z1859⟩,Z2775,Z3886⟩,⟨⟨(R Z1037 u82 82),(R Z6202 u74 74),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z2015,(R (R (R (R Z7442 u25 25) u59 59) u77 77) u89 89),Z2015,Z2015⟩,Z3087,Z5070⟩,⟨⟨(R (R (R Z1359 u74 74) u82 82) u122 122),(R Z6462 u85 85),(R (R (R Z1359 u74 74) u82 82) u122 122),(R (R (R Z1359 u74 74) u82 82) u122 122)⟩,⟨(R u112 Z2273 112),(R (R Z7699 u25 25) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3395,Z5260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z5305,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u96 Z1456 96),(R (R Z6516 u25 25) u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2350 48),Z7744,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3458⟩,⟨⟨Z378,Z5743,Z378,Z378⟩,⟨(R u96 Z1656 96),(R (R (R Z6837 u25 25) u59 59) u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2628,Z3756⟩,⟨⟨Z748,(R Z6034 u74 74),Z748,Z748⟩,⟨Z1924,(R (R (R (R Z7296 u25 25) u75 75) u77 77) u89 89),Z1924,Z1924⟩,Z2817,Z4805⟩,⟨⟨(R Z1145 u85 85),(R Z6326 u77 77),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u48 Z2047 48),(R (R (R Z7517 u25 25) u82 82) u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3211,Z5138⟩⟩,⟨⟨⟨Z163,Z5423,Z163,Z163⟩,⟨(R u32 Z1531 32),Z6580,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2388 112),Z3514⟩,⟨⟨(R Z484 u9 9),Z5809,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1765,(R (R Z6986 u25 25) u89 89),Z1765,Z1765⟩,(R Z2677 u115 115),Z3821⟩,⟨⟨Z894,Z6084,Z894,Z894⟩,⟨Z1957,(R (R (R Z7344 u25 25) u75 75) u89 89),Z1957,Z1957⟩,Z2865,Z4932⟩,⟨⟨(R Z1197 u85 85),(R Z6364 u82 82),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u58 Z2150 58),(R (R Z7584 u25 25) u89 89),(R u58 Z2150 58),(R u58 Z2150 58)⟩,(R u112 (R u96 Z3306 96) 112),Z5178⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5487,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u32 Z1578 32),Z6676,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2434 112),Z3615⟩,⟨⟨Z590,Z5872,Z590,Z590⟩,⟨Z1843,(R (R (R Z7107 u25 25) u85 85) u89 89),Z1843,Z1843⟩,(R (R Z2756 u50 50) u53 53),Z3868⟩,⟨⟨Z993,Z6148,Z993,Z993⟩,⟨Z1990,(R (R (R (R Z7423 u25 25) u77 77) u85 85) u89 89),Z1990,Z1990⟩,(R u58 Z2959 58),Z5058⟩,⟨⟨(R u96 Z1242 96),Z6420,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u105 Z2229 105),(R (R Z7651 u61 61) u85 85),(R u105 Z2229 105),(R u105 Z2229 105)⟩,Z3351,Z5230⟩⟩,⟨⟨⟨Z319,Z5621,Z319,Z319⟩,⟨(R u32 Z1629 32),(R Z6754 u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2476 112),Z3656⟩,⟨⟨Z678,Z5978,Z678,Z678⟩,⟨Z1869,(R (R Z7207 u74 74) u82 82),Z1869,Z1869⟩,Z2779,Z4753⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R (R Z6226 u59 59) u74 74),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z2020,(R Z7448 u77 77),Z2020,Z2020⟩,Z3145,Z5077⟩,⟨⟨(R (R Z1383 u25 25) u59 59),(R Z6476 u85 85),(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,⟨(R u112 Z2281 112),(R (R (R Z7704 u25 25) u61 61) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3417,Z5264⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z5277,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u32 Z1418 32),(R (R Z6496 u25 25) u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2304,(R (R (R Z7711 u25 25) u61 61) u89 89),Z2304,Z2304⟩,Z3433⟩,⟨⟨Z335,Z5645,Z335,Z335⟩,⟨(R u96 Z1644 96),(R Z6788 u77 77),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2482 112),Z3665⟩,⟨⟨Z697,Z5996,Z697,Z697⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R (R Z7227 u25 25) u74 74) u85 85) u89 89),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z2785,Z4763⟩,⟨⟨Z1101,(R Z6272 u75 75),Z1101,Z1101⟩,⟨Z2026,(R Z7474 u77 77),Z2026,Z2026⟩,(R Z3156 u121 121),Z5097⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5345,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1480,(R (R (R Z6532 u25 25) u61 61) u89 89),Z1480,Z1480⟩,(R u48 Z2361 48),Z3488⟩,⟨⟨Z392,Z5757,Z392,Z392⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R (R Z6921 u25 25) u75 75) u89 89),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,(R (R Z2649 u50 50) u51 51),Z3762⟩,⟨⟨(R Z774 u77 77),Z6050,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1931,(R (R (R (R Z7309 u25 25) u75 75) u82 82) u89 89),Z1931,Z1931⟩,Z2828,Z4903⟩,⟨⟨Z1152,(R (R Z6342 u59 59) u77 77),Z1152,Z1152⟩,⟨(R u112 Z2064 112),(R Z7526 u82 82),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3249,Z5143⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5455,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1548 96),(R Z6600 u61 61),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u48 Z2404 48),Z3524⟩,⟨⟨Z522,Z5832,Z522,Z522⟩,⟨(R (R Z1791 u33 33) u51 51),Z6993,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,(R u113 Z2713 113),Z3827⟩,⟨⟨Z942,(R Z6102 u74 74),Z942,Z942⟩,⟨Z1968,(R (R (R (R Z7351 u25 25) u59 59) u75 75) u89 89),Z1968,Z1968⟩,Z2888,Z4955⟩,⟨⟨(R u32 Z1206 32),(R Z6378 u82 82),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u105 Z2164 105),(R Z7610 u59 59),(R u105 Z2164 105),(R u105 Z2164 105)⟩,Z3319,Z5192⟩⟩,⟨⟨⟨Z293,Z5513,Z293,Z293⟩,⟨(R u96 Z1599 96),(R Z6698 u61 61),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u48 Z2457 48),Z3620⟩,⟨⟨(R Z616 u75 75),Z5938,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨Z1848,(R (R Z7123 u25 25) u89 89),Z1848,Z1848⟩,Z2768,Z3877⟩,⟨⟨Z1014,(R (R Z6172 u74 74) u75 75),Z1014,Z1014⟩,⟨Z1999,(R (R Z7430 u77 77) u85 85),Z1999,Z1999⟩,Z3044,Z5063⟩,⟨⟨(R u58 Z1325 58),(R Z6446 u61 61),(R u58 Z1325 58),(R u58 Z1325 58)⟩,⟨(R u48 Z2249 48),(R (R Z7689 u25 25) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3380,Z5242⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5287,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1430 32),(R (R Z6504 u25 25) u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u105 Z2326 105),(R (R (R Z7722 u25 25) u61 61) u89 89),(R u105 Z2326 105),(R u105 Z2326 105)⟩,Z3445⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z5707,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1648 96),(R (R (R Z6818 u25 25) u85 85) u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 Z2487 112),Z3677⟩,⟨⟨Z735,Z6012,Z735,Z735⟩,⟨Z1905,(R (R (R Z7242 u25 25) u74 74) u89 89),Z1905,Z1905⟩,Z2796,Z4779⟩,⟨⟨Z1119,(R (R Z6294 u77 77) u82 82),Z1119,Z1119⟩,⟨(R u48 Z2032 48),(R Z7491 u82 82),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u58 Z3176 58),Z5107⟩⟩,⟨⟨⟨Z146,Z5374,Z146,Z146⟩,⟨(R (R Z1515 u77 77) u89 89),Z6548,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,(R u112 Z2375 112),Z3495⟩,⟨⟨Z470,Z5766,Z470,Z470⟩,⟨Z1750,(R Z6951 u82 82),Z1750,Z1750⟩,Z2670,Z3799⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6062,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1946,(R Z7322 u75 75),Z1946,Z1946⟩,(R Z2835 u115 115),Z4910⟩,⟨⟨Z1164,(R Z6352 u82 82),Z1164,Z1164⟩,⟨(R u112 Z2074 112),(R (R (R Z7567 u25 25) u85 85) u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3262,Z5147⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5476,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1560 96),Z6616,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u48 Z2410 48),Z3533⟩,⟨⟨(R Z534 u9 9),Z5847,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z7057 u25 25) u75 75) u89 89),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,(R Z2731 u85 85),Z3832⟩,⟨⟨(R (R Z962 u17 17) u51 51),(R Z6116 u82 82),(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1972,(R Z7372 u75 75),Z1972,Z1972⟩,(R u58 (R u57 Z2947 57) 58),Z4989⟩,⟨⟨(R u32 Z1218 32),(R (R Z6394 u59 59) u82 82),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2198,(R (R (R Z7635 u25 25) u85 85) u89 89),Z2198,Z2198⟩,Z3325,Z5203⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5563,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1603 96),(R (R Z6720 u25 25) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u48 Z2466 48),Z3641⟩,⟨⟨Z628,Z5960,Z628,Z628⟩,⟨Z1856,Z7129,Z1856,Z1856⟩,Z2772,Z3881⟩,⟨⟨Z1024,(R (R (R Z6191 u25 25) u74 74) u89 89),Z1024,Z1024⟩,⟨Z2009,(R (R (R Z7438 u25 25) u77 77) u89 89),Z2009,Z2009⟩,(R (R Z3051 u115 115) u121 121),Z5067⟩,⟨⟨(R (R (R Z1356 u74 74) u89 89) u122 122),(R Z6456 u85 85),(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨(R u48 Z2260 48),(R (R (R Z7695 u25 25) u59 59) u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3388,Z5253⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5298,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1446 96),(R (R Z6513 u25 25) u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u105 Z2338 105),(R (R (R Z7728 u25 25) u59 59) u89 89),(R u105 Z2338 105),(R u105 Z2338 105)⟩,Z3454⟩,⟨⟨Z354,Z5723,Z354,Z354⟩,⟨(R u96 Z1653 96),(R (R Z6833 u25 25) u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u113 Z2551 113),Z3733⟩,⟨⟨Z739,(R Z6026 u61 61),Z739,Z739⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R (R (R Z7247 u25 25) u61 61) u74 74) u89 89),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R (R Z2810 u51 51) u53 53),Z4800⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z6313 u77 77),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u48 Z2041 48),(R (R (R Z7513 u25 25) u82 82) u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z3207 u122 122),Z5127⟩⟩,⟨⟨⟨Z160,Z5413,Z160,Z160⟩,⟨(R u32 Z1521 32),(R Z6566 u61 61),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2385 112),Z3501⟩,⟨⟨Z478,Z5792,Z478,Z478⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z6982 u25 25) u89 89),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,Z2674,Z3817⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6070,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1954,(R (R Z7331 u61 61) u75 75),Z1954,Z1954⟩,Z2840,Z4921⟩,⟨⟨Z1191,(R (R (R Z6358 u25 25) u82 82) u89 89),Z1191,Z1191⟩,⟨(R u105 (R u73 Z2122 73) 105),(R (R Z7579 u25 25) u89 89),(R u105 (R u73 Z2122 73) 105),(R u105 (R u73 Z2122 73) 105)⟩,(R u48 (R u32 Z3283 32) 48),Z5163⟩⟩,⟨⟨⟨Z262,Z5484,Z262,Z262⟩,⟨(R u32 Z1574 32),Z6660,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2431 112),Z3589⟩,⟨⟨Z580,Z5868,Z580,Z580⟩,⟨Z1824,(R (R Z7096 u25 25) u89 89),Z1824,Z1824⟩,Z2750,Z3862⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6138,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1978,(R (R Z7406 u77 77) u82 82),Z1978,Z1978⟩,(R u58 (R u57 Z2953 57) 58),Z5038⟩,⟨⟨(R u96 Z1232 96),(R Z6404 u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2223,(R (R (R (R Z7641 u25 25) u59 59) u85 85) u89 89),Z2223,Z2223⟩,Z3335,Z5217⟩⟩,⟨⟨⟨Z308,Z5585,Z308,Z308⟩,⟨(R u96 Z1608 96),Z6738,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2473 112),Z3649⟩,⟨⟨Z671,(R Z5970 u77 77),Z671,Z671⟩,⟨Z1860,(R (R Z7202 u74 74) u82 82),Z1860,Z1860⟩,Z2776,Z4736⟩,⟨⟨Z1040,(R Z6210 u74 74),Z1040,Z1040⟩,⟨Z2016,(R (R (R (R Z7443 u25 25) u61 61) u77 77) u89 89),Z2016,Z2016⟩,(R Z3101 u122 122),Z5071⟩,⟨⟨Z1360,(R Z6464 u85 85),Z1360,Z1360⟩,⟨(R u112 Z2274 112),(R (R Z7700 u25 25) u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3397,Z5261⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z5306,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u96 Z1457 96),(R (R Z6518 u25 25) u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2351 48),Z7808,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3460⟩,⟨⟨Z379,Z5744,Z379,Z379⟩,⟨(R u96 Z1657 96),(R (R (R Z6838 u25 25) u61 61) u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2645,Z3758⟩,⟨⟨Z749,(R Z6036 u74 74),Z749,Z749⟩,⟨Z1925,(R (R Z7297 u75 75) u77 77),Z1925,Z1925⟩,Z2821,Z4808⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R Z6330 u77 77),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u48 Z2048 48),(R (R (R Z7518 u25 25) u82 82) u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R Z3232 u59 59) u61 61),Z5139⟩⟩,⟨⟨⟨Z164,Z5427,Z164,Z164⟩,⟨(R u32 Z1533 32),Z6584,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2389 112),Z3515⟩,⟨⟨Z517,Z5811,Z517,Z517⟩,⟨Z1772,(R (R Z6987 u25 25) u89 89),Z1772,Z1772⟩,(R Z2678 u115 115),Z3823⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z6088,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1959,(R (R (R Z7345 u25 25) u75 75) u89 89),Z1959,Z1959⟩,Z2866,Z4933⟩,⟨⟨(R Z1198 u85 85),(R Z6366 u82 82),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u58 Z2152 58),(R (R (R Z7586 u25 25) u59 59) u89 89),(R u58 Z2152 58),(R u58 Z2152 58)⟩,(R u112 (R u96 Z3309 96) 112),Z5183⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5499,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u32 Z1579 32),(R Z6684 u59 59),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2435 112),Z3616⟩,⟨⟨Z591,Z5875,Z591,Z591⟩,⟨Z1844,(R (R Z7118 u25 25) u89 89),Z1844,Z1844⟩,(R (R Z2757 u50 50) u53 53),Z3873⟩,⟨⟨Z999,Z6152,Z999,Z999⟩,⟨Z1992,(R (R Z7424 u77 77) u85 85),Z1992,Z1992⟩,(R u58 Z2962 58),Z5059⟩,⟨⟨(R u96 Z1244 96),Z6426,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2232,(R Z7662 u85 85),Z2232,Z2232⟩,Z3352,Z5231⟩⟩,⟨⟨⟨Z320,Z5623,Z320,Z320⟩,⟨(R u32 Z1632 32),(R (R Z6765 u75 75) u82 82),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u112 Z2477 112),Z3658⟩,⟨⟨Z679,(R Z5982 u85 85),Z679,Z679⟩,⟨Z1870,(R (R (R Z7214 u61 61) u74 74) u82 82),Z1870,Z1870⟩,Z2780,Z4754⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R Z6232 u61 61) u74 74),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z2021,(R Z7449 u77 77),Z2021,Z2021⟩,Z3146,Z5083⟩,⟨⟨Z1395,(R Z6480 u85 85),Z1395,Z1395⟩,⟨(R u112 Z2285 112),(R (R Z7706 u25 25) u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3418,Z5265⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22456 ok22456)
