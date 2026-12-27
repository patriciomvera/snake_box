import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s11103 : Store4 := (node (node (node (node (node (lf 286725) (lf 139101174472861) (lf 3342663) (lf 286725)) (node (lf 10805780629) (lf 14967070875) (lf 9298023803242437673012) (lf 10805780629)) (node (lf 8412526040113757855906) (lf 9372026984762366017710) (lf 140746078945292) (lf 8412526040113757855906)) (node (lf 105015105904783) (lf 115457138711704186634616894) (lf 105015105904783) (lf 105015105904783))) (node (node (lf 1351813) (lf 141300197744817) (lf 3187075) (lf 1351813)) (node (lf 51129505521685) (lf 70925010329681) (lf 12013240332) (lf 51129505521685)) (node (lf 828759099802173604) (lf 62129454063665) (lf 792723699739787300) (lf 828759099802173604)) (node (lf 1482805) (lf 70926621089889) (lf 1482805) (lf 1482805))) (node (node (lf 96216999387271) (lf 128657491869834) (lf 1117015862554853472) (lf 96216999387271)) (node (lf 88521357615247) (lf 16443613413) (lf 78071499702284) (lf 88521357615247)) (node (lf 24741897609229) (lf 16980549845) (lf 130849266335814) (lf 24741897609229)) (node (lf 1564839) (lf 3211529) (lf 1564839) (lf 1564839))) (node (node (lf 14161240211) (lf 1745107) (lf 9297933724652820332584) (lf 14161240211)) (node (lf 8265006124671624741008) (lf 15906726059) (lf 93464662720524) (lf 8265006124671624741008)) (node (lf 130304812916909) (lf 16980599019) (lf 130304812916909) (lf 130304812916909)) (node (lf 9224227824150620029082) (lf 3277089) (lf 9224227824150620029082) (lf 9224227824150620029082)))) (node (node (node (lf 1106053) (lf 4228341791) (lf 3195229) (lf 1106053)) (node (lf 1270046982634954770) (lf 68725718556701) (lf 9371954901322555981888) (lf 1270046982634954770)) (node (lf 8412526040113757855876) (lf 9372022478413690945710) (lf 130849266434060) (lf 8412526040113757855876)) (node (lf 1450033) (lf 140204578824415) (lf 1450033) (lf 1450033))) (node (node (lf 10134610055) (lf 141300197728417) (lf 3383707) (lf 10134610055)) (node (lf 51131384569869) (lf 15101321377) (lf 12013240400) (lf 51131384569869)) (node (lf 101166882300068) (lf 141303419363505) (lf 90166933553188) (lf 101166882300068)) (node (lf 103916265447589) (lf 141304359002361) (lf 103916265447589) (lf 103916265447589))) (node (node (lf 7600842263877932630150) (lf 893021) (lf 6198817663272125448220) (lf 7600842263877932630150)) (node (lf 122606352326799) (lf 1892455) (lf 84667764260876) (lf 122606352326799)) (node (lf 26941055082509) (lf 991351) (lf 130849266434128) (lf 26941055082509)) (node (lf 12416622761) (lf 3244301) (lf 12416622761) (lf 12416622761))) (node (node (lf 83418980732527781374738436) (lf 1761367) (lf 8855446054063609479208) (lf 83418980732527781374738436)) (node (lf 2885984291) (lf 139104396091621) (lf 999895880608120844) (lf 2885984291)) (node (lf 1062952877965025450) (lf 17114816731) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 35738222026805) (lf 3178801) (lf 35738222026805) (lf 35738222026805)))) (node (node (node (lf 729663413244969092) (lf 12819325087) (lf 3514795) (lf 729663413244969092)) (node (lf 1286173) (lf 69825498701855) (lf 9150666047623862812768) (lf 1286173)) (node (lf 15503515811) (lf 62129856913457) (lf 693635711844433940) (lf 15503515811)) (node (lf 8855301943827497320592) (lf 2105473) (lf 8855301943827497320592) (lf 8855301943827497320592))) (node (node (lf 9740061028098481635332) (lf 1876181) (lf 810740301567524904) (lf 9740061028098481635332)) (node (lf 1302559) (lf 15504007331) (lf 5368807432) (lf 1302559)) (node (lf 8633913990596238000266) (lf 140753663525040) (lf 96764003221552) (lf 8633913990596238000266)) (node (lf 9002839869819446395028) (lf 9482761497348356702400) (lf 9002839869819446395028) (lf 9002839869819446395028))) (node (node (lf 11812348046) (lf 14966972559) (lf 7895963154052764991516) (lf 11812348046)) (node (lf 1318945) (lf 135255904018598) (lf 765702099425329164) (lf 1318945)) (node (lf 33538124849165) (lf 2023655) (lf 140746079141968) (lf 33538124849165)) (node (lf 16711622825) (lf 3260687) (lf 16711622825) (lf 16711622825))) (node (node (lf 7822230218758660702340) (lf 1843413) (lf 6862999537914772619308) (lf 7822230218758660702340)) (node (lf 88253503491431971867082756) (lf 1135039063399415980) (lf 103360267517964) (lf 88253503491431971867082756)) (node (lf 26941189349391) (lf 141304224768189) (lf 26941189349391) (lf 26941189349391)) (node (lf 68723570860085) (lf 3359031) (lf 68723570860085) (lf 68723570860085)))) (node (node (node (lf 2483101701) (lf 17114325151) (lf 3391859) (lf 2483101701)) (node (lf 51129237069845) (lf 9371954918370892693662) (lf 5369126924) (lf 51129237069845)) (node (lf 57727112224777) (lf 62129722695729) (lf 87967104892960) (lf 57727112224777)) (node (lf 1482931) (lf 70927023808577) (lf 1482931) (lf 1482931))) (node (node (lf 1206988891270258692) (lf 179227241013254) (lf 1035920282936459304) (lf 1206988891270258692)) (node (lf 52228882882575) (lf 64328477483045) (lf 6174670856) (lf 52228882882575)) (node (lf 33538393350187) (lf 9224480056518695862450) (lf 1071953475720249392) (lf 33538393350187)) (node (lf 1564857) (lf 3293443) (lf 1564857) (lf 1564857))) (node (node (lf 1812111379) (lf 981902380739747986) (lf 6641602578033813061672) (lf 1812111379)) (node (lf 106113677861009) (lf 13282160193960349040680) (lf 90166933094412) (lf 106113677861009)) (node (lf 103915460059301) (lf 1153058410315284664) (lf 103915460059301) (lf 103915460059301)) (node (lf 105016045559979) (lf 3244315) (lf 105016045559979) (lf 105016045559979))) (node (node (lf 10671546503) (lf 2039961) (lf 9297996777246626889772) (lf 10671546503)) (node (lf 88255274414894044227608580) (lf 1648386740367253606) (lf 122052099571724) (lf 88255274414894044227608580)) (node (lf 97318524477583) (lf 1153060609606975676) (lf 97318524477583) (lf 97318524477583)) (node (lf 68723839311917) (lf 3162439) (lf 68723839311917) (lf 68723839311917))))) (node (node (node (node (lf 286727) (lf 139100905971869) (lf 3178833) (lf 286727)) (node (lf 12416458905) (lf 14698569883) (lf 9298023806540972556346) (lf 12416458905)) (node (lf 8412490009117514285188) (lf 8855513644349823500462) (lf 122052099670028) (lf 8412490009117514285188)) (node (lf 131403384971407) (lf 141304358985951) (lf 131403384971407) (lf 131403384971407))) (node (node (lf 1006706695) (lf 141300197744801) (lf 3219847) (lf 1006706695)) (node (lf 33537050976269) (lf 53332689952801) (lf 16576643084) (lf 33537050976269)) (node (lf 96768366002340) (lf 70926083956785) (lf 8707655926492527198244) (lf 96768366002340)) (node (lf 33538930286629) (lf 70926621089857) (lf 33538930286629) (lf 33538930286629))) (node (node (lf 96217938927759) (lf 761937) (lf 8486258962213521129496) (lf 96217938927759)) (node (lf 122606352326811) (lf 134706081079461) (lf 693635708220506124) (lf 122606352326811)) (node (lf 59926403964965) (lf 16980549813) (lf 122052099670096) (lf 59926403964965)) (node (lf 1368215) (lf 3227913) (lf 1368215) (lf 1368215))) (node (node (lf 29139004465171) (lf 14295916693) (lf 8855247895680004816936) (lf 29139004465171)) (node (lf 8265006124671490523280) (lf 16040943787) (lf 1062942977795899404) (lf 8265006124671490523280)) (node (lf 130304812884133) (lf 16980599003) (lf 130304812884133) (lf 130304812884133)) (node (lf 9224218816401005428890) (lf 3195173) (lf 9224218816401005428890) (lf 9224218816401005428890)))) (node (node (node (lf 1335429) (lf 8523341883) (lf 3318163) (lf 1335429)) (node (lf 120409073901723) (lf 12839492374438441811996) (lf 9150666030031676768320) (lf 120409073901723)) (node (lf 11745435815) (lf 1974385) (lf 140746079043596) (lf 11745435815)) (node (lf 11216124826914795126824) (lf 9445881521099734106302) (lf 11216124826914795126824) (lf 11216124826914795126824))) (node (node (lf 11208351879) (lf 106115288670369) (lf 92368641548328) (lf 11208351879)) (node (lf 88521223397525) (lf 141302345490593) (lf 7986708560) (lf 88521223397525)) (node (lf 1342104577746755618) (lf 141303419347121) (lf 8707655929791062081578) (lf 1342104577746755618)) (node (lf 134702859460773) (lf 141304358969585) (lf 134702859460773) (lf 134702859460773))) (node (node (lf 7600842271574581174410) (lf 761869) (lf 6346436651858344083484) (lf 7600842271574581174410)) (node (lf 122606218076303) (lf 61029942616135) (lf 84668569567244) (lf 122606218076303)) (node (lf 59926672416805) (lf 1040503) (lf 140746079043664) (lf 59926672416805)) (node (lf 16711622837) (lf 3162383) (lf 16711622837) (lf 16711622837))) (node (node (lf 83418980840616371454885892) (lf 14967038163) (lf 9150666016837537234984) (lf 83418980840616371454885892)) (node (lf 11476967587) (lf 132507057823917) (lf 1062946276330831884) (lf 11476967587)) (node (lf 1433647) (lf 17114816699) (lf 1433647) (lf 1433647)) (node (lf 35738222026797) (lf 3211569) (lf 35738222026797) (lf 35738222026797)))) (node (node (node (lf 1089541) (lf 17114325179) (lf 3309929) (lf 1089541)) (node (lf 18143888236565) (lf 8265145767599913156766) (lf 9372026976508780085344) (lf 18143888236565)) (node (lf 15503581351) (lf 70926084202577) (lf 81370035126292) (lf 15503581351)) (node (lf 8855301943827497287824) (lf 70927023841377) (lf 8855301943827497287824) (lf 8855301943827497287824))) (node (node (lf 1171595) (lf 1876101) (lf 954855489643642920) (lf 1171595)) (node (lf 18144022454287) (lf 1053968771944571042) (lf 6174113800) (lf 18144022454287)) (node (lf 8633913991695749628042) (lf 958547) (lf 1062946276331094064) (lf 8633913991695749628042)) (node (lf 9002857884217955877012) (lf 3162371) (lf 9002857884217955877012) (lf 9002857884217955877012))) (node (node (lf 11812470929) (lf 16040714383) (lf 8264898035527627112476) (lf 11812470929)) (node (lf 10625756950164884652056) (lf 62129454243941) (lf 792723697592205324) (lf 10625756950164884652056)) (node (lf 59926403915789) (lf 2023639) (lf 1153051255569743952) (lf 59926403915789)) (node (lf 1531963) (lf 3326223) (lf 1531963) (lf 1531963))) (node (node (lf 2080579607) (lf 2040021) (lf 7084360466799689891884) (lf 2080579607)) (node (lf 88255274414894044227608610) (lf 1135037413930598572) (lf 5369282572) (lf 88255274414894044227608610)) (node (lf 61026049810447) (lf 141304224719037) (lf 61026049810447) (lf 61026049810447)) (node (lf 68723570860077) (lf 3408183) (lf 68723570860077) (lf 68723570860077)))) (node (node (node (lf 2483134469) (lf 1581121) (lf 3252619) (lf 2483134469)) (node (lf 33537051025421) (lf 1843297) (lf 12013142028) (lf 33537051025421)) (node (lf 57727649128457) (lf 70926084186161) (lf 6494019616045590200356) (lf 57727649128457)) (node (lf 1532083) (lf 70927023743073) (lf 1532083) (lf 1532083))) (node (node (lf 1171471) (lf 1794255) (lf 1080956279210246184) (lf 1171471)) (node (lf 52231030431759) (lf 15906676963) (lf 6979977224) (lf 52231030431759)) (node (lf 26941055131661) (lf 8121131061) (lf 103360267681852) (lf 26941055131661)) (node (lf 1515687) (lf 3318163) (lf 1515687) (lf 1515687))) (node (node (lf 5570207763) (lf 1744981) (lf 7822194198753371848744) (lf 5570207763)) (node (lf 8264866511433774596240) (lf 16040960235) (lf 1062939679260966924) (lf 8264866511433774596240)) (node (lf 130303739125925) (lf 8523849851) (lf 130303739125925) (lf 130303739125925)) (node (lf 103916399583387) (lf 3277083) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 1253401) (lf 1117015867253227672) (lf 9298023798844391161900) (lf 1253401)) (node (lf 125905692598437) (lf 1648379043718676526) (lf 6979977228) (lf 125905692598437)) (node (lf 105015240155279) (lf 1139548161054703804) (lf 105015240155279) (lf 105015240155279)) (node (lf 68723570810925) (lf 3211591) (lf 68723570810925) (lf 68723570810925))))) (node (node (node (node (lf 286739) (lf 9298023808194401697964) (lf 3244369) (lf 286739)) (node (lf 32437673631771) (lf 16846119067) (lf 8855446067257749012544) (lf 32437673631771)) (node (lf 8412526037914533249156) (lf 9372026984762365821102) (lf 6980075532) (lf 8412526037914533249156)) (node (lf 131404458745999) (lf 141304358887647) (lf 131404458745999) (lf 131404458745999))) (node (node (lf 4764803079) (lf 106115557171361) (lf 3416479) (lf 4764803079)) (node (lf 51129237020685) (lf 70925010214945) (lf 135800692539428) (lf 51129237020685)) (node (lf 101166412513444) (lf 141303419363565) (lf 90166128148516) (lf 101166412513444)) (node (lf 31339638464533) (lf 70926620958785) (lf 31339638464533) (lf 31339638464533))) (node (node (lf 6420178585566483398790) (lf 893009) (lf 8855193843688383250456) (lf 6420178585566483398790)) (node (lf 88521357582479) (lf 15906676901) (lf 81369229328396) (lf 88521357582479)) (node (lf 59926403964941) (lf 16443547829) (lf 6980075600) (lf 59926403964941)) (node (lf 9076653869361316282518) (lf 3293449) (lf 9076653869361316282518) (lf 9076653869361316282518))) (node (node (lf 46732801122323) (lf 2007253) (lf 8855274917277769089064) (lf 46732801122323)) (node (lf 1335331) (lf 15772442795) (lf 96762392346636) (lf 1335331)) (node (lf 846773498580123812) (lf 16980598971) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 9224227823600260169882) (lf 3309861) (lf 9224227823600260169882) (lf 9224227823600260169882)))) (node (node (node (lf 1335431) (lf 8523341855) (lf 3375457) (lf 1335431)) (node (lf 8043492070650799079562) (lf 1826911) (lf 9372026958916594040896) (lf 8043492070650799079562)) (node (lf 15503532199) (lf 70926084202601) (lf 1153051255569743884) (lf 15503532199)) (node (lf 11216124835161333661736) (lf 9445881521099733975230) (lf 11216124835161333661736) (lf 11216124835161333661736))) (node (node (lf 1188963496369373188) (lf 141300197695649) (lf 756688309945958424) (lf 1188963496369373188)) (node (lf 103914654638235) (lf 17248821409) (lf 16576643152) (lf 103914654638235)) (node (lf 8633859947400709554314) (lf 132507124990128) (lf 93464663031850) (lf 8633859947400709554314)) (node (lf 9002857885867424759972) (lf 9482770506746634698944) (lf 9002857885867424759972) (lf 9002857885867424759972))) (node (node (lf 7600842271574514024582) (lf 892941) (lf 6862945485923151052828) (lf 7600842271574514024582)) (node (lf 122608365592719) (lf 131407143526567) (lf 87966299193356) (lf 122608365592719)) (node (lf 33538393350157) (lf 2040055) (lf 129749620686928) (lf 33538393350157)) (node (lf 12953526441) (lf 3211535) (lf 12953526441) (lf 12953526441))) (node (node (lf 117110136348821) (lf 14967038103) (lf 9298239969427482083368) (lf 117110136348821)) (node (lf 15235063971) (lf 1135039063399416036) (lf 1153018270220419084) (lf 15235063971)) (node (lf 26941189349415) (lf 16846119099) (lf 26941189349415) (lf 26941189349415)) (node (lf 68723839311931) (lf 3244337) (lf 68723839311931) (lf 68723839311931)))) (node (node (node (lf 872488965) (lf 12819226783) (lf 3285391) (lf 872488965)) (node (lf 51129505521691) (lf 9371954918371161194654) (lf 9372063005305799114848) (lf 51129505521691)) (node (lf 26940786647049) (lf 70926084202545) (lf 84668570009626) (lf 26940786647049)) (node (lf 8855301943827363070096) (lf 70927023808625) (lf 8855301943827363070096) (lf 8855301943827363070096))) (node (node (lf 1269899) (lf 15302557828) (lf 1008898685172187176) (lf 1269899)) (node (lf 52229017165839) (lf 1876069) (lf 90165322481672) (lf 52229017165839)) (node (lf 1417261) (lf 111830139851395718072385586) (lf 1071953475720052784) (lf 1417261)) (node (lf 93696104730989123072213014) (lf 3195139) (lf 93696104730989123072213014) (lf 93696104730989123072213014))) (node (node (lf 1204243) (lf 184725470445649) (lf 8855193845887406506012) (lf 1204243)) (node (lf 88521223381137) (lf 66527500755045) (lf 90165322481676) (lf 88521223381137)) (node (lf 103915728511147) (lf 13872528070710259515448) (lf 103915728511147) (lf 103915728511147)) (node (lf 33539064422427) (lf 3195157) (lf 33539064422427) (lf 33539064422427))) (node (node (lf 5838725143) (lf 1745049) (lf 9297969755648862617644) (lf 5838725143)) (node (lf 88255274378863047984037892) (lf 1135039063399366828) (lf 6174588940) (lf 88255274378863047984037892)) (node (lf 97318524510351) (lf 141304224653501) (lf 97318524510351) (lf 97318524510351)) (node (lf 35738221977645) (lf 3506491) (lf 35738221977645) (lf 35738221977645)))) (node (node (node (lf 2483200005) (lf 70922862567473) (lf 3424633) (lf 2483200005)) (node (lf 51129237069837) (lf 70925010329693) (lf 7986610188) (lf 51129237069837)) (node (lf 97318121824421) (lf 70926084153425) (lf 765702101975515172) (lf 97318121824421)) (node (lf 1466531) (lf 70927023743041) (lf 1466531) (lf 1466531))) (node (node (lf 148436083138566) (lf 1925327) (lf 1116985076229275688) (lf 148436083138566)) (node (lf 86441664369572614550798358) (lf 130307497681061) (lf 129749620490248) (lf 86441664369572614550798358)) (node (lf 59926672416811) (lf 16980582645) (lf 6174670918) (lf 59926672416811)) (node (lf 1515671) (lf 3383707) (lf 1515671) (lf 1515671))) (node (node (lf 10403094675) (lf 1531274456545771540) (lf 8264916056523206393896) (lf 10403094675)) (node (lf 8265006124671624773784) (lf 15906726115) (lf 792726996127137804) (lf 8265006124671624773784)) (node (lf 130304812884139) (lf 8523833403) (lf 130304812884139) (lf 130304812884139)) (node (lf 138001394393259) (lf 3359007) (lf 138001394393259) (lf 138001394393259))) (node (node (lf 18143619751945) (lf 14967070931) (lf 7084387492795500675124) (lf 18143619751945)) (node (lf 125906229469349) (lf 140203907735727) (lf 129749620490252) (lf 125906229469349)) (node (lf 131403519221903) (lf 2089087) (lf 131403519221903) (lf 131403519221903)) (node (lf 139100906021045) (lf 3227975) (lf 139100906021045) (lf 139100906021045))))) (node (node (node (node (lf 1161947396767268868) (lf 4362592315) (lf 3375445) (lf 1161947396767268868)) (node (lf 1270031589472165906) (lf 68725987057749) (lf 9150593972437638709312) (lf 1270031589472165906)) (node (lf 8412526040113556504708) (lf 9372026984762097385646) (lf 129749620588556) (lf 8412526040113556504708)) (node (lf 8781505959783715651750) (lf 141304358756543) (lf 8781505959783715651750) (lf 8781505959783715651750))) (node (node (lf 4764852231) (lf 106115557105825) (lf 3359103) (lf 4764852231)) (node (lf 51131384569877) (lf 12987084341976450596896) (lf 6174670899) (lf 51131384569877)) (node (lf 101166882300070) (lf 132507192107185) (lf 1071946878650286116) (lf 101166882300070)) (node (lf 33538661720085) (lf 70926084087873) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 7600770206283894702214) (lf 663565) (lf 9371702677753190219800) (lf 7600770206283894702214)) (node (lf 105014166282383) (lf 16443547813) (lf 81370034634764) (lf 105014166282383)) (node (lf 33538393350181) (lf 16443416757) (lf 129749620588624) (lf 33538393350181)) (node (lf 8120639541) (lf 3195149) (lf 8120639541) (lf 8120639541))) (node (node (lf 46732801155093) (lf 1745045) (lf 8855301938875533361192) (lf 46732801155093)) (node (lf 2617548835) (lf 1941613) (lf 96763197653004) (lf 2617548835)) (node (lf 1062946280693907620) (lf 17114816747) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1548349) (lf 3195179) (lf 1548349) (lf 1548349)))) (node (node (node (lf 1335443) (lf 12819325103) (lf 3440993) (lf 1335443)) (node (lf 8043618172539944263818) (lf 53332690001951) (lf 9372062987713613070400) (lf 8043618172539944263818)) (node (lf 11745419427) (lf 62129856913489) (lf 78071500242958) (lf 11745419427)) (node (lf 8855234388183685070992) (lf 9408965512754617893054) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 1188972292462395396) (lf 141300197630113) (lf 774711504548495400) (lf 1188972292462395396)) (node (lf 103364630364308) (lf 15504023779) (lf 129754385449040) (lf 103364630364308)) (node (lf 8633913991695816810634) (lf 140753663541424) (lf 96763197915184) (lf 8633913991695816810634)) (node (lf 9002857885867424759956) (lf 9482770504547611443392) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 97317584773263) (lf 16040845519) (lf 7084306414808068325404) (lf 97317584773263)) (node (lf 8191210140627843104918) (lf 135255434215590) (lf 87967104499724) (lf 8191210140627843104918)) (node (lf 59926672416781) (lf 2089207) (lf 130849266532432) (lf 59926672416781)) (node (lf 12416524441) (lf 3244303) (lf 12416524441) (lf 12416524441))) (node (node (lf 7822122132367603810436) (lf 1761493) (lf 9372026945722454507560) (lf 7822122132367603810436)) (node (lf 15235113123) (lf 1080994218402152620) (lf 103359462211596) (lf 15235113123)) (node (lf 34637904994347) (lf 70926889607261) (lf 34637904994347) (lf 34637904994347)) (node (lf 33539064504365) (lf 3309873) (lf 33539064504365) (lf 33539064504365)))) (node (node (node (lf 1409359877) (lf 17114325167) (lf 3309935) (lf 1409359877)) (node (lf 15944730714125) (lf 9371954918371161129118) (lf 9372063014101892137072) (lf 15944730714125)) (node (lf 57727649128485) (lf 70926084186217) (lf 1153006175592775706) (lf 57727649128485)) (node (lf 483379) (lf 70927023808609) (lf 483379) (lf 483379))) (node (node (lf 1400971) (lf 179226167271430) (lf 1026913083681701928) (lf 1400971)) (node (lf 52228882915343) (lf 57731139264549) (lf 96762392346632) (lf 52228882915343)) (node (lf 26941055131685) (lf 2056371) (lf 1153018270220779568) (lf 26941055131685)) (node (lf 1515699) (lf 3227907) (lf 1515699) (lf 1515699))) (node (node (lf 1543675923) (lf 14698586323) (lf 8855193846986918133790) (lf 1543675923)) (node (lf 123705863938193) (lf 57731273498665) (lf 90166127788044) (lf 123705863938193)) (node (lf 130304007577771) (lf 17249018041) (lf 130304007577771) (lf 130304007577771)) (node (lf 94905178124558541550665754) (lf 3195163) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 10671562903) (lf 1843353) (lf 7084387488397454164012) (lf 10671562903)) (node (lf 88255274414891845003001860) (lf 69826572574823) (lf 6174670860) (lf 88255274414891845003001860)) (node (lf 131403519221931) (lf 139104664527037) (lf 131403519221931) (lf 131403519221931)) (node (lf 68723839311925) (lf 3350935) (lf 68723839311925) (lf 68723839311925)))) (node (node (node (lf 1220741) (lf 106115691421857) (lf 3449251) (lf 1220741)) (node (lf 51131384569883) (lf 53332690051105) (lf 16576544780) (lf 51131384569883)) (node (lf 101716705222821) (lf 70926084153393) (lf 8707628904894762926116) (lf 101716705222821)) (node (lf 1466515) (lf 70927023611969) (lf 1466515) (lf 1466515))) (node (node (lf 148437156880390) (lf 1925339) (lf 1026943870007279712) (lf 148437156880390)) (node (lf 86441664369572614550765582) (lf 15369789605) (lf 78070694395916) (lf 86441664369572614550765582)) (node (lf 33538124898341) (lf 16712114357) (lf 129749620490310) (lf 33538124898341)) (node (lf 1466535) (lf 3178761) (lf 1466535) (lf 1466535))) (node (node (lf 14161191059) (lf 1531287651155091476) (lf 8855211866882985787432) (lf 14161191059)) (node (lf 8265006124671624773776) (lf 16846266603) (lf 93463857414156) (lf 8265006124671624773776)) (node (lf 130304007577765) (lf 17114833147) (lf 130304007577765) (lf 130304007577765)) (node (lf 138001260044443) (lf 3490079) (lf 138001260044443) (lf 138001260044443))) (node (node (lf 10805780631) (lf 16846151899) (lf 9297996781644673400884) (lf 10805780631)) (node (lf 6641602578041397330052) (lf 9372026984762366017742) (lf 130849266335756) (lf 6641602578041397330052)) (node (lf 96218744414351) (lf 70927023726687) (lf 96218744414351) (lf 96218744414351)) (node (lf 139100906021021) (lf 3293511) (lf 139100906021021) (lf 139100906021021))))))
set_option maxRecDepth 524288 in
private def p11103 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8f417843b387660efc017447b82d6102a0bbc17703b511e626e82fe83b30b840ec812e81270b8c0974069812601a223bc333077d0fde00f856e86b70b2411c433b85c204b2183c04d0117022c1fb4301860e08f418041c78676071a1a5c35b0695083e10781e488eb0b14083434586ba0d2a07ec1c9068a03f40d843ff858a0bba1f4c32b06ea0bc20eac3e9031504ae0ea812a83c705f40f143db859608e417cc3ff07b60be2239c0190b1d00c62088030882700942ad841105f50b0e0ac841284b3058c1708258857b0b0c15e833888e302d40f643f3864209520edc1db025d0d260ad84928667009c1e583f90b1200fa0d5c103020203b40d5833885eb0314070425981d6076c0984239804a08e2030c06104b1097e1ba82f484bb097c199825c838f071c1a443d98aa6091c28641f7816e0fca0f8c2bf004208d20f6c02307b200ba0f4c1ed08f611d40f4847883db07b423b81f108e507b60f681f708e116b608b81a701f116ae19285a48b53109c206423f847e0c9417645a786a20d3c17f4567804600ba1b1c02704710d861138190846f009c11b40c38502030c1494343804a08da0f1c253009106161b083630481031e0c280c7009506b61a183650ace078c0dc820f081606b22d2c2db05e1168e127824085b30c9c129830281130164044412985960b6409483fe8b43013c06480e0805b005c016459f810601fc0e243d987b20efa2cec2510192011a20cc0e9000d0656117819480ab0f8c00380f700aa10622b6c2c502be08d42b682ee8b370f041df83e307f203d416982388b3303a407a45978b2e0dc412184f08b2f091c1b8459585520a4a2aec0c90ab90fa61e583e88ab30b6c1824003800600ba277c3650acd10a62ac80f480e3099c038436b84fe09f41e8429f82e60f5a109c36b04260e2a069c0b5053e034a1f0c241050b0a1414183d185760b0419c4181804a005c17d8411005905fe0bf818086e310a427742df805200ac0e240b385be0902043c0b306e2021a069c03d01a60f841e8406980b201a201ec0b50079164e135825883a70b6c01a81d28b2303bc1594563858a158a2c7c1190ab500b603e802c8b1b0ad411a458b8216061a0b8c171007d07861b281e085bf0b7c16e83388a37016404b851a8b1308e40b582c90605161e1a182f28b0b0b6c12982408a2308e428883d68b070b840ab812c8b03020c071457f818201322bec1830815158e16d815f0ac5108e0ad84228af700841628234871f0ec41d7835f071d15e61b183388aef084c1b5838e8aeb05c41eb457382d6062a2b8c047005207122b7c267046915b616f82dd0a7515ae16d8563864e0bba2aec251052d108e01082c5046a0b840758341020e040c0e484228a7709841328338892703ac0984429849614ea212c20f0acd0d0616082f3068208d2211c06d035d10861a08378883708e4208c3f9077d0ff602c8099010d0fde1b681e087b30f2c01e437186e20f4401e43b780c603c20e9c24f0ab901ae00e80f900d60ad412d8234811304b409780e503a60edc1ec808881570efc1fc823680bb02ac02e4329845e0ca40c942c7803e08d2037c0ab00dd0afe15f82c706710bee1658238811b08e417d83db07fd017602e808c87e7008c01e4381809e05f4129804a80df0174037435584a600dc2084143826e050a1a4c34906a90d2e1a5838087a70fdc1e940078846001a1f1c42307c50cd6212833487bb10a41ee43b788360eda1dac41b07f90ece21083b2836b0fcc0da4007876a001a1dcc3b9000d0ede1db800687670ecc0034417869e158a157c351055d023e01a808e826300dc098404580660112026c033009907960cd81e4871f0d3c1c7438b869e0e2a097c037025d04ce01b8132825b00dc096408d806a02320d7c199035d0b3e1a882ce85a30d44168404b8066012a023c033008d102e0ad849287b7102c20b4373806e0f6a084c02506e50406084800b020115a61e083c788460f1a2aac01508290da60cd855484230da41c64181830207120f0c19b042207822b3c19b03c110660d08070882b046c2ad433588320cd2208c18305c610521efc41107bd15961e083d588460f521e1c18d0786106c1f644158266003402643e1882a0f82204c423081114de0c182e308250f6e171813286e700540174371882a0f6a111c37106e60ce20cfc223045a0712008c19f033a00421f7c35704f50a6620583ee818b031406381c4852b0a6411d82948a5708f411f829287e30d3c10983f0871b0d3c1c6452389ce090c27241d788360f0a0cbc19703ad109e21484268a3702dc043451187fa106c1e744ed89da092c29b44c38a22091c2614359869a0d6226ec2170605107e0cd836b03c9107620f841c836706640d944d386860de2157c2af059d0fc61b5838c877b0ef41f881b486b30cf41ac41ad833206b20d8c1990361054e0a1852b02a613720a1c141028613aa0a2c52309a6051428d456386be0e2a249c2e1082700dc075812c83c7066c1b281e286f70d041bd43bb8912124c1d18494824b06e40e0812482530eec2094123824606ec0944049806601222b0c02700790f9620583e487cf108c1f3455f804600fa2aec2810481156e012802e87f310841fc455987c6108c1e043d7804e00fa1e5c42107950f361eb84230799155e1a8810d03891556109836b03c1) (ReplayFast.packedGroup 6 0x1160ab8044809305841b04045809e08642128175001a06440248045044e08f406081e083bb091c0ee407f810601fc0fe439d8682024a1c6c2430a150de6208834286131304251857901f10bfe058805c83bb090c273407d80fa13a2035c2a104a9001600e80a7028e069c0028147034e01aa0ecc01d083101f619b84ec80d300f415183cb08060fca016c025002e01f4016856500d104060c1812c81df0bcc0c281008127057412c803705b6094c07c818303b2024c19d81dd01de044419c830904fa0bfa16bc2c905ae15cc181433785b60c9419b40618a7601821b9c28f06850d1e15a83f6831b08740c6404384a6010c18142838ad60cfc019817d04a6068407c8209030a0abc1e881c30376070414180ce820709bc14a410182060404076834706710b861708132821b043415742a5863a0a92182c3a9082d0bfe10883670719033e067804c8407005410141bd837a070c0934105820a0bfa0fcc16107d1054e0fc8152841b0e4c106421582c6085217fc0210ad902560a38094800b001407842df81d2045608a837283fb05fc02640998992131404c84f6839f0c74276414f829e0abc17f4077839e01da065c28104a2032a05ec513048e131a042c0850179013616f804c82270d4408981c4829f0bfc0898304828707f4206413d827a053c271814309b504f60a7813c80ef042c03b40dd8192037204bc097014a0e720d6c15b03590cfe19385a484b30dd40ae85aa84130dac2504197838206e409340bd8412065c05e83df07e904be096812f01de077429d421584b206b617082f101d60b1401081ac8407009423b802e80ef085403b41cb8406134a0d8c33f039606c20ffc1ff09dd080610083788747046423843a184e609c41d8434b802a0d22148c13f093506ae09f849b049612a20a5c43d08720b5421b414583560914126849a81670b04059413d828a052c09e84d0829f053c0a240478056011a106c291041a0d2a0fec42703f90e7612385148737150c1238502870b1514123850485fb00ac0bc8044859f0b3c1dc41f5803204640fa422b87ca0f1423940f980661612001c01907d60fb41f181d7000503ce170812e800303e400080f283f700641154125824a064a090c1c1037204820fac0b703d902ce1b580b28393146c1e681f6833306640e481c483e70eac17e415383f607cc23e414582a605120f5c1eb03f207d423f4373804a0eca171c1150236034a116c2ad0459012e129804a820b0084082425f8656097a0aac2e302a906ae09f84ae82df05bc0d5436786ce0902050c07d014100c600c8030866f009c1c2824f060a0bfc0b582c90a2108b6116858082ef08bc1d640c780320454017408b803210a42b3404b8066031c1718183001a0904025808b06e505560aa8176829f053c19b42fd85fa085c1c542cf87ca03d20eac1d5007d034e16784d8814302840694395816e0ff41e685608653013c0be83288197032c14b42cf849614a2158c0150071044608882b1059d06760ce8395090e0e7424a439587360e9c247419d87460e841ca8488820b06fc0db8475020a057c0934105833a0664162810489430b6c2d14475833a066423a413f848604fa0d0c17d04a60b6c1938302827f091c250408780b2021a007c00f0b42164c007c00f048e003c09f81a107ee0b1417c85910aad0be612184d68343003c02ac243048a141a007c13f00aa124c1fb82c50b5a003a038c2cb05f60c341bf82f8801f0fdc16282b5003e137c27d84d5084a0bec00c8119001e03941fd803107c601ec07b81a100e116be125852c80ab04fc249851f00aa16b62d885910a190156249813f0a3e007c01284d5003203a427d83f702320bec01882b507f601ec13380548a3f0b141fb44938b5a124a09fc5b3027e133425884c5030213ea09fc5b3027e16cc2d785b30a3e060428645b3848e133c2ce85b30486131a2d9c1810aad16c61258524899f091c26742fb804a0bea249c49309f916be12585128b5b093412585468b43091c2cec2430965164e258813f849612e2095c13f0255164600c8119082500c6012811900620bea2c7c24b09591626123824b0a9108660ab82188ae3091c2a944cf8486133a286c2470a1915be12482450a79156e12184f48aaf090c2824553849614f228fc24b0a311436125854489bb09141268493849213da212c1750b050ebe07484de825703a4095425f82c2097a05ac0b50ac103fe0cc819d01fd08ae08c859883c7028c1b840a987f208e204dc0a9013614520c7c04f03c605ec15480c904c6167401582510b3e063c11585a0869b0d341a783ae875b0ab41d643498236104a1a2c11305a10a961528254866f052409d851e85b30944064804c84c70d4c1a78294836b01340f0813280bf098c02f83488007000c07841a981da0aca0acc0eb02b206a4083416f83320674082416d82da05bc0da40c784a6060c024407780ee071203cc04f02fa078c06382db04a60c9c182807903220cdc117838c84330b840ba812e841704c4212812c835b041c0d682f283c70944064804a831f03142b8407982fa094c16d820b03c60c140c78191009601e410c81cd0aad025600e85ac810f0254043420b82fa0b620ecc15d03b107f61058344835b07f40d640c784a6031a1a4c27d0b25033612880cd042e0132178c2e106910b961728590847b)) (q (ReplayFast.packedGroup 6 0x1601684e509f612c408d803b00a213dc01384c5002e159c1e083bf07960fe41eb857506c605ac26f82c9081613540918079085e05741b88005034e08cc21881b1029501e609a814700f20dc2002c3d507c6001203cc4c503b6132404c80888097012c05a4035806a0f82025c04b015101de18f818c80cb0c7c10e83c2809701dc02580650342044421280eb02be00b425884fb09be135408c847300320f041f183470b31016e071805b0975019628f82db04a600cc016849f09ca126c27d84d5022e019412084b107ee00940638019056a0bac142814f07820f8c07b80f502ca0da4072818305c1019601684fb022e0b6c25883f7004a031c00c82b507820f8c0fd80f501ca040426f404b80ee012c04681a10222109401684b1098a13ec26f801709aa11cc08c80e907820f8c07881a700f205841b84063883611ca02dc0e3096e045c25a404b80ee012a02bc22b03f5012e16d8253006600b426284e509f613dc12080ed09aa045c04984b108e60f041e283d507c60a6402b84df02ba060c025837100a6025400282b50012002c077857f0369015e23983bf07f20f1414c83c107c61024012801d022e00b424e849905b603a40fd81d901e20adc15c805700b601640d2806300ca13240e984f90472166c16b818b064a05b42808335053a0dbc1454093805a13ec27284d5022e00cc16d8253048213dc24d849f098a024c1b880a7034e048c2258459015e06cc1428586812700b426284d5003a13ec27281170936127c16d84b102460094239842f0782014c1f180f705e60ddc04984df01d20764078805900c61324056844a81ef13ec24d849f056a0b040fd809309bd03b601982db04a6090401684fb0936139424f84c5058a15ec035816306e212c400b811b082a0f141df829907f203bc0c2853b01da0d6c15940ef85b60bb411f830b031a1402035c03305b6094c120857b04ae008416282f301de06140de819700d614ea075c02d00f1038e17185310232148206fc1b7037e049c07f4077826a00b403b8079016b00b425f4079852213f40d0807906a20a0a046c02d0ac613f203bc02d00ee12fc04680a9805a13f2046c08d005a1392046c02d05b604d424f849b09aa051c09b837109be01f6080800b073901de01684bf005a04d429b825300660084272849f09fa126c26f82c50af60b6c1a0824102720bcc12b8371030a05bc19c81bd032e01ae07682b3059a0664083406983820abc23c406785b6058c1ff405d82b205fc161405581be038c03b819080870b0c1b4402d848e0154021802d0076155c121850900fa12ca021c055005a009c02e85570086090c04684e700d2140c19b850b054a100c1e583d70aea01aa016c1e10b3a01742ab8043048600b42848181098e147c02a402d80aa017401685030546010c033856309cd019e02e80d10aae010c1f980670152100a016c05504a600cc16d805d0086147c120857b098e0a0412d802d0995019e16481a100a6019c2bd82c504e610fc16a844080cf09c42bd405d80aa019c02e808d8ac6010a033c06700761674028824309ce0154282805d099e010c16d82c5011a0fdc27084c70aea005c1e781d7082902360758021058a15ec0d6821502b60bc41fb826503be108c1798107035e08b4210406b88f61382033c055027e0174021859d0486141425184e709820b142bd80f907ee098413284c7002e10541df81d707f2101411c82c900ce0c2419c823f04fe142c035850280bb0154113805d0b3a155c03ec02500860b2c1878243011a13040b5817308161382033c2dd035101762ce84cf0aae01741138043061e090c1ed85030af60df40648271020501761138043061e090c1ed84a3058a0fdc1bf84c70a16005c1a484e706560412021c24705f2091c12282430a0e090c02e8067047a168423983bf0796010c1eb816b07f208e41648247074e0b6c1938303049e140a02ec067047a168423983bf0796010c1eb816b0ac202c41e083f904720b240eb840507c6091400c81190b22091c12181f7016a01ac10c84cf04aa0c2c16985090a0e0b6c181823b0a1607e426584f100ba131c0d380f701ca03a42c184e080cf091412382430a0e090c08a83a70b4208f40918119008600ec028842b08e60efc1e5856101620fe411c82c903ae101409f824700fa095414d85030942098c1b583f70296131c1398279036210cc2168067086104562d0823d008611cc0eb8405077e091c12182190229010e02183a7047a168423983bf07f208e41648245048e090c28381a1098101ae18e806a8087091412382430a0e090c2d0823d02460e9c23981d7080a04641238043099e014c152850b064a0dcc21d411587e6139a021c243047a091c1b9804304860e9c1238503098208f42d0847303ae10140e982550536006416d83bf07f20d0c134813f048e00cc12980f901920a5413e84a309ce132c05983f7098e016408a82df01ca13840c18355025a05741b44043848608f41238373074e0b6c12185a1047a048c23983bf07f208e4164834303ae101408c824704aa0a841478043064a142a021c43b08ae010c02843a7848e08f42d08591044d01f6123823d06420c7403e439d85b605741ce43738642139a1b0c111060508f61238556831f06ac0c742278486142210cc3cb07f20dcc2b041e1848613020bac24700a9) (ReplayFast.packedGroup 6 0x39404682fb08020f4c011806d007e0a7c2c8816b019e102c03e409380da038a003c267000d01b608085890a1a03a40b9809301d603a40b5806d0816092c0428591011503a612580e9020e01b42af83cf076a092c28682fb0115041e1258001014101a612580688207039c007808c814b029404e84c281e300040784101820203b6125800101d9040600080ee81ff050c06340f98496039a06fc0df057902b607880ac81ef0f6418c809481eb092c04640f38496038a078c24b01dd00b601680e28127092c049406d8496022200ec06d003903be26e80e480b30d4c02c403784fa00da076c4dd015903ae12580e9849a02b205cc24901c900b612680b8800700b4001405b805a016a04cc02d0131039e01684fe81cb00b427e40e3805a12c206bc02d0991033e01684de818f00b415340bb805a153205cc02d097902de016853e816b00b429740b1805a13da056c02d0a8d02a6016854a814f00b427c40a3805a1312050c02d0a91027e0168516813700b42984095805a1542049c02d0a59023e0168540811b00b4279408b805a14f2044c02d0971021e0168520810b00b4292407d805a135203cc02d0a4d01de01684fa80df00b424f406b805a143a034c02d097d019e1ae808480cb0cac0ca4055845e06541a6805480c70a5c14a827d04fe0162030c10b0099017e2bb820480af0dd402b405984de07c202bc32b02ed014e179837500a100d60ee803480a30cc4000832e805b091c016404b844a087c0e2402d805a156a005c00b007b0e34280400b848e002a01dc533048e13aa01cc1750925006e00d8039007614c2013c19d004e00f41d2839f092d00f6013819d091a0e5c2454035806a14ba01dc3150a9d00e6186831f0a69006e191801b062614e201bc26b04a200da000c001000900de0648594806b092c272400386e2026c00184f6804f06741dd84910732121200ec01d03d2054c24081ef0905007610d81eb03d1001e1e882c6800b0014003401b8642073a005c24b0a95001e2a984f2800b090c12384f48007027c264400185b600b400080050a5e12a42a28327097200940038513004e0054001801d0a4a046423981ed077e00d41e58543016e00f428a800b0a31000e002802d000e144c25480010a5e143c00183f6800f00b4002854509720004297832705b6005c01380370a1e0074292811908e6080c0f683c1077e08ec12780b1078e0f2c1fc854307ae0d8c0e4847102d60b2428a85190602006c00381e3056100de01680050a8a12e401280010a5e0684164856300c61492013c02d000a13da00ec02d000a00042b1852e803705440a0837102aa14b2002c24b003a06ac002802d0a3e006c1938027006a13ec01684c9096213540fa84f8806b0fdc16d824f0b4e053c1c4805f07a1009e28f802d09f6074c19382db005a009c25884d508e6002c1df4027899a12c426a84f900320e8a00ec24b005a13ec0d5800505b600b400d83270ac6009c24f84c509aa12c400e847302320f041df81ed07c60f2c1fc833301620f5c11b82390476093c0b58269059213e418083950992001c1b881a7006a04d40ab83af01e100d62b5833f05820aec1af80610671001e05681f9000d009e013802d006a13142668087099100d6013802d03a6131425884cd014213e200dc2e700f1002e1e583330ac208ec17f400787e2023a002c2e70496012a001c32704a605f42ac82db0b4e03e40d08033041200d4034810d055e08440e181bb0652033a000c0030312001401680070a8a129c25584ad095200ec02b852d006e0194292811700360524005851304ce014409184b907ee10cc217855503da0ad4104825d02ba0f040458543080e0dc41f180e7017602e41de81a30001002e01680570a5a019429281490036002c1b880a30072014c1e4400b805a01942928117095a12a401382db02ba09642a5831f03aa05ac096812f03b6039400582350a2a0ad402c82ce80cb0b6c162857b042a0bc40ad82ef05e60d94192842080af009c0168171079e014e0eb85550971001e001818904960012001c2e700961434173804b005a0224003800305ce012c16d802d04a6014c1258525097215541e083c5077e0f8c14c83f904720b24037830303f6060c296405384a60b6c09a8149027614740c183610675001e00182e700960b6c016851f00ce0ffc1b881350496144c25c80a30aaa15a4158400385ce012c28682e7009600b40328089005a062402d8325035601ac003837100a60bac1fb824b0a4a12e4289854b034e000c03b4053800e00b40d5806b01f2094c16d80530202060c079800d060d001e01681ab00d6062402d805705d605741fb800680af00b40d5806b0b1e0b6c03e8053831200b402d8123085e014c02b83f7005a001e12585250a5a12e4289801b08e603a401283c1000e0f1c1f183b70561015e217802d056a0ba4118846108b60234292852d00ae12e2046c289050e112c06b845c80d70b6c09a8149029a04ec252837100fa1472032c2e7009600b4044832503560624016857d011a163c035816306e2092c25c854b023601942aa408d805a04ec2d740898496143a03cc005009501be16982d6800b0b6c01d802d093e139424d84fb00a212c408d8005003e147c1fb84d502460064239842b077e082411883cb09f2086423881f7086a1334264827700dd))) (q (q (ReplayFast.packedGroup 5 0x1c12880d1051a01340fe81130076000c04b81e70102026c01283150152027c04e803c804b115c237846500e6019a00ec0910552032c04180dd044a000a00cc0c90552098c0c781ab04a2048400c8083039a0372008c0c905520a54136855d04fe032c131818f0356001c12880d1051a00740088121003207440e680270015007618a83110129004622b846908aa11bc008846d0396118c00e80c701fe103c232841d03fe071c0dc835908d500761cb839f08d6119c19e820080230e4c10685a9018d001e0d5801104de001a00cc0610389004e00c80b6800f001c0c7805b002200dc13480c90556098c080825100660074059823500ae004c012806d011900a605080790112023a012c57106f2042200ec05b04d202dc0168019804a010400c80ab005d004606482ab052a0e1c128829304fe04042958263003a0b64026800d00560044168823100470acc29d401d81920aac1318251003a0a541c3829304fa09fc0808057031e14ac003803300b6008c18281f3005202cc1764029816e00a4020c08700fa034c1a5807880530064075806c80470d1413d82310a760acc172810f030d007608080c905560a541c38251052609fc0c780c3000e098c1c880d1051a167c040808300fe011c02681e50b16035406c809700b6113c229844d08a21124063820700ea10341ee8022800f00741378006803b0324155826304a215ec01b814500c60e0c0f8400781920aac1318251052609fc13e8007035607c2008c59f07dd001e0c78033000e00740108010803b040406482ab031e001c16c8251052609f413f852b04c60afc29d83450351001e15580c904a20a4c015800904fa09fc29582630202001c00e816301be014a00ec14504520cb41d082d1044608c40d4400781920aac14a838704a2030c295800d0202098c149827f04fa0104021841f005200ac2cb81ab033e167c00380dd02d20dec00e80ae800f0324155825105260a541c38029005609f413f80c304c6067c2cf80dd000e02ba021c04302650106014802b001a0024020818700be04c4105819b057e017202fc15b04ce017c0a281c48037014402d81230036117c07b84ec812f026404b80a50179006e1c8801b00a2117a05bc56f016d014e02982ee8137111c22182f70889008e01180be80d7008c035403b86da083a00dc01b000200ec05d831b013500ee18f83170075024e011806b00d3008c03440898032092c036c0e7082601da02fc08301c2036c11280ae80af03cc0444023804601b4058405584fe0d9a01fc32b045e0ab40328055015e097c02b837501fa017a011c0930492040403680e7004601b403b402380da) (ReplayFast.packedGroup 4 0x3ac003c0b10172023404980570002002c007803d055a08bc0088045019e013c001800901ae01bc07381ab020a01f40038077071e00c417d835700f60fec07083e7018a04ac0bc80490b2d003e00580010006029c0738057001e0232008c08d0016000c053800101ce015c195803d001f01c403b400b80020042004c00d0012003c04940098012002c049800d01820e0400180570b12092c286839b00e2022a008c1030125003e004805700060304053803d00ee02341c0807101cd0026004800f001b0404006400f812606ac02780c1045e0ab417e834d01c2167c0bd80070322064c01080fb04ea08d2006c00d01f2024c00780f4801b024c050800f0115002626e832b0159001e049817b04420492001c00300d201ac001c00304a200cc02a81010006063c01b82a900ae001c109834f03560324128803307160704066821700120034008813305a2004c15f80b3027a059c00d4013804608d2008c52b00b2016c008826f0469004613480b30025000e003818f00a2000c0c780348007040400180f90141000e02b801105c6000a008c0c905520a542ae827f006e06ac02c40038552032c00880190382000c04080968007024406482a9052a09b406582630356037402580028033004400e80c905520a5413680910032032c2ae82630356)) (q (ReplayFast.packedGroup 3 0x402b8017001100160768057000a092c003808a8013039c03b808d0012104a001c0030145002608d80058016092c004400380060012003c0a106960e12001c0030a3e00e2001c0030162015c03b801f04ce001c07880e6800f0024188858d000d000e001824b0015000e02b800301d60054000802906921432001c00300b5002e00180b48013000c2914007823604a417d4003800e03b40038589000e15c402b80030b22143400340038016001c12580a1000e092c04280070496003400180570736022c004850d00e202a2004c09302be003402780030356002419582ad045e0d3401f80650102047408f82f48017) (ReplayFast.packedGroup 0 0x280ef0006))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11103 : (runProg 5 (evenMask 217) (s11103,get4 s11103 0) p11103).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h8 h38 h70 h98 h100 h108 h110
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u100 (R u98 Z1846 98) 100) 108)
  have u104 := (R u108 (R u100 (R u98 Z1855 98) 100) 108)
  have u116 := (R u108 (R u100 (R u98 Z1858 98) 100) 108)
  have u68 := (R u108 (R u100 (R u98 Z1859 98) 100) 108)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s11103 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1542,Z3651,(R u1 Z6 1)⟩,⟨(R u108 Z604 108),(R u101 Z2317 101),Z5606,(R u108 Z604 108)⟩,⟨Z931,Z2854,(R (R Z7015 u70 70) u104 104),Z931⟩,⟨Z1188,Z3234,Z1188,Z1188⟩⟩,⟨⟨(R u98 (R u65 Z71 65) 98),Z1641,Z3866,(R u98 (R u65 Z71 65) 98)⟩,⟨Z684,Z2443,(R (R Z6078 u70 70) u110 110),Z684⟩,⟨(R Z1036 u68 68),Z2878,(R Z7504 u104 104),(R Z1036 u68 68)⟩,⟨Z1307,Z3281,Z1307,Z1307⟩⟩,⟨⟨Z332,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R Z4886 u8 8),Z332⟩,⟨Z752,(R u98 Z2584 98),(R (R Z6895 u70 70) u110 110),Z752⟩,⟨Z1101,(R u121 Z2978 121),(R (R Z7774 u99 99) u104 104),Z1101⟩,⟨(R u91 Z1387 91),Z3352,(R u91 Z1387 91),(R u91 Z1387 91)⟩⟩,⟨⟨(R u65 Z450 65),(R u108 (R u98 Z2145 98) 108),Z5325,(R u65 Z450 65)⟩,⟨Z828,(R u101 Z2736 101),(R (R Z6965 u70 70) u110 110),Z828⟩,⟨Z1136,(R u121 Z3136 121),Z1136,Z1136⟩,⟨Z1496,Z3472,Z1496,Z1496⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u27 Z1565 27),Z3743,(R u65 Z19 65)⟩,⟨(R (R Z643 u5 5) u45 45),Z2348,Z5737,(R (R Z643 u5 5) u45 45)⟩,⟨Z935,Z2858,(R (R Z7025 u70 70) u110 110),Z935⟩,⟨Z1201,Z3251,Z1201,Z1201⟩⟩,⟨⟨(R u65 Z125 65),Z1648,Z3881,(R u65 Z125 65)⟩,⟨Z691,(R u108 Z2468 108),(R (R Z6606 u104 104) u110 110),Z691⟩,⟨(R (R Z1041 u68 68) u116 116),Z2894,(R (R Z7553 u110 110) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨Z1344,Z3291,Z1344,Z1344⟩⟩,⟨⟨Z349,(R u38 (R u37 Z1913 37) 38),Z5057,Z349⟩,⟨Z759,Z2594,(R (R Z6924 u70 70) u104 104),Z759⟩,⟨Z1107,(R u57 (R u27 Z3003 27) 57),(R (R Z7806 u104 104) u110 110),Z1107⟩,⟨(R u91 Z1422 91),Z3375,(R u91 Z1422 91),(R u91 Z1422 91)⟩⟩,⟨⟨Z481,Z2170,Z5399,Z481⟩,⟨(R u1 Z836 1),Z2790,(R Z6977 u70 70),(R u1 Z836 1)⟩,⟨(R Z1145 u70 70),(R u121 Z3143 121),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1501,Z3545,Z1501,Z1501⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R u91 Z1591 91),Z3763,(R (R u65 Z34 65) u97 97)⟩,⟨Z671,Z2392,Z5847,Z671⟩,⟨(R u91 Z977 91),Z2866,(R Z7180 u104 104),(R u91 Z977 91)⟩,⟨Z1251,Z3264,Z1251,Z1251⟩⟩,⟨⟨(R Z165 u36 36),(R u100 (R u98 Z1752 98) 100),(R Z4786 u8 8),(R Z165 u36 36)⟩,⟨Z724,(R u121 Z2529 121),(R (R (R Z6723 u68 68) u70 70) u104 104),Z724⟩,⟨Z1093,(R (R Z2911 u104 104) u116 116),(R (R Z7663 u104 104) u116 116),Z1093⟩,⟨Z1357,Z3316,Z1357,Z1357⟩⟩,⟨⟨(R (R (R Z402 u68 68) u70 70) u104 104),(R u101 Z1999 101),Z5080,(R (R (R Z402 u68 68) u70 70) u104 104)⟩,⟨Z777,(R (R Z2645 u99 99) u116 116),(R Z6946 u70 70),Z777⟩,⟨Z1112,(R u121 (R u91 Z3040 91) 121),(R (R Z7814 u104 104) u116 116),Z1112⟩,⟨(R u91 Z1429 91),Z3386,(R u91 Z1429 91),(R u91 Z1429 91)⟩⟩,⟨⟨Z509,(R u108 (R u100 Z2260 100) 108),Z5431,Z509⟩,⟨Z904,(R Z2803 u102 102),(R (R Z6986 u70 70) u110 110),Z904⟩,⟨Z1151,Z3188,Z1151,Z1151⟩,⟨Z1507,Z3572,Z1507,Z1507⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u91 Z1598 91),Z3835,(R u1 Z38 1)⟩,⟨Z678,Z2433,(R (R Z6069 u70 70) u104 104),Z678⟩,⟨Z1005,Z2872,(R (R Z7462 u104 104) u110 110),Z1005⟩,⟨(R u121 (R u91 Z1284 91) 121),Z3271,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),(R (R (R Z1788 u33 33) u36 36) u39 39),(R Z4794 u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z742,Z2556,(R (R (R Z6857 u68 68) u104 104) u110 110),Z742⟩,⟨Z1097,(R u121 Z2945 121),(R Z7683 u116 116),Z1097⟩,⟨(R u91 Z1379 91),Z3325,(R u91 Z1379 91),(R u91 Z1379 91)⟩⟩,⟨⟨(R u1 Z411 1),(R Z2112 u97 97),Z5314,(R u1 Z411 1)⟩,⟨Z820,(R Z2670 u36 36),(R (R Z6955 u70 70) u116 116),Z820⟩,⟨Z1126,(R Z3100 u116 116),Z1126,Z1126⟩,⟨Z1475,Z3445,Z1475,Z1475⟩⟩,⟨⟨(R u91 Z555 91),(R u108 (R u100 Z2269 100) 108),Z5452,(R u91 Z555 91)⟩,⟨Z909,(R (R Z2827 u39 39) u53 53),(R (R Z7011 u70 70) u104 104),Z909⟩,⟨Z1180,(R Z3207 u110 110),Z1180,Z1180⟩,⟨Z1515,Z3642,Z1515,Z1515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1545,Z3689,(R u1 Z10 1)⟩,⟨(R u108 Z610 108),(R u101 Z2320 101),Z5661,(R u108 Z610 108)⟩,⟨Z932,Z2855,(R (R Z7022 u70 70) u110 110),Z932⟩,⟨Z1190,Z3240,Z1190,Z1190⟩⟩,⟨⟨(R u1 Z89 1),Z1642,Z3868,(R u1 Z89 1)⟩,⟨Z688,Z2444,(R (R Z6080 u70 70) u110 110),Z688⟩,⟨(R (R Z1038 u68 68) u116 116),Z2879,Z7509,(R (R Z1038 u68 68) u116 116)⟩,⟨Z1318,Z3282,Z1318,Z1318⟩⟩,⟨⟨Z334,(R u38 (R u37 Z1907 37) 38),Z4947,Z334⟩,⟨Z754,Z2585,(R Z6901 u70 70),Z754⟩,⟨Z1102,(R u121 Z2979 121),(R (R Z7803 u104 104) u110 110),Z1102⟩,⟨(R u91 Z1390 91),Z3353,(R u91 Z1390 91),(R u91 Z1390 91)⟩⟩,⟨⟨Z465,(R u108 Z2147 108),Z5348,Z465⟩,⟨Z829,(R u101 Z2742 101),(R Z6968 u70 70),Z829⟩,⟨Z1139,(R u121 Z3137 121),Z1139,Z1139⟩,⟨Z1498,Z3489,Z1498,Z1498⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u27 Z1566 27),Z3756,(R u65 Z22 65)⟩,⟨Z660,(R Z2352 u45 45),Z5747,Z660⟩,⟨(R u91 Z967 91),Z2859,(R (R Z7026 u70 70) u110 110),(R u91 Z967 91)⟩,⟨(R Z1224 u8 8),Z3259,(R Z1224 u8 8),(R Z1224 u8 8)⟩⟩,⟨⟨(R u65 Z126 65),Z1649,(R Z3986 u8 8),(R u65 Z126 65)⟩,⟨Z698,Z2471,(R (R Z6607 u104 104) u110 110),Z698⟩,⟨(R (R Z1067 u5 5) u53 53),Z2900,Z7575,(R (R Z1067 u5 5) u53 53)⟩,⟨Z1351,Z3295,Z1351,Z1351⟩⟩,⟨⟨Z350,(R u38 (R u37 Z1914 37) 38),Z5073,Z350⟩,⟨Z765,Z2600,(R (R Z6926 u70 70) u110 110),Z765⟩,⟨Z1108,(R u57 (R u27 Z3012 27) 57),(R (R Z7807 u104 104) u110 110),Z1108⟩,⟨(R u91 Z1424 91),Z3382,(R u91 Z1424 91),(R u91 Z1424 91)⟩⟩,⟨⟨Z484,(R u108 Z2197 108),Z5412,Z484⟩,⟨(R u65 Z862 65),Z2792,(R Z6979 u70 70),(R u65 Z862 65)⟩,⟨Z1148,(R u121 Z3144 121),Z1148,Z1148⟩,⟨Z1502,Z3546,Z1502,Z1502⟩⟩⟩,⟨⟨⟨Z35,(R u91 Z1592 91),Z3799,Z35⟩,⟨Z672,Z2430,Z5849,Z672⟩,⟨(R u91 Z980 91),Z2867,(R (R Z7266 u104 104) u110 110),(R u91 Z980 91)⟩,⟨Z1252,Z3267,Z1252,Z1252⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R u100 (R u98 Z1754 98) 100),(R Z4790 u8 8),(R u101 (R u65 Z233 65) 101)⟩,⟨Z726,(R Z2537 u97 97),(R (R (R Z6725 u68 68) u70 70) u110 110),Z726⟩,⟨Z1094,(R u57 Z2917 57),(R Z7664 u104 104),Z1094⟩,⟨Z1358,Z3317,Z1358,Z1358⟩⟩,⟨⟨(R (R (R Z405 u68 68) u70 70) u104 104),(R u101 Z2000 101),Z5081,(R (R (R Z405 u68 68) u70 70) u104 104)⟩,⟨(R Z799 u8 8),Z2648,(R Z6947 u70 70),(R Z799 u8 8)⟩,⟨Z1114,(R u121 (R u91 Z3041 91) 121),(R Z7816 u104 104),Z1114⟩,⟨Z1447,Z3390,Z1447,Z1447⟩⟩,⟨⟨(R u27 Z518 27),(R u108 (R u100 Z2263 100) 108),Z5432,(R u27 Z518 27)⟩,⟨Z905,(R Z2804 u102 102),(R (R (R Z7001 u70 70) u99 99) u104 104),Z905⟩,⟨Z1164,Z3197,Z1164,Z1164⟩,⟨Z1509,Z3574,Z1509,Z1509⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1606,Z3854,(R u1 Z41 1)⟩,⟨Z679,Z2435,(R (R Z6070 u70 70) u104 104),Z679⟩,⟨Z1008,Z2874,Z7489,Z1008⟩,⟨(R u121 (R u91 Z1293 91) 121),Z3272,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩⟩,⟨⟨Z300,(R u101 Z1895 101),(R Z4795 u8 8),Z300⟩,⟨Z744,(R u98 Z2573 98),(R (R (R Z6859 u68 68) u104 104) u116 116),Z744⟩,⟨Z1098,(R u57 Z2950 57),(R (R Z7706 u104 104) u110 110),Z1098⟩,⟨(R u91 Z1380 91),Z3326,(R u91 Z1380 91),(R u91 Z1380 91)⟩⟩,⟨⟨(R u1 Z415 1),Z2117,Z5318,(R u1 Z415 1)⟩,⟨Z825,(R u101 Z2729 101),(R Z6956 u70 70),Z825⟩,⟨Z1128,(R u57 Z3106 57),Z1128,Z1128⟩,⟨Z1481,Z3446,Z1481,Z1481⟩⟩,⟨⟨Z565,(R u108 Z2272 108),Z5462,Z565⟩,⟨Z922,(R (R Z2829 u39 39) u53 53),(R (R (R Z7012 u70 70) u104 104) u116 116),Z922⟩,⟨Z1182,(R Z3209 u110 110),Z1182,Z1182⟩,⟨Z1518,Z3644,Z1518,Z1518⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1548,Z3691,(R u1 Z15 1)⟩,⟨Z621,(R u101 Z2322 101),Z5734,Z621⟩,⟨Z933,Z2856,(R (R (R Z7023 u70 70) u110 110) u116 116),Z933⟩,⟨Z1194,Z3245,Z1194,Z1194⟩⟩,⟨⟨(R u1 Z92 1),Z1644,Z3875,(R u1 Z92 1)⟩,⟨Z689,Z2455,(R Z6372 u104 104),Z689⟩,⟨(R (R Z1039 u68 68) u116 116),Z2887,(R (R Z7540 u104 104) u110 110),(R (R Z1039 u68 68) u116 116)⟩,⟨Z1321,Z3283,Z1321,Z1321⟩⟩,⟨⟨Z347,(R u38 (R u37 Z1908 37) 38),Z4948,Z347⟩,⟨Z755,(R u98 Z2586 98),(R (R Z6909 u70 70) u104 104),Z755⟩,⟨Z1105,(R u121 Z2981 121),(R (R (R Z7804 u104 104) u110 110) u116 116),Z1105⟩,⟨(R u91 Z1393 91),Z3357,(R u91 Z1393 91),(R u91 Z1393 91)⟩⟩,⟨⟨Z469,(R u108 (R u98 Z2157 98) 108),Z5359,Z469⟩,⟨Z830,(R u101 Z2745 101),(R (R Z6974 u70 70) u104 104),Z830⟩,⟨(R Z1142 u70 70),(R u121 Z3138 121),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1499,Z3495,Z1499,Z1499⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u27 Z1572 27),Z3758,(R u65 Z26 65)⟩,⟨Z666,Z2382,Z5749,Z666⟩,⟨(R u91 Z971 91),Z2864,(R Z7035 u70 70),(R u91 Z971 91)⟩,⟨(R Z1227 u8 8),Z3260,(R Z1227 u8 8),(R Z1227 u8 8)⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z1651,(R Z4735 u8 8),(R (R Z163 u8 8) u36 36)⟩,⟨Z700,(R u108 Z2480 108),(R (R Z6608 u104 104) u110 110),Z700⟩,⟨Z1091,(R (R Z2908 u104 104) u116 116),(R (R Z7606 u104 104) u110 110),Z1091⟩,⟨Z1355,Z3314,Z1355,Z1355⟩⟩,⟨⟨Z352,(R u38 (R u37 Z1915 37) 38),Z5076,Z352⟩,⟨Z770,Z2633,(R (R Z6938 u70 70) u104 104),Z770⟩,⟨Z1109,(R u121 (R u91 Z3029 91) 121),(R (R Z7812 u104 104) u116 116),Z1109⟩,⟨(R u91 Z1425 91),Z3384,(R u91 Z1425 91),(R u91 Z1425 91)⟩⟩,⟨⟨Z504,(R u108 Z2203 108),Z5413,Z504⟩,⟨(R u65 Z866 65),(R Z2800 u102 102),(R Z6981 u70 70),(R u65 Z866 65)⟩,⟨Z1149,(R u121 Z3150 121),Z1149,Z1149⟩,⟨Z1504,Z3547,Z1504,Z1504⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u91 Z1596 91),Z3823,(R u1 Z36 1)⟩,⟨Z675,Z2431,Z5851,Z675⟩,⟨Z1001,Z2868,(R (R Z7371 u104 104) u110 110),Z1001⟩,⟨Z1253,Z3269,Z1253,Z1253⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z4792 u8 8),(R u101 (R u65 Z238 65) 101)⟩,⟨Z733,Z2541,(R (R Z6798 u68 68) u104 104),Z733⟩,⟨Z1095,(R u57 Z2929 57),(R Z7665 u104 104),Z1095⟩,⟨(R u27 Z1377 27),Z3319,(R u27 Z1377 27),(R u27 Z1377 27)⟩⟩,⟨⟨Z406,(R (R (R Z2036 u8 8) u36 36) u39 39),Z5084,Z406⟩,⟨Z814,Z2649,(R (R Z6951 u70 70) u104 104),Z814⟩,⟨Z1123,(R Z3075 u44 44),Z1123,Z1123⟩,⟨Z1455,Z3413,Z1455,Z1455⟩⟩,⟨⟨(R u27 Z531 27),(R u108 (R u100 Z2264 100) 108),Z5441,(R u27 Z531 27)⟩,⟨Z906,(R Z2805 u102 102),(R (R (R Z7003 u70 70) u99 99) u110 110),Z906⟩,⟨Z1177,Z3199,Z1177,Z1177⟩,⟨Z1511,Z3595,Z1511,Z1511⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1621,Z3860,(R u1 Z43 1)⟩,⟨Z680,Z2438,(R (R Z6071 u70 70) u104 104),Z680⟩,⟨Z1016,Z2876,(R Z7493 u104 104),Z1016⟩,⟨(R u121 (R u91 Z1295 91) 121),Z3273,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R u101 Z1896 101),(R Z4796 u8 8),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z747,Z2574,(R (R Z6860 u68 68) u104 104),Z747⟩,⟨Z1099,(R u121 Z2973 121),(R (R (R Z7770 u99 99) u104 104) u110 110),Z1099⟩,⟨(R u91 Z1381 91),Z3341,(R u91 Z1381 91),(R u91 Z1381 91)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z2139 u34 34) u44 44),Z5320,(R u65 Z437 65)⟩,⟨Z826,(R u101 Z2732 101),(R Z6959 u70 70),Z826⟩,⟨Z1130,(R u57 Z3118 57),Z1130,Z1130⟩,⟨Z1482,Z3460,Z1482,Z1482⟩⟩,⟨⟨Z576,(R u101 Z2313 101),Z5587,Z576⟩,⟨Z924,Z2841,(R (R Z7013 u70 70) u104 104),Z924⟩,⟨Z1184,Z3211,Z1184,Z1184⟩,⟨Z1533,Z3645,Z1533,Z1533⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u27 Z1554 27),Z3707,(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R (R Z640 u5 5) u45 45),Z2341,Z5735,(R (R Z640 u5 5) u45 45)⟩,⟨Z934,Z2857,(R (R Z7024 u70 70) u110 110),Z934⟩,⟨Z1196,Z3247,Z1196,Z1196⟩⟩,⟨⟨(R u1 Z101 1),Z1646,Z3880,(R u1 Z101 1)⟩,⟨Z690,(R Z2460 u44 44),(R (R Z6605 u104 104) u110 110),Z690⟩,⟨(R (R Z1040 u68 68) u116 116),Z2889,(R Z7544 u104 104),(R (R Z1040 u68 68) u116 116)⟩,⟨Z1324,Z3284,Z1324,Z1324⟩⟩,⟨⟨Z348,(R u38 (R u37 Z1909 37) 38),Z4951,Z348⟩,⟨Z758,(R u98 Z2587 98),(R (R Z6911 u70 70) u110 110),Z758⟩,⟨Z1106,(R u121 Z2982 121),(R (R Z7805 u104 104) u110 110),Z1106⟩,⟨(R u27 Z1398 27),Z3373,(R u27 Z1398 27),(R u27 Z1398 27)⟩⟩,⟨⟨Z475,(R u108 (R u98 Z2158 98) 108),Z5369,Z475⟩,⟨(R u1 Z833 1),Z2753,(R (R Z6976 u70 70) u110 110),(R u1 Z833 1)⟩,⟨(R Z1144 u70 70),(R u121 Z3142 121),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1500,Z3519,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u91 Z1590 91),Z3760,(R u65 Z31 65)⟩,⟨Z668,Z2389,Z5751,Z668⟩,⟨(R u91 Z973 91),Z2865,(R (R Z7146 u104 104) u110 110),(R u91 Z973 91)⟩,⟨Z1250,Z3263,Z1250,Z1250⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z1652,(R Z4784 u8 8),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z722 u70 70) u110 110),(R u121 Z2516 121),(R Z6618 u104 104),(R (R Z722 u70 70) u110 110)⟩,⟨Z1092,(R (R Z2910 u104 104) u116 116),(R (R Z7661 u104 104) u110 110),Z1092⟩,⟨Z1356,Z3315,Z1356,Z1356⟩⟩,⟨⟨Z387,(R u101 Z1998 101),Z5077,Z387⟩,⟨Z773,(R (R Z2644 u99 99) u116 116),(R (R Z6940 u70 70) u110 110),Z773⟩,⟨Z1111,(R u121 (R u91 Z3038 91) 121),(R (R Z7813 u104 104) u116 116),Z1111⟩,⟨(R u91 Z1428 91),Z3385,(R u91 Z1428 91),(R u91 Z1428 91)⟩⟩,⟨⟨Z507,(R u108 (R u100 Z2251 100) 108),Z5414,Z507⟩,⟨(R u65 Z875 65),(R Z2802 u102 102),(R (R Z6984 u70 70) u104 104),(R u65 Z875 65)⟩,⟨Z1150,Z3161,Z1150,Z1150⟩,⟨Z1505,Z3550,Z1505,Z1505⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u91 Z1597 91),Z3824,(R u1 Z37 1)⟩,⟨Z676,Z2432,Z5870,Z676⟩,⟨Z1002,Z2870,(R Z7376 u104 104),Z1002⟩,⟨(R u57 (R u27 Z1267 27) 57),Z3270,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),(R (R (R Z1787 u33 33) u36 36) u39 39),(R Z4793 u8 8),(R u101 (R u65 Z239 65) 101)⟩,⟨Z739,Z2545,(R (R Z6821 u68 68) u104 104),Z739⟩,⟨Z1096,(R u121 Z2941 121),(R Z7677 u110 110),Z1096⟩,⟨(R u91 Z1378 91),Z3321,(R u91 Z1378 91),(R u91 Z1378 91)⟩⟩,⟨⟨(R u1 Z408 1),(R u121 Z2096 121),Z5204,(R u1 Z408 1)⟩,⟨Z818,Z2651,(R (R Z6953 u70 70) u110 110),Z818⟩,⟨Z1125,(R u108 Z3097 108),Z1125,Z1125⟩,⟨Z1470,Z3443,Z1470,Z1470⟩⟩,⟨⟨(R u91 Z544 91),(R u108 (R u100 Z2267 100) 108),Z5443,(R u91 Z544 91)⟩,⟨Z907,Z2811,(R (R (R Z7010 u70 70) u104 104) u110 110),Z907⟩,⟨Z1178,Z3202,Z1178,Z1178⟩,⟨Z1513,Z3613,Z1513,Z1513⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z1635,Z3861,(R u98 (R u65 Z70 65) 98)⟩,⟨Z681,Z2439,(R (R Z6072 u70 70) u104 104),Z681⟩,⟨Z1026,Z2877,Z7498,Z1026⟩,⟨(R u121 (R u91 Z1296 91) 121),Z3274,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R u101 Z1901 101),(R Z4883 u8 8),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z749,(R u98 Z2577 98),(R (R Z6893 u70 70) u104 104),Z749⟩,⟨Z1100,(R u121 Z2976 121),(R (R Z7773 u99 99) u104 104),Z1100⟩,⟨(R u91 Z1384 91),Z3351,(R u91 Z1384 91),(R u91 Z1384 91)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z2143 u34 34) u44 44),Z5323,(R u65 Z441 65)⟩,⟨Z827,(R u101 Z2734 101),(R (R Z6963 u70 70) u104 104),Z827⟩,⟨Z1134,(R u121 Z3132 121),Z1134,Z1134⟩,⟨Z1493,Z3465,Z1493,Z1493⟩⟩,⟨⟨(R u108 Z598 108),(R u101 Z2316 101),Z5596,(R u108 Z598 108)⟩,⟨Z930,Z2853,(R (R Z7014 u70 70) u104 104),Z930⟩,⟨Z1186,Z3219,Z1186,Z1186⟩,⟨Z1536,Z3649,Z1536,Z1536⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11103 ok11103)
