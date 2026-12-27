import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s39791 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 68727060930605) (lf 999876089399148556) (lf 155653)) (node (lf 53330676293657) (lf 141304359002305) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953526441) (lf 8855193843688383250456) (lf 12953526441) (lf 12953526441)) (node (lf 48934106603545) (lf 7896107289032050409536) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 113260302033030) (lf 62129856913457) (lf 7305703368091958116372) (lf 113260302033030)) (node (lf 6912548903) (lf 3359007) (lf 6912548903) (lf 6912548903)) (node (lf 9298023808194401697964) (lf 9150341751067296202780) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9298167940976811344028) (lf 9372026978707803340900) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 5838675991) (lf 16712114389) (lf 1153009474127659040) (lf 5838675991)) (node (lf 12685025453) (lf 3342675) (lf 12685025453) (lf 12685025453)) (node (lf 14295834757) (lf 9297933724652820332584) (lf 14295834757) (lf 14295834757)) (node (lf 123709958095008) (lf 98417028825120) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 85837127663781805736230924) (lf 139105067180253) (lf 1153024867290447932) (lf 85837127663781805736230924)) (node (lf 864788446912544936) (lf 3187075) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6376005711) (lf 8265006130714777223212) (lf 6376005711) (lf 6376005711)) (node (lf 66528037642343) (lf 6493947545257412608012) (lf 66528037642343) (lf 66528037642343)))) (node (node (node (lf 1204359) (lf 139104396091565) (lf 8781713105571002810380) (lf 1204359)) (node (lf 1008911880453079196) (lf 9482770506747171700928) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 138001394393243) (lf 6641611576436974796824) (lf 138001394393243) (lf 138001394393243)) (node (lf 66526426767385) (lf 9372062987713613070400) (lf 66526426767385) (lf 66526426767385))) (node (node (lf 5436219405) (lf 141303419363565) (lf 1062930883168305172) (lf 5436219405)) (node (lf 7046766631) (lf 3408175) (lf 7046766631) (lf 7046766631)) (node (lf 12953575611) (lf 9297969746852769595420) (lf 12953575611) (lf 12953575611)) (node (lf 105785658228184424395685918) (lf 720652914179440652) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 5972959257) (lf 2039929) (lf 990882084149657636) (lf 5972959257)) (node (lf 130304812884133) (lf 3162463) (lf 130304812884133) (lf 130304812884133)) (node (lf 1035941177416278150) (lf 9150422822457658785832) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 64328745918501) (lf 1071955129416925232) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 121508719763613) (lf 9335178535360133824700) (lf 122052099637328) (lf 121508719763613)) (node (lf 93091568025198314593337364) (lf 1080947480969371672) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7583965263) (lf 8855446056262632734764) (lf 7583965263) (lf 7583965263)) (node (lf 108807751488355205487820872) (lf 8191075021639542636556) (lf 108807751488355205487820872) (lf 108807751488355205487820872)))) (node (node (node (lf 1105927) (lf 69826438324327) (lf 792711605648752654) (lf 1105927)) (node (lf 55528894308389) (lf 3227913) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738221977629) (lf 8855337958876459368472) (lf 35738221977629) (lf 35738221977629)) (node (lf 14832853147) (lf 8486529204579442917448) (lf 14832853147) (lf 14832853147))) (node (node (lf 7748434236364146507923) (lf 958547) (lf 846761397710192666) (lf 7748434236364146507923)) (node (lf 1044931881915957412) (lf 3522875) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 70922862469153) (lf 9150548916650155622428) (lf 70922862469153) (lf 70922862469153)) (node (lf 9371954918370892693662) (lf 999897532962947084) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 102815008792731) (lf 2056315) (lf 96762929479728) (lf 102815008792731)) (node (lf 16040452263) (lf 3211625) (lf 16040452263) (lf 16040452263)) (node (lf 647245) (lf 9371846801737359360040) (lf 647245) (lf 647245)) (node (lf 134705812644005) (lf 129754385449040) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 86441664369572614550798358) (lf 9445881521099734106334) (lf 1153049056546455632) (lf 86441664369572614550798358)) (node (lf 516135) (lf 1135001672419401772) (lf 516135) (lf 516135)) (node (lf 64327403610133) (lf 8855401021365870575662) (lf 64327403610133) (lf 64327403610133)) (node (lf 132506789388489) (lf 792710505600253964) (lf 132506789388489) (lf 132506789388489)))) (node (node (node (lf 1155085) (lf 140203773485231) (lf 1044913185855504398) (lf 1155085)) (node (lf 125905692598437) (lf 3195157) (lf 125905692598437) (lf 125905692598437)) (node (lf 103916399665309) (lf 8855464059666025971736) (lf 103916399665309) (lf 103916399665309)) (node (lf 105181121531399715726917660) (lf 9150593983432754987092) (lf 105181121531399715726917660) (lf 105181121531399715726917660))) (node (node (lf 117110136283283) (lf 1859763) (lf 8117360113933724549152) (lf 117110136283283)) (node (lf 128655344107682) (lf 3227975) (lf 128655344107682) (lf 128655344107682)) (node (lf 141300197728417) (lf 7822194193255813709854) (lf 141300197728417) (lf 141300197728417)) (node (lf 70925010313297) (lf 1044933529370951694) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 51129237069845) (lf 68727732019293) (lf 9445723854422925869104) (lf 51129237069845)) (node (lf 62126769446957) (lf 3441009) (lf 62126769446957) (lf 62126769446957)) (node (lf 1925339) (lf 9150666016837537234984) (lf 1925339) (lf 1925339)) (node (lf 128108608643271) (lf 8559928838321111941132) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 122608365592719) (lf 70926889590881) (lf 122608365592719) (lf 122608365592719)) (node (lf 2023575) (lf 1135039055815114819) (lf 2023575) (lf 2023575)) (node (lf 48934106587207) (lf 9371909858729212428340) (lf 48934106587207) (lf 48934106587207)) (node (lf 16040960235) (lf 891789697402585100) (lf 16040960235) (lf 16040960235))))) (node (node (node (node (lf 155655) (lf 110016824881924623630630988) (lf 1152998479011446796) (lf 155655)) (node (lf 106113677910173) (lf 141304358904001) (lf 106113677910173) (lf 106113677910173)) (node (lf 16711622825) (lf 6641602569237720039448) (lf 16711622825) (lf 16711622825)) (node (lf 66526426882121) (lf 9371846814931498893376) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 122893) (lf 62129722695761) (lf 8191147083631627206676) (lf 122893)) (node (lf 11342766243) (lf 3178785) (lf 11342766243) (lf 11342766243)) (node (lf 9298023808193998979228) (lf 6862963500321660567580) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1826911) (lf 9372063014101892137072) (lf 1826911) (lf 1826911))) (node (node (lf 10268893319) (lf 16980549813) (lf 9445723845626832846880) (lf 10268893319)) (node (lf 11611185293) (lf 3424599) (lf 11611185293) (lf 11611185293)) (node (lf 116561924391044) (lf 7379508369780556333096) (lf 116561924391044) (lf 116561924391044)) (node (lf 140752589652128) (lf 846775147242684452) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 121506840682651) (lf 141304224719037) (lf 108857557385286) (lf 121506840682651)) (node (lf 1080969475564880040) (lf 3416479) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 7449731143) (lf 7896107278036934131756) (lf 7449731143) (lf 7449731143)) (node (lf 66527500754985) (lf 8117261023746805940236) (lf 66527500754985) (lf 66527500754985)))) (node (node (node (lf 106501) (lf 9298240007368016167116) (lf 666610815545278478) (lf 106501)) (node (lf 11208532131) (lf 9482761497348356702400) (lf 11208532131) (lf 11208532131)) (node (lf 1548349) (lf 8264952076524132401176) (lf 1548349) (lf 1548349)) (node (lf 103972048137830297449857048) (lf 9371900862525073948744) (lf 103972048137830297449857048) (lf 103972048137830297449857048))) (node (node (lf 5436219425) (lf 141303419363505) (lf 6493974574551758274586) (lf 5436219425)) (node (lf 7046766629) (lf 3424565) (lf 7046766629) (lf 7046766629)) (node (lf 12819325103) (lf 9298023790048298139676) (lf 12819325103) (lf 12819325103)) (node (lf 123710025162911) (lf 1112485874379390988) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 828750302635278484) (lf 113643749955258445950943320) (lf 1071946878650286116) (lf 828750302635278484)) (node (lf 1433647) (lf 3318163) (lf 1433647) (lf 1433647)) (node (lf 48933703852103) (lf 7822284270745919422504) (lf 48933703852103) (lf 48933703852103)) (node (lf 13134604255219359170596) (lf 103362079621180) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 121508719730829) (lf 70927023726655) (lf 140746079010896) (lf 121508719730829)) (node (lf 101716973625493) (lf 1080949679992307723) (lf 101716973625493) (lf 101716973625493)) (node (lf 101553901350691461298487368) (lf 9150611975841031946284) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 108807751488355205353373736) (lf 9445453618654073847820) (lf 108807751488355205353373736) (lf 108807751488355205353373736)))) (node (node (node (lf 10134610055) (lf 110620845065368920025317422) (lf 9445525677347623534606) (lf 10134610055)) (node (lf 88255274414894044227608610) (lf 3178765) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 68723839311901) (lf 7896161310237346398232) (lf 68723839311901) (lf 68723839311901)) (node (lf 14698569883) (lf 8855473093253559795784) (lf 14698569883) (lf 14698569883))) (node (node (lf 46731190542357) (lf 2023669) (lf 990876586591518746) (lf 46731190542357)) (node (lf 11745468579) (lf 3277117) (lf 11745468579) (lf 11745468579)) (node (lf 96718788228421268288176160) (lf 9298167905236374257692) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 53332690051153) (lf 1062947927746248716) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 120409073868947) (lf 8523833435) (lf 1062946276331094064) (lf 120409073868947)) (node (lf 131403384938639) (lf 3178861) (lf 131403384938639) (lf 131403384938639)) (node (lf 745551) (lf 9150539916047970631720) (lf 745551) (lf 745551)) (node (lf 15906676901) (lf 140749501890640) (lf 15906676901) (lf 15906676901))) (node (node (lf 105014166282395) (lf 9408965512754617893054) (lf 999920069864292440) (lf 105014166282395)) (node (lf 1564857) (lf 1008916274136809539) (lf 1564857) (lf 1564857)) (node (lf 12544308438262509879316) (lf 8264979113515059462196) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 128108474212521) (lf 8560081960708442816524) (lf 128108474212521) (lf 128108474212521)))) (node (node (node (lf 94568470126724) (lf 9372026984762366017710) (lf 1044913185855569934) (lf 94568470126724)) (node (lf 99517413499013) (lf 3326229) (lf 99517413499013) (lf 99517413499013)) (node (lf 139100906021021) (lf 9372062965723380514840) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103322218715) (lf 9371954913417183887446) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 99516071190661) (lf 8389599349) (lf 8781442900588476366880) (lf 99516071190661)) (node (lf 26941055082509) (lf 3162443) (lf 26941055082509) (lf 26941055082509)) (node (lf 141300197630113) (lf 9371846796239801221150) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332287299617) (lf 806241100255068180) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 18143888187405) (lf 70926889361469) (lf 891816085681651772) (lf 18143888187405)) (node (lf 7583834161) (lf 3391859) (lf 7583834161) (lf 7583834161)) (node (lf 5436448781) (lf 9372062974519473537064) (lf 5436448781) (lf 5436448781)) (node (lf 131407143526599) (lf 5903624713299868942348) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1318945) (lf 70926889394241) (lf 1318945) (lf 1318945)) (node (lf 3825639465) (lf 8855139800492854706200) (lf 3825639465) (lf 3825639465)) (node (lf 52232641470535) (lf 9298167918430513791028) (lf 52232641470535) (lf 52232641470535)) (node (lf 16040943843) (lf 8560181039900245147660) (lf 16040943843) (lf 16040943843))))) (node (node (node (node (lf 286731) (lf 110016824868412175078228012) (lf 8781641047976964751372) (lf 286731)) (node (lf 123708011454623) (lf 141304224751809) (lf 123708011454623) (lf 123708011454623)) (node (lf 11584834534455804051482) (lf 7822194189957278826520) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 66526963769429) (lf 9150593972437638709312) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 401423) (lf 62129722499121) (lf 846758099175309332) (lf 401423)) (node (lf 11745419427) (lf 3260709) (lf 11745419427) (lf 11745419427)) (node (lf 4362592287) (lf 9371720694350722990108) (lf 4362592287) (lf 4362592287)) (node (lf 53332690001951) (lf 639588116323221516) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 10671546503) (lf 991351) (lf 792723699739787300) (lf 10671546503)) (node (lf 15906218125) (lf 3277145) (lf 15906218125) (lf 15906218125)) (node (lf 1630279) (lf 8855247895680004816936) (lf 1630279) (lf 1630279)) (node (lf 15369789603) (lf 891811144321777712) (lf 15369789603) (lf 15369789603))) (node (node (lf 103914386186381) (lf 139104664527069) (lf 1062958370958999622) (lf 103914386186381)) (node (lf 483379) (lf 3383707) (lf 483379) (lf 483379)) (node (lf 7449731087) (lf 9150485875051465343020) (lf 7449731087) (lf 7449731087)) (node (lf 62129454227497) (lf 8781343810401557757964) (lf 62129454227497) (lf 62129454227497)))) (node (node (node (lf 2483134469) (lf 9298226494919463764140) (lf 6493974567954688507918) (lf 2483134469)) (node (lf 1859747) (lf 3260675) (lf 1859747) (lf 1859747)) (node (lf 68723839311931) (lf 9150395792063801491480) (lf 68723839311931) (lf 68723839311931)) (node (lf 8255152219) (lf 9150548940839411433544) (lf 8255152219) (lf 8255152219))) (node (node (lf 5570207763) (lf 141303419314353) (lf 7305703371390492999706) (lf 5570207763)) (node (lf 128104447402149) (lf 3359031) (lf 128104447402149) (lf 128104447402149)) (node (lf 17114325167) (lf 8855337961075482624028) (lf 17114325167) (lf 17114325167)) (node (lf 122610245099679) (lf 1112497969007476748) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 101165808427158) (lf 113643749955258445145505848) (lf 8117414165925346115632) (lf 101165808427158)) (node (lf 12819243183) (lf 3490145) (lf 12819243183) (lf 12819243183)) (node (lf 5973286983) (lf 9150449844055423057960) (lf 5973286983) (lf 5973286983)) (node (lf 128108474425509) (lf 12013207632) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 8117414155484147122316) (lf 115457138711704186634616894) (lf 1071977664975962192) (lf 8117414155484147122316)) (node (lf 6936804533563976614036) (lf 1080950779503951883) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14698586323) (lf 9372026947921477763116) (lf 14698586323) (lf 14698586323)) (node (lf 128108608659625) (lf 738667310608580620) (lf 128108608659625) (lf 128108608659625)))) (node (node (node (lf 13356032135) (lf 140203907735787) (lf 8191201123528620867598) (lf 13356032135)) (node (lf 88255274414894044227608580) (lf 3293453) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 68723570745373) (lf 8855401009271242670104) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725987057755) (lf 9298239987019668127816) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 83418980732527781374738436) (lf 2007219) (lf 1071941381092147226) (lf 83418980732527781374738436)) (node (lf 15772000419) (lf 3375425) (lf 15772000419) (lf 15772000419)) (node (lf 106115691323553) (lf 9372026939125384740892) (lf 106115691323553) (lf 106115691323553)) (node (lf 70925010329689) (lf 1153057303689166860) (lf 70925010329689) (lf 70925010329689))) (node (node (lf 981886983818403986) (lf 16980599003) (lf 999895880608448560) (lf 981886983818403986)) (node (lf 35737416622121) (lf 3309933) (lf 35737416622121) (lf 35737416622121)) (node (lf 876611) (lf 8855446054063609479208) (lf 876611) (lf 876611)) (node (lf 61029942616163) (lf 6051171644292049518604) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 105014166282383) (lf 70927023841345) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564851) (lf 1144024264971190283) (lf 1564851) (lf 1564851)) (node (lf 14295916693) (lf 8855301945472603127860) (lf 14295916693) (lf 14295916693)) (node (lf 136904835670185) (lf 7305757406889440149516) (lf 136904835670185) (lf 136904835670185)))) (node (node (node (lf 918828892453707908) (lf 9372022478413690945710) (lf 693635712381304852) (lf 918828892453707908)) (node (lf 6641602578041397330052) (lf 3162395) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115557073053) (lf 6420223628153316507676) (lf 106115557073053) (lf 106115557073053)) (node (lf 123709890928845) (lf 9298240000213807661152) (lf 123709890928845) (lf 123709890928845))) (node (node (lf 117110136283269) (lf 8389566565) (lf 8707709967489032486944) (lf 117110136283269)) (node (lf 59926672416781) (lf 3293515) (lf 59926672416781) (lf 59926672416781)) (node (lf 9445602264933595480224) (lf 6862963506918730334248) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 106390194929471084095471648) (lf 135800021450778) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 51131384602653) (lf 114852675792889672658419804) (lf 8781541995173441486908) (lf 51131384602653)) (node (lf 132503030849709) (lf 3252619) (lf 132503030849709) (lf 132503030849709)) (node (lf 1810637) (lf 7379508371979579588652) (lf 1810637) (lf 1810637)) (node (lf 9076843046387410583718) (lf 666609716033650700) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 35736342749209) (lf 70926084087873) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362543129) (lf 6346436649659320827928) (lf 4362543129) (lf 4362543129)) (node (lf 122609976533143) (lf 9372026952319524274228) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056427) (lf 76971720179724) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 77978150488493595035746308) (lf 130307900350637) (lf 9445732841830971326476) (lf 77978150488493595035746308)) (node (lf 123708011454617) (lf 141303956250817) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819341499) (lf 8855211858086892765208) (lf 12819341499) (lf 12819341499)) (node (lf 66526426865689) (lf 9150666030031676768320) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 401421) (lf 70926083956785) (lf 81369766690836) (lf 401421)) (node (lf 8486285992611741450374) (lf 3457321) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8523341883) (lf 6862999529118679597084) (lf 8523341883) (lf 8523341883)) (node (lf 69825364418591) (lf 806229005090111500) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 1253401) (lf 2040055) (lf 846766895268331556) (lf 1253401)) (node (lf 103915728511117) (lf 3244381) (lf 103915728511117) (lf 103915728511117)) (node (lf 127008023109831) (lf 7084387486198430908456) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 990890336124108848) (lf 1876069) (lf 1876069))) (node (node (lf 103914654638229) (lf 9445872513900345131228) (lf 8781650087062056714310) (lf 103914654638229)) (node (lf 1466515) (lf 3309953) (lf 1466515) (lf 1466515)) (node (lf 16040845519) (lf 8855392013067104190508) (lf 16040845519) (lf 16040845519)) (node (lf 66528037642313) (lf 7305631306099873546252) (lf 66528037642313) (lf 66528037642313)))) (node (node (node (lf 1155205) (lf 69826572574827) (lf 738668409583337486) (lf 1155205)) (node (lf 55528088969251) (lf 3547567) (lf 55528088969251) (lf 55528088969251)) (node (lf 33539064438813) (lf 7896107267041817853976) (lf 33539064438813) (lf 33539064438813)) (node (lf 104576584825608357357961242) (lf 8855446071655795523656) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 14161191059) (lf 1153054011731804336) (lf 8191147086930162090010) (lf 14161191059)) (node (lf 128105521160357) (lf 3359035) (lf 128105521160357) (lf 128105521160357)) (node (lf 35738221944865) (lf 8265096193911231774748) (lf 35738221944865) (lf 35738221944865)) (node (lf 9371954918371161194702) (lf 135799081926668) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 85232590831888008332066826) (lf 9445854497302812360888) (lf 891809488611885104) (lf 85232590831888008332066826)) (node (lf 105015240155279) (lf 3457381) (lf 105015240155279) (lf 105015240155279)) (node (lf 7047094345) (lf 8412616109902717845544) (lf 7047094345) (lf 7047094345)) (node (lf 134706081112293) (lf 122057803939920) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 17044242358287) (lf 141304358887615) (lf 1071978764487606352) (lf 17044242358287)) (node (lf 9002857884217955877012) (lf 864783491928686632) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698569875) (lf 7896107279136445759534) (lf 14698569875) (lf 14698569875)) (node (lf 136904835915977) (lf 8707601870102859120652) (lf 136904835915977) (lf 136904835915977)))) (node (node (node (lf 9740205152083657146372) (lf 140203907735759) (lf 8191246159524894654478) (lf 9740205152083657146372)) (node (lf 125905692565667) (lf 3244303) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115557187765) (lf 8855446045267516456984) (lf 106115557187765) (lf 106115557187765)) (node (lf 68725718556701) (lf 9372081006510169096264) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 83418980840616371656237060) (lf 2056419) (lf 6936768493214165762080) (lf 83418980840616371656237060)) (node (lf 15772115107) (lf 3522881) (lf 15772115107) (lf 15772115107)) (node (lf 106115557171361) (lf 6346436652957855711262) (lf 106115557171361) (lf 106115557171361)) (node (lf 70925010329633) (lf 806241099852414990) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 33537319477275) (lf 17114816699) (lf 1153018270220746800) (lf 33537319477275)) (node (lf 62126769446959) (lf 3260783) (lf 62126769446959) (lf 62126769446959)) (node (lf 1794253) (lf 8855464068462118993960) (lf 1794253) (lf 1794253)) (node (lf 108203214782563847118798918) (lf 639588118269378572) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 105014032031887) (lf 70927023743073) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564823) (lf 1080987063388209219) (lf 1564823) (lf 1564823)) (node (lf 16443416725) (lf 9298059832039456702516) (lf 16443416725) (lf 16443416725)) (node (lf 9150666052579047833768) (lf 8560136003903971360780) (lf 9150666052579047833768) (lf 9150666052579047833768)))) (node (node (node (lf 96217938911367) (lf 62129856946257) (lf 6493992585651732906004) (lf 96217938911367)) (node (lf 8412526040113556504708) (lf 3293467) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139100905971885) (lf 7379454319987958022172) (lf 139100905971885) (lf 139100905971885)) (node (lf 139103322218653) (lf 9372081019704308629600) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 7822230220957683957892) (lf 7852564533) (lf 999887084515360800) (lf 7822230220957683957892)) (node (lf 59927477723149) (lf 3244369) (lf 59927477723149) (lf 59927477723149)) (node (lf 680003) (lf 8412490009113151242280) (lf 680003) (lf 680003)) (node (lf 123710025212065) (lf 87966299349024) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 51131384569869) (lf 114852565098911132447113276) (lf 999902477678149692) (lf 51131384569869)) (node (lf 106114751766697) (lf 3449251) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832738445) (lf 7379535393577343860780) (lf 14832738445) (lf 14832738445)) (node (lf 62129454243941) (lf 8559955859918876213260) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 35736342732825) (lf 116061638501487749844697152) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953526453) (lf 7379454317788934766616) (lf 12953526453) (lf 12953526453)) (node (lf 1108007568553853078) (lf 9371846811632964010042) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727060930661) (lf 1062926485121794060) (lf 68727060930661) (lf 68727060930661)))))) (node (node (node (node (node (lf 286725) (lf 62129722466349) (lf 1044912086343942156) (lf 286725)) (node (lf 6510092321) (lf 141304358969585) (lf 6510092321) (lf 6510092321)) (node (lf 12953526425) (lf 9297915701458217795608) (lf 12953526425) (lf 12953526425)) (node (lf 53332287348809) (lf 8265042170506912530496) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 113261375774854) (lf 70926084202577) (lf 792714903646765076) (lf 113261375774854)) (node (lf 6912532515) (lf 3408159) (lf 6912532515) (lf 6912532515)) (node (lf 9298023808194401697948) (lf 9297915703657241051164) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9298167940976811278492) (lf 9150666050922397696102) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 5838725143) (lf 16712114357) (lf 999887084515426336) (lf 5838725143)) (node (lf 11879686285) (lf 3391829) (lf 11879686285) (lf 11879686285)) (node (lf 15369576581) (lf 9371720700947792756776) (lf 15369576581) (lf 15369576581)) (node (lf 1153045214564941984) (lf 990890335050367008) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 88521223397525) (lf 139105067180221) (lf 1044938474623008828) (lf 88521223397525)) (node (lf 8855301943827497320616) (lf 3219847) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 7449747535) (lf 9150449846254446313516) (lf 7449747535) (lf 7449747535)) (node (lf 62129454243913) (lf 7305604284502109274124) (lf 62129454243913) (lf 62129454243913)))) (node (node (node (lf 1335431) (lf 132507057627309) (lf 9445795892225754628108) (lf 1335431)) (node (lf 1008911880453079192) (lf 9482770506747171569856) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12819325083) (lf 7895990173451506008088) (lf 12819325083) (lf 12819325083)) (node (lf 103971162662587912732344344) (lf 9372081002112122585152) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 401441) (lf 132507192107185) (lf 1071938082557263892) (lf 401441)) (node (lf 3288670245) (lf 3211569) (lf 3288670245) (lf 3288670245)) (node (lf 12953575599) (lf 7084387479601361141788) (lf 12953575599) (lf 12953575599)) (node (lf 123710025195735) (lf 1112477078286237708) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 84628054252200188107210772) (lf 66528306077785) (lf 999889283538616356) (lf 84628054252200188107210772)) (node (lf 130303739076749) (lf 3211615) (lf 130303739076749) (lf 130303739076749)) (node (lf 1035945575462789254) (lf 9297996775047603634216) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 13134604257418583777378) (lf 1112497972228702268) (lf 13134604257418583777378) (lf 13134604257418583777378))) (node (node (lf 103914386137229) (lf 9445872510601273245884) (lf 127550328864848) (lf 103914386137229)) (node (lf 93091568007182266614972436) (lf 810733699330375708) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 7583965261) (lf 9150593961442522431532) (lf 7583965261) (lf 7583965261)) (node (lf 108807456308923179341512744) (lf 8560009903114404757516) (lf 108807456308923179341512744) (lf 108807456308923179341512744)))) (node (node (node (lf 122887) (lf 69826438291535) (lf 8117360104038119899150) (lf 122887)) (node (lf 55528894341157) (lf 3260681) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723839311925) (lf 9150485864056349065240) (lf 68723839311925) (lf 68723839311925)) (node (lf 14967070931) (lf 8855464086054305038408) (lf 14967070931) (lf 14967070931))) (node (node (lf 1220629) (lf 958515) (lf 8707709964190497603610) (lf 1220629)) (node (lf 1044936279962468516) (lf 3178813) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 96716463925156082222497824) (lf 9371909845535072895004) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 9371950412022486253726) (lf 1112511163147206668) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 120409073885339) (lf 8523849851) (lf 990888681219424304) (lf 120409073885339)) (node (lf 12819226767) (lf 3228009) (lf 12819226767) (lf 12819226767)) (node (lf 630851) (lf 7896161319033439420456) (lf 630851) (lf 630851)) (node (lf 15638241445) (lf 135805524607056) (lf 15638241445) (lf 15638241445))) (node (node (lf 86441664369572614550765582) (lf 9445881521099734106302) (lf 1071986461069115472) (lf 86441664369572614550765582)) (node (lf 516119) (lf 1135006070465912884) (lf 516119) (lf 516119)) (node (lf 12544200349672429731860) (lf 9150593962542034059310) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 132506789388457) (lf 792710506137124876) (lf 132506789388457) (lf 132506789388457)))) (node (node (node (lf 3020136461) (lf 140203773452463) (lf 1062927584633421838) (lf 3020136461)) (node (lf 99517145063557) (lf 3227925) (lf 99517145063557) (lf 99517145063557)) (node (lf 139100906021045) (lf 9150666008041444212760) (lf 139100906021045) (lf 139100906021045)) (node (lf 105181121517887267174711324) (lf 9372026969911710318676) (lf 105181121517887267174711324) (lf 105181121517887267174711324))) (node (node (lf 86321931657349) (lf 1728691) (lf 8191147090228696973344) (lf 86321931657349)) (node (lf 128655344124066) (lf 3260743) (lf 128655344124066) (lf 128655344124066)) (node (lf 106115288670369) (lf 8264916051025648255006) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332555735073) (lf 1062947927880466446) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 33537051025421) (lf 70926889558125) (lf 8707908134668730171440) (lf 33537051025421)) (node (lf 4362477609) (lf 3457393) (lf 4362477609) (lf 4362477609)) (node (lf 128657491869900) (lf 9298239969427482083368) (lf 128657491869900) (lf 128657491869900)) (node (lf 131407277777095) (lf 8707502790911056789516) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7010483411371519295630) (lf 70926889590849) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9076653869361316282518) (lf 6641530511643681980440) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 52232775721031) (lf 8412724202890844700724) (lf 52232775721031) (lf 52232775721031)) (node (lf 15906726115) (lf 891789697939456012) (lf 15906726115) (lf 15906726115))))) (node (node (node (node (lf 286727) (lf 110016824881924623630630956) (lf 8191345237617185357836) (lf 286727)) (node (lf 123705863954589) (lf 141304358772929) (lf 123705863954589) (lf 123705863954589)) (node (lf 16711622809) (lf 6862963498122637312024) (lf 16711622809) (lf 16711622809)) (node (lf 48934106505241) (lf 8265105220901695832128) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 2214715405) (lf 62129722695729) (lf 8707655917696434176020) (lf 2214715405)) (node (lf 11745435815) (lf 3178789) (lf 11745435815) (lf 11745435815)) (node (lf 1564735) (lf 7084324429206577840156) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 9372081028500401651824) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 14429659287) (lf 16443547861) (lf 9445732852826087604256) (lf 14429659287)) (node (lf 15906218149) (lf 3178841) (lf 15906218149) (lf 15906218149)) (node (lf 125358017413252) (lf 8264952085320225423400) (lf 125358017413252) (lf 125358017413252)) (node (lf 6913040483) (lf 98417297195044) (lf 6913040483) (lf 6913040483))) (node (node (lf 86322065875085) (lf 141304224653533) (lf 990900775847329862) (lf 86322065875085)) (node (lf 1080969475564863656) (lf 3441021) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 5302181903) (lf 8412616112101741101100) (lf 5302181903) (lf 5302181903)) (node (lf 57731273269289) (lf 8191048000041778364428) (lf 57731273269289) (lf 57731273269289)))) (node (node (node (lf 172037) (lf 9298240007368016167084) (lf 5903651735997144842254) (lf 172037)) (node (lf 1351843) (lf 3162371) (lf 1351843) (lf 1351843)) (node (lf 35738222026805) (lf 8412526029114077249560) (lf 35738222026805) (lf 35738222026805)) (node (lf 1794139) (lf 8265105225299742343240) (lf 1794139) (lf 1794139))) (node (node (lf 1204243) (lf 141303419347177) (lf 720660608143589402) (lf 1204243)) (node (lf 7046832169) (lf 3473717) (lf 7046832169) (lf 7046832169)) (node (lf 12819325087) (lf 9371810766343270563868) (lf 12819325087) (lf 12819325087)) (node (lf 140202833862863) (lf 891789696731340812) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 87971199107220) (lf 113643749955258445950943288) (lf 1153011673150914596) (lf 87971199107220)) (node (lf 11142112670088899641358) (lf 3342687) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 57729796874311) (lf 7896071247040891846696) (lf 57729796874311) (lf 57729796874311)) (node (lf 13134604257418583777316) (lf 135802303152188) (lf 13134604257418583777316) (lf 13134604257418583777316))) (node (node (lf 6936696433977169445004) (lf 69827243663455) (lf 999920069864292432) (lf 6936696433977169445004)) (node (lf 134702591025301) (lf 1080949679992627228) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839167571) (lf 8855473077860397006892) (lf 5839167571) (lf 5839167571)) (node (lf 132506789404901) (lf 6493992581253686394892) (lf 132506789404901) (lf 132506789404901)))) (node (node (node (lf 11208351879) (lf 110621361578709332567638062) (lf 7305757407988951777294) (lf 11208351879)) (node (lf 88255274378863047984037892) (lf 3195149) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 33538661785629) (lf 8265096191712208519192) (lf 33538661785629) (lf 33538661785629)) (node (lf 16846119067) (lf 9150620998433449492552) (lf 16846119067) (lf 16846119067))) (node (node (lf 46732801155093) (lf 2056437) (lf 999883785980477466) (lf 46732801155093)) (node (lf 12550791341) (lf 3309885) (lf 12550791341) (lf 12550791341)) (node (lf 96718788228421268019740704) (lf 9371954881531346681884) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 70925010329693) (lf 1112518859728715788) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 837756402579759250) (lf 8523833403) (lf 1071953475720052784) (lf 837756402579759250)) (node (lf 131404458745999) (lf 3195245) (lf 131404458745999) (lf 131404458745999)) (node (lf 876623) (lf 9371900844932887904296) (lf 876623) (lf 876623)) (node (lf 16443547813) (lf 5460875833932270125068) (lf 16443547813) (lf 16443547813))) (node (node (lf 122606352326811) (lf 2105473) (lf 1153042459476590680) (lf 122606352326811)) (node (lf 1515687) (lf 1080973869248479243) (lf 1515687) (lf 1515687)) (node (lf 12544308438262711230484) (lf 9297996781644673400884) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 136905372803273) (lf 8707655913298387664908) (lf 136905372803273) (lf 136905372803273)))) (node (node (node (lf 112160656171140) (lf 8855513644349823500462) (lf 9445723835731228196878) (lf 112160656171140)) (node (lf 125906229502117) (lf 3408153) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557138605) (lf 7895918118056491204636) (lf 106115557138605) (lf 106115557138605)) (node (lf 139103053766869) (lf 9372026971011221946454) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 117108257235077) (lf 8121131109) (lf 9445525687243228184608) (lf 117108257235077)) (node (lf 59926672416805) (lf 3195211) (lf 59926672416805) (lf 59926672416805)) (node (lf 7121298999747529801888) (lf 8855446048566051340318) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 70925010280481) (lf 98416223453204) (lf 70925010280481) (lf 70925010280481))) (node (node (lf 33537319477269) (lf 68727329366109) (lf 8117459208518689669180) (lf 33537319477269)) (node (lf 91882494649641645491191848) (lf 3424627) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 7315628109) (lf 9372080988917983051816) (lf 7315628109) (lf 7315628109)) (node (lf 131407143297191) (lf 6051198665889813790732) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 18144022470681) (lf 70926621089889) (lf 18144022470681) (lf 18144022470681)) (node (lf 3825639449) (lf 9297861658262689251352) (lf 3825639449) (lf 3825639449)) (node (lf 52232641372183) (lf 9371954894725486215220) (lf 52232641372183) (lf 52232641372183)) (node (lf 16846282987) (lf 8707754992490189996044) (lf 16846282987) (lf 16846282987))))) (node (node (node (node (lf 286739) (lf 110016824881924623227781164) (lf 8560289126291302236172) (lf 286739)) (node (lf 106113677893785) (lf 141304224686305) (lf 106113677893785) (lf 106113677893785)) (node (lf 11585104751533025091634) (lf 7895981166252251250712) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 53332287332377) (lf 9298167925027583557696) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 663567) (lf 70926084153425) (lf 8560136008302017871892) (lf 663567)) (node (lf 15503515811) (lf 3309861) (lf 15503515811) (lf 15503515811)) (node (lf 8523358271) (lf 7084333436405832597532) (lf 8523358271) (lf 8523358271)) (node (lf 69825498701903) (lf 806222408020246540) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 14429708439) (lf 1040503) (lf 8117360116132747804708) (lf 14429708439)) (node (lf 103915728511141) (lf 3490139) (lf 103915728511141) (lf 103915728511141)) (node (lf 98531217821735768226848834) (lf 9150395800859894513704) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15772475619) (lf 98418102501424) (lf 15772475619) (lf 15772475619))) (node (node (lf 121506572230797) (lf 139104664527037) (lf 1071965570347958342) (lf 121506572230797)) (node (lf 1482931) (lf 3408255) (lf 1482931) (lf 1482931)) (node (lf 14966972615) (lf 9371846803936382615596) (lf 14966972615) (lf 14966972615)) (node (lf 66527500738633) (lf 6051252709085342334988) (lf 66527500738633) (lf 66527500738633)))) (node (node (node (lf 2483200005) (lf 9298240007367613317292) (lf 7305631307199385174030) (lf 2483200005)) (node (lf 1351717) (lf 3318163) (lf 1351717) (lf 1351717)) (node (lf 33539064504365) (lf 9371756720948718764056) (lf 33539064504365) (lf 33539064504365)) (node (lf 6241869851) (lf 9298122893429356281928) (lf 6241869851) (lf 6241869851))) (node (node (lf 5570256915) (lf 1153054011731837160) (lf 792718202181648410) (lf 5570256915)) (node (lf 128104984289447) (lf 3408183) (lf 128104984289447) (lf 128104984289447)) (node (lf 17114325151) (lf 9150485866255372320796) (lf 17114325151) (lf 17114325151)) (node (lf 140202699612319) (lf 76971183071244) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 101165808427156) (lf 141303956283625) (lf 8191201142220318539824) (lf 101165808427156)) (node (lf 11879702671) (lf 3514795) (lf 11879702671) (lf 11879702671)) (node (lf 7047028807) (lf 9298023796645367906344) (lf 7047028807) (lf 7047028807)) (node (lf 15906676963) (lf 16576610384) (lf 15906676963) (lf 15906676963))) (node (node (lf 8117414157133615890572) (lf 141304358985967) (lf 1153042459476590672) (lf 8117414157133615890572)) (node (lf 9002857885867424759972) (lf 810740295393411083) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916691) (lf 9298276000423524368428) (lf 14295916691) (lf 14295916691)) (node (lf 136905372803303) (lf 8117306059743079727116) (lf 136905372803303) (lf 136905372803303)))) (node (node (node (lf 891803995751956615) (lf 132507192090799) (lf 8707709957593427836942) (lf 891803995751956615)) (node (lf 99517145063587) (lf 3326221) (lf 99517145063587) (lf 99517145063587)) (node (lf 95509714830349899919622172) (lf 9150548914451132366872) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 68725987057749) (lf 9372026963314640552008) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 83418980840616371656237074) (lf 2056439) (lf 1153006175592775706) (lf 83418980840616371656237074)) (node (lf 15772115117) (lf 3408193) (lf 15772115117) (lf 15772115117)) (node (lf 141300197744817) (lf 9298275991627431346204) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332690018337) (lf 806225706689396750) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 981886983952621714) (lf 16980598971) (lf 1044931877553242160) (lf 981886983952621714)) (node (lf 3288719401) (lf 3342701) (lf 3288719401) (lf 3288719401)) (node (lf 876635) (lf 9150593959243499175976) (lf 876635) (lf 876635)) (node (lf 61029942616135) (lf 6493893502061884063756) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 122606352326799) (lf 70927023808625) (lf 122606352326799) (lf 122606352326799)) (node (lf 1466535) (lf 1144024264971190339) (lf 1466535) (lf 1466535)) (node (lf 16443482325) (lf 9298023803242437673012) (lf 16443482325) (lf 16443482325)) (node (lf 9150666052579048063176) (lf 846753701128798220) (lf 9150666052579048063176) (lf 9150666052579048063176)))) (node (node (node (lf 1171471) (lf 1974385) (lf 6493974571253223391252) (lf 1171471)) (node (lf 8412526040113757855906) (lf 3195163) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 139101174472877) (lf 6641584557038233780252) (lf 139101174472877) (lf 139101174472877)) (node (lf 139103322218709) (lf 9372026976508780085344) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 6641530511650192507012) (lf 8389566549) (lf 891800692518862880) (lf 6641530511650192507012)) (node (lf 33538124849165) (lf 3342667) (lf 33538124849165) (lf 33538124849165)) (node (lf 9445602264933327044768) (lf 7084324435803647606824) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 106390194929471083827036192) (lf 806234503990509600) (lf 106390194929471083827036192) (lf 106390194929471083827036192))) (node (node (lf 33537050976269) (lf 114852675792889672658419772) (lf 9445624781828193304636) (lf 33537050976269)) (node (lf 106114751783081) (lf 3375481) (lf 106114751783081) (lf 106114751783081)) (node (lf 1941709) (lf 8264952087519248678956) (lf 1941709) (lf 1941709)) (node (lf 9076870068535266164902) (lf 666609716570521612) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 53328528793625) (lf 116061638510497148659695712) (lf 53328528793625) (lf 53328528793625)) (node (lf 8120705081) (lf 6641584554839210524696) (lf 8120705081) (lf 8120705081)) (node (lf 1108007568553951430) (lf 8265006138411358617658) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1941613) (lf 990868890010124300) (lf 1941613) (lf 1941613))))) (node (node (node (node (lf 1106053) (lf 139104127639725) (lf 8707908114877520871436) (lf 1106053)) (node (lf 864779649745649816) (lf 141303956119745) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 105016045559963) (lf 9150359763266782461976) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526963769417) (lf 9298239982621621616704) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 663565) (lf 111225898279995991730552880) (lf 990873288056635412) (lf 663565)) (node (lf 1384489) (lf 3522857) (lf 1384489) (lf 1384489)) (node (lf 4228243487) (lf 7084360458003596869660) (lf 4228243487) (lf 4228243487)) (node (lf 105785658228184424664186958) (lf 1112473779751305228) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 2214797333) (lf 2089207) (lf 8707709969688055742500) (lf 2214797333)) (node (lf 130304812916909) (lf 3277149) (lf 130304812916909) (lf 130304812916909)) (node (lf 127008023044231) (lf 7379535391378320605224) (lf 127008023044231) (lf 127008023044231)) (node (lf 59930162520101) (lf 999897535378866224) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 121506840682645) (lf 9445872513900345131196) (lf 8781713137456840015942) (lf 121506840682645)) (node (lf 1482805) (lf 3342721) (lf 1482805) (lf 1482805)) (node (lf 14966972559) (lf 9150539918246993887276) (lf 14966972559) (lf 14966972559)) (node (lf 66528037642281) (lf 720652911562194956) (lf 66528037642281) (lf 66528037642281)))) (node (node (node (lf 11074183301) (lf 69826572574823) (lf 6936768483318561112078) (lf 11074183301)) (node (lf 29140078338083) (lf 3383707) (lf 29140078338083) (lf 29140078338083)) (node (lf 68723570860077) (lf 8265042148516679974936) (lf 68723570860077) (lf 68723570860077)) (node (lf 14967087323) (lf 9150593976835685220424) (lf 14967087323) (lf 14967087323))) (node (node (lf 10403111059) (lf 1153054011597586608) (lf 8707655920994969059354) (lf 10403111059)) (node (lf 128105521225897) (lf 3391803) (lf 128105521225897) (lf 128105521225897)) (node (lf 70922862567473) (lf 8855392004271011168284) (lf 70922862567473) (lf 70922862567473)) (node (lf 8265145767599913156766) (lf 98415686647820) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 85232590957989897477251082) (lf 1153058410315284664) (lf 891809489148756016) (lf 85232590957989897477251082)) (node (lf 131404458762415) (lf 3359079) (lf 131404458762415) (lf 131404458762415)) (node (lf 7047159881) (lf 8486403086197690269736) (lf 7047159881) (lf 7047159881)) (node (lf 15906709733) (lf 135804584968272) (lf 15906709733) (lf 15906709733))) (node (node (lf 34636696870927) (lf 141304358756543) (lf 1153043558988234832) (lf 34636696870927)) (node (lf 516153) (lf 954855485616971816) (lf 516153) (lf 516153)) (node (lf 981902380739747986) (lf 8265042160611307880494) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 136904835915945) (lf 8781388846397831544844) (lf 136904835915945) (lf 136904835915945)))) (node (node (node (lf 106507) (lf 140203907735727) (lf 78071231807502) (lf 106507)) (node (lf 125906229436579) (lf 3293455) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557187757) (lf 9150593950447406153752) (lf 106115557187757) (lf 106115557187757)) (node (lf 105181121531399715726983244) (lf 8265105231896812109908) (lf 105181121531399715726983244) (lf 105181121531399715726983244))) (node (node (lf 86321931657363) (lf 2056403) (lf 7305703374689027883040) (lf 86321931657363)) (node (lf 102266259734690) (lf 3547567) (lf 102266259734690) (lf 102266259734690)) (node (lf 141300197728441) (lf 6862945487022662680606) (lf 141300197728441) (lf 141300197728441)) (node (lf 53332555800657) (lf 846775145766289422) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 51129505521691) (lf 16846119099) (lf 8191345257408394657840) (lf 51129505521691)) (node (lf 7583703087) (lf 3285391) (lf 7583703087) (lf 7583703087)) (node (lf 1925325) (lf 9150611973642008690728) (lf 1925325) (lf 1925325)) (node (lf 108203214782563847118798886) (lf 639588118806249484) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 122606218076303) (lf 70927023743041) (lf 122606218076303) (lf 122606218076303)) (node (lf 2023615) (lf 1144037459110920259) (lf 2023615) (lf 2023615)) (node (lf 1098999269653364884) (lf 9371846808334429126708) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9150666052578913616040) (lf 8707709956493916209164) (lf 9150666052578913616040) (lf 9150666052578913616040)))) (node (node (node (lf 113811198697607) (lf 62129856946225) (lf 738671708118220820) (lf 113811198697607)) (node (lf 8412526040113757855876) (lf 3326235) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139100905971869) (lf 8264898035527627112476) (lf 139100905971869) (lf 139100905971869)) (node (lf 139103053717661) (lf 8855473108646722584676) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 7822230220957885309060) (lf 7852433461) (lf 1044923081460154400) (lf 7822230220957885309060)) (node (lf 11068316686594672459788) (lf 3260753) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 811075) (lf 8486276985408123666472) (lf 811075) (lf 811075)) (node (lf 141302345490593) (lf 98417028759584) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 85835946946058649289785356) (lf 114852675792886373586534460) (lf 1044938474622943292) (lf 85835946946058649289785356)) (node (lf 132503030833321) (lf 3473785) (lf 132503030833321) (lf 132503030833321)) (node (lf 15906480269) (lf 8264979109117012951084) (lf 15906480269) (lf 15906480269)) (node (lf 66527500755045) (lf 8707529812508821061644) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 4362346525) (lf 141304359002361) (lf 4362346525) (lf 4362346525)) (node (lf 12416622761) (lf 7822176175558769311768) (lf 12416622761) (lf 12416622761)) (node (lf 9076798001593970114710) (lf 8855446063959214129210) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 62129722662989) (lf 1071933684510752780) (lf 62129722662989) (lf 62129722662989)))))) (node (node (node (node (node (lf 548869) (lf 68726792429613) (lf 1062926485121859596) (lf 548869)) (node (lf 87046201075363972919820312) (lf 141304358969537) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 16711688377) (lf 9371702677753190219800) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769431) (lf 8486403099391829803072) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 113261375897743) (lf 70926084202545) (lf 792714904183635988) (lf 113261375897743)) (node (lf 6912598055) (lf 3440927) (lf 6912598055) (lf 6912598055)) (node (lf 9298023808194401632412) (lf 9371702679952213475356) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9298154428528259072156) (lf 9298240003512342544486) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 10268893331) (lf 16980549861) (lf 1153009474127724576) (lf 10268893331)) (node (lf 15906250925) (lf 3490133) (lf 15906250925) (lf 15906250925)) (node (lf 15369674885) (lf 6862999535715749363752) (lf 15369674885) (lf 15369674885)) (node (lf 1153045214564941984) (lf 999897534305124384) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 88521223397517) (lf 139105067049149) (lf 1062952873400926268) (lf 88521223397517)) (node (lf 1080961229026328744) (lf 3375485) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 5436465167) (lf 9298023798844391161900) (lf 5436465167) (lf 5436465167)) (node (lf 62129454243881) (lf 693631313797922828) (lf 62129454243881) (lf 62129454243881)))) (node (node (node (lf 1335443) (lf 139104127590605) (lf 9445804899425009385484) (lf 1335443)) (node (lf 1008911880453062808) (lf 9482770506746634698944) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 16845856923) (lf 7084360455804573614104) (lf 16845856923) (lf 16845856923)) (node (lf 103972048106303450790821912) (lf 8265096218100487585864) (lf 103972048106303450790821912) (lf 103972048106303450790821912))) (node (node (lf 663585) (lf 141303419363561) (lf 1153002877057892372) (lf 663585)) (node (lf 57727649128485) (lf 3375413) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953575583) (lf 7822284264148849655836) (lf 12953575583) (lf 12953575583)) (node (lf 140202833862875) (lf 806234502648332300) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 88520954929301) (lf 70926621024345) (lf 1044925280483409956) (lf 88520954929301)) (node (lf 130304812884109) (lf 3244383) (lf 130304812884109) (lf 130304812884109)) (node (lf 1035945575865442438) (lf 9371783751342576058408) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 107598678076773038304280612) (lf 103359462211635) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 121506572181645) (lf 2089087) (lf 129749620555856) (lf 121506572181645)) (node (lf 93091568025196665124454420) (lf 954848888547205148) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7583965257) (lf 9371954890327439704108) (lf 7583965257) (lf 7583965257)) (node (lf 108807751456828358694338600) (lf 8707583855704349605900) (lf 108807751456828358694338600) (lf 108807751456828358694338600)))) (node (node (node (lf 581639) (lf 69826438291503) (lf 8191147080333092323342) (lf 581639)) (node (lf 55528894275589) (lf 3293449) (lf 55528894275589) (lf 55528894275589)) (node (lf 35738221912093) (lf 9298059816646293913624) (lf 35738221912093) (lf 35738221912093)) (node (lf 16846151899) (lf 9150611991234194735176) (lf 16846151899) (lf 16846151899))) (node (node (lf 29138736029715) (lf 1007699) (lf 891797393983979546) (lf 29138736029715)) (node (lf 1044936280432255142) (lf 3195197) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 96718788228421268288241712) (lf 8855446047466539712540) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1843297) (lf 1044933529236733964) (lf 1843297) (lf 1843297))) (node (node (lf 102815008776339) (lf 8389615707) (lf 999895880608383024) (lf 102815008776339)) (node (lf 16040583343) (lf 3260777) (lf 16040583343) (lf 16040583343)) (node (lf 745549) (lf 8265096200508301541416) (lf 745549) (lf 745549)) (node (lf 16443613413) (lf 130853897093200) (lf 16443613413) (lf 16443613413))) (node (node (lf 88521357615255) (lf 9445881521099733975230) (lf 1153051255569743952) (lf 88521357615255)) (node (lf 93696104730989123072213014) (lf 900825483422752832) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 102762974726248130400632852) (lf 9298239972726016966702) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136904835899593) (lf 8117360102938608271372) (lf 136904835899593) (lf 136904835899593)))) (node (node (node (lf 81000834017453136196747268) (lf 140203773255855) (lf 1071934784022380558) (lf 81000834017453136196747268)) (node (lf 125906229469349) (lf 3277077) (lf 125906229469349) (lf 125906229469349)) (node (lf 103916399599773) (lf 9298239960631389061144) (lf 103916399599773) (lf 103916399599773)) (node (lf 105181121531399715324264476) (lf 8855446079352376918102) (lf 105181121531399715324264476) (lf 105181121531399715324264476))) (node (node (lf 99516339658901) (lf 9224480056518695862450) (lf 8560081971703559094304) (lf 99516339658901)) (node (lf 1417261) (lf 3293511) (lf 1417261) (lf 1417261)) (node (lf 141300197695665) (lf 9150359766565317345310) (lf 141300197695665) (lf 141300197695665)) (node (lf 70925010313249) (lf 1071955127135223822) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 51129237069837) (lf 70926889492573) (lf 8781695110963702595632) (lf 51129237069837)) (node (lf 62126769446953) (lf 3482023) (lf 62126769446953) (lf 62126769446953)) (node (lf 6241787981) (lf 9372026945722454507560) (lf 6241787981) (lf 6241787981)) (node (lf 131407277777063) (lf 8781289767206029213708) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 8191210140627843104918) (lf 70926889525345) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1515577) (lf 7084252369413516525592) (lf 1515577) (lf 1515577)) (node (lf 52232775720983) (lf 8855446060660679245876) (lf 52232775720983) (lf 52232775720983)) (node (lf 16846266603) (lf 8117459182130410602508) (lf 16846266603) (lf 16846266603))))) (node (node (node (node (lf 548871) (lf 110016382146554406048989228) (lf 8560280119092047478796) (lf 548871)) (node (lf 106113677910169) (lf 141304224751857) (lf 106113677910169) (lf 106113677910169)) (node (lf 9150449853405299277976) (lf 7084324427007554584600) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 66526426882073) (lf 9150548936441364922432) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 3288457229) (lf 70926084186193) (lf 8781442893991406600212) (lf 3288457229)) (node (lf 11342766215) (lf 3195173) (lf 11342766215) (lf 11342766215)) (node (lf 4362592315) (lf 7379472334386467536924) (lf 4362592315) (lf 4362592315)) (node (lf 53332690034719) (lf 9372081032898448162936) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 10671546515) (lf 16443547829) (lf 8781695102167609573408) (lf 10671546515)) (node (lf 12684992653) (lf 3211609) (lf 12684992653) (lf 12684992653)) (node (lf 125358554284164) (lf 8412526037910170271784) (lf 125358554284164) (lf 125358554284164)) (node (lf 15504023779) (lf 1062947929356861476) (lf 15504023779) (lf 15504023779))) (node (node (lf 103914386186389) (lf 141304224653501) (lf 999907975236288582) (lf 103914386186389)) (node (lf 1466419) (lf 3539325) (lf 1466419) (lf 1466419)) (node (lf 7449862223) (lf 8486403088396713525292) (lf 7449862223) (lf 7449862223)) (node (lf 66528037642341) (lf 8559982881516640485388) (lf 66528037642341) (lf 66528037642341)))) (node (node (node (lf 303109) (lf 8855504637150434525356) (lf 6493947546356924235790) (lf 303109)) (node (lf 15235063971) (lf 3195139) (lf 15235063971) (lf 15235063971)) (node (lf 35738222026797) (lf 8486313005409049673752) (lf 35738222026797) (lf 35738222026797)) (node (lf 6376104027) (lf 8486466154184659615816) (lf 6376104027) (lf 6376104027))) (node (node (lf 1543675923) (lf 132507057856689) (lf 738675006653104154) (lf 1543675923)) (node (lf 89464347826477860678582308) (lf 3506485) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 17114325179) (lf 7822320292945868685340) (lf 17114325179) (lf 17114325179)) (node (lf 140202833862815) (lf 891811141905858572) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 828750302635278484) (lf 113643749955258445950812216) (lf 846773492338098224) (lf 828750302635278484)) (node (lf 91277957943850287122137102) (lf 3375457) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436416071) (lf 8265006128515753967656) (lf 5436416071) (lf 5436416071)) (node (lf 130307766132963) (lf 108863664291910) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 8117288054694580748428) (lf 69826438225983) (lf 1044956066809086032) (lf 8117288054694580748428)) (node (lf 103915996881045) (lf 1116978477548462108) (lf 103915996881045) (lf 103915996881045)) (node (lf 102157552558725185994768402) (lf 9150666019036560490540) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136904835916005) (lf 7305649320498383061004) (lf 136904835916005) (lf 136904835916005)))) (node (node (node (lf 13355835527) (lf 110621361578709332299202606) (lf 846754800640425998) (lf 13355835527)) (node (lf 88255274414891845003001860) (lf 3244301) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 68723570810925) (lf 9150539907251877609496) (lf 68723570810925) (lf 68723570810925)) (node (lf 9224371956933029675162) (lf 9371981927318366765128) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 46732801187861) (lf 2007267) (lf 1044919782925271066) (lf 46732801187861)) (node (lf 15772016813) (lf 3326269) (lf 15772016813) (lf 15772016813)) (node (lf 96718788228420168508112928) (lf 9150666010240467468316) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 53332690051105) (lf 1071955127001006092) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 981871590655615122) (lf 17114833147) (lf 1153018270220681264) (lf 981871590655615122)) (node (lf 8781505959783715618958) (lf 3244397) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 647179) (lf 8265105207707556298792) (lf 647179) (lf 647179)) (node (lf 9003074085041039229092) (lf 5682236762817187397644) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 88521357582479) (lf 70927023841401) (lf 1153043558988234840) (lf 88521357582479)) (node (lf 1515671) (lf 1080973869248479299) (lf 1515671) (lf 1515671)) (node (lf 14832804051) (lf 7822284277342989189172) (lf 14832804051) (lf 14832804051)) (node (lf 136905372803241) (lf 8781442889593360089100) (lf 136905372803241) (lf 136905372803241)))) (node (node (node (lf 112161729912964) (lf 9372026984762365821102) (lf 8781650056275731136526) (lf 112161729912964)) (node (lf 125905692565637) (lf 3424537) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115557138589) (lf 8264852999531353325596) (lf 106115557138589) (lf 106115557138589)) (node (lf 121510733455517) (lf 9150612004428334268512) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 117110136316053) (lf 8121131093) (lf 7305757417884556427296) (lf 117110136316053)) (node (lf 33538393350157) (lf 3244363) (lf 33538393350157) (lf 33538393350157)) (node (lf 9445602264933595545776) (lf 9372026940224896368670) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 70925010214945) (lf 806241100657721370) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 51129505521685) (lf 68727329366077) (lf 8191246184813662093372) (lf 51129505521685)) (node (lf 97318524526761) (lf 3506547) (lf 97318524526761) (lf 97318524526761)) (node (lf 6241755149) (lf 6862999537914772619308) (lf 6241755149) (lf 6241755149)) (node (lf 9076870068535266394310) (lf 6493920523659648335884) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 2214846493) (lf 70926621089857) (lf 2214846493) (lf 2214846493)) (node (lf 8120639541) (lf 6198817661073102192664) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038939215151126) (lf 9150666023434607001652) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1958123) (lf 8781541968785162420236) (lf 1958123) (lf 1958123))))) (node (node (node (node (lf 548883) (lf 132507057873125) (lf 8707863078881247084556) (lf 548883)) (node (lf 123705863938201) (lf 141304224686273) (lf 123705863938201) (lf 123705863938201)) (node (lf 94905178124558541550665754) (lf 8264916047727113371672) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426865737) (lf 9371954901322555981888) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 5436219407) (lf 70926084153393) (lf 8707709960891962720276) (lf 5436219407)) (node (lf 11745419399) (lf 3326245) (lf 11745419399) (lf 11745419399)) (node (lf 4228341807) (lf 8855220867485170778140) (lf 4228341807) (lf 4228341807)) (node (lf 53332689936415) (lf 639588120886624268) (lf 53332689936415) (lf 53332689936415))) (node (node (lf 14429642887) (lf 974951) (lf 8560081973902582349860) (lf 14429642887)) (node (lf 97318390243469) (lf 3178845) (lf 97318390243469) (lf 97318390243469)) (node (lf 98530627489893313900199942) (lf 9297969753449839362088) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504007331) (lf 135801497845808) (lf 15504007331) (lf 15504007331))) (node (node (lf 121508719730843) (lf 139104664395965) (lf 1153030364848586822) (lf 121508719730843)) (node (lf 1532083) (lf 3539327) (lf 1532083) (lf 1532083)) (node (lf 16040714439) (lf 7896161321232462676012) (lf 16040714439) (lf 16040714439)) (node (lf 66527500738601) (lf 6493974566855176880140) (lf 66527500738601) (lf 66527500738601)))) (node (node (node (lf 10000375941) (lf 1957999) (lf 720654011073822734) (lf 10000375941)) (node (lf 24741763391523) (lf 3326211) (lf 24741763391523) (lf 24741763391523)) (node (lf 33539064504349) (lf 7822284261949826400280) (lf 33539064504349) (lf 33539064504349)) (node (lf 6376087579) (lf 9371909869724328706120) (lf 6376087579) (lf 6376087579))) (node (node (lf 10134659219) (lf 1085498367919587504) (lf 792718202718519322) (lf 10134659219)) (node (lf 101716705222821) (lf 3424567) (lf 101716705222821) (lf 101716705222821)) (node (lf 1581121) (lf 9298059818845317169180) (lf 1581121) (lf 1581121)) (node (lf 140202699579551) (lf 98415686582284) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1269787) (lf 141303956185273) (lf 8707709976285125509168) (lf 1269787)) (node (lf 16040468655) (lf 3539297) (lf 16040468655) (lf 16040468655)) (node (lf 57730333810761) (lf 9371810772940340330536) (lf 57730333810761) (lf 57730333810761)) (node (lf 130307497681061) (lf 120958292295760) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1302559) (lf 141304358985951) (lf 1044957166320730192) (lf 1302559)) (node (lf 9002857885867424759956) (lf 810740296400142376) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698602707) (lf 9372062976718496792620) (lf 14698602707) (lf 14698602707)) (node (lf 132506789404873) (lf 8191093036038052151308) (lf 132506789404873) (lf 132506789404873)))) (node (node (node (lf 335897) (lf 140203907735783) (lf 9445579720543152078862) (lf 335897)) (node (lf 125905424130211) (lf 3162383) (lf 125905424130211) (lf 125905424130211)) (node (lf 95509714816837451367415836) (lf 9371909843336049639448) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 53332555767837) (lf 9298276015816687157320) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 83418980840614172431630340) (lf 2023635) (lf 6493992592248802672672) (lf 83418980840614172431630340)) (node (lf 12550791331) (lf 3440961) (lf 12550791331) (lf 12550791331)) (node (lf 141300197744801) (lf 9372062967922403770396) (lf 141300197744801) (lf 141300197744801)) (node (lf 70925010329681) (lf 806232303759261710) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 1286173) (lf 17114816747) (lf 1062946276331159600) (lf 1286173)) (node (lf 62125695688745) (lf 3162479) (lf 62125695688745) (lf 62125695688745)) (node (lf 99740291233317385855844362) (lf 9298167911833444024360) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 61029942616103) (lf 6936615359831718608908) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 122608365609119) (lf 70927023808609) (lf 122608365609119) (lf 122608365609119)) (node (lf 1466519) (lf 1080981565829988363) (lf 1466519) (lf 1466519)) (node (lf 14832803989) (lf 8486403092794760036404) (lf 14832803989) (lf 14832803989)) (node (lf 9150666052579048063144) (lf 846753701665669132) (lf 9150666052579048063144) (lf 9150666052579048063144)))) (node (node (node (lf 3154370575) (lf 62129856946281) (lf 720657309608706068) (lf 3154370575)) (node (lf 8412490009117514285188) (lf 3244315) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139101174472861) (lf 6862945485923151052828) (lf 139101174472861) (lf 139101174472861)) (node (lf 123709890928797) (lf 9298276029010826690656) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 7822122132367603810436) (lf 8389566517) (lf 87966836457504) (lf 7822122132367603810436)) (node (lf 59927477723173) (lf 3178833) (lf 59927477723173) (lf 59927477723173)) (node (lf 9445602263833815416992) (lf 7379472340983537303592) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 106390194929469984315408416) (lf 806241101060374560) (lf 106390194929469984315408416) (lf 106390194929469984315408416))) (node (node (lf 51129237020685) (lf 114852675792889672658288700) (lf 103359999246396) (lf 51129237020685)) (node (lf 132503030849705) (lf 3408249) (lf 132503030849705) (lf 132503030849705)) (node (lf 1679501) (lf 9297969755648862617644) (lf 1679501) (lf 1679501)) (node (lf 9076870067985174806694) (lf 8117234002149041668108) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 4362346527) (lf 116061638510497148122693696) (lf 4362346527) (lf 4362346527)) (node (lf 8120639529) (lf 6862945483724127797272) (lf 8120639529) (lf 8120639529)) (node (lf 1108007568553951382) (lf 9298023806540972556346) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 62129722712165) (lf 999876089399083020) (lf 62129722712165) (lf 62129722712165))))) (node (node (node (node (lf 1204357) (lf 139104396091621) (lf 8781695091172493295628) (lf 1204357)) (node (lf 1008894837821505688) (lf 141303419248833) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12685107355) (lf 9297933715856727310360) (lf 12685107355) (lf 12685107355)) (node (lf 53332287234073) (lf 9372026958916594040896) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 3288604685) (lf 111225898279994892218925104) (lf 999880487445594132) (lf 3288604685)) (node (lf 2751782949) (lf 3457325) (lf 2751782949) (lf 2751782949)) (node (lf 8523341871) (lf 8855247889082935050268) (lf 8523341871) (lf 8523341871)) (node (lf 105784551419033653416149022) (lf 720652909616037900) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 48930482233365) (lf 2023655) (lf 891802891542118436) (lf 48930482233365)) (node (lf 130304007577741) (lf 3293533) (lf 130304007577741) (lf 130304007577741)) (node (lf 1035945575865450695) (lf 8264979106917989695528) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 64328745951333) (lf 1044933531652653104) (lf 64328745951333) (lf 64328745951333))) (node (node (lf 103914654638221) (lf 9445872513900345000124) (lf 9445795924111591833670) (lf 103914654638221)) (node (lf 33538661720085) (lf 810731499300257803) (lf 33538661720085) (lf 33538661720085)) (node (lf 16040714383) (lf 8855401020266358947884) (lf 16040714383) (lf 16040714383)) (node (lf 62129453998121) (lf 720652912099065868) (lf 62129453998121) (lf 62129453998121)))) (node (node (node (lf 1220741) (lf 62129856897071) (lf 7305703364793423233038) (lf 1220741)) (node (lf 29140078370853) (lf 3178761) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723570860061) (lf 8412616101106624823320) (lf 68723570860061) (lf 68723570860061)) (node (lf 14832853203) (lf 9298167929425630068808) (lf 14832853203) (lf 14832853203))) (node (node (lf 14161207443) (lf 1007733) (lf 8781442897289941483546) (lf 14161207443)) (node (lf 828759099802173604) (lf 3440955) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 70922862567457) (lf 8265105201110486532124) (lf 70922862567457) (lf 70922862567457)) (node (lf 9371954918371161194654) (lf 135799081992204) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 85232590957988797898440714) (lf 1121531563521933496) (lf 8117459201921619902512) (lf 85232590957988797898440714)) (node (lf 131403519221903) (lf 3424615) (lf 131403519221903) (lf 131403519221903)) (node (lf 15638012103) (lf 8855337967672552390696) (lf 15638012103) (lf 15638012103)) (node (lf 130307766132901) (lf 127555362160720) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 52228882915343) (lf 140204578824415) (lf 1062977062656868432) (lf 52228882915343)) (node (lf 466983) (lf 1116985074618007563) (lf 466983) (lf 466983)) (node (lf 1744981) (lf 8486403089496225153070) (lf 1744981) (lf 1744981)) (node (lf 128108608430249) (lf 6936768482219049484300) (lf 128108608430249) (lf 128108608430249)))) (node (node (node (lf 122891) (lf 132507191861423) (lf 990869989521752078) (lf 122891)) (node (lf 99517413531813) (lf 3326223) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557187741) (lf 9298167903037351002136) (lf 106115557187741) (lf 106115557187741)) (node (lf 105180088500219139439820828) (lf 9150548947436481200212) (lf 105180088500219139439820828) (lf 105180088500219139439820828))) (node (node (lf 99516071190675) (lf 2056371) (lf 792721500716531744) (lf 99516071190675)) (node (lf 128654538801314) (lf 3162439) (lf 128654538801314) (lf 128654538801314)) (node (lf 106115557105825) (lf 7084306415907579953182) (lf 106115557105825) (lf 106115557105825)) (node (lf 70925010313305) (lf 98415820800014) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 15944730714125) (lf 2072701) (lf 8707854091473201627184) (lf 15944730714125)) (node (lf 35737416605737) (lf 3309935) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794255) (lf 8855473075661373751336) (lf 1794255) (lf 1794255)) (node (lf 108203214755541699262988326) (lf 8117206980551277395980) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 122608365592731) (lf 70927023611969) (lf 122608365592731) (lf 122608365592731)) (node (lf 1368215) (lf 1117024657037197379) (lf 1368215) (lf 1368215)) (node (lf 1761367) (lf 8855392017465150701620) (lf 1761367) (lf 1761367)) (node (lf 1925227) (lf 8781496932788888633356) (lf 1925227) (lf 1925227)))) (node (node (node (lf 113811198828687) (lf 70926084202601) (lf 8781388850795878055956) (lf 113811198828687)) (node (lf 1368103) (lf 3391773) (lf 1368103) (lf 1368103)) (node (lf 139100905906333) (lf 8412471988117571960860) (lf 139100905906333) (lf 139100905906333)) (node (lf 9298167940976811344076) (lf 9150621013826612281444) (lf 9298167940976811344076) (lf 9298167940976811344076))) (node (node (lf 1237015) (lf 16980582645) (lf 1062937480238071840) (lf 1237015)) (node (lf 11068532865974057410572) (lf 3293521) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14295867593) (lf 8855211866882985787432) (lf 14295867593) (lf 14295867593)) (node (lf 141302345474209) (lf 87968916832288) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 85837127663781805736280084) (lf 141304224768221) (lf 1062952873400860732) (lf 85837127663781805736280084)) (node (lf 132504104607917) (lf 3506553) (lf 132504104607917) (lf 132504104607917)) (node (lf 1695823) (lf 9297996777246626889772) (lf 1695823) (lf 1695823)) (node (lf 57731273498697) (lf 8781316788803793485836) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 6509830173) (lf 141304359002353) (lf 6509830173) (lf 6509830173)) (node (lf 12416622745) (lf 7895963151853741735960) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348821) (lf 9298167921729048674362) (lf 53332287348821) (lf 53332287348821)) (node (lf 62129722662957) (lf 1152998479011381260) (lf 62129722662957) (lf 62129722662957)))))) (node (node (node (node (node (lf 90119) (lf 59930162339885) (lf 1071933684510818316) (lf 90119)) (node (lf 88521357631641) (lf 141304358904033) (lf 88521357631641) (lf 88521357631641)) (node (lf 12416524441) (lf 6420241640352802766872) (lf 12416524441) (lf 12416524441)) (node (lf 53332287348761) (lf 9150485886046581620800) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 927837191354310790) (lf 70926084186217) (lf 8117360107336654782484) (lf 927837191354310790)) (node (lf 6912532487) (lf 3490079) (lf 6912532487) (lf 6912532487)) (node (lf 9298010295745849426076) (lf 6641602571436743295004) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9298167940976408625308) (lf 9298276037806919712880) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 10671562903) (lf 16980549845) (lf 8191345248612301635616) (lf 10671562903)) (node (lf 12684992677) (lf 3359063) (lf 12684992677) (lf 12684992677)) (node (lf 125358554317000) (lf 7084360464600666636328) (lf 125358554317000) (lf 125358554317000)) (node (lf 140752589668512) (lf 806241101328810020) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 103914654638235) (lf 141304224719069) (lf 8707854098070271393852) (lf 103914654638235)) (node (lf 1080969475564880044) (lf 3391869) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6375989319) (lf 9371810775139363586092) (lf 6375989319) (lf 6375989319)) (node (lf 66527500755017) (lf 693631314334793740) (lf 66527500755017) (lf 66527500755017)))) (node (node (node (lf 89070240841860) (lf 139104127590573) (lf 6493920524759159963662) (lf 89070240841860)) (node (lf 1335331) (lf 9482770504547611443392) (lf 1335331) (lf 1335331)) (node (lf 9224227824150620029082) (lf 7379508360984463310872) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 103972048137830297584074776) (lf 9298113886230101524552) (lf 103972048137830297584074776) (lf 103972048137830297584074776))) (node (node (lf 663601) (lf 132507192074417) (lf 990873288056700948) (lf 663601)) (node (lf 3825541157) (lf 3391797) (lf 3825541157) (lf 3825541157)) (node (lf 17114341567) (lf 8855301932278463594524) (lf 17114341567) (lf 17114341567)) (node (lf 123710025162959) (lf 806241099718197260) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 101715631349909) (lf 66527500640313) (lf 1062939679261327396) (lf 101715631349909)) (node (lf 8707709976289488437388) (lf 3277151) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1646665) (lf 7379562412976084877352) (lf 1646665) (lf 1646665)) (node (lf 13134568226422340206628) (lf 103366106153020) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 121508719730837) (lf 70927023726687) (lf 130849266401360) (lf 121508719730837)) (node (lf 103916265447573) (lf 1008892084880957468) (lf 103916265447573) (lf 103916265447573)) (node (lf 7584096337) (lf 8486529189186280128556) (lf 7584096337) (lf 7584096337)) (node (lf 108807751488355205487591464) (lf 8781370831999322030092) (lf 108807751488355205487591464) (lf 108807751488355205487591464)))) (node (node (node (lf 4764852231) (lf 110621361578709332567834702) (lf 8560081961807954444302) (lf 4764852231)) (node (lf 88253503491431971867082756) (lf 3326217) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723839311917) (lf 9371846792941266337816) (lf 68723839311917) (lf 68723839311917)) (node (lf 14967070875) (lf 9371972920119112007752) (lf 14967070875) (lf 14967070875))) (node (node (lf 29139004497941) (lf 111830139851395718072385586) (lf 84668301574170) (lf 29139004497941)) (node (lf 1044936280432255140) (lf 3244349) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 96718788228421268288241696) (lf 9150593952646429409308) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 53332690051161) (lf 1112516660705427468) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 120409073901723) (lf 8389615675) (lf 1044931877553176624) (lf 120409073901723)) (node (lf 16040452239) (lf 3309929) (lf 16040452239) (lf 16040452239)) (node (lf 876621) (lf 8486457129393218813992) (lf 876621) (lf 876621)) (node (lf 134706081079461) (lf 135805658841168) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 88521357615247) (lf 9445881518900173848766) (lf 1153052355081388112) (lf 88521357615247)) (node (lf 1515699) (lf 1080969471201902603) (lf 1515699) (lf 1515699)) (node (lf 12544308436063486623764) (lf 7084387492795500675124) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 136904835899561) (lf 8191147079233580695564) (lf 136904835899561) (lf 136904835899561)))) (node (node (node (lf 112711552966797) (lf 9372026984762366017742) (lf 1152999578523009038) (lf 112711552966797)) (node (lf 125905424130181) (lf 3293461) (lf 125905424130181) (lf 125905424130181)) (node (lf 139100906021037) (lf 9372026936926361485336) (lf 139100906021037) (lf 139100906021037)) (node (lf 123709890978005) (lf 9150593984532266614870) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 117108525703317) (lf 2007157) (lf 8707655924293503942688) (lf 117108525703317)) (node (lf 33538393350181) (lf 3342663) (lf 33538393350181) (lf 33538393350181)) (node (lf 141300197695649) (lf 7379508364282998194206) (lf 141300197695649) (lf 141300197695649)) (node (lf 70925010280529) (lf 1153019920428040206) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 51131384569883) (lf 70926889492541) (lf 8781713125362212110384) (lf 51131384569883)) (node (lf 7583703081) (lf 3359091) (lf 7583703081) (lf 7583703081)) (node (lf 7315529805) (lf 9298275998224501112872) (lf 7315529805) (lf 7315529805)) (node (lf 128108608413863) (lf 9445372553860781031436) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 8191210140077751713934) (lf 70926889525313) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362543157) (lf 8264843990133075312664) (lf 4362543157) (lf 4362543157)) (node (lf 48934106488855) (lf 9150593965840568942644) (lf 48934106488855) (lf 48934106488855)) (node (lf 1941739) (lf 8191246158425383026700) (lf 1941739) (lf 1941739))))) (node (node (node (node (lf 155659) (lf 110016824881924623630434348) (lf 8707854071681992327180) (lf 155659)) (node (lf 123705863954585) (lf 141304224751841) (lf 123705863954585) (lf 123705863954585)) (node (lf 1531963) (lf 7379472332187444281368) (lf 1531963) (lf 1531963)) (node (lf 53332287332425) (lf 8855446067257749012544) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 270351) (lf 70926084186161) (lf 9445525680646158417940) (lf 270351)) (node (lf 15503532199) (lf 3227941) (lf 15503532199) (lf 15503532199)) (node (lf 4362592303) (lf 9297933718055750565916) (lf 4362592303) (lf 4362592303)) (node (lf 69825498701911) (lf 98418102820912) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 14429642899) (lf 16443416757) (lf 6936768495413189017636) (lf 14429642899)) (node (lf 15906349229) (lf 3227993) (lf 15906349229) (lf 15906349229)) (node (lf 125358554316932) (lf 8486313014205142695976) (lf 125358554316932) (lf 125358554316932)) (node (lf 15772459235) (lf 846775148047990832) (lf 15772459235) (lf 15772459235))) (node (node (lf 121506572230805) (lf 141304224522429) (lf 1044943972181082182) (lf 121506572230805)) (node (lf 434227) (lf 3359103) (lf 434227) (lf 434227)) (node (lf 6375989263) (lf 8855337969871575646252) (lf 6375989263) (lf 6375989263)) (node (lf 62129454227529) (lf 8707556834106585333772) (lf 62129454227529) (lf 62129454227529)))) (node (node (node (lf 1409392645) (lf 9298240007368015970476) (lf 693632413309550606) (lf 1409392645)) (node (lf 1368227) (lf 3227907) (lf 1368227) (lf 1368227)) (node (lf 35738222026781) (lf 8855247886883911794712) (lf 35738222026781) (lf 35738222026781)) (node (lf 6241869907) (lf 8855401035659521736776) (lf 6241869907) (lf 6241869907))) (node (node (lf 1812111379) (lf 141303419347121) (lf 6936768489915630878746) (lf 1812111379)) (node (lf 97318121824421) (lf 3522869) (lf 97318121824421) (lf 97318121824421)) (node (lf 12819226783) (lf 8265042150715703230492) (lf 12819226783) (lf 12819226783)) (node (lf 140202699612375) (lf 891789700019830796) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 101165338640532) (lf 113643491687329514818043960) (lf 846773492874969136) (lf 101165338640532)) (node (lf 11879702695) (lf 3440993) (lf 11879702695) (lf 11879702695)) (node (lf 57730333745223) (lf 8855301938875533361192) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241507) (lf 135802974240838) (lf 15638241507) (lf 15638241507))) (node (node (lf 8117414157133615939732) (lf 115457138711704186634747966) (lf 1062970465587003472) (lf 8117414157133615939732)) (node (lf 134702859460757) (lf 1144000075715338268) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430150867) (lf 9298239971626505338924) (lf 14430150867) (lf 14430150867)) (node (lf 128108608659657) (lf 738667310071709708) (lf 128108608659657) (lf 128108608659657)))) (node (node (node (lf 13355901063) (lf 110621361574202983892762670) (lf 846754801177296910) (lf 13355901063)) (node (lf 88255274414894044026257412) (lf 3260685) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 68723570810909) (lf 8265105198911463276568) (lf 68723570810909) (lf 68723570810909)) (node (lf 1810525) (lf 9150666034429723279432) (lf 1810525) (lf 1810525))) (node (node (lf 83417800140907063963435012) (lf 2007251) (lf 1062934181703188506) (lf 83417800140907063963435012)) (node (lf 12550774947) (lf 3350935) (lf 12550774947) (lf 12550774947)) (node (lf 106115691421857) (lf 9298239962830412316700) (lf 106115691421857) (lf 106115691421857)) (node (lf 53332690018385) (lf 1153019920293822476) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 981886983952629915) (lf 16980599019) (lf 990888681219489840) (lf 981886983952629915)) (node (lf 1450033) (lf 3260781) (lf 1450033) (lf 1450033)) (node (lf 745539) (lf 9150548923247225389096) (lf 745539) (lf 745539)) (node (lf 1892455) (lf 5903597691702104670220) (lf 1892455) (lf 1892455))) (node (node (lf 122606352326807) (lf 70927023841393) (lf 9445732885811436437596) (lf 122606352326807)) (node (lf 2023609) (lf 1135017065582231619) (lf 2023609) (lf 2023609)) (node (lf 121510330785941) (lf 8265006135112823734324) (lf 121510330785941) (lf 121510330785941)) (node (lf 132506789159081) (lf 9445525676248111906828) (lf 132506789159081) (lf 132506789159081)))) (node (node (node (lf 112161730035853) (lf 9372026984762097385646) (lf 693635711844433940) (lf 112161730035853)) (node (lf 125906229436549) (lf 3490073) (lf 125906229436549) (lf 125906229436549)) (node (lf 139101174472885) (lf 9371657643955939688476) (lf 139101174472885) (lf 139101174472885)) (node (lf 139103053766813) (lf 9150666047623862812768) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 117110136348821) (lf 8121131061) (lf 846764696245076000) (lf 117110136348821)) (node (lf 59927477755949) (lf 3260747) (lf 59927477755949) (lf 59927477755949)) (node (lf 9445602264933595545760) (lf 6641602578033813061672) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 106390194929471084095537184) (lf 98416626106394) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 33537319477261) (lf 68726792364093) (lf 8707755018878469062716) (lf 33537319477261)) (node (lf 106114751783085) (lf 3539315) (lf 106114751783085) (lf 106114751783085)) (node (lf 7315496973) (lf 7084360466799689891884) (lf 7315496973) (lf 7315496973)) (node (lf 9076870068535266394278) (lf 7305577262904345001996) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 35736342749213) (lf 70926620958785) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362543145) (lf 6346391613663047041048) (lf 4362543145) (lf 4362543145)) (node (lf 122609976631495) (lf 9298239976024551850036) (lf 122609976631495) (lf 122609976631495)) (node (lf 1925347) (lf 9445624755439914237964) (lf 1925347) (lf 1925347))))) (node (node (node (node (lf 548899) (lf 139104127639781) (lf 8781650055176219508748) (lf 548899)) (node (lf 123708011454621) (lf 141303956250849) (lf 123708011454621) (lf 123708011454621)) (node (lf 11585104751532957909018) (lf 8412490000317058220056) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 48933972287513) (lf 8855473088855513284672) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 270349) (lf 62129454063665) (lf 891794095449096212) (lf 270349)) (node (lf 15503581351) (lf 3424553) (lf 15503581351) (lf 15503581351)) (node (lf 4228341791) (lf 9297942725255005323292) (lf 4228341791) (lf 4228341791)) (node (lf 69825498701855) (lf 1112467182681440268) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 7895918115861830975622) (lf 974935) (lf 8707655926492527198244) (lf 7895918115861830975622)) (node (lf 130304007577765) (lf 3195229) (lf 130304007577765) (lf 130304007577765)) (node (lf 98531217785703672605851654) (lf 9371756729744811786280) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1053968771944571042) (lf 98418102566960) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 88521223348365) (lf 139104127525053) (lf 8707863110767084290118) (lf 88521223348365)) (node (lf 1466531) (lf 3277185) (lf 1466531) (lf 1466531)) (node (lf 13893165199) (lf 8265096202707324796972) (lf 13893165199) (lf 13893165199)) (node (lf 57731139051561) (lf 6936696424625011425292) (lf 57731139051561) (lf 57731139051561)))) (node (node (node (lf 11074117765) (lf 62129856929895) (lf 8707583856803861233678) (lf 11074117765)) (node (lf 29139809902627) (lf 3514795) (lf 29139809902627) (lf 29139809902627)) (node (lf 68723570860085) (lf 8855301930079440338968) (lf 68723570860085) (lf 68723570860085)) (node (lf 6107586587) (lf 8486511190180933402696) (lf 6107586587) (lf 6107586587))) (node (node (lf 10403094675) (lf 1153054011731837104) (lf 8117360110635189665818) (lf 10403094675)) (node (lf 128104984289445) (lf 3522871) (lf 128104984289445) (lf 128104984289445)) (node (lf 70922862583857) (lf 9371846795140289593372) (lf 70922862583857) (lf 70922862583857)) (node (lf 140202699514015) (lf 76973800554508) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 32437673631771) (lf 1153058410315284712) (lf 9445579739234849751088) (lf 32437673631771)) (node (lf 97318524477583) (lf 3424613) (lf 97318524477583) (lf 97318524477583)) (node (lf 5973352521) (lf 7896107275837910876200) (lf 5973352521) (lf 5973352521)) (node (lf 15369789605) (lf 135804450734160) (lf 15369789605) (lf 15369789605))) (node (node (lf 52229017165851) (lf 141304358887647) (lf 1062971565098647632) (lf 52229017165851)) (node (lf 9002839869819446395028) (lf 864783491727163403) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 9372080991117006307372) (lf 14430134419) (lf 14430134419)) (node (lf 132506789404841) (lf 8560027917512914272268) (lf 132506789404841) (lf 132506789404841)))) (node (node (node (lf 598057) (lf 132507192058031) (lf 891790796914212878) (lf 598057)) (node (lf 99517413499043) (lf 3211535) (lf 99517413499043) (lf 99517413499043)) (node (lf 95509714830349899516968988) (lf 8412724187497681911832) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 68725987057693) (lf 9372062992111659581512) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 83418980840616371454885892) (lf 2023603) (lf 738678305187987488) (lf 83418980840616371454885892)) (node (lf 15772115119) (lf 3473729) (lf 15772115119) (lf 15772115119)) (node (lf 106115557171377) (lf 9372080982320913285148) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332689952801) (lf 806234502782550030) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 18143888236565) (lf 17114816731) (lf 1071953475720118320) (lf 18143888236565)) (node (lf 4362477615) (lf 3244399) (lf 4362477615) (lf 4362477615)) (node (lf 1695949) (lf 9371954888128416448552) (lf 1695949) (lf 1695949)) (node (lf 61029808136231) (lf 7305550241306580729868) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 87421577519247) (lf 70927023808577) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564839) (lf 1080987063388209163) (lf 1564839) (lf 1564839)) (node (lf 134705007206549) (lf 8855337974269622157364) (lf 134705007206549) (lf 134705007206549)) (node (lf 8855486620552901755048) (lf 8191201122429109239820) (lf 8855486620552901755048) (lf 8855486620552901755048)))) (node (node (node (lf 81605370723245044522893318) (lf 70926084202605) (lf 8117288049742616723476) (lf 81605370723245044522893318)) (node (lf 8412526037914533249156) (lf 3277083) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 103915996946589) (lf 7084306414808068325404) (lf 103915996946589) (lf 103915996946589)) (node (lf 139103322218701) (lf 9372063005305799114848) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 7822230220957885309074) (lf 7852564565) (lf 990879885126402080) (lf 7822230220957885309074)) (node (lf 59926403915789) (lf 3211601) (lf 59926403915789) (lf 59926403915789)) (node (lf 581699) (lf 8264916056523206393896) (lf 581699) (lf 581699)) (node (lf 141302345490653) (lf 891811143248035872) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 51131384569877) (lf 114852675792889672121417788) (lf 990895278289190972) (lf 51131384569877)) (node (lf 132504104607919) (lf 3424633) (lf 132504104607919) (lf 132504104607919)) (node (lf 15906611405) (lf 7084387488397454164012) (lf 15906611405) (lf 15906611405)) (node (lf 1908841) (lf 8191020978444014092300) (lf 1908841) (lf 1908841))) (node (node (lf 53330676293663) (lf 116061638510494949099438144) (lf 53330676293663) (lf 53330676293663)) (node (lf 8120639513) (lf 7084306412609045069848) (lf 8120639513) (lf 8120639513)) (node (lf 1108003719927611542) (lf 8486403096093294919738) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 62129722712109) (lf 1044912086343876620) (lf 62129722712109) (lf 62129722712109))))) (node (node (node (node (lf 1335429) (lf 132507057823917) (lf 9445777877827245113356) (lf 1335429)) (node (lf 8265006124671624773784) (lf 9482770506747171700960) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 16845873339) (lf 9371720692151699734552) (lf 16845873339) (lf 16845873339)) (node (lf 66526963769369) (lf 9298276011418640646208) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 5436088333) (lf 132507192107241) (lf 1044916484390387732) (lf 5436088333)) (node (lf 3288670247) (lf 3359023) (lf 3288670247) (lf 3288670247)) (node (lf 8523341855) (lf 9150395794262824747036) (lf 8523341855) (lf 8523341855)) (node (lf 105785658228184424664121374) (lf 806232303625043980) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 5972893717) (lf 2023639) (lf 90165859713060) (lf 5972893717)) (node (lf 103915460010125) (lf 3342685) (lf 103915460010125) (lf 103915460010125)) (node (lf 963883583378350214) (lf 8412553059507934543912) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 59930430971941) (lf 1062947930162167856) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 121506840682637) (lf 9445872513899808129212) (lf 120952453791824) (lf 121506840682637)) (node (lf 93091568025198314593337380) (lf 954846689523949592) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1071978770998018190) (lf 9150548925446248644652) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 66527500509225) (lf 8117288045344570212364) (lf 66527500509225) (lf 66527500509225)))) (node (node (node (lf 1351813) (lf 69826572574767) (lf 792711605111881742) (lf 1351813)) (node (lf 55528357437477) (lf 3211529) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738221977645) (lf 8486403077401597247512) (lf 35738221977645) (lf 35738221977645)) (node (lf 16846135515) (lf 9371954905720602493000) (lf 16846135515) (lf 16846135515))) (node (node (lf 14161240211) (lf 958563) (lf 9445525683944693301274) (lf 14161240211)) (node (lf 8560118009301034123428) (lf 3506491) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 35737953509409) (lf 8855401011470265925660) (lf 35737953509409) (lf 35737953509409)) (node (lf 9371954918371161129118) (lf 990890333708189708) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 85232590957989897410068490) (lf 1153058410315186360) (lf 8781541988576371720240) (lf 85232590957989897410068490)) (node (lf 11745419407) (lf 3178857) (lf 11745419407) (lf 11745419407)) (node (lf 15570903238) (lf 9150485872852442087464) (lf 15570903238) (lf 15570903238)) (node (lf 16443580645) (lf 135805256138832) (lf 16443580645) (lf 16443580645))) (node (node (lf 86440483642843358226989070) (lf 140203773386943) (lf 1071984262045827152) (lf 86440483642843358226989070)) (node (lf 466967) (lf 1116985074618228776) (lf 466967) (lf 466967)) (node (lf 51133264076821) (lf 9371846805035894243374) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905372803301) (lf 7305703363693911605260) (lf 136905372803301) (lf 136905372803301)))) (node (node (node (lf 221195) (lf 131407411994799) (lf 999877188910710798) (lf 221195)) (node (lf 95119098552453) (lf 3178773) (lf 95119098552453) (lf 95119098552453)) (node (lf 103916399665325) (lf 9371954879332323426328) (lf 103916399665325) (lf 103916399665325)) (node (lf 105181121531399715726983196) (lf 8855446078252865290324) (lf 105181121531399715726983196) (lf 105181121531399715726983196))) (node (node (lf 117108257235091) (lf 1859795) (lf 792721501253402656) (lf 117108257235091)) (node (lf 128655344124076) (lf 3211591) (lf 128655344124076) (lf 128655344124076)) (node (lf 141300197728433) (lf 9297915704756752678942) (lf 141300197728433) (lf 141300197728433)) (node (lf 53332555800609) (lf 135799216144398) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 33537051025429) (lf 70926889607277) (lf 8781641067768174051376) (lf 33537051025429)) (node (lf 4362477613) (lf 3375473) (lf 4362477613) (lf 4362477613)) (node (lf 1925327) (lf 9150620980841263448104) (lf 1925327) (lf 1925327)) (node (lf 131407277777123) (lf 8190993956846249820172) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 122606218043535) (lf 70926889590897) (lf 122606218043535) (lf 122606218043535)) (node (lf 2023591) (lf 1135039055815114763) (lf 2023591) (lf 2023591)) (node (lf 52232775721043) (lf 8855401024664405458996) (lf 52232775721043) (lf 52232775721043)) (node (lf 7449976939) (lf 9445579719443640451084) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 95668115988614) (lf 62129856913489) (lf 6936768486617095995412) (lf 95668115988614)) (node (lf 3154452519) (lf 3490077) (lf 3154452519) (lf 3154452519)) (node (lf 7084401006900703232156) (lf 8855193845887406506012) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8265136760400524181660) (lf 9150666049822886068324) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 2080579607) (lf 16712114405) (lf 1071944679627030560) (lf 2080579607)) (node (lf 11879686309) (lf 3227987) (lf 11879686309) (lf 11879686309)) (node (lf 15369674953) (lf 9150359772062875484200) (lf 15369674953) (lf 15369674953)) (node (lf 140752589668572) (lf 135800424103968) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 85837127663781805736280076) (lf 141304224768189) (lf 1071960072789819452) (lf 85837127663781805736280076)) (node (lf 132504104607913) (lf 3539321) (lf 132504104607913) (lf 132504104607913)) (node (lf 5436465223) (lf 7379562415175108132908) (lf 5436465223) (lf 5436465223)) (node (lf 57731273498665) (lf 5903651734897633214476) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 53330676293661) (lf 141304359002337) (lf 53330676293661) (lf 53330676293661)) (node (lf 16711622837) (lf 8264898033328603856920) (lf 16711622837) (lf 16711622837)) (node (lf 66526426882133) (lf 9372026955618059157562) (lf 66526426882133) (lf 66526426882133)) (node (lf 68727060930637) (lf 990868890010189836) (lf 68727060930637) (lf 68727060930637)))))))
set_option maxRecDepth 524288 in
private def p39791 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x53295dc54d0a924aea9a4c57d0a9a152c2a4854123224634862880f0b1a2d248c99347970229c499ad33502754d16057802b027a10ac067534380364cb29a0d11d264300dc1159320a67f0bbc8c8533d96b62b2299dc2ef05da3faa99ccacf14a54cde0508fe6a66b103c999c3470fda0b8c998c02301054cb61a38082834b26dc31d8579034a1bdc33f932d0d714cbe45289b310d92c5e5c18b16a65b173c2fb532b8fda158a994c0490bed4c9e985932580360202991cb4f24221982990c30904e14c7e31d86bea63b18ec4db86f70d7d4c6e1a387ed24c94c6637c8579033e18ec35f867f0d0626f498bc90713354c560b88660a62702dc4d153118fda0b8a987c0b70c8e0532986d173136e45c2985c579033e01aa984c91f12361b0a983c91f12361ae2982c3d311c21dba981c1a104494c0619e808294ef2d6c53b52ff84560c9a97ec8a910d94bee11582e2a5f326dc35f52f792fe262447252f5860e4bce1158274a5e34b6458e52ef89aa139c1f152ed87320e5c01352eba3e2203a881c2a3048d1ba688186db0dd2441a881d1c90dc6440a974d00b0db64002973c7630a7a148242dca2910b6288a972c1d30d754b8e97192e50d9e1b6c8e752e5a5c646cc36391baa5c71b4437386dd23554b862bd8070a5bf00f42b885d50a1148362bb920ca5bb07340e883e2a5b715bc017806523e2203296ccb2916a14b5e2ba80708d83101c09846bd8d82157435e48598abe158435d485190b221442b152d5821e17d293cc91b095a49e24e2c91b13894b4e233895313354b461c980e507fa0ed2967c1a10332176a966c3cd0792079a947c6f90d052bce57985549277246449d4a4196e2290249fc919127d2e3e9478b8ea5972e0c5a552039232480a93dd27b07414b262059202a58f039c0964415872204dc20a52c587221052961cad125832e445c752bf8c6a06f409c52bd87b213ca95dc0af02714ae609c92b7a3ea292295ac113256716bc2fb4ad995b22b6c5c64aa996f22aa2958c0cb07412ae65c88ab8a55f0a3c3b8412987b204a2956d287074149de48c840924ed4aae063927fa4fe0e82954c9190f8e24e2953c899111e22148e152a5923249da951c905103a2662950c919081223f43e68938a53f1f34940529d91b6267294dc4b110d54a6648483b6955f026c7624a3994722aba1d0c38f07414a5e48d894d13814a565c48b02a527024c7ae5291872611bc1fc890907694a3e5c88b7295332d9454c528d9042267a945cad516ef2de45bb43b987260ee2944c39307f20ed2943caa716e94a16484899ca50728e456c4a6d96f229b2940c91912060ffc49c527fa4fe048a5b3cb8914d528ee51d8b67118d49fe5538a6aa4fb1c343b8527b95a62a9e5c48aa6a4f325644e24ab194762ac41e24a9796f22a5a59dcb91167549de47e893896c72d945b152759d6a49ce0448edc94df24341db4a37946e29ba1d9c39307650ede1c983b6892b1254938c94708270e442094f539ea649be044926d812602447e0524ba49649ae04480931f5d2c1e5c88b06a4d325344e152678fce499611582dca4c70414097526198361844608525f96b629924d1c64102990ec61c983b0933f268c465899ea4bb31dc68384351a31496e48f810b0b5e17d292cc91911fe486a92bc9051342495646c874ca49324649245253920e26827a7cf4f24a3025c0528f589e9f3d3c04d9034a49f34c469486111a59493624791f789960f148fb8ad0a4973d4404d9038a43b246490e506b923a0a4c38a876e9a5734c469585ff1a5113d646588db0bb504ce27a906b0db6419a095c133079a04aa27ac6e70dba4172278c4f5079213c2924c409120224f2923ce151ce627b473b524587920f5c1614e879c323a1c4e88e88a487066c2ea867ea48302dc0a6523f833e48f601c806aa47736044eb8da4a473101c1625237832e48d601a806aa46704c40ea83e2a463100c106813089a7139426983e2968f1e8c519ca33168d3d4e91880a701363d4a918d03f01323d62917c3230af600dc036522d87ae13b2915c579006a06940355229880a24fa8f1c03923c5489648c9224a44f00e42ba806ca44b102449f42c7858e0f644e352238802101c1115221862a01b2163c91b0bea236c4e042c185820f2c163521b881224f2626d21b189a314c2fe8c5aa43f102c49f521d881624f26a7d21d1a9e354c2fe8d48a43b48746a685ff1a89487630286111a85486e6248c4f0bfe312a624c6050c22312290cc2970e1a1dba90bc8ff126d485619a886aa427293c908cb5b1635483e48288e4a41b1f9c2b1520b8fc2158a549cb291525482620d81c90295481e188882ca40b191c2b1520391fa24ea900c333010547fe5c48b68a3fb2e0456e51fb90f620328fcc3c5154a47de5c88ab094ab2e0452a51f5970229c28f9ca731706295a8f8cb51165229428f7ca4d23db2dc454751eb8e3e20321dfc3bf0786131a8f4c65311e625d2598cb331661479e2468391085a104a071c5ab0bd9036e06d80e3004d47962568959084d099e2ce808684ab09541338026a3c715d428551e1880e477e085812ea3bb12440fb84caa3b70a5c3ba477d8ef21df472747258ef21c2c39251d987ce0e3c121843f073d475e08585f4a3ab0aec15983e2a3a7013c29251d187ce10ac262475b8e161d6a494c9111251) (ReplayFast.packedGroup 6 0x15342a585490a824eac0da81d3038e46e48db90cb26864dbc8d5896f101e4d1c5a453ab9e464e8c05485890afe15f4042834727554d4e04080490df626dc9a986bd0c864eb648f85f6967b2de459e53ab8afa020404283290092012c993834f0a9615242a091c31e8a3d1c8d882ef12de203c5a58b4f17062d6c5518b1b0cc61984362834307c64eac25a84e708060dac4cf88b700aa31929d5c221032e428c2df91a6a7473c8c05485870afe4e8c0e993a981323fd29d3c221043a100c27653a3815245b49d153a581323fca9b7c2ef26dd4e8e2c4857f274302647fd539f8b5e2392791c0a90afe3c8c99a539da646203a99ac0a321dd4bee19383470fda4bea5b4cb69118d3c8e05485870afe152c2a485411e464cd48d591b721f225bc0b882ef101e2d3c5ad8b1b0cc21b7c8d05335815215fc99a939b814643f29ccc7ed10d94cd60519334a6e721c443682e3114a08c41178770a66b0bbc79180a90b12162c2bf857d0a9a152c2a4854121ee40d487f896f101e2d245c08a7126e606d40ed90ab02ce4cd29cbc153272b00840405369868e1fb49b45373815215fc2be858b206a16248b590fea2db15f48b5c34701092a1e5998a869e473c8c8b5916d0e0d4c369159028a2db02a48b680a30c7615e42c4857f0afa4cac87f516b81523c8c2bf85870dee4cda876c1591f093c8e05485890b16161c2bf857d1e4645b4876905f20ca18ec8b550ed8b0e15fc99b916d21da4c329b7c2e505ce4c6c893530d8afe16248e1863b0af215f499550ed81460bbc8b685890afe15f42a58541220243fc4b3880f16922e04538930d036a076c855922b21d94c3631d85790d7e02144308562a2db15fc05180991f353c8e05485890b0e15fc2be8f23236e470c87e863b013a3fe48b5c57926553c8e05485890b16161c2bf857d0a961504177916d101e2d245a78b8116b629c45648f230af245ac76f8edd20be419481a863b136e4c7425c86b9036a044c0d2902902d64aec229902f081e064c0a88683017e261c9b8516ba2d64c3299fd37911c94c362bf916f8b0e4cda8b5c5410a960bbc4078b49170229c405185890afe15f477f90ff263a06d40ed81df21560694876d07502be4aea791c0a90b1615fc8768f2322d543b62c3857f21d93c8e05482ef0a82152c8b6880f1e4615fc2be931d036a076c0518f9b2156058c5a84f238b1215fc791516d815216242c585870afe15f44ae916d0af245bc8b6895d0152161c2bf930d266f028c87c53298e322032986c5790b1215fc2be936f22e7028c87f516d92ba02a42c4858b0b0e15fc2be857122da45be76f905f20ca18ec9b9516d815215c44ae85890b0e15fc876857d26de3c8e7918ffaa2d73d6404e9034a1db3fd404e90f89e47027487f40a9a66e45bc99f91690b0245b4876916b12ca45cc79186fb015145c632e904b962e2bda791d33722d2160c2c0916d22de4cfc876916b12ca4c348b98585209645c4791857d0152074c9a980810d7a190c994539383b64c3a9c7cb4b17062bda876d33722d21614825858322e215f49c79343015302a487653918b7a1a129b7d31d03be4dba9c7d33722d202847e853818ae24e029c6ca3f14c32e0c530538b947e01629c4c11904454e1e1ec84eaa7034e0433e53858ba6173499d5231820e48c29c1c03d0a1d4e062e985cd26e14ad648f92b4a6ff2dc4531537d96ee2cba584cb7916114c2698486bb010216bc994537b845609da9bcc7ef0ac54dde3f893758fde23929a8c231004d4cde99f895d0afa4cdc053919126a2259c9ba9199231a163c82b934326b54dd68ca85790c761bdc341819f26b54d0e9a1930aa51f18ec9475373a63a26dc33e92b50d714dc699d8562a6df18ec37b89b70cfa1ae49b6c91f25654cee3f587e911c94cde99f9337267602849a8535383a64be29a8d19112de462a99dcfeb12de3f9299bd33f26a24d4c99d9336a6d30b8c0118086a6774cec4ae854d0a92150431d86f90d0619f40aa819b031216f40538fe1212e431401780af00ca29245268b8116e229c4531813d086e035a9a9d369266f4cdc9a9536ba5de0f8c49a8a28a66f160499b5369a6a24d4c9b480a11fd54da62c2936901423d5a9b4d33f12ce160c2ac857d03a602847f792f91fd946665b391930b1a46325b3c5830b024662581cb6716054d9e05780cea67f029c99f809120ad4d96323814ea6bf08c417152f98df64be24dfc9bf0d7d4d6646688d913414d3e51286bf144e25449a6c8fd13414d2e2b89242a68308ac138533f814e45a49aa80a70afa4cfc9a690f302d605c49a7533f814e4d5499f935f26824d642be80810042006c8629349830a4d2c0355341a6be029c99f8135268206d40e99348a6834d7c053934126a92b165c18ac4a6c7348c2158d14a68315f40428329010201240259327267e152c2a485411e5e4644796918b101e2d2c5a78b8316b62a8c58d86630cc21b141a183e324464d8c25a83f906d60a8c9a053638442065c84b85bf23114d8620184eaa6bf029c9ad535d8d9619829adc0a321e54d660da81d3038e4d229abc02326212d462a685490a822d245a88b81165229c45288139000201929aac0a726a702647f05351814602647cc534da69a071c862816702be4d3e8c5922b212d4d360aa93270102462c010801b02ce01ac862934b8ab2)) (q (ReplayFast.packedGroup 6 0xd2493e886a96970bfc585c33304560b6c932855f0fe2109c0424a5394a62b76298917494a746042b8804522fa4dac7e984f70a22294c0aa93b90a2a2b7c56e8ae117062e045b88b4b16162d5c8c1930d2182057484892df0baa4e0c2b8856f0e321d0c3d787c122320bdc409880d12ba1f743ef868522fe15749e2530d838e268c010808100fe16742cd832922fe45e43ef92e5934e212a8c1d1750ae245ec29f892525be424408f86270d8a4c32529d17d26d63f4c01480450ade016c27b8511230645d4532803f22320bdc0328a53159e2b9c28a916d8bba178c8bc8cbf8b3618ec37c92e494cb292c8ba85711e56299484892df0baa143c3e287c90f8231fc65d8ccd00aa18442ff8be9198a32fc09286f90bf1299652591750ae2047c53280ab015e43040e389a2949745d42b880290ade016c0c4819b21824244057811f14ca00fc88c82f700ca29245258a4d17022e0c5b88a2b147e298c00c8059046f08dc0674a65805215bc02d93c90b7a03445318a6516e22d6c5268a431462019402c801905ca0bdc14d822722da44629e4c05b0a12143c38c87430f5e1f0488c82f725b61f743ef917f278f16749e2c33d10d5460e8c0857122fa4dac7e985111e5645ec8c191ff22ea14fc492850b242e32ca8ffc03d278a42428c1d17b230215c48be936b1fa614447958f27033642449e291750a7e142428591ff23061b448bc53c580b6006c01f911905ee1c7c96d87df22fe4f0e2ce9300a78300ec13a53bf81123f4a986c6270c4a1b442de930d22f14ef68b988b2a77345d42b881550bba178c8bc863b0df24a3c921867f120e42444cd815d129a43040e586bca75f134419d8388a7471f7c42553a18ea61e829cecfd326d715e40cf830300dd4cce1159172948f2b3c523523f8ae248fa8ffd1751e5645ec90b852f124a32cc33a8e3aa30718ec3629183242e14bc4928e4f196622cc33d85992701460e8c186e722f5465e482899aa2e71fb419a82dca2df25bc3304ab3878a231c8ff8ab2a2db1d0c13a40a9815245cc8cb919910e615f48b7936b0b0e3cb48b681c7266545b60549173232e45b48cc536ba2da071c439936a84f70ae41f1427384f6007c139434980960d24041536b9e7215f4999d19d26654d6e48289a0a6a716c4326534f83ae0f8a8b7c0a922e6465c8b780a922e6465c9ad51e58c7a23928ced1e5276d46668cc85870b1246e28cbc57f0b0222448cb5173815215f48b981d3010a4d3c8ce857f0b120d1c9d7534f8afa45cc0e980810092012c04280a927724e849a986fb015221cc2be939d0b123d148e18f4725de222c8df934f0df64bbc11189bb136a0f8c9b5922308162684466890523b61f529d0c57d03a64c74993939d0b124e828b9c0a922e646742bf80a327454eee9788810a1db4eec0b790eca7773e6c0b190aaa2e715f48b989b7015221cc9db5173a7764ee48b94ab7878a2b6c55b51738b1245ca9ddc0a910e615f49ce89b7276d4ee62d080a8a69b28949a68a2694e72e0c53953b7868e4e629dac30926354ece9d9816702e242aa9d9d0f702b243229afc7ef26bd4ec64998a28a75f4a9c8e353a3a1fa223c880519da746464444c919ca747223c4489194a73b4e748c8858323354e7643d889123254dce0e3916aa43f191c0ed921ea68b2e0c525534384c20b0298cc03f0a154c3e1ca91e4a61b18ec33f52b38c26198a90fd3950299440e0e393129e47255c4e24b5192de203a58dc34307c52b264dc834b10d9109e1ca84ab084d2a8e1a382668a83152c2a4854112de4e72547c919243d29c646c87eb0ee221c22fbc6e50cc11536025808286d70e5421341a5868e1fb416e413394e203445c08a5e815302a42bf81330afa3c8c2c5904d0b0e45e40e9858922d645fa099cf23015216242c585870afe15f49a18edf20be419483181330396073c817836b02aa058c0af81671eb240a482e81a50af21be431d867f0d06241c2e7899b0bee26f435c436b8afe162c2c3905f039640bc0da82ef0b1241942a6854b0a9215041b58aa320ba25bc4078b49169a2d3c5c08b7116b629c45478b1b257604ec09c86632052103c0558013000216f40cb803501f21fb41cd936f220640e2551c57f0b16161c82f858920ca0dac0e5902f036a0bbc2a585410af2067c947895d101e2d245c08a7125764c321b5c1cb205e073c0da82ef1dbe15f42a585411eb22d44407895d12ce25bc833905d0df626dc31d86b90ae24acc33e4133815216242c5857f268641942c3905f1e4615f4099815506d63d6498c905d02ce05dc817930f20510dae0aa816302e605e4817902926264172099c0a90b1615fc9a1906305de1624832858720be3c8c2be854b0a92150404c8f59263241744b7880f16922d2c5a68b4f17022e0c5b88b5b14e22a8c5318ac9163619842bf858b0afa161c82f858920ca4e8c81786c5268a114c207836b0266416a1b5c7ed1dbe26dc9b9832906d60a8c81c93ab8612489a9a2c58b0afe15342a484b50442088c0cb8119268a40a29d1c1850c8e053c97c840f20ce12ec229536f86124d1e11582e0a6334c7498c53439e4602a42c485870afe15f49d1934726de074c0e391b921964d0c0b391aaa6df15f4054857f1e464e8c9938589268e020400d8021269245ac8d8816721a14d1e79193a3015216242c3857f0afa) (q (ReplayFast.packedGroup 6 0x13a44548388972b2b045ca53fb82ea00bc03253f98aa619829fbc18323314fd600f82dca7e71cdc3a588e496db191c5b653f191fe1eb49f7c70d0e994fb694188c6a7d726dc51253d180764f429f4c2ff04e94f9e5858848a7c347d431993e102714f962de865ca7c747d4319813d27c3005451853df8c664f76057813ca7b71d4c28b53b78a2e4e7642492db96162b92525ca4b0afa4b6c044904d2667074c8bc858d0b0e45fc8b4804d26594bfe2b8803d0baa143a96dca4b170f02248268b891731292e8be8f271e56292c43992db170e1bf41089181110e21dc447917b22fe44b4044904d03a2073419e8b97a3aa0e225c3cb9925b6292c5c3917d0ade3c9c7958089209a07440e390c1266645fc97f8349172e4b7484884e325f20892999c1c7218207340e888730ade3c9c795887710ea46048bd84e923aa08941c5838905ca0cdc5cb92f921214cbe29e92dea63b1d8c43553098c6a2de2982c33307114bfe17282f72666446297cc125024e0f8a96dca4b22fa4b6c37e918110ee223c8bf92f922594b6e04c92da8e631cc43af8716a5b7292c5c3917d225a4b6c97cc089209a4b9e19e859d01094b6e896917f10ee46042748220a57f157c16e4a4b8132292a95dc597009a021a919c02305c5466605b80f4a20718f431f873711c90a663b2829898931fb498892ff05bd2e1e5c38873033642440c4917d2206466443d917f2466312295cc7630a4148ce860856f1e4e2e5c2ce919d26d1487e0268b32a33344b40aa917d0ade066c848802f170e440c0328a4923ea062486080af011241345cb9198a3a3165c0268080a3330ccc042807f0abe166c01182e322f2103c31a813ca20721cc17282f705e24464896822b22e645fc43b8875230245ec27482b707153126046904c970f2e1c5ccc09922592e5e0da81d316f218d48bc4b91881e16749b44b8782aa45f42b7819b212200bc5c38065149247d40c490c1069e292c95d81b527a62e262be808501020cf4026917f0b1245a25c3d17d05ca0bdc1789119225a292c115857d22e645fc2c4858d0b2245a48bc904d03a6013419980869707166c9844a71820e48ca469c8d314e12e0602d92da96f300bc95c4b7185fe4e72564c59d15912dbe3f5932e96db166497c49bf8b3226fa5b5c05f257d0b1e48d82c69363187c624475b922a1d6a3aec9150eb91d6648a8758882f0e4420b4411872210422f6c9170bd9038e48b80e2925b24444964931922224c2495c911125524be488892e9227244c4d849af922626ba09fc05f027d04f602f813c8277017c09d451389ee144a28bc4f70a2d1df63bd877c8273017c09c43a5871e0e921cfc38f073d0e8e1c783a280ef017403b451589ee14525b4c48d23a1019602d806496cf060c8814b37966e46625b2c59d276d2d6e2cd921e966f15fc5b34b338b2a4b9a56dc59926392b0656d8ac095372b6c54d4aef96f22bba1e2cb7907892b3e5bc8b36946b2b3c51a4acd959e2b3254acacf152929ee5678a7a94d32b3c5344a5d959e2972574cb8315d128b65c18a2c951b2e0c5464639966618e2582cb33160929fe5998a7e96732d9459c4a9d96ca2a725aacb8916d12d0e5c48b8695772e2455d4a7d971229f254fcb91153d2a065c88a8096532ca45cc4acb96522b2a590cb5b172d2c465ad8b1095db2dc45764a2f96e228ba589cb7116852c3e5b88b0e95c32dc45704a31970228c2515cb8114552c065c08b5495ff2e0459048c796de231a578cb6d118d2bbe5b588c68c732c4c31c45ad960216b2576caff0b591556577855495d72bb42aa4ae995d6155255acaf10aa928c65748554878b2ad41e2401994620062516ca2d003128d651a8018945f28bc00c4a2b94560062964c91925914abe48e92aea5ab16dc96a5269923649a2954c409255149f648e927ca42f246490b5229923248a290dc9192435486648e92189383246c4e049c9923627224e1c91b138524f648c893c9273246449c4937923224da4e3c91b138d03061cc80c0876b0e4c1da4771923a1dc28edc91d23b51dd648e87748edb24743b651d991f247623b7c91d0edd1dce48e8772a3af247c8eb45f3923e17ca2fdc91f0bf517d648f85f48bf3247c2fc43498b3a0d2246bc8d726094a8650692a0a4cf0c2c93352598f8e49629cec333038e02142af9264949744b49ce8a4b22d244b49ecd3d327af01342cb92009097212c34f8b59164f2d6c59352b980b6057405792b900c94f5617f9264a7a7022482653d187c6049c1d480f2a79f1d8447253cd856e09d29e4c03f0ae2174c986c74b0a1d490e2ca8562a3ff269c74451e58c7e4792660c711004d292e896936b1fa60224525904c94c72dc453180d09977155c2ae867e9963071c4d18221004202ec26884e300fe2d7619b83e296172ca45ae4a5385ca2c2a525d17d26d63f4c2888f2b1e4e15c452984e90dfa292c0aa8221038e43040ae9091007a4b7c2ea92430a1e14fc31f863d14cb1cbc39f88e4949701149b58fd309ee14448ba853123fe45d445886fd09d23cac5258a65196233141128221007a1404083812f03a632ec2fc89350c2217f466051ff8dfa13a48bd91ff278a4f2411081c7261a42449e5c53f25bd4f260c4819b261a42429e2c571277314fc285530d80b63cac38c83331696446417b92db0fba1f7c8bf859d1152) (ReplayFast.packedGroup 6 0x474404185210a3e4c040e981cd066e1dbc46f85f495db45a48bd942f0afa15dc96f87db21224464154916d230245fc3f0859d067a0d242b1917510d649f45765181808a00a42c487530a2e45d4573811f148e01628b6d169008a45ec062857d114622bc8bf91810b121d4c28b917515c645b45889182a8e3192c21281508fb715cc3ed531d8fc2165444f931ca8df0ffc49d543b817216eaa17c53b22e94f0601282748fb71d2498c40fb915a15dc39e82b7062e50bca1d88330fae1f6c13987e313221dd41ff829327820ed207bc0fb003a03daa36c63f0c820daaa35c7e7060a0b72826d04d1fa64f4c9eb8b98a77f071c04351798ae61ccc3a284ff23ca1a1440b8562a09b3f4c9df9179209951a6973833d069207440e692dd23aa138c1c45467868e499aa2cc577105226448f28562a86f071ca015179a2d2149c2be8f271e5615cca1b91190a7e1cec8ba90c122fe1f842ce889f1052158c4a88b990b3a4b9c19e81d103a6073443691d527fa2712576caed0c76161c8bc50c18afa1cec2b984f7005216245769177173232c62b6857d115a51646588a4927f601948488165218251960e39407280532c60628a870ada016c8fa946114612bb62be8573008a13dc014805b018a3c9c795916d25fe14548488adf15c62b9c08f8a611622291c02c8099225a2bb486080af02ba08dc5164aed8c8232c40e3814d0d8a00745768622a8c716743f092e711460cf41a481d3038e21ac436877112ae237c3265461818a2a1c2be87dd060a0ccc16f82dd081e008c03f81b5038e43040b2813aa8bf0574a0d5437a86e2e62a2ec8ab133950ee3f083172875516e3f383051711516617294578fce20b2a2ac31100d9514e2cb8082a65b16749964d378bc634daa28c577289f262c41440c58afa0314a26c311244d512e1fd83b4a8930fec48783b4a88f0c7491340c58afa3f4c062830517314f4e9e98fd2a88b00fc3a4850ea88328a4513894d139150d6256895913914f66386876e94f3155c2af882c818b3f4c5cc80c527b23f4a062cfd3173215f4a1a91190fce031411382dd06664f4a062c57d171245ec8b48573005229e40aa80c52122066c01e91770ada01945288a9328824ee2a21c08100920f8aa20c7190e76092c154917a818b14cc154804509ee00a402d8a790afa510412582470e3220b4451917f0b121d4c28b8adf15ce28b452380c500b1510602d8a7902aa2a2c8f68a2b149a02bc03290c10ada06248bb543f8b5e17d2a1ec7e12877228c4164a79a81229e253bca770aa950e63f0889f105950de2be8b478666499a53cd3bf209a3f4c17281550afa15cca1b911905d244b43f3833317120b7c16e917b081e008c03f8083036a08240e981c7084e16742cb8387070245e4860895322fe45a4439829b0c6a20c43a9813b0e3214cc5a38a78a86f15f41729435807e15cc3a4850f0fce08aca0f827904ea0feca0e54338c6604f2a18c5f1022d48163169204a85f22b439e882ca85b254c26884e906d606244ce542b89520daaa14c69d164e2b8a0a1c1430c92192c170942784622392a0fc5730e8a20c4483850ea83b03bc1da54119062502e483899ca66718ec2c9920ca46747f451e4b898ae622b439d882c8bd320c433d850e8afb17a42be9411209a4ccc2f48b8923a202a48964a4b936e1ae22f4ca4b1fa617a491e517d815e058409c45e98bd2504482681d322f2071c860863514963f4c0da917d033e065ca0e9177212215ac860805f14ee29e45498575244e0b941818309225a446401992330aaa507c1b3940aa4671f743ef917f0b3a0d1c2b18083246650964ad8426a817005c27b940b0495508e1f19421821a0444013541f94f24b6453b8555101a13dca05d40b22d150760aa8185032e4304848941b815e04e2a0cc29b0711505e01a8068a82b0c0ca09801f00d1504e1819172a81f1d8c28e45e98bd25044826916b8b3a45aaa05c7190e3e478c29e917aa40b1b1c32e51f38b324812794c90b0e992bbe0198aee9e4b47cc03b4aef84a2035c38c8aed8b7a143a517c2dd05be089c2078a2f14ea04f22f4d17f22fa503c5258fd30bd2055491e45e994963f4c2f4923c957b00dca094a878c6618b48608b5b22f117a6a059411209a292c7e991d122d213dc8be941522ee15ac8bf87df03d206140cb90c12122017c31980af15e629ec09e81390fbe15ac82691d122d213dc5188b49101a1c64407896b12c2125c5798a6915d63c947948575244e00e428785bd08260c2455e8abf22322a1c019871b01a22bbc07f8aed0bd2070aa0aca4b247e3f4aa07c87b281e44b2a09c30900d15046a078091225948f62ba923ca81f292c7e9940d8606489aa05ca4b1fa6502617292268e6308b43985403830649025c3c53d0a19294e46d93ac949702248268a4b0afa4ccc5c38a4ba2fa02248268a53149645dc2b79403036a074c0e39179218218b40b29409149200a40324a5385e2294c8965409949645dc0b2917d0ade018402d91f527c204ec3ef840f22fe0d1c988859d1892008c9805403a2fa292c8bb8089209a2e642b7805b25ce45fc529940327f64244014806502aa05948609241280f1574a02c3330109500e3ef9339066601fc042804d0b3645a48bc84f70c5a2bca529c2f722322dc452942298452009aa00c33527f94ffe2e888e4a7fb)))) (q (q (ReplayFast.packedGroup 6 0x1e5ead987970f3a1e3c6ad4797ab6635843cb8e7eab671e643cf87931ab134e669c95b31c861e5472755b38f221e6c7224d399a7a34fc3c68d38ab633f1c2f18fc2822f007400d8116ab5f247c320863b0226079ca1283d1095e4d7c8f255ad8c7e19042ac855d068e54dc9b4942518924c4400f930aa6d3087caac9368ab571f7c2c18a30ab5326dc97e55a7836a177435055a5a4261972ad1c62d0b022ba2343c0470a2d1a0634085590d0d56864a99546ab3f2c54330559d934e1a7a892c1a9063201ba7dbcfb72249566e20382c2a5d715bc9758064ab3313741c355978312268aacac5e32b27011c28a51158c8e072c35d4fb7a22a3eda8bec63322f956463f382e0a22b4494053940d2229563e2df9204ab1b2b3458f558b89c20892ac4ca4900c9561e09384e304495616186806eab070f2c097558186020e02abfc3a701e555f62ad8559083a55ee0a89579804a0b82abbc0450a293ede04d8fb6aaeb18d4a0d5573816e10740a855718592009a18ec57b063920ce4758928905720ac2ad8832aadf215cab6c2970edd55ae14587c7057d55a601392ed05220f8a4a8c94f12a2158aab3c40b0261559600d802304f10d2e1a581d10109558e2b88562aac315e40cf867eaabf4964924850caabb289c51288fd2435556e3f693d4aab312841b55453809a514aaabc943135d555647983f108864ac2aa9c90912a60dac1e484a924ce0ecaaa8c493098d553e24884c690a321444e152d188f64b42aa6c6111259552e07f86192a93032c09155478282109aaa2c4912a87278c1f9892d2516131aaa0c7e1105d54fe4a689c4a6bb18b49ae553d8c7616642b153cd807e08ac3a193cca78b00fc9e254f189ee53c2a9dc6c90b5154e63a99532aa6f0ccc3f6859d27864b9c2b18023038e54d6a129310aa671e8ca98ca3315c92d2e5b88b4aaa5f254c170552d85fe08ac2b086410c7e4994170833106d554ae25989c8aa531b8444185a8aa4f257433e55258cfe1a1c315895d2a4728c45a4880ea96b52d49205469914e51a2a90c63b29d1547e2b0882caa3b0624320867eaa37158433f55198092134aa8bc6f714954ffe2ec93fea8c7067ca3155158c820542525c5991495544e0b286330cb915562aa9511a422196aa87c18303964902a86c9190fa94466419882d129e4462a85c73b25fd542615b8317071550e639d9438aa0f166c0e98080aa0b026c7de54ada40a18b4a56550383a60882a80c98b0dfa1a0c2b08828a9ff00fc3a1850ea9fb19f4a7dc7e50fc6174ca7cc5cd11c953de08f80d0a9eb13a41c554f394622bd254aca9516a553c69ed87df15d553be4c5867ca9071d24a4153c58e924f12a76cae115f153ae04d80c4a9d3166c35d54e78c662ba2a72c1d325cd45fe8bf88e4a9c71bdc34154e18b2614828f9c7ed23e5537e3f0886ca9bb16f431154c7921a531a848c7ed21214f9e9f38ab4a9b7257441854d992a60daaa2ac57b28a9535e01a857b00d9534e18194d2a9ab2d740efc1df0101534e199806d0106156c01182dca9a319143f88562a99f191432194aea99b4b6455a54cb8b360202575cae115d5532601a818b00d5531e13583b2a98b062c91e54c387920daaa60c59526e152fe2bc819300d552f61f6892aa9771dbc29254058b36076ca0254b98d0619fc483894f11c95236057948c895b256425689c2a96f12d41c454b58956054218ec31d00d952ce5888ae2a963192c32494af8e661d1447254ada422155299ac60f0bfa1452896c19324793f4e3a18276818b3f4c01c8575018a44b4181806c818b031499a5221807215d491054ab8aee20b2a54c1130bf147ee3ef91faa94f22bc41754a5920a1d32a51c58d14612d760408b5d010552861fe83b4a93f29a458f549d8b9e45a2a4dc22b061609d258dc33f16352d762578b5c8b6f16dc9d65499831e43be05b81509fa73f4c062809721dd525e07c81d72571525605c94938bde16eaa48c0ab002603e41cd824ea91f2b04463548d836e522e31a8138846f08dc5155489a0d61492a43c04900960f8aa42c03f0ab2192c32493f30a1d4f6e2c493daa69f07649a75483862e09caa40d1690ac551fe45889c2a333063c8cc547d80a20f8aa3dc0af01a14fa611593e88baf15dc4c885d70d0951e63f091f2a8ef08c438b5475a8762392a39c74925fd51be01e85d501ea03e408392b987fa04c22bec595257103ee365865a818b15f406280fb0af60c4403754638af60c740375461a4be293aa17d37f14e94f4e481946ea6031d4c7165183865e0b728bfc0f3121e03d28bbc953084d45d637e8682a2db0fec1d951698fca44663f188e4a18315dc8b6504d924a47fa795c0f301ea243c1d94f27921a0ee2658cae116312e662f18514950f45e497f40fb9fa641349e98a8701f62e6256ed1e511ca1f942b140fb81f64f5c8b440fb81f645dc0148f2b1e4e15f4456946922fe162427b85730e7632c207dd3d70afa3cac79388ad28d245fc8b480fb15ba4462576c30510592b7656e90c122e92a1e9e9904d1fa62bb45438b98a1230d1c1714a87a1222a1a8bdcae916452a1e8bb917b0afa45a40228533150e45fc3f0859d28c646062b98562950f13dc0628a870ada016c2c487530a2e2b7c539946115d12bb67e9904d27a62bb45cc516d905a20c44c588b895db2bb4848c597009a) (q (ReplayFast.packedGroup 6 0x25492d866d0c7e190431585610aba097c72d953723ca56f408282dd09c20c3c09782e51452288c203885528ee13fc28e8221036a1e5c730880b04da029c1558ff51fc234dc7f8426d9f863f1c7e08fbf0bc609b2405c0990136452484195c521651e5e31d87970132026c8a3466f868a19b491e4345868a1a040cf8c48868b19bc91e8344820b0424082802687b7202c2a38812868b4da44c392fd0cde262cae9863d0c7e190431d85610ab215741a2850f2bae4fcc1f083db2b72097c50a83472ba94bf62b088a52a5a56e48f24345930e262c31f86410ac2157400f803f2b8624741a28e5b05ba4c3c97e8326868b0cd41a2832706d60b82aebc74d04621c34ae1d5d710ce21ac98795c2abaf22a44fe832710e20b841a2836a9893574c72e80950c7e190434095af2b7a084c514885b11423122ae4c19b0baa00f407c5369872a23449b48347066a445c76e80911e25445e05380931db1397604a86410c7615842ae89190816445ca9b95c90336049449e88a52bb21a0407580df004e576caee80530ec621ac72e95d6abbb15841a38ac91cb60e541f155db8ac215743b2834110d5576645285610aba28444fd8b6510da575e1a295d583ce0882ae9c1a12ba3263c34055cf834213844c78482ab9b0a946ac552d8e5e54b2ae4d117012a102c49e89192b92067c09783d5020e47943af8e5d04415726205893d114a24642b0855d2b921eb44358335068e3d4aae4c5612a5a47941ea812eaa5b1d7ca3b51178c7e19042b085590aba261c48086810342066c0cf91171ea602544c389010d020684499840b0ac2157419a88a92a5a4ff443595c7851e0b0aae1c2e1066a0c9aaded30f2ab2288aad7c4e9115228a2ad6c2a5073a0942966c34f1ea5025604a92ccaa832284aa040958c8218fc04a81a10ab215742b0819b033e445ca968f52a59b15642ae85610c8218fc04a81a10336067c88b866f0c763d4c27483351152088c9fe886b14524b3414787bb05851cb639691e4ab173d340578f4aaaaf043c0135537872e08c48f2536984be396a8ced5472ab2088a88bc347010654dc00d8023009a012c16e9311072a4c3c1b5919d10e20f2445088a524fa0c9c3b882c504ee23341da40958c7e19042ae8095068e097cac595ad26d2262cade942518b6396a887c5e31c55411e3b485248f2f14fc80990031fd2178c7fb826d8d9e14dc715425f8ac2157448e891b10e10256320863b043a4b3404a825f0f2e5094270898f091209b4340826301e2314e48783b68f2f097c31d8641043a15843cb4a0585f20bdc88744d589aa44d4179911689ab0bb4174911a859f0b9c7dc425f8c820874167825f208e261c26a425f8c76190410e8095059e4b3400f825f26220d0419a82bc859f509422d8224812b0874320863b012a281462984ab059e54d6a1081e698a7281404a821d208e261c6298680a08f190431d95c703ce0f84088810d2ae2396a629c21d012a281433584d5844a190431d855909c21354274806b03ce0f84088810d004e08ac16483271cb6316cade4a05812a0874320863b0ac209b4a12879785c20b7c1cb8231068a079c1f091e5130e174c340426d8c8218ec270898f091212143408393121e12ac0f383e1022204349a891e4812b190410e8561003e0254170958b2849025600f821d0c82025418083352a690256ac5809504da15646299501007e0c9a04ac26d012a0874320801f0f2e50541868225284a314c5008a05262231343ea904684db18ec10e8641003e41a40f383e107aa316c8f2870d0aba1584ad7886b066a09b41888f5284db09b4aab55af84da56ba04ac63b043a190400f906903ce0f841ea85610aba02541368c5b23ca1c3443395af9142555e11284e109d248fc1934c5b930e242c3404095843a18ec320801f20d2079c08983e107aa1e5c2b0855d18b621b443383352aae19ac4c391e50ebe089450889b10129555e2b0855d10ce1a0450f890123ca1d7c823d04723a702440539060a08f411c0499146a0d312bc255931098b7562c6294b939286555c4ba8b431725314e00f821d0c8218ec2b09425262208941a28857142a079ca3b868107aa0f842e991e48c17182c6298c5b187618146214c5b8c1a181c71d4c538c1638ac61c861f1c61182e3058c5b189e186c6294c5b8c421874733460b8c0618243058c5a812b468c834809522a51e5e31d8641043a4b342b0855d0eee570c340898f130e5094ad795c703ce0f541ee83e1022204348f28e5b0462474c19a802705c257243cb87770a7d572e9608b2c8f2f1ddc2b0855d127a08945008a1510ce1c343cb55c984be0afaae3c3db095e396aae1d5c3044949361a8827f249957162b78b78ab87174c335821d0c7e190431d856109c21354274955903ce0f541f08111021a479411882e1004e00e401f85052b7a0c9aae0c0470b1601da8e9c76923a534e62c086cf0b511e5e3cb8d38ab7f307460c87f9182d56f62b08559114220a2a5ec8ef297956ee47a844f074225ec51c8b8c9abf2ddc5b047858f361e14725479d8f061e643ce8d5eab7315842ae95b7923a246c43355b5809e1482ad9c03b01e5398629985390a76462272ec5610aba281450c88669cb74c449af839723c931364318857143d26c662689b11cb6181c3008e609cb739743098e66936318644d8860d1cb5) (ReplayFast.packedGroup 6 0x219ab6cc63b2daf1be433f561180765842b6ac11901a9006692f8018a5af00e496b5313831e4c4ab69c63f295d5b462bf852d2be15b3e32081950d0948260c39208ad97072cb6556cd8602106419882daad97191c0c3814cad931f9c20c82dead8f0c9403656c5881624eab61c29b04955b062df865cad7f06bc91e52e186224b82b5ec14d0aba0202437c86f0d3d5aee2bb867e81bb037401356b98cd2158aa55c7e7295552360ab948ca727062c9c956b78fda0b7aa3dc15728f55ad64808936a6e317343339370ad671fb44539214a26f13dc31685871461415629994f09fbf031404d8093014e3f7c82a92bf226d5ac601e93b8aa1f191ca8754458fce0b72a12c5732889051e0a39424ad5f00d403856ad89ea502a023c05d008e14bca7856ab8b5e17caa51c62d29455aa629593daad4f14cc9ed4b958fbe21d440649af91a60daa437c4991296104c5ca89ae90d321bc2af8868a50f5a1c94394bcad4b02dc0a5422980a208a25ccc58717315a8e2b9874cad43042c0964865938e49e4253848490c321844328562aab70cd4aad569f928e25d2b4ec8f1128e1fe44b9569b91f20e82b4ac8f12d29038e34880e2a943243c07694a0850b0a1441e875aad3323ac3ca83f512555a5e2268243073d5a564028947087625ca72ec3f71cb95a4e1fa879b1261599624c9664ad2307d4aa7568f91d224b2b46c10102455a2e47a83a095b30fcc4748431128e131c56c8972ad131f34912568791de0e7ab42c3f92d0724241d9568194221014901567f95724b12b3ec1a12cd559ee30f95cf91de573ab3cc8fd126d59de04d8f54aceb12c44e356739286244ab38c4f51cb559be009813caa8723a4aa1566d8df2087ab35c98f0d0559a64a58912accf0fec4868265076d59964a5869712255976481965cacc71294277566187fe0ed2b2fc4f524a559761ff893cacb70ffc48183b2acb3243c0779288acaf22bc4c6882eacab297c0675653932e20bab28c56f00c9593e0b08f86a693071c0c2934900d600842ab80809377240490e41d59376075435f564d94ba2caab25c47109e159260d4963eac8f2654472557d8c820654abe564587c62c6c20c82daaae70634ab95643809a009ab20d21d044955f620e814e83230644abe806eac7f00dc18f8070ac7b00dc184806cac3312ecb0c563b836a0212b1cc597009a474428f81b50bba1a72b1bc3fd076121360268afd109a2c2c2a98846ac6b108c16d55a38aca568ab19c04727b558c62df8622a097412c330562f867a514ab16cb5b0e0d58ae1798064ac531d4c69d54f3a9e616a295fc303257d589e011906b0a4158962c495f0a73b16249ce95f0ac47269c73b56218e1a1db2b0fc059271a033a919d23300b1587616d802502a1586e0a9802505b558664b48452a60713749815617817607140a65615861a584e0ce8068ac230eb4138560f809a15f2b06c18d27251d1e0cc84e109111cd63a3873511c9212e0408083036a0ca4425484d8b2e2bf457a8b0b15fe1a7c34d81b50bba021c29283290e9e2132b05c20b23a1547e2ac951eac130fb41d1560792de1f7c97556058abe0b7ab01c3fd01da04bab00c2810ebb1c2c3ae55ff88e6267aafec41d05bd57ee1859346a9a71f842bb953d1e46158a95fc33329a601b400d801f257e020aa69c3330aae156c9fa94d2abf315ec192806eabef14c402285e328521452afac1710d9a18b42b5916eabe708ac20e82e0abe3011428b55ef92ba2022af6c7330e8a479433e539192ba4e42af5c22b05b557a604082230092012c97755e78b5e579608985f4abc71cf441555e18f564862aefc1c723a1577605f85baab4b569403255db920e176aaecc1d323a1575e26b8382abab263441554ef89ae0ad41c553198c761bdca7748c18a7a4c622e5c63b2419170e2e588c10b8555261f5954881c7040c07155cf87da24b2a3ec04f28f957162ba8508ab87076c0a946b98c76164c35c4dcd8072143a652c22b04f130d69bd8326984b16ac2e24be5994a2f9406480c71b992f965f28c25019a30d2adec04d0b2e147aa07c595281d56e620184eeab63042c9d655af87b20f240985593847e090422b4129880604a427754e18ae2143a9d8c02504ed4da62c59592994b2f9464d80cb19494bf62b885068213101c084812ea56f069c07b4e5d8c3223b44964e5b8ce635f648389989aef15e40d480709aeb4eb4a7085f49adb03ac06f80269a6f1f3c29f4c8ba7e6321e01f850e8873111422584391b8d314e6298c8f190e10ac6454c8f98a610bc21a8d6e8f0b1e1469f87811a753136057802f027a4adc032485b8726216c6268d75087a321a644c5f50a49314e6448d6d088235da626c85b086e10d46474c499dd20e74783485b872a0e4c6be8d6d089e322242ac3950726573a409c4d51f95202ead88fbe8f2f261c9d8466f834212121f0c3e11b0a35d42158d7c87c30f846bb84371add0f8621884431ad90d1608381e684db03b4629425f836a088204ad3691cba02542b083450cd6174c12f850504da0f3c20191e51452288c42a947684db0d1412f85051cba19ac2ea85d30cda4da404a863f0c82158409783e1020e4794a3b8c4d1cb656f4270822084bf0d142ea85d30cd6397404a825f10b6139c09783e12a6e041212fc66f26d20d142e992fd1cba19acad785d50c76))) (q (ReplayFast.packedGroup 6 0x5fc60e58187083a4d92bf6d7ed04495fbe19a87d8afdb041c110573786265cda2bec8b10b2a1d8c2be95b506764752bf5c7df10f2203abf4c7df10f220322bec8b10af95f9e2ab86baafcb0c4c1c555f782f257daa95d52b043d1f6618083868e831d0448482728afb16543b1857d0fb256d4028893507c60cee19d89b910d15f8e2ca87632d6557c68fe95f10e9e5acabf0c04d0a3d17de4b285f6afbf0574be59588aee31b4cbb857dd883a5262ae8c1a72ba15d460c49750af1b02d4bc657db83361a02becc1890c825cb2bebc63518995f562c39716afa74d3c95d57d190f6222c8df57c5845a009aae5c2970ee5244e48995cb0ddd18e62c197c4816302c40578638af9f1d3c42457cd83421a02be3c7f105b92c0e0918b0318495af60e397c6863f00dc18f5349ad7a4d22be5c58d2e2d5f2608f816101a15f1eaf9841d030e15840a757c58fbe2122be1d2f107b55f060da91d0ad7b006c00e81c7030a5af2bdfc081004203cc1fc821aaf7b4e3c2d45613868e5bfa18fc31f2c255eee48f891b0d795ee6177896f07b55ede3a987a2aafb071cabe57b5a5f203d2bd9c96f02ce1982bd8c5dd197d5b7e0c396deaa771604a9d57af838e565abd6caf91a715eae24482cb09055ea614582beaf4f128c27657a5a5ba47429b3c15902360e749b357a3808a2e62bd0c7df29455e7e25d9100af3b048408d9098af371f7c2c48a3095d31f7c2c48ae8af330bbc4b7952295e3129c4e346398c722bc2bcbc30d261d5e5601a81a3061a01a2bc9c0a521cd5e46a3b88e4af1f1dac292578d816e0792bc5c22d0e2d5df602f977caf1315e4b1e54e38c76538abc3c7df101d4bce01b830925e55e1637b867caf0703e40128278a1df062c877571980be5c62bc0c6c50b515dfe2ce891b123a0d1c3f68870abeb57d40c880c4aefb18ccad542b1856216a2bbdc443250d5de61c9839704ed5dde371915aaeeb09741fd847707615dce0c68150aee3178cbaa576f820e0f8abb5c22b2ed55db6041855f0b36009c171807f028b04340a2576b860e5842bb4c30726355d9e444887922c91ba636b86e8994b0c1c652572f8b2e5cba5a8c2ef16a14e5e2cd81db272d5d9696a8026aec7028c87d541b82ae506abafc6332ebd548e3ef887b2a455d865668b52aebf056c32e49a3820e02ec4d1575da3ea523214cc22f05315d6e1cd80d8aeaf08acbab42b1ab562bd213dc2b104f55d662bc81930c821a12babc41d060e0b6a099c11b291a055c0578132aeab06dc31a869c94ef017c31a8a77291900468f68011049506461868190aea7269c70e57518c82053ab8bc05f2e2d5bee32396faae9f1074242574da972158aba5c34728a50516255814503c952663209498ae9305bc0b99074ae8f0ce404284a5070d5d16139929107154f0600e93c0ae870e4c1cb8278ae830ad41d48272ae7f05bc0bc90f6ae7b484c03241df8092077ab9dc0971df55ce631981650cc15cde1d681992e6b137424457338ab215844174b5d80962d72b98c04d23a207345ae572f923a247c0268524ae5b071c0a7572b8b06220c37385a8ae53138c15d838aae4f0c6cb92c99710552bb63f38aeca2171b24370910aae47247429257218636594a56ec57715b95c7e2bb88290ac219f2b76c5572dd95c762c1887f0b515c6e2c49576ae331604b8bc63514615c5645695e2ae2718cc31690caae231f9c19982de890f0e4c1ca8486ae1f0e641ca8150ab67043408395b2a39f1b5c37691ceae1b166c0ed808095432d0c55053958312071c9ca89a2ae1702dc0c6803b075a03e2a15c2e128560b72b84c2792aa620c2904c7e724115c1e012814a994b00ec1d68ca4ae0b15642b08830ae0724943145701934e364ab7fc59b03a60212b7ec99709095bee05b8152adf3155c2af8830adef24341d95443a5ba510ab7ac91f02260f8ab79c48102821222a86c91d2a195b260cc92f904355b1e1c2838708020b0ab4bc577132e068494752e58b1a4b92b03c1070259011e2c48046abef0be4b0355ad806656b2926c3ef2499050e2b08142a7c7017c9f153e180be4f825c1d1d11705219694b886495b3278c56c4c8f8b0e57da21cc439191d31360ae8c4cab57159cad555018aee5402aa5c3eb2a9555164749544aa53160ca94542d89ba50b2943c3ed250d5656478969683ab1bec0ea4a058b1656523cec2f114091e163ce8784812b1bf404a5509915a5422ab5c4092ad55536476954ca863013ca1845ad89f216b2b43c30f2d911de62bd96c681c717f407142858ef20a12b34c3ed2d0d1a1e2c58686ac031264b34477f8efe5802b04c8ef2c1157ce18395f2a08f1654823552d8fde54b2ae9c6fd2ba544962bc9124a79b0bfc9e6555388c6554aab3c10b2acd0d2e2ce834aa7f715b49fd4b6d83962db29efc16127bd59262bc9648acb311b4b2c568588de5a12afdc7e72bf55bc650792c8ab8b00e4ae24dcd8aea3732a3bc7ef28ed09b61fe826ca5a3242496856ef82164db2398c7e90e614b5648f92d4a55323fc95456ed8abe20bab29c5772ca55bae32081890d055ba64ae8684adcf128c1a656e5932e5b3ab71c7e7105d5b86316869ca4131074abc814a838b02dc90484dd030655cc20e83010ac25a94170847f05be0714011801f074e55a2b6fc41d2d495b7619a8386adb70cd4afe529ba536) (q (ReplayFast.packedGroup 6 0x3140d987b9073a22b4afe8be2803300b4bce92330032025ca2d8ff6803315c4bce812b0b12025c7fc8f711fe21f7c29887b9003205540ab8f8516b63fd436997a303da2b8c6478b270a8a1a847fe898f29c629dc7fa40199fe214c401692331fee011427b846d11623ff43758019005a0b9419989951f0a017c0578235047608f4516938a846b00b4067961f14be08d45154019916200b43ff8f8500be02bc1808c0f0f9e1f045f88c17048208e400c80ce8fff0654b168be688db14c401692331fee3ad475c8ac50a8a11b443b87ff10063ff4610898f09be1cfc3978beb158e06547fa8f850da606dc647446d98822fa44fc880718c20ccc3e4846c958b14c43ef802d24663fdc75a8eb90ae201142c48ac510ee3ff44c784df14ee3fd42cd863b0dee1e5c9bc8ac694ef14c427b86d30bc65e8c53b8ae31f0a2c44a6e96ce984321dc7fe898f173b0c04adf4ac7a3ca15c437b867d144a17344da88e4958b00b46208be9032a3e1405789f9066611b414d87c92c3e090c630446d85ca30041c1823d08da30ba4fcc30118311ee6298802d24663fdc7b88eb71d663fe4062816b05ea0e74056887311623ff4c1f86eb097a259c5668ac715ce2e6c9bf971b13f217fc06c40ad873a0bd4016804509ee144441a95fd184e2e7461788770666308441e8c2d0f5e58943de87b918562b7c5738bf3186208e4b4c87f9158a28d414e82a716e6115c056848f156157f61dc890d2bf963763f39180abfb596c1dc83b107f61f5446683cb0ee94cc620e95fd05b6157c99858db8602610ac6cc8b1070d635e39d8506b1ab0c6c39d9724a6cb4d942078454b1a71c6497e58d18b12178cbd189a715c62c9c34d58cfa46604847f858cd8bba5c6a6c6d6211b194156022858920a9632e27b862d15d65e8ac64c3893043012c269580d8ad66082a99c96530194f6e3a988750a660aa438f95332c4948ce2998045055248cc9ed5761b07e5d841ed58c787ea0ab2c62c177318725bc33249958c8206544ca58c18c5a323ac5fc9090771609e17f9826b17b45a4c2c58bba57e3e9ac5cca95101962de2cd85cab16b05d49fd92132b1d1a862c489a70da2178c3505711860a5c42c59c1632c5700c4b1556fd89ba0c6cb7e58b1873a37aa41bc513106e34e2595c8af15d929ee53d8b2ab15f4f8458a58ad89fe6162c55c5e31f615eb657097acaf6f14acbdb58a98ae21a0a6d3c71f1b4d5d56019816b073a033aba2c10b0bf13a6e26e9580849f0e7412741598bc606dcbaa863502b22c8c5928a7315c25d1409c41df8b36077a74cce9b1d320f8ac53c33328d562967518e9f09a5628e3a9892510fa3a0ac50ca7316461a7ac4fcfa10c5a3e7a548d25f1521627637186c91f41626e2c1858d1fe936a62c18581202d369e6d38cf90f1236a2ac0c3332b0162664499828b06f071cc1b529d919e4a72644c8e311ae3222c4bc4e90dfa0892c4ac7e51385615e18d9856b1272c2c4235891863622bcc20588f92a6554c1b5846901e5615e4579856b11b1aa42fa5647930a591ac45c153029a1174232838aa39f1b8c8e758898dca46aac43c30105b948ee91d8da2b10b06641d6847eb107173c05c80f4b1031e147278e490f1234f2c3fd34500c94f06c3c93c0ae071b9cb81587d866261e2c3dc0ab2d9561e615a82af07c558d61989634b0ef0e6c126587580465b32ba7c1872e9d61ce17980c4b0e3269c71f5375862e4dd2c37c0bf02a15d160048b98ac3b262c37e971ea6eb22b415b873d2e8a5c524cac41d2c3919be32081a1083a19bc0a88985132a009405f937505c154bea97942ab0db18643098da2a87b22b4415882d287a0e2c1c287e32d02476c3ea586ba5925a041125869a8e22392a3ac5770bae1a144c09474b0cf0c144175865863620ac4c99118adaf18ec0cd96d6ae7b05e4b9e9860b0c7066426e8224b0c325a49ae585f847228aaaeac31b2ba961762b08684a0db160c836585b85e63edab43c0b7030603ca928c3312d0d022e045806124a161664cb857710615d264568a78ab3b164431a81bd2b39355e6a88d5713b634b2b92c8ad2e4926fec17938f2e5507760ee89bea4835d24062418d831a4902c2bc4df071561561c9839704e148563f69214b0a70c04b669851a3aa0e12c27c31309096136901893b12021a12c25c33526214e6619a9398b09347f4524584591626112ab9d5730ac257f2c1ad83522e5611e2cd8084b08b137c1c158439162610626f8386b07f259c25e8456b07b01840448f4eb0770e0427488b2b073071c0a95837830e086ac1ac33d26222d941808959084d60ce0bc816321914f460c193d0b0630a6c1c0582f92ce5e1ac16c7dd06664f52c15c3332dfd60a636a85a8b04f2d2c26e8333070160963b1940f2b6a219c94d85f511b62712c11c485253211fac10c9652f0d607e0449056b03b0c048b9581ba422198ac0cc8db1331605e3b09476b02b0adcbb55813a8fa17c42925811855e0cbc1c0580f8c3224bac06c7df10ee2022c05c7df10ea2022c04c91b10d1601e316865ab00b40bc0ae9028b007009400f80f8b0030e4c1ca847ea7a302dc9e857ff881e19babfec2ff05c15fee43b87df2ff15b7626e8301114e5b72bfcc96702e64baabc3c8772f0d1f6626e87d8afef05cc03257f582c64baabf2c4dd2fc95fce48c891b144d) (ReplayFast.packedGroup 6 0x3e5c18088c72ae63e7c7bf977d15ea1ce22a6c56710f214b42c484f705ea15347cf896f2fd62d2496c977d15fa3dfc2d48949313915362b388790a5a4b7c97f87c10f923e744df87b91f523e841c481df0b361534c5247398b521b6c7ce472d9f3e627c319960d1efd056e39c872c82b34afc052801902b2025c0ad45f7b1262b920adc5730a22516cb5887491fee3ebc01698ce82b3025c00c858909ee3ae475a8ff906661f7c4fc8faf27b63fdc0ac83012ae63e1402f88c71fe615ac0ad863314622c542fb98431ff9231e01e81a725be175497f85710f821cbc39f87c923ca0e0c342846f2c8e081605c80f882b300644fc8faf27b63fdc3ef8589018a05647f9856b12de05c419980451fe214c4090820523fa2e647fa859b010a06d40ed93e11f09081617a802d169228f45618811101e0164ac98873053652da0acc01925be4bfc3e0872f0e7e1f247f881211d723ad48f2801925be149c2b885d5007a0ccc2c48389096a29dc8768f85118e05641028ff51512166ca6891fd01062394b8d80210bba16ea463ceb51d721bac3698ffd1fea139446381df304108161028159036a611c7fa4a77a62648c48cc49f9807a0ccc75a8eb90a224f549e6855b0fe25ac49f985d10939257e2b9803d0e7622b428785d130c925162ae8684900f4b7c97f87430a7d006695f80188f431c6429f91e286571594ad18af72a75006600c880706563e6c7b8811b008a00ac4a28ff70ea614cc0568adf15ce2984523805905361e847f9816d007e257c7fc87df10ea4e74194822b05fe0b6c9f4838104e21d2c22c928892bf50944af94829293076cc2347a1900e0cac4a28ff70a663dc47cd811b0ea600642888835025614fc61f962114ed127629f8508865725144038019069e01cc4fc80970543193c02d85890a2243ec3a98533015a2b7c57292cb161628cc9e290fd0fbe15bc43a9055273a211c24e894914ee1c64c0587a10f46203447489cd05420be44ba8aa1065529de29f896293f32514403801913f2025c2b787df0052016c87d90f70ea614cc43a90552bee4e7431980c506525d5c85549f9928a201c00c80971353144440190fc92c700fc2b8850a92bf16f4bad4945a79a0062463c59b29a9214632381db29d1201e052809b0032144441a8f69007e14b49e68fa30ea621fc0568adf15ca2b845398b0b15f2200c7d285670c725c7419488071f3e15c40958f9d0a7e047c2859621187d20fe2b893c9007e538438c873710124794a934807b13a166c04281b503b645f47bf48038a7e1f6a163c98b2e3d006600c82c721ae025c7d747ff8e3257ba163c09b014a3e4a00cc2c700311d5e2b39529271e60322f3c63d2da50b1e01680a5058e026c7b48f9d023e48cc7d185e7005a047c9198fa31d463a7c17288790ace0bd43dc8f971f420ccc0ef859b01060214011804b03c259148ea84d72b010b1e095809b1f3a0b1c7b4811f005a48cc7d185e7a8b63e92163c02d1ed2047c9198fa30a5a01142c484f70a2221e42b382c70f723e842f38f9f0b7e1b6c2d48af715ea2be49658a612efa2904bf48f7f00b209045ad815501b1179e022852d10f2159c3dc8fa103be166c016811f24663e8c7518e9d1d423a7c2c485710c76558c3ff8fa92e562bdc57e8af515f24b2c58591fd14825facbf496d12e3601644b1895f0e361d5c2f385e1054e231c55b848b13524e8c194808300460c043f8985310a2307a3ffc8b113f11ee629697ad2f450b1e2b388791ed220d47cb839d137e3ea445895fd185d02c64c5882a815b0114b53401980323e6c83a802d008a20d487a8531023e48cc87d80b1015a43dc0ba856d316a16fc9fd90f9149229342cd91fd14824dfcb8d805901b203442ee829b073a02ac05780c52156191c0ed939731161b0c20d842128fd02c617b80b0815b0064016907521ea047c91990fb015a02c6a2d90fc815b00b483a90f5023e48cc87d853102563e6c05687b9220221dc16380b1060230643ff87c1181d1ffe2e987ff182e1f3c3e58bf11836090460483b709ae30344f789e3182a19cc60e40b190ee00b408f923321f614c43ff80b10f8227e2058c4f7008a00b4298811f10ee1ffc2b7864f246643ec02d8efd1df216241808c191822305c3e787cb0b821c6c5f88c1b047217fcabb8adf25962ba45169787128a02c2163c8350d12178c4d386d10e0e317c1638c4e8fff0c0460747b98ade1f7c2b884f7131e137c45887b90ba617343ff84ff17391ffe87a8eff1df614446228c410ff230f43978ac70be643e42f18c388f73263cb6790ab2fbe43e431d9784815b00b483a90f5023e48cc87d853102563e6c77e8ef9018a490405697fb11624402236c5070a1a156c9fa423b86660c0420e82da846b06dca468635314105ae0b5839d05ea259cbb04019805a04acbce92330032025c7b88ff11fee3fcc0b686df046a08ec18d88ad0e7620acaea870917ce305462b847b048630a211dcff11fe61b7c7b885bf02da00b4bce92331fee04ac7fc823b05ca0ccc23688b10e123ff4625896509ea35f462e446d9fe23fcc36f98410e123ff443b8c5884773fcc01692331fee08ec45887091ffa2f9c60a896508fa317211dcff11fe616fc29883330602301c6088c19181e305441f84ff0e12307c4ff95be846b3dc47f9816d005a48cc7fb8511106a))))) (q (q (q (ReplayFast.packedGroup 6 0x4c06015961ea4671624a785187800252428c2c561297144d64aa8562a23728cc52250f18a625e8a861c02d246542562e88a649fb73f6c06250538bc614bc9804fdb814a024c053809b21e2414c89a8fdb247e4d249108575247a461c861911b246e0554319802d212a02bc8c298a18b7e5b04a4f97c8ad83159436d96c0b13f190401e85d526264d2c10793f6aac318ecab056318d8e58c2c4ec59d06920d2ca21463990f218e2c49c53131955e6e27b979aab531664ad4585180723ea2bd6c8af13165ccc8ba574781724fca2bec53d0af954669e18049067a229cba39850a2671674bd65051a7860d24a8c4fd7b0a644cc062809301363f5c828588b830a48f2c29c0a70189612e18887e700da158c00f814705c1611ea978830b0832ccc00d8fa8b05f1f7ca6691fab047237c3a644c189823f7ac10c55f10513f5e95f8fd6afc3237c46685daaf9b485cb5a9382af5b4cb43f683470046158c0428147262154962de9524af5308aca9755e190ae5782bd3c81d29495e16ada943eaef708741108403025d1aa6354943eadb70c04b6d5347860e4d1abb9c1792c555d96b1992db285321d43a987df0b1221223cec1bd285113563ce84d4aec312bc1a2575bae623a1cb9cd7312eb5387e70f8e872e625ce270fc9d313b6273c70f575b93ce3a32b98c9ed13ae5cc2b9cc9d3139a386ab98c9e31d155c3e1ea88e30be90dce1b984012f4d5b4e1e484cf0952608ab67c3752f515a9e42f82970e252a263258a88a8df02dca375175931645d2b22c7191b99590eb998682ac5b0cf49fe56278b5e147aafed4fb2ac557e62ea96d6abdf1fbc3a65235834648d2adfc7df0ad621ec5a855978396565aac9c47d133d560e0ed86bea7d71bec9f55385a70a549aab9cb8d12e54c662b697388e2b15dc98c429385261c543b853f9a7f22042a14c58f0bc650a49b4479b8f3652f2651c293004d326e4f1977a993307c4aa74c538f7e485a21ccc530872328c64c842d1935328e21f843319455506aa095731c22276c73b557393b227c4710554193da27ac4e98e14aa5300ec1d68278a39b47348e586c92351473636586d5233d472697191cd23421b848e452b58fc61c5a56dc3dd2b05292e31d8a4b256a2b6aa93c5712a791aae04184af0101104e4a584128d4b1aac3528562a9d315dc4c59540a9c7165cb9854dd920224eaa6ac397072a0bfc16d54b7807e0adc6155497872a57eaa46c04d0b2e1482a41c575246d51fe1ca8399038e060c0a54ec981363b246168c4f27eb029c7534ec99d92029c91383031e3d3e76323839507323e729cbc9972f993b667908ef91db14e2e2bd9236a4f70674afc4d11873a3442918c3970732590a8ccc189158d43b63f085772a793ea62b98fa89fa70b9474e4fa98e7614f42854f9d8396054a7b4c3950732071c0c3814a9dfb00fc13c4ef9872e0e548484ef59392287a750c5730e7620a25f4c39507262fa464d4c2f807e0c846174e9f861e3a761cb83952b2135f62208d0498c30c34913434d87a60f441cb839505b60b843f6834c989f1f9c1cb839506220b825f1c0a717c6024c6274c5d8aa6198a5f1cbe3257e029404d8e9e989f029476a4c3f80724bb2127c033049d30f618c81ae98730e5c1ca984a890f069c2434c2f872e0e4c3a48278985b0e5c1ca83052b2130ae1cb83931fa530862b9853d31ad121e4cb8486982f0cf42ce87e1114621aa607c193158d30263239396980f0f9c5f8c42b24f62da25f4cca9086e328a5f1c0a51de92e7647a969e958f1904b874ac581ea0ff407c4ac38aee44644c8882a956f14e429b9002954301342cb97e12c4e5d92003c007001a56aa544c0b708425dca53bc171318527e619992ba935315bc17c982e932b0014bbe49498a7a1ce2389c7130edd231e8d986cd23751ce63a189628a9b02942a6472d848208f4bf4454d80324f5c04b8fe087530ccc180899480334afc00c42a18db616a200cc54d0752026c0ac80190a2243ec3a98533015a2b9451982a1018a1cb487e85732d6226a438c90d705521e8c199887d31224402396c05b0a224f6c2b7905521ae1ce440390f68543056487d80ad15be2a3401480190a220d3c03982a121fa15ccb5887190e92435c15482f30496089cc5342a1a1f600a49ed88752bee435c15090f6875315340ac80190a223e6c7d1852d015a2b8457c88c71f4a159c9ed83a92e3a3e4c4038f9f0e5a627482a960d00be3dfa463cfa3015a2b945198f9b10fe14442b988032d623e4c38c82a92f6d0ea60ac8f970a9a3e8c0568ae516162b7c9658f9b10fe1d4c7518e9f003200f428887df0ace4f6c31c8f930652231c172822b27aa0b6cbb6855f0ab61fc4010804b010a5ac49f984272a8e4d3c2e883a901f1231e406880f0e3225bc97f8f9e8a9b153404d854d0052016c0ac801909ee3bec77f833328b64f3487e90d70ade0bdc4a480c50602231cab990f721561ce40b2979b2b11252617b856f0fbe00a402d84f713f243dcb9f806514925e6c89b863321f2252485549f985ee15bc3ef8eff1df600f427b85d525fe15c438c872f0e7e47944fc90ab3166294452492d910222574bea867d21f21bdcc17910093f302dc989818f292e466239cc62d0c6643e4b0690aa8a9b056400c858909ee3e6c74f8ea30a5a0ccca2d93cd1f4a3e4c43c85670a9a) (ReplayFast.packedGroup 6 0x3a7c74e84ed018a208425d8d071a3210dc6994ed78e3e3a9276ac03f2ef133e696792c6869b3be41a64be997d222a4c828f131df2445a5f4d90717d2024404c8ef91d252fa61e383d31db2641c1a782c5321a642cbd18be90122028c67c8ec9069e0f441e3839309da3b547a48efb1e1603149c584bb1dd60e746834ed59df23b8a67cc8bb24f63bea5f4ced9320e0f1c1e9834f058a6434c8597a30fe6642c1a78ed911ba234404880a31dc233e44cd8edb1df23b5c7738ed512ce2fa276dcef91db533e6c858ef3061a33e2779c71f1de6643e0ce923c9dc3024477c8ee0b21b0d3c45d881f244d641ec838c391e25642e01b9778b213024c04d8e92b20f3b6476487f3187222ea76cc835114e641478980931db1641605380911df23b72ae1c395073218ac31995c31ddd4fd69fa8ea73207026c78953f59da602849fa4ed381323ad25f4c3d1078e0e541c984ed1db612ec6e98df5073a10d4769819717d13e7629485a89e3713dc4078b49226e28c478d86331f3a3bb2af7cb33003614f4a07855b0fd6142428585af14c945663a29158a263438c89890e0902b2054af7590198de594ac40c4a306ee13cac2ec4a7138932b6c1e8cac9c4b23542ed47879c4a1e1a821c0a51f3d389e04990429c4b389432c86551c79389671386571c4920ce419937da6fa1bd2c29c061012e3e52bc7c0992f1d5f2604d8fc4af1f026c8a1564f8c8218f40604b5d87be2d72af5cfc905523eaaa82cf752136028484354eb9ee6593c7ff49138ae6143a34bc04b0101127e4a18697093e244a20ac49708294ae604c8180a55f10f4b4f4f959f2a026404d90dc9f2b3e540538f9aa39b15cc9c1516184ba45823c1c61113aa1e0a8e5c3f52a994726957877ca2631b3436490dc971f190433e478392522e3cb00477d8efa1e0a034c03700d125162ab8944a25f08b447250d9818a05dc0b3906e9cff39fc857c091014e417273fd0430126450a73ed8531f7939ee7de817902ce3e02725c61113c2472a724c5570ab21afa669c4a503c932f68e691c880a301442ca978e8f171e2c4ef89cd19a132d67d380191f3132b67a78093011e3e6a637c55b30b931b610c92b892370bfcaf5479f9232246c50f478b999e334c4e98cd68f0f32b465a8653195d1e163c598810f0a1e1c3cf8d5c8f330834b0347938caa43da3c5d8810f0a3a0c3c58d608f1f0864098477d8efa1e3c725878d1c911e0e3c987831cf61e6473e47838f0e1e0c73f47939c8a39043c08e428f1f1e3c3c98e8298d731ac6368cbd0d32332a636c6970d22330a635cc6d18d61a3c637428d80960cdc03f40e987fa04ba06ec0e901b90a26146828888272ae420942b18ace0ac283fc02b0b7e5f2281dd56d0a493ef6c8090d92076520ca758fbca077031483f8093207541fe83f80c5225e640486c90af226248fca8250afb202436404d8fbd247a4d240aa98a1215d640605280c4b1ff21f44928e88a56718cc2b692b3263163f64b2935cb1f71abc43358f9a8fa009ac7bc937242e23f44145413803e504ab5bc3352d6d63d612e98a4ad1b1834b4642898512009ac79c0df24c563c6475878d125563be184936f0ab601b24aac955138163b61ce8002af8f00fc11593d505fe5f1c2ad87ef31d74fcc64588e5121e09e2905c59d241563a637e898b0d01546e2ad951ab1c34744040984d809217e2128c405309909263f382de800709440018248b1af256ca155255919649526f4cde90856384ac49c8df11b219329fccb1725964fe2c0dd81b169d5abe2c398929abf357c4954bf187e623bc5f8451ba5aa009c28d81150bf152060d196aea2c30f5c1e482bca2b3533ca40514da99e547a875c0352c2942fe3f085992301423e0738caea09300f47d44fcfa29a42fc7e780a521d64124a41908ea17f026c8a64a8783362a1a824d14d31c241248b0923f31ad4126c6b9159229a024c824809b1f9e00e42ba934900d642fc0aa98a0b1cf43c4658958eb14302bc319802b3141639631a8c8eb1af635c8a658e3815e057c06858e181363f3a95ac7612569637e2d985b102a15abe2bd83252d5d635e05290eab19f2d24aea58cb94820162c5acb3d16c1357e6af889a99371e541208c9ab14b0fecb41497792ee22f44bd486390c64862c25c7ad27b147de48a83ef050247daab7c7b32add60461c983fb07c513363d793d8899311e412e965a877713341dd84c8affb276c73c4dc7889a10ec6e34a0b9416271a956c8ef255a52f2bf5d28b29795cc64eb89db1ac1473634492e32399372e2168447087e372a743ce1f1d0e5cc470e57e98e662b72beac57b30955f462de865aabf315c4afc57a385460aac7db4e1f934a387a8bac57722e92e7621b8b9c99330fc464c55338ad654ca0acc1e902b15d9e2b698b4ae770bfcc08572586365c92b8ac4f72fa95b6e2b397e8ac3f2244be855d58ace5faa1a0c8912ecd0a661a08298aa771594a9d4133805604ca374c1e90dd148261879208a2171b8c88554ef862653baab0cbe32e75538eb9794e295b3123456c54f18df25582a5ac0b7296930ae01f8c2a8827126420954958c865252a5cc8af2ba9524611597fca6e31fb4b6d46a9862e5c522dbc1130d51043e08785b69df72f8c77d4f419d923d02425c58d109528be02f8a2e846f00cc11b46718ce24dc2426c58d1099)) (q (ReplayFast.packedGroup 6 0x2f8c1c983992b9210a476487f311ba23444d0885b185648f419341c390e62fa47898ec90fe622dc45a809d08523c8446e88d10726030c0e184351e3226844b78177194230ac624443581863b243ef856717c6160c1c98ac70dfa3bb402f80af02be10d42bc802b093257545a6937f185631245d1952501ad12660158579158e3bb40af80af01863b243ef85670726257434086830b7a18ac24c8b4914be203406b87193216312224cc15f00be47d4ad593dd086e2e8a21acac71dda057c2148ec90fe63a9c01792eb12ba216c6158326838721cc5f48f131d921fcc45b809d1e42104c0e18f188827030c2148ec90fe62f8c46e88d10726193c4b789a12baa2d245a9933927f63a9c0c28eed2efa2f0c5e08309189102767898be31f7a21542708f19013a05540ce818703323a9c7768ee90c664fec52792112d823c5a04ecf211e263b243ef856717c6160c1ca8393090611fc4ae95d516a64ce41868ea700b64fec78d8ee91e223d4c01e9230811b2fa4439839507263b644e5808d1e423c4c5f18ec9013a3ef442a84e11e32104c241847f12ba2834aea8b5326720c347898be31d4e4fec21a81651dda3da47a94435872a0e4c6408c7318ea2fc463b44139f7a3b243ef8be303d2159c747838d02aa06740c381991d4e3bb4774863327f62e040178c4d14924bacbbe88f1128e13ec27c8bb916aa055e56983ba813b2fa40468f131d921fcc45a87771db223744688429013a070c78c89a112de055a0e1cf1317c6067c9fa408d814e02320abcee10d2610d4699409d872a0e4c209925d143210d404e8437087a31ca04ec395072634142278c74811b3b644e58be910e60e541c98f45189e3d0445a87df0eee055c25a808d013a07a40e18413018a21542418f3513fa28342b5880f169212641f3849f1a4a3484bf59550893f0f9c24684c715aa2b445bb92c1297a2ef45df8d692946580224cc39507262ecc5da8d051a26345ca5183f32aa24b0cb004413872a0e4c209842f1af9104e1ca839318e610ac63a41c39e82237446881550826031477089a10336067c0e1441382aa06740cc81c2813b027479841c39d6a3bac01792ea813b055c77d84b9018a12fc25a8be9189e22d43bb8ed913960e541c9809d0906263c5098a0d1e6a1b7c6858d5318f605b4956408d82ae12d476c83950726257476d80c50906023479881c3013b104c0d4809c88273bec46883c711c60f5479a809d03463bac09685db023a16fc5fd41c391a2238c42a819d259e066479a8eb51dd616fcbb38d450df63ce2046c157096a0e541c9895d1db603142418be9189e22d47a08ed911ba0f44362849f1446272424c808d0346066404eceb5013a3bea046c689096a0e541c9895d1db603142418f4113963bac20981e910aa06740c386f31e6a3ad47778b2d166a15ac328808d15024a0c6268b79077e12340e1449991ba0f445f48ed90d8a12d44ae8a231392126476d80c5096a0e541c9895d090613ac77586c5144605541cc8d4f0d5e1ad40a98eef015e183c42a819d1e6a3ad4329802f27f63524526861f14c5183e1e383d51df604b410081f717d9127e25a83950726257476d80c509062fa47a28ed90f96280c3d98f310932127c275c199034e3bec36f8f34893f3cc425a83950726257476d80c509061f7c775849f10aa067479a8eb50ad61944329805b27f62eec6a38d4b1492210c518449f878e0f5477d812d04022fe43078bfa893312d41ca839312ba3b6c062848311a2238c967841384063bea0abcbe9189e22d43bb8ed911a20f1c47183d5072a0e4c24f80c502ae257420987cb1432285c7988d27090634b4307861d1a5233e45fb44138eee055c06289cb11a2238c1ca83930932341c68c8d31128e0fb4a5e92ad16e62dd40618b43173a193c2098d35140e34b48f485db1a5112664e5839309c2282450e8efb093233bc685847103fa31ca24cc395093233fc6a9847103fa320224cc8f507da52f49568b7316ea4b045a1849919e2349468e8471128631d432b897489332e740b684eb08e2340c24c8cf689d731ec64284998d9a1264b394157818a272c1ca83930d2613ac2708a09142a3bec6b58d231a2a34046b3894b093211c41f694bd19064ab45b981572cfd13ae34980c513960e541c98cf31a0e34646998d31131e11f44fe83ed297a3cd463b8d35255a2dcc0b0894b093259fa24fcbe9189e22d47a08ed9093e13ac349ca19141a34ca275ced9189e3d045f488b5093e10a43bb8f451396237446883d107aa0e541c9843524ba341c68c8bb91a662edc6988a13134227f447794bd1a5a193c33d8d3516e62df49278d2925822cc43c196650dea1a24345869319ba07a4a9181e50ade303c75a44358852272c1e883c7072a0e4c5048a15143a13ac6b58d231a2a359c6aa8435297a320c5b982092582599466f449f88521ddc4e583d1078e0e541c9896f12da3b4c5048a19143a13ac0f48bf50f8224a421b844f1a4a34746908d1b18ea186c104849f19b524a66858d131a12186c9be892897eb07a41ca839317ea34346828d0b1a2610f44198c730c3e084c5f94bf583d210dc2278d1f1a3a348463a88330426187c5fa4ed3872a0e4c68384371a31313e6278ed29dc30e541c993631db70e541c984310886341276ccbe9116e1fcc7648f491e260f441e383950726) (q (ReplayFast.packedGroup 6 0x12ac1f1804b03c511a623494d889d723cc1d08aad14722c145c685c5118a25d225fc955252e20ba24fc96f2ba910d62de9644864b0c940d489972c85104e2f185530a8e152c29486cf08262c9c34d8839108234e4a768512882714a42f185470a962b8c57d8836871b1b441c643d189d24faa1cbc7df0b222bca1c6c53131a10dde3a7863885b709c41bb841307a2026c79e94b706ee00a403083930732558421a8eef05b63cd4ae48eeb28b605747a0856f071a01945248397072a0ccc9eb82e32dfe3cb43ee849e85b710d4777805b072e0e542b684eb02ca30b461c833327ae0b6c7a08f451e5a0b94bcd9588893f5c5479c4435838e501c2fd4413882609c21e8c27107a2104e1bb809b24e50f463bb8271011a238446e83d307a20f1c20984350b3a0cf424f93c329ca514c00d877110d621a42ad89c509d258b41c382c304c24ee224fc49f067a0ddca29861c893f0ddc25f859d067a23843bb83d30a221dc41ea83c70262238c9d688d1127a0ddc042849f0a7e182a24fc08d10d61f74434805b0d5a025c7818f050ada5aba21ac271086a127a30ec0971ded127e5f1837700c218747a2443584e230b41388777086a104c1bb805b1e8215bc04d849e8bf70e541cc9838893f3cd424f84ebab8618b479c449f9e5a41547a2441384e2104c24f8376897f025c780449f81363cc2209c3770826127caec9560893f238c1ea93ad197e5582209c777093e0ddc209809b1e59127e1ea804d0b2e4f0c6444413ae1e0ddc209809b1e71104e470877707a614443b8853b11a20f1c49e808d0bc614fc7168e2f0f0238c21bbc377281a3ad21bbd40d06ee3ab49eb990886ef0ddc01c841332110dde1bb8413a81a2f8c764856718720ccc76696ff10f23b043dc8eba86ef14441e983d500a64bb21a6c33329a909c61ca82711e0e00fcc7793f484e30ddc78e827132063a9c61f8575011a0f4c1cb83d5072a1fb4988834700a614f43b1940f0b2a490cae298fb287d09c6138834d05ca3c4c7908be31d4e00e4a41930b2c2a48f47748f1908263c3a24cce1f2eb6388a1bbc23311c223443bb837709321d321bbc49f0e3e0dda24fc37707a608cc1e382bd055202346ac88891e2512663f983779d923c4a1a6c271244e3a9a138c06127e902361bb849f011a09c4783408d893e0ddc7898be309323c7c04682e505ee0bd47538fbd033a0d34c0084e1116d127e04682e51d3a127c138808d05ca3d0417582ef1d4a3c247858be3033a4b5a24fc271011a0bc41748fd31e1909c6138808d05ca0e5c1c9849f0f863bf224fcc2b04e30ddc04682e507a60f1c162827089333f4c0464271872e0e4c01f827086ef30b404682e5244e0ddc7a0808d071a126404d8ea4893302341bb8f41071a0e54172839705ee0b6c19980931d250e3678582f71d690dde04682e5072e0e54275408d811a0ddc24f8397314e3d021bbc08d093e0e3495f83770bf61aba1bbc3770a5a0e36046849f09320e3400c861d1e5a00e4918438d811a127c1c684bf1e1622c47a484990fe621cc32886930189194601687df07260e6495f86f31d690dde0468499093e0e341e888dd17d222c44e1887306ee194435a92bf1d691ad6046849f071a21cc24c88b107a223745f489c3097e0ddc3288f0b005a3cb400c8f490fbe0e4c1cc86b5018a1bcebfc95f71dd6572479a46b5811a127c1c68873093222c41e888dd17d2270c1bb86511e5a00643f9869389ba0c0446e88d1072a0e4c240847f03422662328c651257e1aba1bbc08d093e0e341e888dd17d222c44e18777072a0e4c29e9453291a0dd41bb83710f661eac67a8d791ae235fc6c98d911b16090421589d7250d1946328809b257e3b3a328c4f70eae194404d92bf1d7d19462c18be307a60f441e383d5247e4664307809b1d823a6431a86d500be0ac2307c59b0df2074c98f45fb811a4f5c24f45eb8b2e0134ade87b50a4912fe04694b7071b127c04684bf06e2514c24c838d1e7a3cb49ed860f1e1615bc9108eb4871b1fcc5f488b31396127c04684bf06e2514c1bd837d11ae12645f196ff0ca22abc35a85390d5e1d4c47183d50bf62f8c0f4838d072a0e4c3498e051a7638b46de8dd51bee0c4c48b924d085617ac7eb46938fe62344470874d0d261abc3a98e408d6b023424f84bf06e2514c29f46af81363ab2349c09b1dae3b12328c8e111a20c542ba80390e9a4ee230ec54d1df512fe913861d155e2fa424f861d17c610d404692270932026c75680ad27b62b7c75292cb097e1c64b6d443587aa01342cb84348c3b023424f922717d2235c46883c71e7a3ad42b7860f1e5a48c4a29948d007e0dd42818f0b127a369a307c08d09321f7c43980ad27b62b7c78592cb265212fa275c03f0c1d127e24f84eb24e9183ec2a837505b513aea06808c897f00fc76a837b2e85127e046940d321112665f48f450932026c766449997d2023424c92bf1dc912665f480931e8910d6aec8c8883875c54524409d833a5612046c08d17d20f4c1e3809d17d202340e187c323c64fd20e1c3d3078e1f3c04ec8b5292e0afa046c08d014e0272046c09d011a0aac1518f3d18563c2a04ecbe910e63c847898be31d92159c3f987df116e22d404e81c31dd212645a484350336065c0c18f191d4e3bb44ca95f68933203c406896f0e324bfc78c44359e26) (ReplayFast.packedGroup 6 0xa5672989f11c8e1fd43bb85a706d21eec72682951b7e10241018ab5167a06d436284b5077a0f9c1f8875d1bb6311c28889030d221af4ad896ef127616d47148a250d7e4b4465d8cb704421e4a55ac9f115aa2d841dd91dd113a10a41f283e707de1ff46ed8d411b26213e481825d07651fee1f3965d1bb51fd636284b50a9606d472386c50406394c2d389f1096a088c88090fb144a1e4447e921b1a8107d672386c51ca6169c4f88369096a1ddc44e87f90ffa39646c986951a821f5c6c6874f044207d4ab386bc8d2b1ddc36282031ca6169c4f88369096a1eec2648e4d1bb60a546df82cb06da37e486e842b044211f46c4468d87e6132c94598f083eb1b1472985a713e233a40fa8491096a2f445e98d4107de132c56a8ad7152e2d8c44e889b0ff21ff43fa87fb1cb2364c6c6822121f2437434a868d07122ad41948b0b109d36361f792d108fa376c06282410856362e6078b699bf21f4e1658dbe8d23391c3628e530b4e27c467481f5096a1f5c3e984090516362c16d822116d238d434891bb228a28941b682b725a2364c89182431bb52da648c8e5313e21b1425a810b23ae0f8c46784a9127637e451292d11bb62da42158ad51b122aa423e91d91b25362e87c86912ace38d214ac83d050a62d444d4291881624643d68e4d107a36fc3568adb05220a546b64d899ca638fc2d380c49b0f4aa4415449b893633a26c1c63b0d052afe53f8abe9afb51f42924d7992021ad2678d4eb02d233c2043d487010d35dec5484f49ae30facb454d6b91de4aaa235c3f908d613b26b3c91d052e0f8a6aac9e913de0d8c72c8e5725423502416c5730e9220b266fd4d1267d22fe2b985088e57011408f8058816322ac05847278e4e22fc3954cdd99be33726a9c63302ce0bd4be186609a971b243168581067a16746a5963b0d3d352e2c08b2515c2145c02093c2935f1fb49889887261e26ba68bc15b241531be3428c6f1a2d2e0e0e98b829a930a2c3564d47a5fe4d2c9e49102958f265c5634d3b864262f2596d2ff165a4fca69ac63f12a21a12563d653158e6402699c1d3043d34c64d38e8a98eb260c4c994250e9217448978c749a5b39bc73889e31c1d34a637e88b11451349e37e966a9a4b27048ff4d1ba2ea22ac68d4d2392025902690d0470e99347e4e48a229a3b485cb5a94e09a37056ca804d198816288a68bc15b105134564d3858d0bef1d4c2fb80ac82d305a404d815d218d343638f83da9a131f9c187965282d302240b44d078b9a4794ba6451d923e247428e4d058bce5c120b4cd05013605a40ae885b02e6030c04c82db300a42cc68390cd1de251a486880c51a12137408f802f008a14c46868ae7148e016414d95809a1b14c4878971b2f62432a683c15d0136030cc0280992166341c684d3d72189341e29d87770132026c0ae90b302e6031408f8d050a2214fc68390d10ea6430c856831300c636344b14d078eee144429f80450a76026404d815d216605cc06280c3300a047c0b4885b005e4b9ca7294a9219643c42f1806315ce3624523831300b20aa48564d0582ea026c0ae90c89a0715c431e863f14ca141c2e9855d0ac247943b0871700461482680c7692f1533e601f93c90e861cc4a708cf7a3ca173499d956299e3429c0b29070904b03341d04817902e20942b14cdf99be36144e68d8299bf275c4e88db299bb36dc6c389e31b69336e29a86db2e3932c6a6790be8347068cb1f4c89861a35da581c30904562c0c9794c858a221d4cb108e8298f70fe4200827698eb0c84a9440fb8c5a259407d4c4f845e0cfca22414786221f9c2ce8347288a0b7c0118087028e2eda624c909076930fe3f395f3155d30f64a893168d631ac4af24c398a7a173497e4c2b81ca58da607c27f06a20ab25fcd7af038e008403f4bf5830e48225f8c63b2cf92fb608e862897d302bc83f4bbf977e03125e1d87907112f061758fbc977f026c7ea80a701263ef495f904e977b53eca284bbbaa5e20ba5dcc42306620b8c2b08152976f1f9c2bd8562976b251c20a4bb385160af25d1cf9530a602947e04b9d89ea37325bcc09928123e925aac1952a292d4e3f8841f268d2cb605c803b034e0eb42e780f89607512c13c4ac78ac2175ca4e4aaf8fce15ccafd822b0e9200fcb844a63924a393a50ac6ab03c92826a2894d294071734bf4499da1e232c490249959b1e4d0c69e496d8aca45c42d4494d8622511248bc59d122d24f631692050892196a42dc85b127a42a24a5c57f0bc61b3c34e4943aa222d3a49ec0a7215524a626f8a20922f19d4336867b2701238e2ce951890b7238c7bf885b2155238e04d90aa90d7489c61e923c8ce3174c338400981a2002402c485ba57e024c81548438ae600f4489949522b12106be288e4907302ec9e04837807a1f9ca0f85730e76142c489882d106217443da89832f211f2e1c7849123f21a4a3c1c60102021c1c37f81e90c9e2c0a3abc6772d711bd6258894d2a7e49a44ce90ed13351bce1f981ef83de553a0fcc60d03f2550a35ac40512711abe2028a1b29b912be25794228d5b12bcbb7469391ea110c1cf45c78b56032c2e3465192025b122e2c8bd118a171230ec4b514425d6c7ef45fb920659821ffc90307fe0eda08ac1152aad152e547921d11fa28920f9c3792c95078e30980ff03e65522088c1110282)))) (q (q (ReplayFast.packedGroup 6 0x376c8e295cf297a59ec43a86050eee1e0462391c71c6a1d3472687692ddd07e60598e0903d20dec0fc8e3f0506395c1f989ef1f9e288c1228ddb096e2b545548b771536573caa686051c5238d448385af06f60b0411982612c12030c4b185da850707e471f837b016638240f492a10f9a39644f487fb0eba376c22183bb15aa2aa4208869283f338240fc83e707e6376c1438e5683f30dec0598e0903d20a0c6ed83fb04ba091472c82871cae278c0fc8e290b5a311c10a820f196e33a422486f31f7a2b4422f8ab9176a37e22d6c9e31cba2dfc94184b78f321fd45b441f99c12243c13683b3188e10a422f84771bf232dc10d848d0b6e07e471a4287942e4a7a141c28311ea23bc72c92a11cad0a0e1bd80b31c1207a41418e5908860a1c4e583bb15aa2aa45bb86931536104611982c087eb39741f8c825188e0e4610a8cb6850f3f3c4f196891cad0a0e5098821050610a423e8467196e37e424683f48507267c7de8679088232da059ce09069e0d8c1ab836906be35046df8e531b261a8c1f889cb0976355471f80b307f6101c2048ddb188e395c4f188ef1cb220841418aa716ea0e444cf8673050d0e46704835f1b260d8c6a083571b7e0da472986a307e2272c25d8d551c7e02cc1fd8ddb080e311c2048e5711de278c72c882105062a9c5ba8aad146e0d3c0f4847d196e086c063968d1c6a16dc143ce29301e1ddc45d4283a5620e8471480c70ce6564c65b40b39c120da472983631a820d5c6df835f1b261a8c1f884bb05160d3c0598b75154e0a0c15f823304c209747238ddb11f20e7a141c7cd0f86395c72389e311d639641228ddb073e08cc15e40b39c120da472983631a820d5c6df835f1b261a8c1f88d551c7e12dc25d89cb069e1a9c3e687c30f6e395c72689e31cb20b2c6fc80b31bb6091623c98f481670e443bb8e4711d624bc410870b12222f445e984111c5219cc72d894109ea030c1d088b7154a2aac41a8b3b157228ec59c875b0eb24b1405986370e520a1c14185e1048a28d42d6441191d6603c6238215041e32dc6748137104a2a9455c84108d4f38241b48e5306c635041ab8dbf06be364c35183f113960d3cb448e5713c6396441088ba8d470f9454143f187e22b545bb8aa91c120d5c6df83631a820d7c6c983691ca60d3c5428c47153620041e683fb0812376c72b967b1cba573c71f8e290c1a38d4a1f86a70d461bec45d88b910464caa400ca9b05160afc12e8ddb12e6200254dc7770f9a1f0c72b8e4711d624aa542c3571b7e0d8c6a0828b06be364c1b48e53069e101c1658df9150a25ce21589731cae4a843e68e59057e08cc3494a859bb6097415e4973a97a59a43bb8233057d0fc670483571b7e0d8c6a0835f1b260da472981e907e2101c4b98a8387ce0fcc6ed8e5704ba1f34b6743f19c120d5c6df83631a820d7c6c981e9188e0fc44b9c7f510030b2c6fc47f5891a131c214842b0862376cc7a8e588d2b38fc72b8e0913de07a430f83f7144e288c34a8ddb2cf62dfc9418691098e0eec246835f1bf2364c23395a08f330d5c24784ca8d2b27bc23d89092b4237e424686951b7e0d5c2658ad515a22ddc55c954d125a38a445e88eb01de479c72383b904d6364a34ac47b2b4237e424686951a820d8c2658ad516ee5a644988e470f125784726469588f663d41ba8d9306be1a52348c4290d211e4e9248e288ebb1f34b2e469588f663d4ad08fbd1b2610b46fc46918412382421584431bf2568472c449b8d22376c24d869506f2458234ac6911bb6126c1ec8c6d09b5126e3488ddb07f2100424d84ee8d231a542008d41093656e4348440188020de427646958916128425184a50d2a37e46df8ce903d2085c10c8cb7188e01d409b83eb018e03fc0df8a8515062aa455d83a1117a105234ac4f106f256bc26dc6911a81126e6a082190d211256252966309da08441be8d8888bb084c9b043f589862b5455483a1104a030c71486732ce103f607e810709362ac21f6c60d0783176c2d78e3481d7136c26f89cb0852286c50c8a111c7e394c72c88f507da364c40083c101d636fc65b845d1bf2251c4b98b8b155256541cf8e47046608f4ab58d4087db23d4214847108b632dc6fc8657255e2e2c5c28aa915725a2c5da80c3018e33a43cc8c46878323d4214880101d632dc22e8df9092a251c560957281d723d432b897717162aa4aca839f1c8e08f492c8d4081bf0fb4ae7954d0c3e18147148c471c6a5a84b77891f021616bc07580df28fa0f8c6518d74877b123c26241fb9bb6090472b879511d60fd40fd83c1073e4a1c1de8aab13da364c54c8e53181e36fc1b883631f7907ee72b8ddb19363964120879511d60fd4214839f15562a9c54c8ad3181e36fc1de8d93059611f46fc8cb7091a0d8c0fd84c2877b395c3ca8ddb04820fd4475839f15562a645538ad3153a0d74c6383bd012e0bea1e0cc9b1cb209043ca83f5088210ac21f8cb71bf2364c1658dbf181e2a6c5bf9699139627bc4f68e3f1ca619e494643bd84fe36fc1de83c1098610ac21f8df90596364a14ac7b32ade233490e427d84fa09fc3568dbe83eb391c1018e530b4e27c41b481b50fea1ddc55a8a97052a35041f791dd15ae2d8c0fa869180aa311a14ac7f50eee06d47238e530b4e27c41b4829523ba2b5c5b1889d0ff21ff472c86951b25) (q (ReplayFast.packedGroup 6 0x168217dc9ef07e623bc21f83bb15aa2aa45bb83a12cf624b40618c470c0a478471a41c183ea395c70480691c7e27bc0fc8d9303d2070496880e51cb2288cb3384471c8e3f7c402846115b237e20e0c1f51cae38240348e3f13de0fcc0fc8d93016607a462382230c3e1a540bd83bb1fbe2b5423d8b772d1e39620bdc44708d23962034c1f51cae07e46c980b31c1207a40e08e4700d208541058c4719d205ec214843f085a111c6ed8df91cb20fec4a98679121226841da81832aa505ee07f849107e6130c56a8aa914da47646ed83fb01de05ecaa28e5908f631220bdc6191c52243c33a83ec81df030c07781230c3238a2034c17b1c1207d472b83f303f2364c05982db03d232dc034844500c60bec1dd84c313da278c24583c3091e12442468e531cb236fc6748df906ea083c7de8ea9188e118c6ed8d6b018e24947b68fc92b6609ea17dc44504662b5c54e82fa82f707d472b81c11c8e23ac0fc8d93016638240f482fd1bb605ec48789091c5239644f18447100a0eec56a8ad316ee2d0c72e897b188e19641c8417b85fa376c1fd81f51cae07e46c980b31c1207a41d983b70852030c0cc8cb700c605ec6fc84631cb2278c1dd8ad515a629b453e851903021964714417b83f2364c17e8ddb07f60ecc1db8199196e018c061842903ea395c0e08e4711d638241f980b303d212342618ad515a62ddc5368a7d0a3205ec714813719d2083c623980f0eee1decae38e4c85fb07047238e0903ea395c1f981f91b2602cc0f4843f23b2090c5538ad30776130c4f6848f0922394c6df8ce906ea082c1078cb7188e018c0638fab282e41e20e0ce0903ea395c1f981f91b2602cc0f483f508222b545548b77096e13246ed88ef0742030c1f881c1042a082c6238ce9256238a448586752fc20fb4496954513da3964bd38e52838338240fa8e57016607e46c983f508222b545bb84c91bb60fc447783f315520e8406184b715ae2a7465b8063019a38a448581c11f7a0bf43a687112fc21bf433993bd0c390bf63f982fc87e31ddc3e194bd13da394a0e0ce090992376c0fa8e5711de0fcc05981f91b260fd42088ad515520e8465b80c7188e083c6748491080e0334714890b00c6030c25b8ad314fa2b4454082db03d2122423f83f10bb6489c28288d50b5e16cc2d88e35029a33c40e081610b42008c16a807f1b7e01d47ae45a1880e152e082812e8383040c6c98cb700c607a40e081bf0bc601d47c18dbf2da60b54c7c44c983ea395c70481f91b260fd4059841115aa2aa425b8ad314fa29b45bb83f303d20fecb7b96670186066465b8063030205ec28c8e2911da196472c84631bf204dc674820f188e603c72e877713da132440e8e528a3338241f981e904da311c10d968d0b6e38d2264cd9307ea07a42088ad314fa599c06183fb15aa2aa425b96f7033232dc031818102f618cc4868b770d8a0fcc5e88bd30e9a4b5c38787110e1a393426489ed0f0224ac80d88e911da15ac3fb85550b423fda264cd9307ea104456a8aa9096e394cb6782dc8563160c15844b784660994b348dda87e3193c33c8673196e38a403188ed030220941f8441187e607a41dd84c3139627b44f1848f1ca639646df87c3103a0dd445d43f5888e0fd472c43f19bb60a0e061966683eb07e40598e0903ea0a0c6c984111cb2111c20481e911e220141f88e2929ba49244e587770f760eec7268ad50e162b3c39143f19b26104472c88050e32111c0f484b71ca620ac4f38fdb07762b545698aa916860fc4b4a89771bb637e432c8461196d12de50b968888231024507920284c3254c6fc41f583f2364c0598e0903d238fc13092a124b2391c0fa8ce9082211a621684451bf232dc0a084ab08d1104672987fd1c7e169c70489f1016607a41dd8ad515ae2aa45b191d9113a376c3bb965c87eb10a421f8ddb04ca6292130ce3f0812364c7048e5913d2111c1dd8ad515a62aa45a18261050749647234261888e27a48ec9695100a376c6fc89771206195c3298cb71c521184a0e41f9816638240fc8e5304c2395c1418e3f13e2169c2088e59144a0fd47e792a91b120c6c72387f9238910460fc8e531c1202cc1308e57050638fc2d389f10812246416d81e90992376c1f384b715ae2d8c2088d8908fa08941108d491b7e152c3bb87bb113620f472644118992376c2208cb70d2233a492c81f48507102414189cb13ce0a1e9018e58850707a41418e5907ea0eec56a8aa9050e59746ed879307e323d41f3955507e10fd620484290886213c6ed42878f8e391c3fc88f10f76393459e8acf050a1c946df8233050e0eec21484432cb6376a143cad316860b2c6fc84312d390a0e26496f1141e376c6238fcf24ee4aa41f5836d0f76391c25b8dbf1c9a2b5459e828484c307e472980b31c1207a41f989ed05060a1c12284b71bb62b544778b7731e224ac72387770f020984482882706f74fbc72642879c12394c4f683f3124207a472c8a2111d23f3c1b68dbf091e1e643468ad51c8e2aa45bb826112561ddc3c08e4d0e1a0a3c3b7927d0b2a537c3a6890b121a38a46ed844307e90a0e7048e5313da0fcc4908e3f144e169c7e7836d1b7e123c3cc868d15aa391c5bb82612a9a38a448582831cb223a4495892d0eee1e043028e4d1c6a1c34147876f24fa1464a6f874c8507242c1308245104e) (ReplayFast.packedGroup 6 0x44120bec601020255220abc113311902ce481890111fa03940f48ddb1c52311c72c8e092aaa2a9c569844307d6055c6fc848d016505ee4818ddb120238a447e8e592aaa2a9c569844307d623fc72380ff0922326426189e71ca65a243d98d411c9a090414f89150f95055e0f48e09059636fc24780b38166130a072c9031bb6311c4808e29019623fc72388fd1cb2232c47384052452055c6b88aab14722ce45c6818102f633a424a847108b632dc6fc8659128e25e43fc8e532d1203920bdcddb1c52311c0658d71155a29fc51b8aa51572078c71f817b02fa11c424d41818eee23fc72389031bb623f472c8d93100a090c393417d988e376c71480cb196e03dc32c81eb25fa41da0bdc1e9042e32dc32c8bb502fa06046fc813500c6556422d8d9282af10a422684371b2637e4250840101c904b6b488ce881e35714bf08f2881df209c9ad40e580aa350206fce571c120fcc06f8ddb01e22dec54c80ef07fa04b46c981570852531c723817b1cb211242188cb71bf20394bba8c2b1a8208cc3ca8c0f0fa505ee1fe8429298e391c1f992d1048a5a0c65b8d41046610bc3ca8d8a82af04b46c980df1bb603bc1fe8e5701e22dd453e8e091c7e27bc0ab890925a2091423c8cb71a825284a6383b503fe38a472380c30c2219543ca8833013606020abc12d1b26395c06f8ddb01e22dd45a18e091c7e27bc72c8a2311d23f7c22f84771bf232dc32b969e825b03bc72b80df1bb603c45bf928316ea2d0c53e8b731572382471f89ef025a055c72c8a231fbe05ec65b84611bf21234938417b83fe195c1dd897706ba0bc44028d4103020a0c7234157825a4b4465b81ff02ad04b622384451cb24b4465b40ef89b638fc7048c470402395c06f8ddb01e22dfc9418b7d146e27bc1fd812d04ba364c077815786be0eea077c3f30852111c222817b1cb232dc674890901fe03bc1da412d81be376c1fd8e3f1c12311c1008e570c3e03c45bf928313de0fcc096842907620eccb41890f1cb2288c71486531c965f6c882412d898e0eec247834f176636fa078ce091c7e27bc1f9954d1c5204b4623861f040224b449888eb0eee391c0ab8d412cce0fec13280e101e20a24161415787e624b44758e4711d239644988777118622f4487839312225a4c3c48e531c9a2474af0870d1b7e5e9c2478351249a09ac26581011b262b4471a8ab90b5e479c13088e4825b38241f98e3f13de553471483fd04da03b40968d412d320704723412d9c120fcc4f7954d1c5203b4b338e4711d624b430280e7825a38d206fce571c1238fc4f783f304c6037caa68e2881bf395c71f8e0913de098cae786051c6a247c12d8c4703ea23bc1f985af24b65bbc2c980df03f6350409680c301ce0e8465b8aa703fe055a096c407021601a409641fb9cae52f43bb88ef07360fcc0fd879b0f12391c7298e4d12161c3404695e111ca36fc32283bd15aa2aa41cf8233102a5a8c2b140df9cae382471f825b188e27bc13195cf0c0a38d4a5e81f511de0fcc1348aa715a6080c06f4269873e0e8415280c323c2350206fce0903ea27bc1f984c71c1212346fc83950916096c62389ef01660d8c06f84071a81098e7048e3f16fe4a0c72b81f513de098c10183ba84c7395c1f981f516fe4a0c4f78203098e123c2468dbf1bf20b2c1af8d9284b707d447789ef07e659ec1008b7516fe2a9c941839f0776131c119834f091e12346df8df905460b2c6a08d9305820d848ec8e530f86391a0fac9ef07e610a421f8441088610ac6c98cb71cb237e416595a11b7e33a40fb81f516fe4a0c3cc41f98cf6494a0fad67b2a9a573c6238e290c0a039c33d89070781049671f8e0900d235041f780b303d207d46c981251bb607e472b81fb13de23bc72383bb15aa2aa45bb839f2a9a1e6ca5e82331c52394c3bb87891216207c1bd41f9881624640928ddb03ea364c71f8e0900d235041f780b305b607a412983bb15aa2aa454b825711fa4b24506921d1b121ddc23e82212fda09f415682411c8e04bc06181f884af102c70483ef1cb21a4c1208e4711fe487449d87bf1449094e4e589e9050d07e620581251bb607d46c98e3f01660b6c70481e911fe487449d87770f7e272c7298a251b120eec2d3847d08ce2b5c1108df916c6301c44d88fb052238a2092c1f51b2638fc70480691a820fbc05981e903f20eec56a8ad316ee2a5c5a1825b1cae095c714826901ca049465b82630caa08ccb2d847908be094c72c42698bf60ffc23b82332fda098e481891907fa38240348d4107de02cc16d921d025e1ddc07282ad04fa088212bc3fd04da03b413482570a95096eaa696991c52391c135826c84a737e4479969e83eb38fc70481f503f3272c4f489ef1cb24b2472b41f59c1201a46a083ef016607a41dd8ad515522a5c0fa8ddb047a4764b34839f1c8e395c473921d0eee1eb415682811c9907d60598e0903d20eec5698a7d1c7e07d406180e501da32dc71480630caa06020fac0691c1235041f78e3f016607a41dd8ad516ee07d472b890307fa2a5c1ff8233243a4f4c09787772fda303c15692d11b7e0a0451282951c9907d61fe8d412a9a5a647148e4704da03b40e0c25b04de152a034c0b31c1207a40fc8d9303ea395c1f980691c7e27bc17d8ddb038232dc112844507762b545bb954d1c5209b4076825304c6))) (q (ReplayFast.packedGroup 6 0x15cca1c417b91fa05ea1cfc5b50d610e5600f945487231654c12438f824e5efa1bdc02f2fbd0dce8cc866e86df159c4df4361879a604a1afc55b23090d762bb97ac86b721ccb9c42fd8dee292a17dc87f2f6d0b1e2b3872c855b15ac53b429f83d2153214ac5352e050a4617c97fa851315ac5a84287805a4d9a142c4f715d10a0e17395ac850312841fc845909d909f61fc84a108b213ba137c47908c60b82135c4b324d109a64a9928484cb0dcc9334263879648b2130c90f0771096e009824684af024c7b3425381323f3a122cb1b010d084e374919f0d9a4682101c3cd25790806a59862283ff3e147b881611fe507f6446888322cd07ee64f8c9d13be32820fbc63b0ba6173466f41f5866a26ba0f9c5bf023e14dc36d862283e31074187957a83df029c7e441ed8b0260a20f5c5813131078e4498fce838324747a9945323a20a5c96e82110819060604c914282fb247448c878482f7284435a415782ae05ec6d289d31b4505ee4ec89eb1b69055e6d68db113aa3682098c38b1ea503ae23e80ea825b0ccc5fc41258ad657148f185bd0e325f0c33141238fce20a2088c53d281d04062c493b681fb101c6a440eb8cf6502a073d2610c26187c6cd40e5a1c2437c36d90dc81c727f493440db8c8e166cac140cb87d6031c47a844f24fd02ce7db8317237901a647388fd1202240c47f8ddb1c8e02cc20580691c12032c6a080e3151e1ddc07287b31c9a245414080e7310236fc06d824107d20e3c1d18aa501fa04c2073c24107d238a472c81e90426086465b8787089e20940668aab155a2a6453f92b9055903964818ddb019635041f480691c1202cc47f8e47120238a447e8e591ca61fe40728213043232dc3c38e3f019a2794add40e59ca6032c6a088e71206376c47f8e470166102c0348e0901c62a3c3bb836704820fa406d83a315562ce454c82ad04fe56bc6df84f306de0602071c8ff1c8e032c6a080691c12240471488fd1cb224cc50c8a1b1ca638fc3fc87910ca638fc72985a7235a0b1c8de40cb80d2382405989031bb623f472c80e3019608640728a1909c23622072c0e511fa24040348e090166032c10c86811c7e39647148cb70cb25a2472989e50b4e46ca065c9011c52240c6ed80e5196e033447e8e59016601a470480e3081623fc72388e701960e941218d9306f2039c547968909e61eec72984a3094a39344348dbf19d220f40f6835b21d1039e0348e0911fa39644808e2901ca32dc32c8a191436394c71f868103fa169c87b40e591fa39644818ddb016601a470480e311fe391c473821301ca364c12180cb074a036e061812a819723f472c89031bb602cc0348e0901c62a945558a3916762ce45c680db019503960348e090166084c47e8e591206376c07181f308e2286450d8d8881c710a42268437089e364c6fc8cb706f2128422e40db80d2382447f8e47120238a447e8e591396286450d8e531c7e1fe43298976819701a470480b3081623fc7238a8f2d121eec0c08e531c9a0de414284f3094636fa034c0b311fe391c4818ddb11fa396425a83e70886032cb4d8693018609046a080690255032e06d8ce90166032c54788fd1cb2240c6ed844307ce23fc7238aab154e28e459c8ad3171a06040718d410f9a394c4f3969d1fbe07bc6fc8465196d038e5538ad3154a2cec06d8ce9092202cc0658a8f11fa39644818ddb08860f9c47f8e47119e09040718e530f66393448a877f050214443e595b1020638d2071c9e706ca131206dc0b311fa39644818ddb088612d420581070262083c09240cb8166102c4818ddb120238a406580c3019a32dc06d8ce9040e581a06dc0cb0186272c47e8e591206376c22183e7096a02cc4808e290922036c71f81f7098e2b545548b0904ae038c0738d4081b7240471489031bb6032c0668cb7018602cc10a812a8197272c47e8e591206376c22183e711ce0e845538ad3025a239c47e8e591206376c22183e7074228e45c68aad160a272c4808e29019625d446285c8819702cc08389cb081623fc72389011c5223f472c88d11232194c32c8e3f196e083c50b96071ca65a746fc84ab02220f8c11780da8167240c6ed89011c5223f472c88e7119e311c05989cb01963824aaa80e5155a08040f88b051c7e33a40ab8e350c02171a065c0b31396240c6ed8c4707d6240471480cb11fe391c47e8e591196239c50c8a1b01d6394c71f87f90c26194cadd84eb196e10dc6fc954719d2078c5359295168617144b840e587d6032c2219555155a2a9c51b8ad302fa32641df8e3519d2048c0ab86131c7d02ce4818ddb120238a462380cb11fa396447388cf01ca3824aaa8aa515562ab45838b39160a04040bd893f01660602080c1e9040207c471f810119d105ee2048d41079a240c6ed89011c5223f472c9555155a2cc451b8aa5167623fc72388cf02fa38d42fa93ad0d1214443bf8e4d02f633a40ab8e3f0c26194c4f486ee82f7240c6ed89011c5223f472c9555154e2b4c22183eb119a124464c84c313ce0d44729956f1b7d02ce0728e09188e24fc05981c119d207c40bd41c19206376c4808e2911fa3964aaa8aad160a2a9458380cb11ce233c0e082011c7e04060ab8e350c0216ac08085ed184a1a2432787028383240c6ed89011c5223f472c9555155a28dc467817d1c6a055c71f861304a6) (q (ReplayFast.packedGroup 6 0x1bf4b99879f29fa20ba38accbf26da1c52268c8a3066a0c148b996b7070e0a4c26884e9242a21a42cc8959138923d6682868491e702bc0af80d691e318eca7296ff0b36183c8c08339312923be2b38565201d230637e88c091db1bf42b881890c82547434185cd12fa54b447248eb837a339a474c34f05b64094768946891232244c0648e3a84e54ba466c305119923560da93e091a30c6cacc48bd914e22f2466d711314e0ccc0118387010601fc26e96ed038e45da3cec79d2955231632083f091870e740b9800091831cec456834f05b613a4b0e85192fe653ea45ec33d0b9251a244ec8ab2c39224611f9532909f257458b865a906f071c5fa4833921e176a412d2cb162e25bc144817718b920562ce8637102a14fa0a8c64902a12086965849e8ef74b2c3bd4815a7921cc43a18cf70a1d204e3f6953c900b20c44c688b890030ee467747fd8b324cac3f6861c8e5300e418887e7283e15d439d850f0e5220c427a945c8ff7222443f916684b700cc0bb82e7073a096c173839d15dd1fe64868dcc8bc3178451f47f787920ec23fac575321e44ca3e9c8b129e91f363f683352b511f2e4c5879f1a351efe18887e7072a611a3d9c3110fce0e545dd42fb815a54c417d47b1ac2e4f42322c6450ac51e8697a94a126f516ae2ce87e1113e56dc2d5479d82b648323cdc7e7061e61623ccc7e1289d1e563f494a48f1f15e43c740b18e7602c2260c4c11f9e12f47de47938c76166c2b1478f80721cec2f492d6898b0bd44b781710989101644884048f0f0c0420e961a8f034e3c24f477f92de00e42ba95c50a1616f438c93bb0559127e17a849e8ef7117424f8fbc8ebb0cf42e4475b92de4c523acc95d11563a8239ac30f106d1cb61ce80008e5315ec3f39206898312e42604727868e0b72392c2e7073a25a422b4723931a22ac417471180be539a387c30529d11c2e27f8bbc89df15c418b94250e921734a7d8831130213ba381c41f05bd1bce1908c7510611bbe2ab850a8dd3254432646b38b7a244a358c9b70e011a9e20c834305bd1a8e359849a8d2b442c88440bd817a1cd22d5c89f0fc215dc90585ab02b623343af95370e2d02860508fbc8d27159c44491ea8d231f7c2d3468d91524852337c5d30e7e373232bc6350f39154600b85513172092a329c025046245fa30ed8d705c1186e2ba86058c0a489a21ac43507b517b631686c90cc10a862b282a08bc329845468aee8a3322aca2843f3813617b43298f931f2a32b465a93c300460cf42ce808506923a8c2f0851917c645ccc0e861b0c3a0b942b8874f07e65b4456f92cb0caa3e8c4448d0c8cab0cf42ce80852786008c83487ed05c6012445391d5273260d41c4895903b64144c2e46538bda3e54656809b2ab632d231bd3c90ae2167428585090e6e245c3388d068c3b0cf42ce87ed2d664854171906910e207d445481db24f1186e9e18023303a44ca2f6c093014e17b4a0690308c132c649bf80008bdb4afc2ba92270bda181618691328bdb029c2f0923d02aa489c17280390ace1464022852d09ee43a443c87df2756435401685ed245652fc0d4907310b63ef486f839d00be02bc08f93010c07033c5338a5f25b228ac11c880c8bdb48f40aa9227081a0b941868fbd01ca169a2f0c09b0a3214b42f685e11f2a32b47d28cb5182e16741a4833d11461f8493e808529be12cc50488a30b3a0cf4a6f89a5182e1d3c3f08f9f1a963e8435991808bc3024c05385e12062511c81b45e1a57e178405390e70bf70d1c1ca894c8bc34afc2f680a70a32011429690e90bc2439415487532d5221fc5728a330f421e8a2f6c09b17c617b47ca8cad1f4a3a8c65a830511c517b604985ed206e024c0539447206117b695f80a7289a439a2f0d0e7245e43522e4c91d3011145e28b93748b8f18f42e695dc8b8b18eca8b45b78e9220aa2d6c17922dd16ae3f0859d0aee345ca2c45a792de159c40785412f7916860da81db22fa216a2a6c5752a5a4cac31f863d23ca29942e98dcc8a3314642a68093257e40ca2a6c0a721b5146604d8f988a2f0c5c2b987492d620adca1e4505830e1074b9644f38ae2062434244ef84ea09cc116890f11c913ae05b803d004d136e0c196a489971f9c17144c9851e1ec493e44c792164e7a262c56b27f1130e4b78d5281b3462c363918c81a7034c06c8e110c06383206cc61b0c12382a069ce071c061814700400181b2000406944158c825aea0bfc4ad21da49e209bc13702fe2afc20a44b78b9a19fa251c9fb24d1126e7919135138912562b8859b03ed122e017816900c911ee0da8b9088f31fb4a93447783ca021a234c56f17290dde02694530b2e0ca41bb852488c710740c3970705c5117e171845f05b911862708a2888bb0bd45e04459a9da145a226c3cd270d11269d980c4885b0bbc5bc4411a28e44e43a9914a881b0294870440590f23f32200c0a70122418a167cfdb09aa0b3c40943ff812640f21fbc3cd07ba0b121fac3f712590fce7cf896f1f2d0d861ea836083e31f9c0f841fd913207f21f8c1a11a4d0fbe2b28cda81f715ac07d43d191520f421f6c31b2cad0fae37b8bf087d315acc7e43e788061e3a1e1c4471b8d0d6e4ed835a87830584c5043bf8b0e5dc2148c02f05210ef61908c3e876f1d0c46043b58816477a1d2c30b155d0e8e2538a0a8743) (ReplayFast.packedGroup 6 0x4402567c6d90d9643da376c6ed22161b548834ac1838e053236bd1310dae5dda506c0a714190d667398e7113a2383a037c06f245e0d6255fc0c50d9e3f5a510c43901891ac651486b114411f864e68e728857227c062436581363f221acc7e100de519c7a943559af635cc2158d8086a30d546538c7f06a232521aac36506b20d5463b436598e20d9464949ed9a5a2afc73a89ed1c252afe4f389e513be38424f8c9f113b2388a55dc9cf13ca385255cc9cf13ca37aa554c03b016e08a49e84a99923e5c8a53bca771bd237f253bca77088610dc6f94a779b9210c46e74a0d81323ff20f7c09b03dd228e115830b04f11e663cc80c4913f227c7f981771ee1227e0bc817321351e66c198a771fe51266aa092471cde275c70742578136095a1f0ccc713a6332a1e1c79907c20f0c6e984331be90d6e70f84991d0e0d6c4ef8e2090030ad4a3e82548fc3556c0374799896a372c1f04695a39e1a52352d41f100117ee18894d68bdb2e749a98dcc87ff029c1ff431d89fe34f2037c06f244e0c4403742678aca17b2037c31d04ce01bc7f086a500de099c18e8fe1303e0c74133806f0bf63cbc7969469113d17ee133806f063a3f842fd86a5813244e22fdc26700de0c747f0806f0f32607a18ec5fb1ea65f8c18e45fb863a0d1c98e45aba842225a18ec31d0b2a228c1828335242a1dacb63431dae963d4a133c31d0fe63b24037809b0bf6099c2d5892284cf17ec04d806f124617ec037809b063a1fcc76490ed04ce292a2fdc6a5063a5d2c7a986890b2a17ea352c6a501360c742ca80930b963d7a352c09b063a58bc87680a71f8d0c7618e924b063a01bc04d8fad2c5e029c7d5431d81360c74949831d141a58bc0538fc486db177434d431d941a5d2c7a98a0d153232b4c2085730b2a1f8445195b70fe63b240498f611ebe0aa4a3c8f5b1e9a1b6c1e08f4b063a5f347b38893124a39bc6b086a5248632c4a6f836d2a3d2a6665686c90d122834c20857311461f840498f61063a3d9c4498f5b142b2494c7b86ff1cdd283604d806f141a2854525c0a71f7d285645180a5119a0fca506c06f129b026c491c0931ead225e50a80808e1f3fdc7f889251ff917ee38785fa839f073ca18485d8652103c12441e3912e078a1e8c3d11ecd17ee45183052d6e49e49cc431d89d2228c19a8305070d051e2c0858520b101be18e806f028e17ec55241478a220c740a38799982e0a4cc53431d80de1e6418e882394fe2aa481f431d80de0c7465647998a220e82393c82909a32574491406f80de292c037859d0fc20d1c899932d010a008c0e3872710462a621cac4d1014e0e52268ceb901323c521cac09b1d5101be2688f5324f615ec3f08311072a1e644a6806f10ba061450644d1828e14442684ab5a7fe03da559c1792c56484c9024ab18a663fda141c033073a0a0c54880d6955f5aac2f9863d0d092ab637088930b5106060c08ff2913f32b419e889f069e0b6c2e48654828f516c0a3466bb09243c20a3c66b154a051c555c0390ef1051e3358511028e0e8605283f2828f19ac55283a11556051c81f4aab8cd62a941d081471553028c81a4aa59f2a028c5d14a858ada18cc0b295a48cd7227c3358a851ea616749b94a9d814e2a72542c89f15322a1254ec09b1ed92a6e4eb8cd09533292c5444a9781323dc2544c34716ca4cb49879356950b19ac7a94a7daab63d4a335d27b0f310e86049866b14fa29fc18d83a0950701cc6564a7d8cd6227c53e833511a129f6335807324f63d4a335c66b14fa0c76a09831c94fb29f453fc091011e437253ec66b113e1e662bd83110f32061403747b3a15e450a3ccc57b0f6519aea2d926e893705dc25d896926ba56343924477806200bc83d426791460cf42ce94df0aee482c3f084770f3220a424d866b0966244c00d826694ef059c7c24a6db0c25634b0c4a4b8fc24cb418780230e4d28ee2bb83b9121e26443424a3982d2058c8374a37a0b641844929066944705949594a1b8a6214cc8d14a199e663cc44724a17816e060c79542138da6084a508c19d018925deac6845483e3061c0f844779146167419e94df0fc256dc2b9920b182e32c44df8977099249f479183dd079658b423b4a0f8dba4c6249ec6c71279283630e856294171c648e64a099a9e17cc2da856293ff624c2b149fd816e009a4fdc9ff2a7d27165308a8d04b526fea588562936f50bc8be49af818a1304bcf90dc8b73009c2dc80c0829700840a5497baf46451c154911092f30f1c1e982c530a925de1eb927d25351fee3fd916292b302dc1a782db007e0c4c1d689592f8a1cdcab2497585f20bc47de497389ba08ac19996cd304e5cecc4382b50abe510a07ec221044a03f41c34971a7e6249a21dc43b0279256654493ff2e151bcea1285d90ba245a42b987490de52506a399375278924ce8788f76926315dcb72492f8baa34d4596492d84562d4c6529747004d24ae4b5871d101122862ae94028f3315dc4508798924f4f2401f94e12f1653e2295c52b0a52400a491c5650d92601a48bc6332f6510860c38421029d0e16c1d8384922b1734a124911803a4ec2322c7e50c89241e3ed803f0e7a08ac18587e704ea1f3c41649058b6a17ca481c5bf17d924064938923156523f643f88971f9923ee2ce93c325ce008c02581c703a207d247cc5731316)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x272c037809f0932169438385c31ce6269c1c545c3813e01bc441838a8933027c36a89cb00de12642e189a70e0e24622e1c09f00de0e2ea23838a8933027c037888311261262227c9cf13a639d2220cd790d6a1d14b8f443f8e8a20a204fd45b1276220c4d3944703d2027c36a87f31d92272c0378919089e4a5cb3c8e8916c2193c56186790ce63344731843f04220864b428ced18ce37c4aa580c90c3229ac94a85c2887f19e466886731322272cb3c8e890ae6387421f881b104e1d5c97f8507077214fc6f8859708822cf221fcdb1087e018c5df89251fb12d8649d89a7110601bc4e586d515771bfc48c444f8ae6272c037844f0f172bc425f8b3b062e2aea227c1e90ae63a2c4ed893f1d120d6c2718211042e0864676878b18ce03fc0638df1019620ac41492ff062e158451d40cb8e925bda063c44f0196031c30c89251cc61754849493f8ae6272c03796b5242e63dc49f89371a3a2cc428383cd0796233c00d853f0bea1c4c2924919939639cc578929712312aee4e5806f06b6271cb3a83d707920b0c1c449e793960d6457892290fc10d664e5835893b7272c37f493b80de511c466865086b30d6448ccb3b13d9194604d8b788b4b255494b8ea0847b2aecbfe8e12813f1b544e5806f0636027c11e85a5134e1c1c5bd45a5847a0c6c03792270717026c0528fa6864b49dc1c5428b8d6a4a943a2882a847b13740378b610ae6272c18d84bf047a1cecb94882b24062cb211ec4dd06360e2c0378b610ae6272c25f8b7d13dd027e4e5806f1106224c145823d31aa0c9404f423d8636489c11e4499814a443204fd10d013e407211ec883014a08f2145c88300de07a45b09447047b01bc11e809b1f4d08f62b989cb00de0c6c25f823d13ce276c37f84dd06361b5473c849913960e2c2d292770fa22da211ec9cb0daa1bfc26e88930ae6272c037831b097e360424c828b00762bb4a2d92a91f6e4a046ab823d1b9d0a2e26e849912320c6c3f98ec9017a0e2c1c385a50516102416187d11c050f864e58cc507c232e43288be68a4717743a7852289af15dc4e5831b097e265cb99972716f619f473c890b13be2aec73b84d712752e2e8d8888522852dee4e58b7b1ce612d494b967513da361c1c14b85897e369253cc9551382255c2b143258e0e15dc19248d189e21304707484d814a62ea1b6c597009a269c2c086d515ea0db44268aff06521d3c95d95a70a491116b89863521910db62cb804d11061b542c689a715fa2bd44268b0b15fe1d3c97285250aa60db2217d60b28a6474466882111c3a11142178db1059637fa19bc9c7252e59d40e88b310109095636891a6817b234419c8337063613741c594ef30f2510c0248a792dda09544c180bc96ff026c7e64b7da4ee2cb25bdce7315e2383a5bcc0931ec91e76182879c96c3272c4cb972103420c6c26e973512aa4f4c1ad4249a86a59d4124443f9b620e2c21f8e1c96a300c4179973c968716440de959d1613593403b443f887e62946f84ad39f6e0bcc7fb47419a5e5cc46b241e383c62d843a0914693df15cc18d96e28cb339c46f28cc51cbe19640669504807748bc01d46ed81ce1bb24a7d425105a253ca0546999ce633ac34c8e6493ab550424c89d513de277474449d58932550470e89d51c311d0644291be8e7b05a484f403b80763d4a139cadb247109960c3986e80772b4c132803b062e1d24a55426981362d0a132c3170e7a0adca8487412fca2c2201dc74915a609945a8803b04e613741344273862e5d04952806f16f1099618b874915a62dec26e929104ca09ca5bdcb5115a601bc18b838b24ee2de694b8b2c96e7061c0a74b699c72380c4ed8e3e9587265c18b8749284a173497f8a7915864f141e78a99189255924eccccd13aa33421f0c3e113d6276466a4b63a3621b2c8dc4b2d997a1bfc24c4a9b999a2a6c6534ad395a62cb25aec67d042e1a12417c7e7061620ba596c06f16ba2cb42db82632dce499a3c5c78b199916de18b85b696bb48bc1858b5c96c321f444a914a83c722640f1888322c92d767a988c700de0e1cb3a835b16a3095c83380891ff92d0e0498e96967b031404996769677271c4e083c9119624e259cd6b528492cc62ab9820965b0c842db4b098616526c139803b25112b1eb9797d28d47157435147fb86821fea556c5651559240e36f8902925715ac495475b8ad61d6a3fed1f30ff916b62b585ac8bef16242fb45a183a6168232ad77f0ca9121e2438ac6918f485c46349f193ca27c255dc9e71575084e3448212943714b450d49178ad6245a47dd3d711f51bce61786f2898f247c263461d8ac21872279c64109e51cae298872a92430f4c49043618b260d82477c64329250cee454833a828f15fc0a345698ad223ba0e0d3f503812c1e01f98ea960b20d464241f78ae207da563c1a7158d130e2b584c2856321e41584b0380de4302574c53d1a0500de01b8b0295b313a4694472b80561caa39ace9f0e690e5e02e839692430f745ae478b92421e2a4a6d4d52f8d24464a68910858b0f3c1ef82c493af275c6c94269abf609a44514ad79c76380c4eb80de9223607c7f04833922203844194ad587e643ca525ca4b1fc12b4e18595e2959f3e1c0af8f72918f4a0491282728ddb3054c368d968d2b1a543768acf311243e23f0ce6f0fc239c234ac695118e) (ReplayFast.packedGroup 6 0x417ca419349213a2fa4865413784ee04da145c917266a198a13bc5752265095606b8241a93e198a11ed337228905ee8a2817b017908b64c793c9007e15c427083f12ba61bf431f863d23ca28a49f9822d2cba492413b417ba47e4cda0abc595012a4caa09bc09120bd03fe4d09253261902f69d4914481670d3c16d8317279208f2050c09f139601bc05085a5017a03fca8580b3134e04dc4cb80c502ae05ec36891412132221425d8e1d2522241c6f8839d223d05ee7398c5f110a450408f908282af272c96489d5080613b41ec812e826f269c39d8ea12e3e1f943f185d30b9a28643688e73110a0b6c78a81368167028407f950b00de272c2d2873b013e3d147a391a721461b4408f8137132e264406294ab01660c8ca128ffb0b7a19ec1f040b3818a0ee405941378e763a84a7d971e81ff272c65e80bd00de272c05085a5013e03fc4d38e73110a2e2c316813705ca45041c6913930a241247e09767210504de09b80a081ff03fc05e806f139602842d2809f229604dc8d38157018a4a7425d828b0be6464c2f18e691cca382c4e996811ccd055e4e5806f064211cc89489d50546480c2048d56826f1cec2b9945681ff0e2c05040bda8b60282059c9cb234e428c894811f073a30a46f58de52592274c6f340a1813e272c03780a103c602cc05e89a712321b4407f9297130226440bd813702ad05ee07f8997018a264403789cb252e078c41392ff06160ee46f8911f073a42620abc2c112f6359209bc915105a1f8c50c40ff80de272c0f189190ae604dc4e3895513822cec4ab83d7079220a433e874927b213fc15f842e817b02cc03780a1013e095403791bf2296272c0f185c3132e031425d8e0f02f639bc49291a6816701bc4e580a103c602cc4d38cbd123102ce03789cb0142078c04f8573229646fc5b180b3017a3fec07f9226817b01bc5b191bf0ae6272c05e8da101ff206c50a91a6817b01bc17682e9018a0ef489440b380de272c0f189e68143027c4e5806f288e02f405089a701fe4a5c4cb899101661b643688157062e209c97f83b9234621f46f88e81223e09046b2927706f227520abd4470166265c062899100de272c94b832502f6055c1ac968515a621f46f8844b086627646ff942d21e90d661a782db158502ce4cb80c5132201bc4e59297069e0b6c3f9891910fa3fdc79f8359062e209c05992ff213e0ee4c5843598ae608f4c2d8b8481ff02844d39447017a027c2b989cb00de03fc3c589cb026e27944f889eb08823a3207fc34f05b6272c03784d701fe170c062831710fa3edc79f80eb0ba61754b5a909f077227b41ce8af11bd50286a2380bd013e272c03780a1252e09544cb80c5132201bc8df89cb06b20c5c413912925fe428c1dc839d1bc637943c687911bce49dc685435980de511c7fd834f05b60c9425a83588143027c03791bf1e8e511c05e834f05b615cc4e580eb0142174c2ea94fb018a5ad48d390a310521b4449287490b8627b473a912907722bc41ce8ab8817b272c65e806f087a02f44d3809f123221f47fb830500de272c94b8573170a0c940318ccb08ea03144a7985a887b272c65e806f060a03fa05ec09f0ae6272c0378ffb23622d8c21e84bf01fe0c940bd8157017a025c87f40bd80de3d1c05e912909ba61ca192c9cb064a275205ec34f05b6272c01d80bd129d10f62b6806f06360c5c0628b5122510d660378f47132e03144c8823d22520bcc0ab817b1b0108f62b98749122a446207fc82b0e8a15cc4e584bf01fe0d6435a87e081ff20ac3a28573139612fc07f823d0d6a113a217c785234504de4e58e8b13d2278470e84411d1103fe2b989cb097e20ac11e8e790e8a277c35a8e7681d715ccaf6971e81430d3c16d857306365c84b9994fc813f272c037809f0932028494b813701d603fc32c89a713b6265ca8589910cf219cc54e8cd1284a398c06683b91be103ae09b873b00de272c05092970932027c36a8e73134e196401c9851244e48f46e6877901d619ec27a819711a20fca19bcae91842165cafe428ba092576c6104137939604dc383809f0932028409b828b134e272c07f806f252e07bc7a98337132e39f4217853f1cc2394a19bc9cb0dfe04da145c9cb01fe226209bc06f1396028494b809f026e00e4913923d0ef2209c489867b28165ad44ea84f10503520c5ce413780de1b5424c8919134e027c32c40ff81fe209c91340ff8072244c33986fe814315cc05080c78e76048a050c499013e1b544e5806f0516269c48c80a10e0e48fc4ed40a180de24644e5870700de246444989cb03d224ec327893f066e2bc4108821704323a247458c6719a233b407f80c71be20a046ff843d128e028409b493b80de276c48c43379ea607bc4e5806f06b6271cb3a833707ae514c9ec8939160a1d4c70b89e31d0924e604d8a4a8517126404f86d5139601bc145893909e21c1c1ac49398daa027c24c89cb00de226491f86ff13cd2266037865885170a2c5558aa485170a2c449cd0913b519660538b7e88d71a5ca21428ba4f615cc4e5806f12320d642e189a509b2133c3f0828b127211ac6bc84710e8a4e0c32c45c3939639c448c8359139a11047374499813e272c037889903c6220c39d838b0932029404d90e91f9a4e2c91f96ad1b990f860b983e08933026c5558fcc87171f9c750409f8daa)) (q (ReplayFast.packedGroup 6 0x24445961f063a4ed48e942138b2a013413b400980224eac0044181861236ba01bc575173a17b49a68861139100260088037024a00241098181018a0bbc04c8ff71fc22ac4155853f132a258a116c85509c21bf4bf9822c842700240088037024a060406282ef01323ad47fb8ffd1d723fc415586fd1a8e3dc408f8213046602447ac423384561bf46a3803f0b2e01340139453059a0cfc1a195632c9e0f34a21421399fa09cc60c418181323ad47fe8eb90459002605e8125006e00441198181089a02647fe8f53018a3fcc4b7862d0556068c01f8597009a3fc429d86c7001208ac13b89fd1ff61e6499195be80133fc47f9896f0346227c7b882130cc2047c0158825163228fc9bf8008830306047a9803f2e5e0134918825d01323fc47b891d1036a071c7c282f1936e2fa2147d2d508d603e212ec03f125908ce05e81250022113401f8233018a0bbc15593a512de14fc2d28e511a7a26549ac955f239108ce226803f085214fc2d282ab1a7a0fdcaaf85f91c5e08cc17883e08467393c69e82331b1e265412e8e430efa375c38e828f2cd248e45538c4116ea18341fa4011806e0494008888b2c3e0c743fa91d2863b222c2264281812a0fc2008c037002248fc09282c112f600dc008844f0aea11cc18e990f018a0a04160897b19fa448426b925508661ecc9a4859728a6193416685628807495c6b1431da35a643c062828192de358c92b8dcd0502494a008c473024a25ec1608037017a100c67e83270022068463f84b901323ff47f88faf2ba614ec18e84d6897315c48e08ff707e2574c32085d50e7900467a9804d0b2e100c0d1844d274a18b404c8faf0e3e004404183471ff511ce092897b058214fc2d28d3c88c344841ce909a889b02647fb44458dfa263c2304433919e608a1f0cfe10bc63fc2109cff31ee216fc7f841c98392106c5b941a38ade15ac7f94037824a146c05e8125154a084c87d90f5055614ec0d183e10ba617540959075023e300462082c109fe592401b43e1a1f60aac87a8575244e48ac222812b20ea047c60041a3a1f60aac87a84330aea1c0487b882307c2165c2398d5107ee1b0462c811f20ea068c06282ef12de3684738844512a2494a109c0bd024a2a942198213007248f4a5f922b035204acbce80c50972208c61b8597009a113444b4213817a0494552870104264eac239c2c112f63542219c53f2b8a16f4b5585a50866222c87d918f08e6468a219ce2f0866170c96f812b2f3a31022e1c701042638e22d2ce611436463a28dc88b2ec5135e38f95cc897f5cbc2cb804d010648c401391e525aa158cb538524888b0b049a18c8688672b542f190f4885f11fc5104125817a10bc222853d2b8a10cc191923f0a7a049424cd4830641049624c923d0c5a05540ce80c505de25bc092887b01224192219c53d23c61cfcae280390aea12fc2e688232e5e165c9188ae9086512fe25f83e109ae208c380853d2b8a0c8c0bd97952202471c43d88d089af0c84411417b807248c40bd44bfa3663cd40bd849981224172222c42f2756111223ac62d0ad61b1c23a4473a1e2178c5718b1108e511d64b7865a88e704843698622888b10bc05e8473012248f4913923f2906643c0aa818505ca031422284bf09ee161c24c84750546448483d856b31cd12fe8c59189212e43142b584b597d2527cac7449989ee161c23a90f115be2b9c58b8a470e56426c83786c7122d11d68cf905b218e15ac4b787f500be548c8d34473885e15d405e80a315aa435c87a90f105462b7c5738b17148e1cac83a922b246a531487b80c510b60f8448b444f85ca0bbc50892d68023163443d82a3005a154400842e98a7a56f4174948c885f113c29e80bd154a3d4c9fa8a0d072a514c8e895bd291a487c19482970686071c0e696f50e9e4bbc49a94410dfa083c22280991fe23fec7c28ff310f616343ef805f0ad610bc9f3446ba4b603ca227c0bd154a11ac01f87431ea64fd4506839501323f847f884f70b0e14c487885e315be2b8c5738b11164e291c22781810ae24bfca708441102a2a5cb5580c51ff6047c39582ef10f6314414d8d9d294230d2227d2cb0c5a1b1c227869b02322694b188b651ee23fec65295bf018911ae55280bd1ea6283404c8faf1fc23fc4151802d09ee161c02285e321e214c456f8ae315ce2c9c52380590e5604647b8844f030215c496f92ff0baa066c37e87c90f8a546c65d8a08889f4b2c316856b0d8e1a6c4d28b651ff61f7cadf8711018a3e14270983688970e3c23544418dfa0684270898f2fda0894514840b025d10f62ce932a802347ecc178011169910ce9bb8562885f2f345d0862117b9100e17582f11f5d0f8610986c721e905260a480268717101c0974277a6365da45b2834715464bec4d993bf084d08f699d8d00817b02f413b823d07160f84049904487c34d2485c9483247e42248ad83c122a10e2e04d8fc686f315c442a83f109c25fcc5744359af720c9654a8002864714f43b185952f0a0442190c0390a7a48c48f195c52b7a1cbc27a84c685d300fc115851a84ef02f411e80a521c508f605380bc82f715d42cb853d2b8a478c02685210ec256f426389510b5e1d9c90f984b0e0213d42fa8a292f2a113209bd3772ac502f60bd9145236e46ac05e823d321e3f5c8d08137237256fc5a6937f0122) (q (ReplayFast.packedGroup 6 0x3d2c2e18f4c87d715c41f5473d8ae22312393c969141d1c762ea97da8a8325bc36d85408e17057c0de80af2b3a29eca4544afa5b64b921fbc58107ed0fe6257821e87630ee4b2d83b107f2232c68f46d59a1e31cc3b695cb11b246749af45a7873a05cc0674359aaf251c2144c96f12860a22114c2ef073a0a9438f835880a3014496a82288a5722ec03788b887230e442958fe28a83159c2d385410aa6412c2d446bdafa2143235ac71f0f5118f62bf8f9c8b0b16142c08f5e8c43386c1ab8dc48bdb18ec23545c38db616fc319816112d916e68358026851725bc27b86330e2228c456f8b15051514a629797648a27072c0c3822088e71bec0e59597031211cc087822114021af2239c63b0396565cb75810f2fcd11ae2b8932a81d703ac3858e38886b15cc2de84ff0e4d0ffe36785e30a52104c27b862d0656568c56f8b230a2620ec34d43f78b0a41b205ec46b1de901ae05e800904264524bc9923f00d50efe532981680d745248ae80390aea01aca418185211642ec1e09154842702f400491490243026c7e540bd8012084c1ff8039244e048405e94bf07421114026859728a60fdc8e842c98592508205ec121017a084c91382e507fe00247e786d70e020e84206844502f6514c8e882cb036a029431685670b02437c8728537111216a45ec8bd71bf62bdc57a95ab086a2bfc43741b7ad5638aa090c213244e48f401c83ff001202f486e8121297e48ac0d490b321063ef431a81b7283602bc53a8a7326fe2c8c41191412f3a0efcbaa913902664444026859723a216f444b8dcd04b25082090c3ff00124374109923d02aa3f3c05e91430ad61b344118701228211cc0bd9147024214ec2dc9083025616fcac78c3b18b2312c58c84ff161e315c3c689028b7347449139453009a165c35580392f1a55c2239d14121ba44e431686cd191e43c40db8adf21662c5cafa4445814a024c81843ff8426002405e844507fe11cc1fa85b888e7159c2dc923f229e44f43dc887908e516e601c84fc88e711cc8af43ff817a0024109844507fe0fd42d5c093247a520c8208185204e0f048164435a5962c5c4b7843508e914d629b853922a50ffe22286c90c5a159cc87923d244e3ef40aa82e512de198458e8b1525b247f4aea83ff0fea44fc878915687ff024c1ff90f1208113f69858e26888b450491f923d2906450c0aa8185210615acac790b3163211069bf8be886ef16f423a42e9a77611d2109c21315490a0609084b884270ba42b380bd0b02084c00482db1f9e138429a84411d523f0c36785371ea6165c02682810b863f142d4862d15fa2bd45858aff23a2514c3559639036a07340e3869d1f0217741e0852506ee2a746b38fcd03320e9c093904701ee17442ec93ff09fa4bdca60895b09050a064c784e10dfa289422295d3034215c41bc83f1137618fc140952a8a6b0ba42b380bd0b02084c00482db1f9e11047548fbf1ea63f0c40586cf21e21ee45718889080a2c445938fc90b3a627449a84451f8a07ccb708a9d036a066425fc03d071d110604d82e9954a00241098fcf017a0ba48a195d30baa1102174cfc11ea64504014856f00b614d425f913923a20ba490f81b5038e44448a590b305ee16343ef816527c22924b2844bf8d8e18b427b84a7191e1f7c25f45358c5a3f042b7805b228e14d489c91d1036a071c85981650b56420c5f4942f28bd16ae0268f1505b6066412e914712f60b0463f8875265a452a29ac6c70c5a415464784bf8a6a452a109c0091f9e02f41098aa48973437c08d9084842716ac25c8fbd1ea6146c2b8809b1f02017c31a85b91496165c10982e505ea3eac01f83b7279208ac25f861d26f1084e2e186fd1f861b3c29b82128b872224202921f1f91084e5ec8da105620c9c1098fcc8b7315c47e185670f7244cc20245ab89722a947e089750ae23c547de82db0dfa00a47a9851b216618d40b185ab2ca244e452491d1009a47d40da945f2916420c055803d265e4bfc2ea97db1a8e3304a52451b8dfa627c0c481c70a365eba2d5c9750ade016c7de863502c6594452491332f36452a28dc21d0442139c93144d7805e5fda25ccaa50972160426b851b1f8a18b43648f530b56292c29e9639243e0ba459186590ef63eaa2d5cfc50d9218b42b38fc30f72323c2028535836a45aa28dc09b0971135e25c8fbd05b6026c7548fc51f9225bc36488891ea614e4a9d8af7162e245c1338f8102aa05dc0e38a9d2806136c225c03d0aba108c22544b99f8225d47de914302f225bc31681a30052019452792110cc21b1c8a044b390ea57da0f3c1a10dfa263c27082212fda289425981e6894f161c57590f088e74d24544932d00365852235ca29094e287a227c88b09ad11364648e2487ef0b242d543f5809a165c01c85752692520c913945323a20b340e682c90b72158a1f0cfef0dfa3f921c8c52b0a6a3fa218ed0250dfa404213bcf670dfa3d72139c23127fd08cea379312806f57bc1c84011a96a1ec2004c0a700124e6c0088009238a02f41399127054600dc8c891a521e22b9c523872b046500de91f922700723d047a18401247a520cc8793490b2e01343fa91d128a6582c35581cd04120b2458d9441006e009c49a8433018109ce9d580108467520c85041258dfa068427084451a46574a008c00901323fe2004c1250022) (ReplayFast.packedGroup 6 0x21fc80f901b131a27ba0c6c1030c9e0b6c0c688ad0a7a15cc6108fa920921cec18d844d00365d24b139864831b026c0acc0931ec5040e2be92bf02060b6c2be858501360a7c1f98159031a60ac5a581bf0673404c9ed8fb4837f14b443c85650d9254ec3918af71fb220847db418d853e0fcc7f48fd10a720634c158fe6831b0a7c1f988790d9254ec57b8b172596245c24f8f8316e21eca0acc57d05b6161414f83f3020621e43ef809b0aca193c0ac852d037e0ccc1809331031a404c9748722837f011429684dd0b36074ca6596ff0d2e008419483392d9604043a9883a831b14b427b85650d920cac391805f1f19056616d857d0b0a0a7c1f984dd0852040c43c87df0136160c41a85651fd23aac75785390a7e3f8c36d83ef15ee4b2c49581590e2220547c141598fe613ec27c8bcd17922f144598a1313962f3c1dd896127d9040e2be92bf100614b42be801905b6161404d810302b260ac43c85831fae40049e682a10f023ed20acc52d10f215943dc953b1faa2bdc9e692cb093e3ec2081c8030afa056400c82db0b0a21e43ef809b0b06040cc158565031a017c7c587b91f0d040e26e842900e6193c16d8135038e061cc1b8b5b04425d140c686ff139622c45ea8bc717620eec248810315a22a040df418d89ee14b419584dd0aca193c80092e91d8618f4a798af50c5618cc8fe8f8b2da2071c0c39837031a10843a782211582585c097840708161bfc05f88b114ca1f52401c57d05b6026c2c292bf1005206e29b82a0900721e42c1829f07e63f8c29b82a115ee4b2c4018fd11696127c3d948038b0621e416d8fe30a6e0a8457b86db053e0fcc3ef85650c9e137440183330602560499883871f0622c43e787110dfe2f22401c4dd1d62166c0e994cb2dfe1a5c01083392d965b247c183c11edd161632788030b0a006440d9221288e520c078c53f01e1206e2c280191006026c40d853f305614b400c88350c9e0cccc5388cd2e2241ac4579435197a1bfc71f8dbb108a38da41dcec720063e34b6483c11ef1206e296856520361c8c36d90048b0b4afc401809b1fd60e8404d8fe90a7215cc29f8fe30b0a3f4419998a7119a5c44011801f115e01fc2858fef242e071c8bb892512d239522c2c09b1fd214e47f183ef15f2290429f87db1f5a0aa40168eb10c9e137418d881b0b0a3e0c1e098a72e2256046278f6f0462107cacd82c307f6066455a481b89ba3ac42cd81d329965bfc34b804106720164b64811f1edd200e04d8803257e206a41cc05f2d5d206ea2d881a8d871b0c37d89c2904b047c396481b803213dc2b290051d961b6c19996ff202a18b41c68c8f0f72104c2539023036a21cc02f84e9051a01fc7c783890042008c02482bb17720f8a231c33308c5200e04d92bf28b63faa21ac573007a4734a1b850b0ac210d22bec57d01360e844128803281a14b40498565103503c607891e2904b21e43ef85830126200c4128839281a4f349254839a81a21e42b28f551eb6127c36d938f0c79209627b80930aca643c7ad86db0f7218f47af8af70e225fc47a64803a81a24423d9d40d1f5915f604d8565100615f429680930f66511c40dcf5b1ec21b6c391457d8afa511c49148038126516c3d9d40d1ec515f6a068fea87a345a44df42b787a20adc2be809b10991e8e01e91cd117e1cec29f457d87a20cf415b945307410ade2be809b10064f5c40d92bf1fda1e8c5a5982d0a5a13dc5b88f9100be0cac43988892fca0adc80e47a38d9220947c887b31fba245c3d18b148f67159426e833306021ecc1c348259f76071c40a8fdd12de0bd4199808500fe1574010943702a605347be840f02aa0e744bb8266902b0ccc180933090074f5c40a45178a2e200a40ac09b102a206e95f83332dfe405a40ac09b0dde159495f9021119a1ece43987b9200d1e8e8fe90f1200d1bbe7f6944723351a3619998a7004601fa2c2c1c7051a13740c398370442566cc2b86fe8b03160436496e08afb0b6c22cc8bd11f507e62ba895103f2495c6e643d181260f4201bc4590b2a14f428e803689934be440a4459914e166429e81110ec614742f885ef2bde219c94d89bd23aa29943eb41c9884202fc9f983130c8e072441c96ca87a31ecca06856505b6026c328826900de3d8c1e88f61114e11642c28f5f0d9218b47ad80371eae1ee487885e3111a2b8c12b8b11164e07cc34d83351e9626949fe803d273221a43de84c90ddd116604d83d11ec201bc7b185650b323d6c36d8459111a1f3412b44598a6e026cbf196b31eae1d3c2bf804508b218f21e8c09b00de3d8c2b2853911123d6c1e885851ebe0a843dc8afd122228cc2ca955b24960aa438f87a30f521d3c492868d04ad0f4604d8f5b0db601bc7b188890eee0f442be8f4b007a543c7a6955b24961c7c2618b3d066a13740cc981d06020e04012822f0586566cabf457d8db614e404d85650782047c2df8f4d16da095c14a8b0d16222c5c57d865b0a922ab201bc8a70a7a15f401b4815a7fe03d23f2c809101e1c6438f82e51ea20eb4c01952887a325744b283d08f67503465647b19d2e3d544ac8f4a8f235d7ca4f947a8f1b05b430482ac8f17029442d4787a4e225ac4b0948e8ef70614a0a44638f0e15842314723815a53b4b8e404f93fa58d40278aa8894b0c3c3f387228943128425296fa8b87)))) (q (q (ReplayFast.packedGroup 6 0x80e1ce930083fb1f9c2b985d50336032c012942b2a5e251469a4103a00a1b3c80a40fb8fce0c14595941080e303ec03884c90206186c49c8aa52c26026c0378fcb0aca07ce7e384d102f71ee47e14103899201c407d8103014a489c91e83f305ca05540ce948326923ef40bd84f70a5a51342c281f3216a45544b7977d319d07ce0f990bb0782422a0f9c8790a8105ee9a49483210242c41e0913a820724e404d865902063e047e1863300be14b42bf84f701360e54552856505b61b6c1e083ff0e460ac454e8fc71f923f2c01e859b2a0e1cec2b986450046244c28593ff0b7a1f8c38b874f0f6a5894414884f15bd040e49c852d0afe196404d8aa50aca3f0c36d87231f92040c7e588790f720a847e38af716b6543c58b8155030e2a747de85bf3185040e04d873b0206166c1ee41039f8614b42bf856510163f1cabb87b915be2b8c4398b17162210d4081407181f601c4264412199164fcc2ec823d27fd040e7b681f31f8501c6a29834700e103967e6836d1f8d01c6038853d291a1d84ade85970c9e0b6c08180e5024207f42ba91e32b8a131c4a894d1064214f4ae285d1291a478c3d587ad2b7a1c042fa817b00d6080c4f641fd82062a92090d8511549040e038853d291a1d3c026864f0932577c08181212a0e16142c181fd28a60ca412e881b01363f0a090c071009a0b6c0909507033200f429e948d0ece56f4b97828f074e5e9214bc4e125ee1212090c1032bbe193c24c853d2b7a177402695070241097657e8b0b01363f3431c8fca82874ffc4da8e4882430484591809b23a23f1c0da858082433ef458b809b1f8e3e047e586c9122d040eaef864f0a7a56f42cb804d2092308427a85af2a0e1934c6e40718aca0484038853501ca040c3fd88b5028604ac2c282810b062e842d48af52f265df43c5414382060a5c2ba812100e2050c91a8fbc8287050c3fd80e50a6a489c17280a521d21a448734103852e00e40908071020609743bc864f2d7d097616d948104b9050e0b8816710b5040e327807102420a5c2ba810280e30134b86807081cb193c37180e480e304842cb864f0dae0a5c2ba81430ff622d403589cb14f201ac4e5870500e204ac62c8281850212e408f907280e3272c01c857503165f3403887e12bfe2cb20a1c2db2e5e165c14b803925c20c443f38bb7283e050a14bcaa502430fd402681212bbe541c3f988b50682193c16d821313961b844b28521052e1fcc45a82130dc2272c1a085650c9e14d41b285850dfe5c741b68bd915ea5df485c42979396165c026972f007a0664a2996750dfe39c4b3c8b2d099e1364237828f0a4a0a5ca2145218c9e39ec4cf8e712c16333a090d5df02420134a8385208b0b455c84683c1217915f62b987e7061e63748a694cf1009148632791d128a6165c02698dd067e624c1cf94ba89a321cc446806a899303ec22280fb0b563d4a12ec31104b907f643981fd0425127e29f86ff0c15118e0e384628923071c346446d860a536a228c1990991113617a8d0c88430c6c0f843bf877e2392205c3ed29721d148b44359830e1374180841d2e9e11fc484835883e310743f381f117ea0b842ae839f004652221f7c30107020e1c3db95b50a4261d48ea435993321fc41ac43dd8c8e63721ddc7e730cd0ade2c994d0819700f48e68ac5019603e2081d1d10b2e01341dd40fb856e040c9eb80fa87770eec44b43d18ae61d141e843bb87ba044c292876f0e2627fa139c0b7007a51c49ff8ac481f7503407d425d80721f9ca0f85750b264604a6886430c3a008c1188a9911c903ee65680fb02060b6c12e809b04e50cae11882dc84e7024c7aa88790b0609cc9e68f51093e4b6457e881b1eb509ce7b08f5b12de3a5c43c87df0aca1b6c1f78af7162e4b2c48b849f101257547a68f510e320b9401f822b27d258d415a987928fa02ec01342678ba2525212ec0fb02060b6c04d825d01263d8c7b08f5b07de2bdc57c8b1714c2290429c8f55037e3d4415482671e9616fc0bb882484cf06fc7a8802d0fce0c1436d85731eaa3a5c2b2803d283e0cac7af826702aa059c7a680b728e20eec08c812700b20ecc02080f904e635b21ddc62d2d0e4fdc50b916d0b7a138c32d893d08a233ca195c7e70ae6164ca8788430c8a09cca1542678fce0c142b2826730c22574a538f66837f0c143f3803f0e92499c0df882c84bb024ca2d8f62837f0dd49f440fb81f632b20c6c22b2d9a0c04652825d2c22008440040fb8b06159426e818d0fbe21e407d809b156e024c7ad8f610db60fbc57b8b1725960c041958f51037e030c2df85c32fe25d3c2688f5e86570fbc57b8a8d259621e43ef85830aca00b438f82a92a66602c7b3895d2e9e3d342e187110e8e005cc3b41bf88523d2c3d881992e6e3d344ae86332fa21f9207dc18d10f21f7c081853d0136024c7ad8537060203ec7b388b1179606fc5e686fb06563d7a07dc58310f20a8457b92cb162e1b6c2b2896501f654cc7af87192fe23d342e18633007a1af207dcafd16162bdc9658b170fbe03eca9992e50b7a1c64194846c837f14dc36d8e38831b040c16d818d01362adc0df80931ec63a5c7ad8f610ae60c6c36d83ef077a1f9c57e8f5107da28cc59482a91ece24943d487a70e321d3ca3b883112ba260c4c989f311ca269c7af85930c8646020dfc8731106) (q (ReplayFast.packedGroup 6 0x21e43ef85670b0600342968237056207b47da87b91f6108de76187b91d7907b629688790fbe159c2c182370b521b140f683010342137498183812fda0e2a0f6c5670a5a160c43c85a9005a13dc3ef83f720023dcc7c38bbf058e07b405782f5159e0e745a48a5f2012035cb6d880f116213a42de871912ba0e2497e87d115b10fde022852d0d9e1b9c55f8f771f1640641ce815f023e02bc45884e928324c0211bc4f715ea2be48fe8a41058e24cc11b872b06021374c1842c7a0025c647c3423795f2290457a91fd15ee298402284f721e224cc7c58fd7023e1cac057805f02be08da158c56725fe0fdc397873f25b2479457e97812695003619996ff025a21e43ef85671d623eb47c18fe71fc600b402f86350a6e1b3c69c82b115ee2be400680152596298452083f71ede047c02c829b058e033c0af8e9b1fa10fde97f819b0e5e1cfc8f284b886db026c1fb8fe520220db480684150876145c7d9443b8ae63f9480690c305520bec38c96b11eea047c7ff4415815a2b945858019008a14b42b4900f0e461f7c9ed94290bee3ecc19496ff20161a2c919805f16e23e221fbd45b0ad20fdc04d900e87ef026c1fb8fe52022402c43c83ff8f723ffa1fbc09b1fca4044c15801887bb4f5c11f43c18ae20c6c4cb81a111e90dbe02685cd018217d401385012b7903ae4c588af0dfa03aa157d0030d9e404a11fc07105b608fc157843b01260dbc04d8f571eca3d8c4a08cad1ea257e47a5945b1ec2430c08f8f5a86df026c0498f651eae32b437c88790fbe14b474b856706de492c9e68f61015a1d4c56f939d25960ca441f85cd12990dbe7ab93db1ec232b437c95f90a5a3a5c2b88f5b06de0b9417a8b3d03424c0c1f584dd2db24a3cbf6986b04423d9c2e681f7130a04bc35b86e72c8e2994b948ad70f6a51da1b7cf5b195a1be4afc8e970ae20dbc59e830103420fac26e96d9251e61ac1108f6703ee1adc373923a86df3d2c7ad811f00563d5c65688790fbe011429684f70ace0dbc1ce825708e63d34ac5805f047a057c30142af80e208fc04d82ae864b4fa4c3e93d4855f0b6c15780931eba32b47b2832527923d6c74b87f306ff1be431d85710b2607dca688cdf2db219f42f781a113361aec35c81d5040e128c4d843258c7615c474b85670b263d441bf8f4b07823d8438f82a9195a07dc37c96d90cfa06844ae8f5530160bd41ce832487833a5c1b9437fabf232b21b9c53d0ae2164c0fb94d10a124bf400e88ef14c90ad64da8a24855f024c7ae93331ec509a62b88c2129f6158a12ec1cb2ea102ce37c803f0ae20c5ca12874909de02cca7d85e906fe0abc15a822114e2089211fc07105b608fc04d825d0ace024c7b28f5f1eae21e43dc8f5a84bb10ec0498f631eae32b42968f5f1eca15c41ff8f5b0636265cc6a84dd0342178c209825d155e0f047b0853f1c6638042fb89d104ad08fe1fb807105b610543f985670876026c656809304d219447af87df10f23d6c29b8d3915ee2bd457c92cb161e0f7426e81a108de3d2c08f823f249625241898f6106e616f414a825704ee263cc4b97ed2c065cd21b9cf6103423d6c3ef8f5f0fe620fcae982771166231c432904c847f024c04d8cad1eb6047c0d084dd0ace14dc43c8d3915f2290457b8a6125962bd43ef82690ae200b422182e506e63d3431a97cb000e005402c82c7055208fc06a8f61101216f457496e888df175499795d3116611ba221c5670a6e21e469c8af9161e2bf45858af725961b3c3ef8093195a026c2b886932db63d8438c853d265e0de497e850b1e96095c2de801b023e269c3118523108d0f762b3809b01263d7c1fb843b0ca232b47ad853710f234e457c8b0f15fa2c2c57b92cb0d9e1f7c74a8e9104d22cf4221825704ee0f744a48d47107e3d847a585bd0b9a047c31486230bca177c4a68329274618e44d689ab0eaa1d4448043dd8126026c2b3924b05ea1a4c4078f6112ba22c41ee44b98ae2175497f87ff0d090de637e88b106f111be7b38f5b1ec224942b897dd2f9a3d345ee9716888f0c041b944438ace21e469c8afd16521b3c4d3896706de27cc17a89251ea24f347b043bf95d215c4341867f12fa17341df443b81364a4a20ac09b195a024c134865125263d7c7b185711eb60ffc29b84dd03420c6c4cb98d506ba0d942448d051ec2095cb2e8685124a269ca7d98ad1cad0ffe59e809b01263d7c3288269195a3d6c29b86cf07fe095c04f89a7115a3d8449284351106105221ac571122a4f2418b94250e922ce48b48831252e19cc73b44159eb63d844928b3d1ebe32b492582a9082a17542e996b51e960ee408f839d1bce30c4689843b0cea268c1c544159ec20aa47ad8925082a314c21a8e571a7e49144e344158ae23d7c97f850f1e96007408f839d087619040c4841509e6053451d9297041e30ca21dcf4b073a00b47a6958b0c6a057c11e80cf0016299c52f8a93165247d4123843b13e510d62b88719103a1d1439985030f5213cc8f28b41168a1a145308a8d164205540cd89f313ee562c7a5844708862bba1ffc98b115e16dc1eec4e90dfa289451494352cb629da1e0cf6110fe3d920fed89f03f90db6808887f20190d96a1a8865131a12121a0d50d279e1f5a190c73b184214f47508b310a3a53ea150c685128a2a648f2425d915e23e211ec0af02be) (ReplayFast.packedGroup 6 0x137498197ed01d107d602e87df22f656720f9d06903e900ee45686a9131600ea0f7c98b115e0eea0cfc7e70aee18ec0cd96d70bae4a3c2e7898111c5039637d8224814b14943da851e8137165cbea91d080e315e40cf928f29e21be431d8599260e30f417e85792a7a1fa42ca819f29e21be4947835f187a17bc2e24007863a026c01c80a5000e4c2cba583a0800f001c052807101360c743fa840c814b026c01c800701ca4c2c052922b244e48f41f981a921be14dc184812b05023ef483990d5046e0e74613853d058243941548bf283d713c42608c3681cb026c18e800700e2457c20692270612520c8439349216e02bc02f802b321e3ef491e8155244e0b942c180390aea444c1ce83f5227a13dc022945522ba159c3ef80e522b618d4be58af31692297c5458a352db608e457740e58056166cb7f82cd0ac6453c315811f2f36595204dc007063a0c8c072809b2e9601bc2b88fbf1f96159c55281f30c765bfc430860e82f715c449740e586460c7400382db01ca07ac55283950136196449c817b1f964f143a4942529f63f0c28c8fcf110607bc7e387b90a8a0e320f7c63b0df22e0a0bdc52d0b06159c43c817a83d70394191831d000e0b6c0f7809b03d63f2a0f7c9492e5e1d24a1294fb06162c0a072c323063a001c10980e50136196449c8fab1f9608340f793cb21862a7408f8fc2841b001c49c852d01362a94191831d2a161cec7e18a9d023e62dc7e3880b0d9e43c45718ae116222be431185bd113a3f3c1c685452e55039610982db009a165cb978aa501361964a2991d1272a57647e58fc71f0206d40e683370c6a0b040f795eb0a6a3f0c47e86cf06722a7408f80af01ca5c742a3884b134a269c7e7898b0dfa2ffc56d820d1a321ab2072c2db0b2e5cbc19c8fc71f861b3c7c08635066e36a40268af715ea03945398aff1f9e522c34e898b0dfa05542ee86810a4a41ac1b74339950e4b7a109c567154a026c32c84050b0607ac7df852d02f7084c0bd8fc68427183c65f96ff134a177419493a325b655da0f5c09b080a196455285670fe657647e38339116a07bc109853901ca07aa19ccaa52bb23f1c2cb93951f0218d48e881b528a60ca42c1853d291a56f43a785dd0c722d64593869d0d9e3f0a09bc53d0b2e15c428585090e7e173409b4323800e01c4be4431d863a00e4003807109fa111209bc53d0a3a2ba409b41218c96048218ec0071ea50bee2b88b33022214f400d891f0a124e1419142c783425b62158c9731695070e0e198b2855f0be426b4295984222b433983208527062413b873f0dfa0efa13bc53d0ae230e497e98170a16174c00e986884af04fc1f7840f2c0908fe0578033073a057c5b58a7526fe035c30b80ce83fb0c141e081fc84671ccc06591e525aa51d20c7c18f046508de1dc85d30ff1001ea068006828f0aa411e4093805a00ac83e40078136001c03880928207138c1f1409385b6024c0a3962f074215c42ce806f25ce22f49e194e500360e4429f94a9046e142476581031fd6401480a8671221d08de2b393c300360d24a7288bd0ae214fc284850b0ba6173493e823f26763b1c7588889046d08fe1a592e70ae20cf42ce9563278e21c445486a282b315c4320843c828f0b6c821806f201e15a4b1788bd29ca3f94806900b11120ffa049c2db047e32b403781590ace4a4c23c814701263a5c7ad8f5f1eae1b3c3dc90f10bc621cc446888915c6095c13b8f61164e13a43cb88ed1e9a18d434d89a5066a289c43487bb27f908fe65682db00de024c7b180371ec2222429c8567252615c47ad823f1ebe34e457e8a33111214e40ab955b04ae492c49282a90d6908fe2ca85ec840322b43ce40eb915a137418d81a12e4a265cb948489090e29ba04fc1a109ba1be4a81400d89ba111a003c071047e0f7404d836d000e0e8400689411f761fcc37790070402405c8788ae7148e027c29f901d25be0aa43958f7c813f2304456809f11d1003616d800d1282516c29f812d0402516c2b8852d0d1a629c0da94a9003e0a4c285871901d60a543a982fb1c5a0aa4c554295a0060abcc728f8c81d7404c7da82a905f500364a08fad001a3fa4154887f0a723ac429f8fe325be3dbc08f82011fce1b3c0758fef124a269c14a8937167601a214acd3f18862b6cacd420183be1c54478400d918222b44788fef013e3f9a003c3a1001a001c810901d111240842b38fed3056401c3dc9016800f00341b68007100e00fc2b8853f3056258c28496212d56080480d8feb200a414c80a42018ae200fc29f85090b9a16f4c15856710f2080411b83331299080643c87df0ace2adc29f8fe71fc63dbc7f48d390d9e047c57a8af9161e0a547f783e10a362f24be58f82800f14fcc1592df000e406c7f58fb91ef64014084c11f2185001e084812d000d042643c856706721ee480193db1f61001e43c8567156e3eb47f38fe31ede3e0c7f4802d055234e408f863515ea2be400398ca801b0db4006836d1fda40842b3982b200e405c36787b910e62234474831d09d2146c7c88635191e06d41998221044601fc1c4819b0211003616d93cd001907b687885e304010036006982b1fd6401480a90f115c62c9c20985e3020613dc2c18333025a3e3c02f8635071a129c4a5869b2046168c0da89a511621bf403f984d0d31003619996ff025a))) (q (ReplayFast.packedGroup 6 0x23040508ffc828f001c062853d1fea20d47fc81471ffa269c36889671c7e4a5c71e4147800e3ebc0628f71073a14f475a8eb909d222c43cb83b9184e0a4c1df8f85040e23aa074c0071fea3d6402185911d6a3ae441a8511140a167c5728ae315ce2c2c5938a4714ba1cac14d80e91ffa110c1008ff881d313a437e88b107120ca4074825f2b81014e00380751ea6014c0698fe081bf1be431d81892c2e072cbbd40d3800e3ad475c837280a7001c03a8f5900a61ce40038faf0a221be431d8f71008601747f888350ae206e47fe814709ba068498182c704421a0cc3596ef04d6034c06f89dd15ad014e03a93cd000e01d428885710df218ec7b88f590086017475a8eb91f5e06e40a384dd03424c0c28982c72fda1a0c56d85cd0a02014c06093512c8d051e0038ff128b6001c0628ffd0ae213dc37c863b0056047c7fc887705ea259c0dd96d90d0616f42e9899b028e254c5338a5f24be097496c8a431f0a0f6c39580af30bd06ee00382f5073a00ac0aa81891f0a02bc11e80cf14ce297c96c8a2b04720f6a0dcc0071f5e0d3c28886f90d123dc40158ff1023e010c7598eb7139613a41f588b108e61e5c06283b91f0a0e740af823d015e0a6c153829d019e0e2452f832914aa47f4ae08687037606e41e291f7165e1bc46e74147800e0e7447983f71f0903c62c886d103e901d6003807501e23fcca4190f681e3001c9158f531f36001c9158eb51fee3d6475c88352bf2627c7fa8f85008603c4a398d471ff21b1437e88b310ea3ff40a38b4281e3001c91585d51d6a3ae40fe8007245657e47fa92ff0ae23fdc41a8ff924aa21d407881f7116607ba0fbc007313e4bfc2ea819b09d21bf4ae88c5b0442561c0628427076610e2078c00724563fdc7fc887525fe4954afc8ff50ae23ae441a80f1027e07be7fe870f2f9a349209fd89f25fe57e42ea819b09d21bf40f3989718b608849a5951b084e54dcbb082e281e34bfc92a989f0baa066c459837d06e21bf4ae88c5b04424d2ca8d84272a6e0b8a03ac075069e42bc7a98007247e208a03ac0f100ea001c8a1940d1fe501d60038415000e0b6c41a8f711f823e6c75c8f591fe23fdc2c880750aee010c08f802b0a764ccc7fa81ef01d204fc7c2864122ea3ff438789a70da207dc15484351f5d07de4d3887d008601645228b0b14662ca497287a913e61f7438c846c827f18d40de8f25027d07be0038ff71fe214ec0218577065207bca3592671ffa1c3c00f8faf10fa1b441548059148a290c5198b110f5218a438c86b2827f001c0578139027e057c20796fd018901d60038f590b223fdc7f88f9b1f823dc416d88351ff21f7c43a8043023e00ac29d80750d8a1be437e8ff511663ff438789a7088a3ebc0a380e903ee4b947c28b5716b219045878b210ae218a49c889f2828f001c7fa8ffd134e1c3c41a832905fe246c46394351d1101d60038ff71fe214ec7b8802b023e3d640218ff90b223e6c0a38ff500ea03a40fb8f850c82585cbbd81b500ee0dfc2de85712a390dfe29d88750fbe296c52c8b0b14822c3c9d1884900b21e24312868f0c5107de0038f9b1eb2164402180e9005621d43ef80af0c6a06f403b8a5714b629645398b0b148204e409f92e500b2057c207840d05522cf4274898f309e3eba074c00702aa06247c280af037a3c945b54075800e3fdc7f8853b1ee200ac08f8f5900863fe443a8835065201d40fb8059147e4b2c539837f01d23e140038eb9001a03142b896eb2a3a25742e6894d089a3eba074c0af0c6a2dac09f815f081e2cf426e80e9060211fa1bfc00702aa0624aba8f8483ef001c7fb829b05520e1417f8fae828f001c7ac80431fee3e6c41a80070ae2164c29d811f1d720dfc0fb93c92a3a0b1c7d78f85028e0312078c007080a43dc20280f10827001ca418ff2880b4f2c0784109924a1112078c0f1215e03c4084923f000e0d3c4114109a59a03c60788109289a111a084c40501e251340038ff701e2001c7e08f711fe225040848fae81e3104c0784447800e3fca222c2a90e3e016488d87a888871f7c43b86a100ea4b9221dc11f047903c600391431fe648840784413800e101429f843b1fee3fe47a98eb91fe2104c9ed85711f5e00fc194894d0b9a142221dc007082b48fca0690dc8827001c7fb8ff90a523d62206c007220248fc7fe4405800e2b5491f8fe081fb13a4a7a97f301f90ffe2bb81ee87ef062437c9597039602acb6a821c83eb18d40fa43f38b7e63121f7c39d0c6609560578254834f15e4409417b834e05ea1f1c22b06121ff21f0c8a902490f7618084192d6d0e962df839d023a1e321d0c98b0dfa19f21c5c38b0e0d061e0c3841d08fd0e4626e83012e9d0e2e4e5806a86df14140e38187083a15740a5808086db15c42fa839f096d0446088970f05f504de01c9231026d0d7e452806a8673207c6ae43378fce0c443c742138f36084a191d6a70ac50c760c482768293165c026814931b90bf61cf91d0850300fc9e4804d0b2e5cbc42b88530a4a558c96a97c523c9089698381f6826f00e409b4149abf608ac01f81490749029e0e384db286e060c2254007814e001a109c7e7044a0c2c2ae96f92f520624bd79617003a084a11bc57b0f7d0896afd9267241a12a4a364213861657ec933949b1146313c2549810841b229c5cb40e98342) (q (ReplayFast.packedGroup 6 0x567a0a1c53d0c6600f43ef856b0d6a0a5413381430cc2198c36286dd0b7a1964284850d0e32299440889b51692235472441438a7a00f43ef856b0d6a0a5458e8b1525b24f844089787036a1c6432c850b302e143437d814288431f7c016859100ba1c7c43a82a910221544a664033806660f43434417a4260e420c3c5bf0ada1084526937f023e1cb2019c0890066004c7a9945b030d0e4633285450cbd061e12b83730aca1aa435985bf023e1a8c20b84dd0fbe15ac2c8805d06020e5c0aa81ff2fe20d6420e8391030e160c4ae8989253218b436383fd0aaa2e7cc6f85da872f10a42b5811f0b7e1acc35483970ce25fc40c385830736182490243978fbe15ac2df859117d218cc52f937f14d20e5c9f193e1163213ec27c84970f0e198a20bc7df0ad610ac062872d05ea0e744b78a6726fe4b645658b191022115c22a86630e421c6c24686330c5e18c4a47841680673d4c0448032884310acb1580c48067004c41a8257053a0dcc2b285bf0066010c08f853b055201648618a3f08724b2c5308be90ce21e0435184210e5b10ac39680c48f0315ac38f8b952a66602c17282f50cb2257406284e92e9d067eb4b950f033d1de694096b501ed1d563cd80c4864321dc4d383208ea317349bb461592ba5e1a2d3c0310b4d004e327808900250abe2b782ae8a5f0be4b284431983a30342188c0a87b707a43914379886e59ba149c52f052609da190ca7918cd0426016810885272b9451993a084ef14bcb194257847e093e0f48cac847f004c11f940d1cfd08fe223801380261a1c06ad40d0e45034e151837e802748fc00940758122170a029c5310829004e0298075052a06e435086b50a6210e40098fa918421cec00f85cd0ba64ad44728981064222b49364013a4da14c421c80d30b06149c96f856500860a5400984dd06f2196436880d5001a19c206ac6b5052a02bc0de8635168656741948b2314e60c0412b40138a4e4b7c2b28531087225241b986a301a6160c3a8811f0056031411f867112920dcc17a852725be15941ce86b5052a09dc14987190cb221dc4b389a70da20f6c5a68b4f26fe47b4590824f13e6004c30a80d48ea306840c480c5047e19c2029d23f00a5068e8788ae7148e1caa003c0070345169600385a4885f001c2174461800e11823a3c0070f3110ae003842a8e47001c4114717800e28e238ac00712f511de00384768e27001c53f470f800e26ba385c0072e251bc60038a368ddf001c38740d9800e0362208c00708211126003844883ff001c0ff46e7800e4362371c0071abd1b8600398048db7001c92046d7800e5e72367c0072e7d1b2600391c28d7b001c8df46bb800e3cf235cc0071e851ade0038f36818b001c06246b5800e3ad2359c0071d651ab60038ffa8d53001c75b46a3800e3fe2350c0071fe11a6600390c68d2f001c87f4693800e3baa348c0071e891a3e0038f308d0f001c7cd4671800e3e1232cc0071ff91946003909e8c9b001c7a3464b800e3cea321c0071e6518f60038efe8c73001c76f4629800e226a312c0070de1186e00391bc8c2f001c8934603800e46422f6c007236d17a600391c48bcb001c87e45df800e42822ebc0072291173e00391a48b8b001c8a545c3800e45022dbc007228516ae0038f148b53001c8d745a3800e467a2cfc0072365161600391aa8b07001c7fa4581800e46ea2bfc00721f115ee00391a08af3001c84e4569800e428a2b3c007213515960038f708a8f001c8524541800e41d229cc007210514de00390988a6b001c8d3452d800e46e2291c0072361148600391c68a3f001c8a2451d800e437228dc0072199145e00391008a27001c87b4505800e43d2281c007235113f6003906e89e7001c81744ef800e433a271c00721a1136600390ac89af001c86544d1800e4322267c00721a5132600390c4898f001c85944c1800e451a25bc007234512a600391b4890f001c87d4473800e4702237c0071e7d11b60039192889b001c8c6444b800e425a222c0072239110e003918e8873001c7f04435800e462a213c007231110560039138881b001c7974405800e46521fbc007223d0f160039122877f001c88843b3800e44aa1bfc00721ad0df6003912086e7001c7d74371800e44a218ec0071e150a9e0038fc0853b001c7fb4295800e3ae2135c0072051097e003906484bb001c81a4239800e417a0fec00720c107de003903883eb001c82d41ef800e41720f3c0071db906ee00390568373001c7ac4147800e418a09fc00720cd03a6003903e80a701d402995f91ea6001c7f880e9265e201a074c0072a163fd47ac80e92fba3e140de8635027e1b14647932f1fc104fe0038f592a163ebc07497dd1f0a13740168ff5106a618c09f81191ffa1b440dc413f89ba22c44c781e7027e2892074c0071fea3d6407486c5313e4cbc7c28fe1037a6392074c19b01d215c42ea92ff0e3a32ec69a919681d3001c75c88b101d104fea1a949881d3066c2b885d5027e32ec69a4053800e01d47f88f711ea63d6402980e91fc225240038ff51ee200ac08f8eb9028e13741bc8ffd0da206e40068f848373010cace8b43164a0ca45208059060260c20a3c0070a7a3ebc7fa8f711d6a3ae441a80c5073a051c36282950dfa3fe47fe89a712ce1c2c7c2831d1e4e376c94b8dd8828f001c7fa8147115a) (ReplayFast.packedGroup 6 0x5dc19b43a18ad656fc4b7981a84af024412b434db21e031212bc361321e16441b0807303d2018411f80430742017406283970bae15d43ef83af076e1d0c20a82572a1e0d342634257807215d428785bd018a175c4b7864f0a7213d40bb802b023e03fc145826f098e18ac0e58185029a2fac12b840731e50ebe2ba85d70b56031416d83bf08ba0ebc29c950f098e059c145801708290ebe016896f0b7e05dc08f839d04de00043198a67098e2b2c0e5818526c90e861b0990f06c24eac03981e906c2018411f8385072f50341b04385818a193c41a82c1077e1c542eb84c1116a1c7c43a896f080635621b0c1e900e6011a1a6c167051715ac1454281811a0a02144c56b051103fe01f80fe868b13dc2534337805653da198c56b07e5029ea3f80a6840330b41004229911608a2197d23f093109de25d827684eb1bf413a4325866e1ca2002c54300090bfe547877885e315dc1d042b1869a0ac2004c34f0011028634480a085c33be432a42b7845e460a0c7d89f031d0a5e1e5892085270f641b042858ba633da13cc56b2f3109de0bb87248023060c008427591561f2a132c03f0c6d095e2d98832844b18ec112424dad6a485c643424384ea512413c4077868a0882023c08900ee011c9e68f52808f01dc7a98257048606fc023404f837a0bc2023c5830c5a0a74351856b008e10e435187df0d8e18b435a8295007e164417f822b049a063402780c50ad6193c3388747037a62bc48b424d85fe1a8c3ef86b5052a193c2c8805d0aca16fc08f802b04de031426e839702aa07fcaf9841d06b215843f78265052d090e0df82570d46090c12684388393191c0e496ca849b0a7443a87df0ad61ad414a864f007e164441a82ff0456093413b950f04ce0634338861d129a03143a3833112de0a142ad94912856103c46c93e32ada2d241b088090e320c92142c2670b260adc645937927fd09de3ef859100ba159413b85bf023e00ac13780c4849b08ac17f85930d6a0a543158633049a19c42ad81cb2c6a524421282850d864452142c03f0be217bc9f9832484ef159432784dd2fe207fc1cb426f8ad625bc0bb8663162a2c64518937f002a0342126c2b704560bfc2c986b5052a18ac31993790ac619c458381cb2c6a17bc361885884870a7435188750fbe095c2b5859104ee1d4c023852915be2b94315863306522c5c58582ff0ce24994bab88472a1e072c2af80c5134a159435f86c507e5073e2b68ab2800b00142a841438c662fa4a4f865a82631d142ec91cc81fb1f7cb5740fb8bc62b8c588963080ef01dc044868681e3636c06240ed898e543c28f40b98ada5dca03bc089002500ce13386fb002e39244da8a650851005e29e803d0a12142c15b9094802749b412b926b0066004c03b80170332137405c40e58ae6102a05cc573007a0c6c35a8295106a1f9ca2d941f07da0a7449b86590dde0aa443e86dd017203842c183650dfe588a070c03d06361f9ca0f857304ce0adca5788e515da20c4118944504de0dd46898d5b048633fa05cc29d08725ac438c8292802f1a8c3ef82570ad600cc009926b00ee066401680430d6a0a542c8805d106a071418086710c6603842c181bd0d8e5abc21c80e501da0a7400b865910ca1bfc07889a717b5005e29e81bd0c660c0401e819909ba22c40a188db0172174421480f90a121c641cd85590b76177434e8b23151a1c4400b824d053604c2076c6c70ad600b438f853b0552602c5a48b4d169e2bfc52092112dc20164300865a81cb0a540e28301007a1a8c0cc84dd0d6a25744b29735090a19641d3841f083250d4a3e80e5053a22c40a18429125202e43e3802705aa0e0a072c77701ca08bc16a82c30709039606e95350435038614a81c50ce218cc180803d0fbe15ac0cc84dd00861ad407d80e5053a03f421c82670a7a050c32c88770dba0a142de85d90cb64ddc58e92d910121c64214841f08fe0b7c17083a701c203b41988023039e55a2142c301007a0664284850d0ab6299420f82df05c20cbc19880252f69050e0cc828514ca1cbc0a142858332605c2148143883e0a5a07ec56b005a010c02e8531050a5e6c51f8adf16922c549b480fd0cb6180402c829b11221f4c32c40fd8d6a1b1436e80fd0cb104ee33193350cc1039601687770e3e21d429d82a930162d345208b1300b21ea408c80e50ddd03ee14a83010332137435a895d12ca5cd42428659083e106437d80fb08724f6c14e80fd916203f207dc3a7075e0c0401e819909ba099ca3e88e526ee08c406e918307f2117a03bc1430ae61ad414a8077030602dc06594710ba252bc07d4077818a15cc1dd945b053a0aa4182802d00861ad414a85910e8e19c43198421087209cc2c181bd0d8e01dc58a865f0b7a282c22b407794aa47d403b885d0275115e29d80430b2228f459f80590c3218043d487a50d3a20f45844421855214ec2b9803d0a22430c13b87530a7e5ac456f8ae5117e1c6458b8a330b7a1e9430f8390877725744b483bb115e1962139c57304ce164c15b94af01f6210a0a1c6a3007a031417a896f0fbe15ac35a829500ba050c0c180b72a1e51c42c196af0c5a10e4210829d08521cbc13993ff2dee03e2214c53d007a605c9ff850c8287031417a896f0fbe15ac021859100ba1d1c3388633051610e4210829d0286160c0de86c727c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc03542338d9639c2059c0c508ba0bbc1df409589e2267c654407384ae0fe2021c5b705d60df2009c1312bf2175497f819b078208ca008c0130022010c149944700e500ee2b9803f0e9250940598915062e00ec9e48d3b29f6090c418906b1302249a021c01100261b240088013008615a422f94830525010e00880130086148c2df856b0526117c04a84e30c662fa40b0937f1632198c4b7834c812b0254149404380860a4e008801301121ab2133c8b1007a099c2c98a650a1614342ac85d927fe07541a087610526475212ac97f056902462b7848a80e702442e2401180de0042027d0f10c050046027801100e65034174404f812200442ba845f246e013a038c0c50b6e25bc1df82c10e2a13041af8c82809f004422f804f05f60b6c03880c505fe15d42cc831f0ad625bc8f9932b0dce18aca0683bf0a72131c0168254863f50342db42fb85f60042120c5bf04822fa217fc45f00220c7c17f804e86bf1c7c92b8c7c85ff15d41f142fbb21e117a12ac5bf073a09520a6c5bf07dd013e008845f2906013a090c5bf08e9013e090804f0299095e439888f00d5013e008812104ae117c17d8185012216dc263804f0a710bee91e801084af010c00841bd93960d7a090d40d0021040e4b3896f0b3d0256c45845e808748fc22f4011812a01cc7a98043002202241a7840b0b32117c21c858b0a6211e422387cd0cb21b7408196dd088e19c406289172be22c52081c103088d04260ba85bf082e4fea021c0731ea6004422f8121008614fc2d28089088e1f3432c86ef12ca1b740de8257007a04244cf8e552d6a485c2864109888e19644b286dd04ae1bbc14e829503320bfc72a848d02120bec1b987ed066a0fcc38f92a31c890426467981880870484021801108be022408441c983960d3c16d81c882130d3c16d8295053a111c3e68659110e259436e81bd0ce2095c133803d0fda556c19a83730e3e04242618119018a0fccc0e81990ca50bee01f834f05b61374189973703320eb4c42895313324fcc2ec978284af19c4223856503fe095a0dec6dd0207543c2b2811f0205055e4b782f90a5e4bac5278553242216b2090c4790023004404ac0890d450046008926e80a3466425340118112004201bd245275d004604a845f069e0b6c2c1858f0c5a1b1c00888a7006e10e429885e321e2195c6478adf15c619c40da8b17164e4dc434d80c5134a0cc49cc88a10ac9004604a85830d8e18b422f829d0a76055c2b2803d002210e429f90f10cae323c56f8671036a2c5ca0193710ab203141bb8508802302542c1829d02ae159402186c70c9e117c2ca80110ce2014432c86ff110e556c1b9871f0212130c08c98630189014633881bd0d8e18b42c7845f09d222a49cc89a50d3e2c8c58b97ef122e0312008c0950b060a740ab85650d8e0a54327845f069e0b6c0c1801106e61c7c15480510cb21bfc37782ff12ca221c23f8e6d1cea4954951405188be0d3c16d82950b06055c2b280b70306165401e88a9242a4e64a38876b0ed226e49ff92f927ed004601e805100221564324812082af1b1c027811f0ce2040e2df80c30c9e556c9b88373018a1cb4a4f8330812b022422f834f05b6160c2238571012a1964368815705f610e42f1853121e22b8c5738b11148e195c338989f0c8206242b2811f0e56188c14d85bd0cfe229c9d78295069e0b6c32081892c2e1a144fd833510d20e243b2810282af010c04a865908be0a7421081570ac9108614e865925be4bfc2ea803d033614fcaad83730212046407b80f5121a008496a8d2082af047c0848420812b160c22f834f05b6055c17d843921e22b9c52386fd115213a419a809507124d2c14d872b0ac9055e14e845f0ae2556c0ab8373279610e415481a30ac9129e2b8951d08ae1fa414244998172125e90985ac891b221c531447f9aa248947374469833255fa22fc0730e46503454144578c82158a21fc5b1087d11263748562887f576c21f85da885317ccba2988281f303e45629682884b1b4c36f85848843556c1b944018bc6100220fd3710189042629d8887021103fe4a880fe883300b40158f6a88170b6c01b44018a2a2b8c588862687f3221c260408f8c9e15b400386a28027023c0098712808f16f402343f386021c0a1e5d1f108d1023e044808e877714fc2d295c52cbe31121cbcf270772243c6e6408fa81a023a1c8c0c50c9e216c224828a811f023c009868680bb1c7c43a84c2808f25741c8401381120174009922f008d0e162bc8be909ad011e023926c802707a40398013289a0172188c0390fce0c44192871505821a92023c05d03d201cc1c2922f008d0e1602e81e900e6511c009436180c23d4a174c4010bad0536048851e80bb024402e400990e64a9c004405d86c215d41cb807303d2018411f864f029a017441a851f0bae1b1c3ef856b2d5e105417483b7116a130403588751396269c55d42e9872e01cc0f4836100c208fc0a6851f00ba175c2b587df2d5e1054c8783bf0bae15ac3ef80c5070a11744b7853d2b8a478c2de871905d1095e2df8be9293e0e420a6c09104ae0d849c5927b06c2095c021807303d2018411f83cb07760fcc0e58647030a053400e92e087e7511c26343cba88e14e21ddcbe924be290c1dd853b281a014cc2884c08777047c0158059245e50341928714875f) (q (ReplayFast.packedGroup 6 0x1b742cd8fcf094a15f2019c00b02ca04d40cc85ab0e6a1c5416084c10a7631e429f859701da6372005c837098d0006044800b00860004bc793ab088d0006000803327561ab2019c0010066024c9d582a68127024c06295bf169e484499e8b4d26fe2d24580887b05de25bc2b5809f2692071c21585650b7e0cc409083af0cc61b142c180ab0a9218ac06d8153134a103c9d1835708a5027e04f93ab0ce1027e5f493ab0ac9024e9d586a280670314a4186a30d6a0a54153808f0fbe21ec0198671286e543c31594850b0616f436382888067520c15380c52b7e2d2402f86332f36027c21c4001813615b406281790066026413885ab0a72175c014811f0b7e0abc148803f12ea25bc2598a4d149e3f3cbb3810909824dfc908851f0d8a1d0c5f480010cc6166c263839b0c5621440ea822b26f6045413d40338ada03140bc805b013209c42d585d7005225d4b2884b32bee2924260887310ee00ca023c74326f5010e062804701e2010c09d83710d5a1b242b48093269215ac4b78177029a138a021c4470b52010c2db837d0ace11849a4857507ea00e491e82a309a210d40aa872b015e178209dc0c502760a9c1df85390bae4d2401681770ad625bc0a684c68277031409d93490aea0fd401c86e7015208dc30b84d9088a1f7c0e14247808a0a2a11bc2a3046e177c30189c5147e1caa11bc2a30fbe56fc5a6937f23da096c22584fd038701140a4c05f051504ee06286a306e61594adf811f0b7e2d349bf872c81e30184bc780f106e2061c2b440f180c210ac23b84d5018a15b40328a5125b20364adf83bf030e14e206cc0610bbe061c30b4047818a011ca4186a306e61ab422382a7005a0a8cadf8b49169a2d3c8fe8a412422027c21c8531008a5c6c87880590b06181ca8789170ce1027ea418447018a0a9cadf8b4f24220b5433889170d8e0362023c0c509aa026cbc7856d02f2016c014806514a2292496c809904e216ac2eb84b32bee26a4260887300673f3c03581d32a1e131c319979b00661052005c0470015026e04c85c4808f1f6c0a489070a7d002e062808900161714291837105ce0a8c04c86ad26924e2c2718569073a2fa45338a9300061c6411b400b8112027c005944d06e5002e00580c5008e111c2db843526924e2c1518531008a134421d8566808f002c023944d054e159421c82a3023e16fc395938d0e59011e00580c527160a9c21c802d05ce0a8c298809b271614c414a86b50fce03c42c1862d008e029c3a340f18fce00f42b9873b0a164734022859b03a653449ff94770e9e1ed4b128ea115ce502c52386fb00b20464af44047a1e21b1c1c68adf0cb22c5c023409b8ae610e4153829d058214fcb5888810ea633d4b108338808f1cec45591cd008e3a82005c00b01360dca005c00b0136111a005c02d0b2e0314078809b054e159417382a30fce047c2df839d31ba1cb4533925f15262b2c521824704ee002c32c8059038614ec14e40f18b2e637482482d501db165c02695d928a64744c49839f20750366aec8582813f022407882ff2f1e031405c8a4d26fe036404f82e881b3031405c8a4f242229248fe856d02f204ec06c90f1013203b206cc4c9286e02dca8781830c5603649f280ca827702e45279211149247f42b681790fce18cc39380991f9e10540298589008a589409d8759082103c607882ff81320efa078c0c5011203c4bc78061018a02e4526937f05d2047c2df872c85d3026429c41c38ae63084455843e81e3412438a80f103860b5602681c728a6136c16a84ea8387026426340f1af1e165cc6e862b0ae6013404480eb2a0e026428f40eb8172293c9088a4923ea2944549816300620bcc36381cf263216f49c1871900060de4125409f823e16fc461408983ea14d404480f100c6173c1748643038603ac06291250d4215bc3ef82f705fe109c9ed84b705fe109c27b91250d42027c2bd84dd066604b418095810d320e1c3e1837b25fe14da17fd1250d42027c2bd868f29c6577c8e88699036a4c2429b83a7024e175495b40eb8c8603ac0e1c2b107ed03ae075936b0d4103ae9eb84270fbe15bc199812d2dfe1a640e1857a80c7022403180ea85f70bec35040eb8a0a025c95f86a080c702245a380f10112518c35086430a6a0fdc17f809f01d6137418d8997034215ec244835d06ca59742818cdd134e018c66b8cab13c6335217fc08901e2518c35080c505e64f5c07880890a6a0ffc1829711316e516c28184ad0af6169429f970081e3022429a80f105d3141495f829e81e303c41fb80890c860ac2078c089257e02242d185350d420ba42e7829f0a0a0bdc3ef856d00b60ccc9eb96ff084e15ec9ed9137096e2d24524980d017203c428142e985d20bee04b850485d3022429a8333119a5c449eb96ff115e22b4a1a85a50a7e15ec28186ff197a61c2044c5c301121a84174923f01461412174c5a30a6a022435082e905f6173c2e183f52692643c21380a90d32031427b805f0c6609e2174c0890d420ba417dc5050146170a174c5c324f648bc9c580c507ee14dc17382b5873a0c42098c13125fe4b7ca8587330a7e47942cb98dc8527066c97f92df2a1614fc2cb9178811302642e140118112004203ac335303a0c0426e82272d860e02008c0110d42503403a425786025ada0eec64703b9090e03785ce80e7) (ReplayFast.packedGroup 6 0x159c0b4809b015e10d4022801909ee0ccc3f383052dfe28bc31a8584801f134421a8019088e016c007809b8b5215bc3ef810730561612007c4350032003c04d41078c6a0d1207ec001257e013a04fc6c90032180a027c0010112013c07f80fd013d03fe343829f0d5903f69eb800081e316f438c8b8681b31ab400c843881571a5c00c8ad4813f027c04b8ad4813f006404b869681275cbc2cb83052e22629c4fc8c4f028a007c25581e5079a041c089988f2b7a35f4266906b115a20aa027c04f0126027c231982b011e02ac2b2867103fe12d42c140ab81f6016c38593d7015603642f6844d070a297cbcd852c81b316fcac7899d1632110426440ab8ad2177c2bc80fd0895027e049804f0156577cc15842b011e027c2b2858331ce10e204fcb4b005210ac06280d905f214bc52491fd013e15e40c383c48157013c215809330560314047870b0156159435186ad0ce2160c2df811f00561f7c02f858d04dd024e049982b01e103ee0ba816509f903c618d84dd066623345a393d70d1a313cac09891115a52a4acd9689093d024e2488092814b047c29880fb21e1027e87897670895024e027842b036260ac9eb88cd115e22b497186ff0b4a14fc657404f869e0b6c04f808f01e2137402795df038e543c26d841b051a5b2432686b9052a192c20687df00b65aba027c09f01e2023c19993d72dfe024c19996ff27ae013c32686c909c614b423682b100520594878837115be0bdcc3f404f80b60cccb7f93d7009e0594052404f80b60cccb7f870b27ae013c052c4ef099203f426b404f8052016c26e958105360cccb7f830127ae066405281b501fe13dc2988045009e292451e8b1500ca016408c8a2330c625743629737191e0f1417b85ec81ff07340e893d7069e0b6c301840d0562475422285a50a7e0bdc64640f1a8ca1d1cc15808f01561a8c35687df27ae0422076c4970a5d02ae38580c506662d2c9eb80ab0d9214b41b886c7093102ae59b805b015617b426b844d0fbe091a055c05b0e161b1c05596af191e1f7c0da80a509dd02ae301849908890296014805b010a01fc2af802305c60b7420782e500ca29248fa804f002a50ca04fc00f0922026e3a38573007a0ccc46693d70d1a516cb7f88af0b4a14fca5497cd25c61bfc45f908f0c15024e35186ad0fbe03c2007c31b09ba23345a398a7189e56044568025003e566c23482c2800300040078513014616da038c56b00561e42007c0890002003c6308aa480871c541608bfe802f119460481ac801f024c00b85d7018a147436f80430a720cc458c937f0b7e04743c6839b074a0efc58a9853054e00e42ba85c50fbe25bc2b585ab04e204ac0a183af098e02ac00a800f2946147c2cd81db0c8e054c2b182d9004e012402693210846091415c83ba8087614c00b82a7012614749d585750b8a175c3ef80c512de15ac0b886df01661dfc0218415008a1624a648149098d010e2eb85c50b2e14f445a84c100e21c54160887503f2358a00bc093018a005c05186970bca010c2a0887b16922d3c2df817723ea47f45809211074211d419885490c6615fc362885b0b42036c42889a50bba4e8c19492bb15aa14c4abb4017b0a6024c0518687018a010c5a491fd0d2e17943ef80170bca02a456a804521e215fc9c9885b00be0e4200bc0c500862d3c90885750d2e179443d896f085a165c00b88b5013603fc0c040178aea3bec31e853d002e57141bb857e81370dfc15186970bca21ec24388b50582100c22740938126147404d9853054e04ac29c811d018a48bc1df839d064a0e5c38a82c117e5026e04998530bf60a9a049c0a330a603143438093013648bc0628541056a0dfa04dc2e7245e0dfa049d8530bf61a1a021c6972b7e1792005c11f0a810006000800b2f1e643c223400b800202240058093013e026cc8786ad06de15942b5867100be18cc5f48a5f23ea5e6c021917c8137026ca4182a6813703b404d80a481db520c35640a5814a027c3ef803d0ad603b2084d48301e319c421c88390b0503b60cc90eb0d6a0a54338843900be5abc2c1859b03a65bfc0ef838f1635029604f887b2bb21c2c2cb804d0d56514caec972f013e1f7c0cc90eb067e1ad42c19443007a1b1c42583a7134e029204fd90f0d45024e00580010112024c04f80990b8a175cb5e85390ada016c263863317d2297c8fa979b22fa5f0420a409f81320efc2eb853905ee16fc0ba976727f6147c526937f17d20cdcc3d84c68127066404f8092814b0a3c03580a51169027e1d6803d16a63294bb583070e861d2c39b8979058a23949ff82048137071cb6f4093813600a42b6805b01320efc2eb82f70fbe024c26381c72c1a50dc8e8851f0c560d1420a40938fbe15b402d863302ca5944524979b082a4744aec81b50a3e16349f0404fa3fa2cdc51887df009e17b2019c56d2a25002e000808900160ef493d82a706e60a8c019927b0aca20dc3388be914be497c8fa8a4322fa1cac021c1b523a210e2019c19924f60a9c1b982a3052a1ad435687e7106e0c3c39a8c4f0d4e0a7416092f90a7600cc21c853f0ee658a2019c30f189e1cd43f3803d0ae601342cb98dd0afa624c550876f0a4a4b542da80f5089213fc418400b80020ef40008089013200cc29c800b0ae605d42df85ab04e215b43198be926fe2c64902865d0a3e))) (q (ReplayFast.packedGroup 6 0x5eec156c1df04890a5e1df809906e5043e14f82ad03a61becbdd859b007e0a5c98f93c9136a57642d7810f26da0f540248840855b0a7c0e986fb2c2600fcbdd859b001e18ec9e48571051e17bc9188cde853f1bec0e99521052f584c007428fa9fe12720ffc0990d4503ee0ff816901f6159a145c9cb028a14ac67e400780c215b400385a884a7094c32c42898412334a13dc56d0969096e2e985cd040a51dc56e40db981212b406d420b84164c920f0c9c303c2096a137cccf1c36592c6d741f5a3de03d204ec55703ea155c04e80c5246e07240a3823f038a5034074826f045206e2139c87525d509c6363819884df16740de813e84d7026420a4267838a08fc7a940d381a6147212fc5972e5e57f212ec59b0c89096e258808480ab095402a80fd18cd09566b28d61139a358a11fc23f281a03a211fc835047e091e327800e847f028c030823e84730a142b887e908ad08de16087150a56300211ac7c1071508164858a0283fb5cbc20641f38b3a0ccc14b93d724020b84042802303e505be0b78171088d07e604b81f900de1a8a0fcc09701b22a920fbc291018907d6b1e81ac83e322a419e859d27860214828804903b22f0a0f7c6470b36019c2b182d3181104e600a854f0271026e49880c48023004404d4071802201c2044c01101110006008800080670044019404f8022013a070c01101c1079e00886f083cb004437041e3802218e20e8c0110659073e00884f28393004413541c58022097a0e1c01104b906ee0088238837300440fe41ad802207da0ccc01103e9063600881ee830f00440f34183802206ea0c0c0110371051e0088146827f004409f40e9802203a20bac6870d9a160a0b5c16b1826367c30c8d9482d705ac608860d1b3505ae30085ff1835053617382ed06e505262b8898b2bd905160f1806f0286186c44784c08287225444385d68277269c2c686d90469048600887df2ab6097a08ec3ff0211045604b85e4801f0044007410980220422089c021003603ca084c06f001d03f663289cd18c503de43b816a81eb0bd4c7640f18fbe21d42fb40ed910a5d4a053c7df014d03ae9bb832b11c9011e01f804681cb08ac01340b9916a01aa053c87725c901763ef88751a29003e007803300ba0c64913405d8066003c00081ef0112017405c80c5028e25bc2b5826b0056039412e86df074a029a072c17731164884279814d03ed02e600794470065017601980890002097c00781ef288e051c062805d014f48840fb405d8fbe15ac2ba923704ba1b7c17a877f00ba5324279405d8ad6017c319891700ba2c540fe979b0a7a06ea019c001037260f400080b903de06e404d826b02ea02242df856d00b6003c31c825f09ba029c0a387df006613cc07281f7039208e42c6958f295a2c6400a937f066d039617b97672fe208e2019c26b02ea16fc2b6863317d2297c92f937f23ea293c58c917d27be4fec0198663036a103c17282f70d8a2574240822303ee08ac1fe803f0a95029e000809b011202e40dc81ef001e0c6c07284f328b6029c0fe826b0112047c12f90c303e206ea072c31b09ba09ac0ba85bf0ada18cc5f48a5f26fe47d458c917d27be00cc33181b5081e1b1436e895d0902088c09f83fd29721d2453740b9801e000404d808904be03140dc826b005e07bc05c8147096607f4070c1ef037209ac0c393cd03ed02e6135811f03de06e413585bf014e031405c94610e59026e00080711e9d00c601880e480e30004038950f047207bc31680890d8e06e400786390052026c0a380cb038a0312065c17901d9026e00081ef011201c4a878239030602dc0dc800f0c72071406280cb0b7a073c0534071800206e4007825f011207bc27981650c6600f42b6805b03ce18e40148071028e026c06284dd033203ac0fe981501c207dc2de82f7150a019436286c70dba292411c813f2f3622c40dd82550a7a099a075c02900b6079c31c9055037603940c681f681cb0bdc38f83cb00c9038601e809b018a1f7c0b286330ada016cc0a81f705ee01945288a4925b22a4c8fa979b037614f428687191022461c4ae9433081e0c04242409b8fbe0594319856d00b612cc4b782f90a5e07f45288a49149e4b64bcd9211102206ec078866280e307bc279816503ce18e42b980710332257c37981fd03ee14ec154809b0ba20394be6813f0de21b746638cb30dfe038429f409b8c721bcc0fb81e712be07f4154831b0c72079c4af81990ae600f43f39251056e0fb497c97cd0de203dc07a8c81016a6042038c4f300e216f404d80a7837e07da04dc0c503de079c31c80b9039e292411c91fd04e6516c0dd80ad03f901c6062857303de18cc0f38639284a47343d181f70e7607f4154827301d608e2007c00103de097c04480e9001e029c13585bf01fa097436f8071289a051c04d8191018901c60448001001e029c13581ef01fa097408e86df0b7e13cc0848071028d0426a26800e81fb097c07e988b09e503f613585bf01d218cc0b0944d028e0e841a640a7814e531427940a783de520c12e86df01d2097c319944d028e029cbca80c4814f56fc978875a81370ab497895be801f3d4c000c089000203f495f86b70a46111c9eb84350032003c0538567013616a419984632dfe03142c2866b055d026e21a84910031003e21a8019088e00a402d84d1001e) (q (ReplayFast.packedGroup 6 0x27604e82472ab603140d680b70302032c65640b7a81a027605b813f048e01bc04e81b9037a037c391409d8e46091c037814701d2042c062809d035a08a40e481971ea502767a980df021602dc123806f030a15d4115809d26560c2430e410b821648f4656410b848e01bc0a380c5016e04fc06f8171035a062c07481bd037208a4085418b848e032ca0a81808197091c01680df037618b403780cb028d05c6123955b157a3d4a065c271019502de0b880b70386037c0dd824700de051c0c580e90fda067c0d6936f081e2af42b58155033a03141778a6c833f062c0748171016e070c06f81bb048e01bc0a3856b033e06740cb80c5093607220cfd23d02e1062ea06817182e2073c05b81c301be06ec365824700de051c4b281811ea600a40b29319163e4ce4b2882f701e505c605b81c3311606047a980b70386037c0dd862d00521b2c123806f028e032c06289cb0c9e0d6205bc24f016e5e5412780b703d2193c0c8812990d61c8a05bc3db049e031425e8171048e01bc4e5864f133e07a40a38965016e072408d818b033e60fc1ce81ad062a30740948d84833f0724372824700de051c5658b1d066206620c5c06f028e0bd4079d55b035902de0f48cad018a12f40b886e503d2091c037814712ca272c3278035033e073c05b818b199232a43828647094243bcadc827d01e5067e0b8824700de051c48b8b1d1596556c18187ed066a0b7c0d6840f05ea114a0bbc635261211ec62641138046044c0a0c1412121059e3f4877082031fdc1d840eb88ae171ca7d83d129c1038e4a8920e81c3556c9e68121038a09cc0dc40df81c6037c327800f00de051c0cc80eb01d21f3409f89650dba04040e7950f26e2059c44381b90ef60382080c64f001e556c19a806f028e15ac0cc8177018a607426e83012fde009400f822f0702229cb0a959b058606042348165020105de319864f001e556c0d6806f028e1264093d40d030103ae06f80e30c9e003c03781470ad606641a780eb0d8a1bec09f8965111e059c09381ce82cf038c06f864f001e01bc0a391f32a1e5fc40e480c5005605dc0ab8575030103ae1a780e301be193c00780eb02ce073c0e597f103ba4e9c0c28f5282cf066409f864f001e01bc0a389650ad6049e7a98c61024e0312080c101039103ae1a780df01c6193c007806f028e15ac0cc8b6d039e03ac062896f024f059c080810b8392520c7a941018c660902075cc612599037e07180df021e060206fc12701d6038c07480df0f9a071206fc0e3033e051c08080eb024e037c1f580c52bf207241578a4d26fe294496c82f902e615c42b7802903c60b6c37d87df10ea00c497581ad12ba20fcb7585bd0332042c0e7419f824e038c074810107fe03aa06fc127020203ac07180df028e0ffc07440df834e040407580e3037200a42b895f907d6072406282af023e29349bf80df033e073ca7f80af0b4e06b20d3c0e30331067e07181c90b7a066406f811f31c6073a093c34f00c2049a080c0e3031903ae0718101031a043c0758479038903ae071819901d61fc40d381472666499c0cf8182834f038c0cc80eb0fe2060409f8f5307e6074c06240eb81c604fc2b880e3034e157c2c9818301d6051c933819f835a3d4c071818703c60c140cf81c9023e430c5c481b881d7038c0c0818703c6049cafc81c90522031416383010b9a174c07541a781c6060407185cb028e1be40c395f9044a072416381f6821702bc19b410182160ca407181e3030e063409f863b0df2043c0c08029024e0cd40e281a7037e03140d09697058e5fc4341814712ba26143ef95f9044a17340f2855f0b26066497581830a620bdc0228101035a1d3c4b841bf81c60cd40e281a7037e051c0e9c2912bf207220dfc0e3066a071499987e7060a060c5c481bf0372572c0d6875305520bcc6d5837519f5069e43b887d028e516c0dc412781c63d4a087c18d047e069c0e2410b81c6155c2ac855b2ac60632073c6ad08721a8c078829c81c75764b09800f01ce32fc07196130b36077c52981e081cf584c307800e81c7038c16d834f01ce15d49fa40e7ac26039c3c9800e81cf039c16696fe81cf038c16d810f01ce3a7418e82eb1e81039e071810f2c260f1c1e982db069e0af40468e9d0d220c747a082a310f633f2071c10f03a61becbdd96130b360a7c00780890c764c9c0ea982b04da172c19382b9055a038cb2d80e71a661bb40cd826081cf042c1fe824481c70ab4087859b03a6584c0079327305609b42e582b9064e0314093863b03aa1bec98f829f13961a24071930f16ce037a071c00f0c9e02240f4842f07860d540cd84a30cf6038c31280e7166a47848ef928307ca0b1415a8dad0c223662162c3bf0a7247741ce8d6e856b0da41b3924e855b166c0e99613001e18ec0ea86fb2f76139c1564127b056043c2cd81d32c26003c993826d0b960ae419389cb0c9e07a434482b50c4a2cbc5bb863b03aa022414f86fb2f760b14aec810b2dde3384167812704890b3e8f083b519b2472c67242c583a6166c5f78613044a3382136c1d32c26003c14f810f0342263c27095d32cda09b416796ee856b166cb09800f03a64c9c14f810f0df60ad41e684e7058a06844c795d32cda4db4b0182cfaf564aea162c5cb064e338c15cc0b3059d0ad637d81d30b36584c007863b03aa) (ReplayFast.packedGroup 6 0xcf42e4859d010e4754c22810b08ce11f405f8150825300340ec84df069e0b6c089800f11520cf42e4859d010e0834094400b8dae002a094c00d021e044c26f800f11521ac4018812101d25974b79831301c214ec065d62f0195049e21285130d8e15fa090c0e9021e0bea074c00d069e0b6c089800f11520cf42e4859d010e01bc08780310e024f0cb1792e7069241441c380e92952076406a831923aa557436084090a7e26cc514860b01de4d6425b87710ef9044e006912d0242043c08980f282430034199800d021e044ca2980aa8227056400641118b3a0cf49e1808500460502087c00d038e13a4973800103121bf4110410b801a239499d875f278d03ce04b80fe81d363240064087801a0f341ec81d7010d038624380970539036e08a86a281970d2400cc00d01960cf42ce8019069e0b6c06a84e50712003419e806f0b3a0a6c1fd959b2786021401180410226036c0fc85e481b7003406d80970a82121c1bf871f021608ec06240db888e1a1c14e817506e6159420c871f0236016451f84c5083d0356006934f010d03461a782db03e1032e00683d71592059c19d4019801a07f400c875d0c99030e0fe80190c99027e04f800c816f076c042833d01b5026e298809a813b25a44b28fda80d3395c0348936813701142c385e3080231444e98c5481174f5c00640778486022203ac347001900ee2fe8bfc806f00dc61b8363180100de1b4836717ed00c6a02800c802b1e543ab400d801a037c04e810f1959003601b81c5047e3d4c01b808900ee072408f8037038a06ec00a813f134e00c40068075013a06340c381e3007653ec0d6830528b60adc12481b92d6a079c1548c692b3635a200ac09d031a00341ff801480ef02740c685d5006302740c6800d00ea061c0f180150062004c0e440318332005404e818d001a01d401b81c5047e06040dd8031035a01dc9cb80c505e60c141ff8249027e269c3688da480ef00540068305006e07140dd809d031a01d437e813f134e026c0cc811f001a15dc03b80b70115026e061800d006e071411f8181013a06340f28173013502de37e81a1042a085c33c80c5183e05fc218408b8116324203bc037038a00c40d68015001a01d411f8181013a06340c381e305e60f040624031a84a003200ac03704cd003601b81c5047e3d4c01b81c5028e1f7c03a823f030200a404e818d001a031417c8031002a04fc43b896705224bac0e481630195005601b8089013a06342b880750dfa54740e78037038a08fc0c0802902c614bc52491f5037618d42c6856f0fbe5c5c00a813d027206d4b8a8183149a4dfc27482f9030e078c03b819b0392047c2d380cf035a10dc07040778dfa15c433f8681174a2e9c10f8ae9130e184490e8bac806300dc0e2823f0302031417c809d031a15c403a80290b7a17540cc81c9052205cc157811f027e293437e937f31c6230c0e781ad2dd62574070400d813a06342b88037038a08fc0c081470ade1f7c03a802900b606ec0c381e309ba003439e83f1131e1bf4ae981cf0c56066438e85bd020e07240f28183015e047c57480d10372297c01891f5035a4f7418997fe801b02740c6807503c600340cc8037038a06ec09f89a7013a063403a81a1047e06040a3856f0fbe00a42c681cf00ee16f42ea81c903ca02bc08f80d114be497cb8b8a4f175e5944172886480ef00dc0e2823f0302016c0cc81bb028e15bc3ef81cf020e060c09f89a7013a063403a81a10ae201dc97f932f242e06e445998ff011729e494b894480ef00dc0e2823f0302016c0cc81bb028e15bc3ef81cf020e060c09f8877013a063403a81a109ba15c40e481e500ee06b4a7f8313049a22cc4328a9a80ef08fc0c0856f0fbe02740c6803105ee06e45c0853d31a501d601b81c5047e32b201bc0750e4600dc0934075806e02dc0c0403780c23d4c07980770392018401b809d031a022c65680750197627c0e74075813a0634037814703724b7c293856f027e221c38f82a905ee00a40f387a900ea2d02045c06f028e0bdc03b81c90ade00a40dd809d031a044497f81830e3206640c790f1012e073c56f81c300eb4d1454698b300ea031203bc06100ee29f40d6407780ee06e4037814703760bdc1b097e30306022c06282af149247f487881988117032c9b8808b1492073cbae81c280ef01bc0a3802900c201dc0d682f705521c7c08580c501962944549824b044e60747a940cb80de051c04c809126e203a2045c06f028e15bc04e818d03c6003412b81cf081e5f5a03bd55b06c100de0658f532ab602740c6808b037201bc0a380cb0302035427488a90dfa06b4154871f07c200dc062810b0392066cc4f8077312d042e0fa82ae81ab32b4065c0d5016f027491f818c811701bc0de812700de06f40dd809d031a022c0e18111030602dc0d6819900de051c17b8045005202740c690f10a622b7c5739345148e59440aa98970232016414d9400816f02740c6806f028e022c0e18571114a1bf427487970ade016c0c381e302421cc46a394ff23ca06642e6810711ca073c4be81891aed027605b8181307a02dc7a980df037618b405b8181013a091c03781470ad6061c0f193712ab61fb419a8301303a095c1ee82b7039e06b41f98025003e08c420782f7189a11440e440b7816e643c04e40b7813a193c0c897950251)))) (q (q (ReplayFast.packedGroup 6 0x1405580df0c960ac41e28333019e024c296800109ae006403b856f016e0314c598a5125b226a42c084e931b102de00680770032001405580df0c960ac41e282f70af64f5c22685310666033c049800f09ba02dc06a81a130865a243e7858110ca36444eb8d7e819f003400280ab01be024c296864b00ee12a49eb82b1089a4f6c1e240ab81560032002c00d000a02ae045805b800200c40f980aa800b003404580770032016c0fe800505ee0ac42224005800a016c04580e1089602bc0498089023e0064000816908da003c2b8863500ee15bc0148091189a2944526840f25b24dfc19b80cf0b7a0e6c06c84450b4e031426e81a12ba6120c30a840481c3003403b808b0126016c23687df03fa003c2b880050d120d3c16d8019005200f496f92ff100e066c2ea853f0e5e1cfc222842923ca0bdc9a5868528761bf44ae9647080a031443b97f480b70034049800f0112022c002801900ee15bc02d8001008a041c2988b990fbe2b7c326934505620dc417b98b3012203142b480d5016e34dc96f40db801a01342cb964f25aa558c29295bd0a7a5a9a002c00d000200149eb84c8800b003400280010d320d3c16d801900ee15bc02d8345012e1f7c42d845909c50016000807700321a64344856f0052154c31580d101161324878809715be216c9a292cb0126138c00293cd09b20bdcb28809102aa13f49a584b90dfa21dc267400580021a24068808b0d320064264809710b6024c27185310bc601dc2b885490a3614fc002805d01e21364267868b01b21bf40db40d59d36003204fc5d30ea101de00693d7003201dc2f680df022901de03b800d00320d3c04f82db012e11642f2409f8d92035431a80190002180c007857121e20e3456f8ae70bd22984523809f116214fc30d92df0bbe05a4057811f066e430c06d409f801a003c04f86fd09d2180c29880450d720d3c16d80e1260a01c60068019005201c2070c57101aa006429f812525be3f6c2ef8163015e047c19b85a701b716f430b80d9807e0a3a06ac00109dd0016154801900b600042b793db10ea1f7c17b871f089a132440680050c6a5332068c70b0b0a18d426840b7801a0ccc3ec4031812e0062016c2a90e3e0a1c54880f48033003495f800d005a000433880930d5a03fc06f85830c6a006414e88b10cb2022c01884388033003400c80930d5a02dc1b986a327b64f5c21c40938126003205bc00d281a02dc14a82b0816f0034a06955b01fd00b6a06800d011600b406c8093800207ca016c00d011610e43508531008a006435180010ce20a541a782db01be160c31a90f115ce291c19981f305621ab40078373071a00b49ed8659053a13a437e838900e30a6c15d82b300b24b749c44033801a1f7c0268597134e21dc368884a80330004a2686710032037c2c1863500de1ab40458439006622bc018865880670034466801880630e343504019a89a006408e865880330034037834f289a036434380010ce21ab416d80190b0604ec04985648033003403798b7001d0006006940d0002071c973801900662d9c0384019801a071c97395df01be503401880190cb21ab42c189a70d1a039a019c00d0002071c346800d005200040e392e7051a037ca068033018a00c400c88b3016e10ac003833316e201fc04296c700421574172815300ca103c5288a4f1596484407080d50206034422a8291073a0dc2068c59f08e612cc29040b7801a04b4000c00d27ae003400086410ae210f40684001801a02dc0378000816f503405b80e301b502de00680190d8a1a542cd80b681c70064384800d003200c401980c5281a03bc081899f01c6332404b811101fd03be0718517090e1a1c28988870052055a071c6cf02de1a1a019d371001a00cc892800080670034071803301fd03a68e8800c81b3036400640e388c60032019d371006503562a3857907d2159a019c00d075200ca030cc09001900ce0308032806300341a782db00624d2445e80d5006503862f485a930c217b206ac00d025a00c2065c67312a629942874031801a032c01880d18156503407940878cee038a025d453001900c600680310a7a56f2018c00d009600640188707010e22b48e881d70bea50fc46788db01a2266c0ca836c810f0034199808681a30064018870701d1021e006803125aa006438385970196030c025834f05b6021c95d85f5287e07648ea80d50ece2b1c07080d101d315c45c740e1801a012c2cb80cb01860802068c8db119e00644cd80d12bad0356006853d2919034646d88cf13364b4c5aa40cb801a012c320843d0ae2012e006804b0001030e061800c80970b840064019801a0d3c16d89cb0062043c089800f0e0220d42ce806f067a22a42e480870242049c00c810b01961ddc02584d3269a26e48ea80d507060f9449a80ef145217e492989a11a9e239c0688e111b8639bc247827f0c52074454f8b5e81a31b8c73285ff1cbd012e00682b300960a62065c00d021e044c00780e90242038406888a90062032a070c53b01c1042e006859d13661fac43640ef801a16745b78763126a1f540778a2881a30034089800f11520cf42e480d080330034089800f0b3a0cf4042800d024203a4089800f11520cf42e4810f00620d3c16d810b01c214ecb17834903e20062085c00d025226244bf81d9069e0b6c089800f1152) (q (ReplayFast.packedGroup 6 0x6da030c1e9037d00462b881df000f030c045806105ae0212000c011000e07dc000843880c701f4031920c807b0a8c0f0401180220674997800e807721cc039861b10e6050c0354011807a001c00081f70076004201ec1f70076001c21c8011809a059c008403b800e01c4071803d00e2001c071811d25fe1754026807d03ee024c16d81f501d2012c0c1809701fe037c03280ab0392035421985f50a4a00ec9f88d670e1a083c0d383ab0e9901c60518070807b001c0fa803d030a04c2038c0dd019601c400381f502ae01940e44157819601c4155848681bb032c03894730391032e0fb800726a901c602580e9009a01f40fb800703ea00f497f85d5030a06fc04c80df03b202ac14e86a10d46019444580d5086617d4292803b0e1a578443193f1010e0954035406580fa17542b8819b1a6a00f40c292ff009a4f240bd8d470e6e1bf48cb82a0805315d40dc4021910201c2003c1f90042032c007806f02ae001c0a880dd005206ec062817900ca29248fe809903f90546172815082af520c0658165001e01bc01080df08260a5435a85830d4643c43638adf162e06ec0628475122e16f4338948502ad059608e948301f3026435040dd81320452065c0210a22201a05ac0df0167041c01ac0990b05009606f810702420e340c8402182ca00d42888201038e009496f803d0336037c29f8429004100961cc83932b91008696f92ff0f8a1cfc39787f30baa15c401e803503364794342934b2876032c0439647025203bc05980f90112008401280b502d603741f3842e840305942ea85110f4600d40ffc1ff024d00d601a930a82cb520c0b280df0b06111c316800f0d4204a43638c8f036a05fe03a808482cb520c0b2817f0132049a0bfc06f00210596a4181c7032e026408a80cf05ee08040aa816501fa02dc0ab855d001e05fc0c642018052594452491fd03fb037c08e90f1020d07e60df81f7a45615d40dc800e83df18ec482400d83de00320fac1fd001907ce0fc800c83e3097c0064001800209aa0f5c00104dd079e000823683cb000411a41e38002094a069c00101a50786000829682ef05dc00641df8f2600320eec0010515076e12e800c828700040a140b9800202e20ecc293001904c6098800c809f013c006409580020252021c0010085005e00b800c816700040594073800201ca0dec0010379014e000805283af5d2c00641d5800207aa0e9c21300190746140800c826f04dc00641cfaafa00320e6d0910019072e197800c80d700040354145800205120e4c0010e29071e0008394838b000438741c3912e00320e0c00112e906fe0008aa483775da400641a5834a00320dcc605001906de24a800c835b099400641a7800207020cfc00104c5067690f800c833317ac006419780024fd20cad8e1001906460008fce831f44cc006418db13a00320c5d8b70019061ea46800c830b48c400641838d5600320c0d7d9001905fe25f800c82eb5db40064171ab7a00320b7d72f001905a6bd7800c82cf4cb40064163a57600320add72d001905669ca800c82af50dc0064153ac1e00320a8d31b0019051e000964a82830d2c006413f9636003209dc001160504e61a4800c825b2d6c00640a981520032041c083001901fe03f800c80930124006407b80f60032094c59d0019049e00085d6824b000429541218002171208ec0010b85045600085b6822700042d54111800214e2087c0011169042e00088b6820f000428f40ff8002147207ec001098d01e603c800c81eb000427840f3800213b2078c001098103be000832681cf0d0c00640e380021052070c001057d035600082c0819f00041df4085810a0032040c0810019030e0ed800c816f071c00640ab839a0032049c001054d022e2cd800c80fb165c006407780fa0032026c04d001901c61559539015901a621e800c8077353c47f921d006300c401d8d450c023532018c03117fd00ee30986071a8500c601d8bfa802700fc63d4005939e03f2000c00d000a01bc00798b7001a001400088ad119a004a00cc00d0e762cc4750857729f631bc33e820b1225004e0028001115a01bc0078577069e0b6c06180190ac2056c009882880330034002806f001e15dc03485630b2e0062009c005000222b4009806f001e262c38380a1006101a63f38004800300349eb800080c70bf40064001801a004c000863500e20014037800f00c601a41b88445071a0ffc1d940698a7e0014037800f25be003400980010c6a0014037800f00c601a435e8443071a0ffc2394069801a004c002806f00c60aa4034846d034615a2034c00d0026000431a800500de003c031806908960e341ff854680d3003429f85a500260014037800f00c6047c861971107fe50d420289a7124a01a2000c00d00e20014037800f00c60004271851b09b2022c29f84c925be430c08f84fc80b700342cb95bd291a514c8e8839f064500c601885168033016c00640138c960014037800f069e0b6c0388019002615e2038c00d168e001200cc071003212a2038c00d078a00140378063023e14b486193d70899004e00980310afd0066a2d8005801a033c00280ab01be024c296800f0c96000426b857b069e0b6c00c80770ade0ccc9eb82b1089a0f140228531016e0c0406298b314a2293496c8a411352160427486fd116201c41c440b7801a) (ReplayFast.packedGroup 6 0x262ca26800701ea037c0f180a10165001e4c5806f13020064a26801d000e480c1e49269003e022c01a401fa89a00444c58a0c803b0224062967903c6004425d807113aa383c70c89c10dd6249406f84868033262c00c801b8322513450640198032062c33986691316499ca26920d0022031438380b100fa006c39d882701aa5e8c0ee401b931626042bb85070a1e14fc00e801f000e05a426594c3240500660c5899113161bd4334806f0cf219cc2bb80010022031425d94250772006400d80070e763084b78825124062f941e683e500ba014c2fc80c880375134a1280712cf202c400880d52f4607743a08d6118fe0b2c10886ef029e025a00cc01101460402003c06f0036262c003809b0dfa1e7c05e88dd0c7e006204dd44d037d001e00d898b000251342bb80df03be1bdc6c180070355006e0c5944d003615dc04586590b06028439d85070ce6048a00dc01b289a06fc06f944d00de004439d853d01121f54048c29b013201fe0288583034610e200dc7af00361f9c28c401b80de006c3de85770a7a1dd403f83d71386076c4e3407f818a51340378011123a476c3ba83d3033e078c1ad89d51302264433c88e506a200d40488097017e05a201ac0c5002212ec35680f701da160a00dc7af0fc65144008944d141a1d7c2bb87e303be1ebca2888d9138224743de88df11c21d8441487f3289a03fc08080c5002212ec2f98089020e00d4044857701421b4410886790ce60864287801b022e01fc09f83e50192014c236811f0135032600889a7110a398c6688c671d0239ac47b80c90f05041e00889d50ce6321c69582a306e203b41e24101802203d40e2857f0d2e03b428b40ff83d207ca07ec39f032903ee104814681ef037c00880a30d0d005e00b81b281e362fc08040eb82521532002c95d0009038e2b597a081bb04a414240cf825233e2066c12911a5032e051801081871b1cc6040bb80021182058c14d002102a603781bc8013002400840a7800210aa04bc0010e2d024e00080fa8123000436d408b81320042043c0a9002101ce953801080e3272c0a24065809a411a030c0010ca10176000857880a700042b4405180021592027c0010a8d010e000854080830004349402d85560042012c04d00fa1492005c0010015004616d80010226044400880ff01be041c0168121004a03f402081270ae6010c08a818102d206243209435003a02ec96a811d22ea03ac08f819100fa269c36880e300a6178c0f68cc318aa033409783fd1bc1010e00880ff004a03f4c45802d0c9e013a020c041002203fc01280fd3116024c05b802d0242037c0838001022206040b48189286a4b5402180c5052205cc0c886fd18d5010e00880ff004a073c07e4025804a0106016800e804b004407f80df020e18d4016811305b615c4020812700860094028807d00ba0814399874515ba479446d918105e2205c4e088190322485c5ae8cdc80bb014400880ff01be041c02081270002044491f809302ba02bc08e811f01d206d4a458a7526fe0cdc2de9425019e169c3aa4051802203fc06f81070c6a01040938025278a00b409080f101c602b45738a47000204440e4872b02390096016801101fe044c16d873b023a0144071802504ea22ac4c5889d0cda0062028c07d15d209a2021c041024e044c16d82e50086038c03e920d15d21f9c90685e70275010e1728041024e0004088801101fe48fc049815d01be041c31a80af00be00b4090802b09ee011402180f1015a2b7c5398a2d027a089c2079590808700b400880ff0162009408e4041802203fc91f809301be041c31a805f005a04843f987df0ade01040e082f7019e010c07183450239010e01f8571005a048400880ff01be041c03e83b701e2043c05c811d045a269c68e8a7931fd01062b7802d02421f7c3f98135002203fc06f81070b1a0004088837b2612024427b81b514a2038c58581630652029c05c806b0a7a21ccbe78186805b004407f80df020e0004088811305b601bc093802d022a48fc04980430ade01040bb80fc808315c4094816903121904028823908ae007405f850f0d0a1fa4043402d8002044400880ff01be041c01680fd02c20104049827b0239010e049806f024e054417b80ce8083004407f8575321e063a016c01101fe04a400ac0b702fd004600881e9005206fa008c00f03d206fc00881070002044401c80150b7a04cca5f80fc802b00040f4812b002a038c6e695c5289a0044016812100821f040874041824e041c0008111023607a4035805d10ee1b6407881e518b100b6a2680110002044408d811305b604a4016806b139601042a6803b03cd010603589cb025207a467c964900760752016c0152b8a37343e0853e802b3734a2681270022041c2b8864f0002044408d81e900fa04dc01d80f1023a04ac36980410242018406781c901aa079c0218bfb1802272c50e8a07002a17045fb8c052eb2300c24980fd005a2e4a030c0010222046c2b88011020e5134093807d026e07a409580410242044c16d93c90e6e47942354041906a02e408789cb0641004603080651b9a1c64ae28527289a049c23c81210002044400880fd015e15c40ef808b023607a4913923d0352031416683090096020c06780e3008208f4baa80f70392297c0c887c523fa1bdc08e812b319a26c2032c11305b6))) (q (ReplayFast.packedGroup 6 0x2c00a8009139604b420e8583000a0fa408586ad162a2ea45d580e28017000c00a8009014e024c045805102da1a1c05b841d0296002a00bc0150116006c037830f018a0c2c00c40158006002491e80148013000c00b8009002b022c2234009802a01bc000801700120c3c18580c5011600664b48011097601442c186ad06e61b2c44289a704ee27d45668b9a802b000c00b8001003204a400e81b1002a06ca00ec01908ca001600281668033005c00c808b000d00664e5810b00e6000400b800900220064238847d0c42022cb3a85831a621ab200cc0031396042c0398011000203140d9899f0976386c04582170466160a00bc00302aa0b9400889cb289a0c24033830d031e03144cf8073021612ec00b80df3116034400c809d17c22f7c70d821701f639c407486cb010e17b413c852c8033000ca26899f018a00042d480bb072e040c6f740178006004406284bb289a272c4cf81eb01460274289400b82b602dc2ae80808013000c06f8016800f000c22389650d45001601181cc8007001c0df923d0012001c01c8571000601f40268193000a03a4164804a8007064c0aa800700723224bc480c50ae2004400181ef00d2002c0444003af12001c2b8801903be000c00e80890d1e190c075401d8326055401c8c89018a0044005c0a30016010c42d8ad501a60dfc05780450a62080a001d7890006001c2b880010256004406a97a30a7e00ecae2866d00d20224087800b180100660038003007232240009789072e031409580110fda0224004801901aa043c051801e803300e416882cd02ea01242af80850016004433780190b9a028c77d863d26ed00660c995c51b9a1f043e287c9006e26c414486f7028d002601c857100d9001e003923f007e071c01592ed0012027c003803f0056007400c857101be036428794ff2432009496a80e48013001c01f802b25da48fc0e393c90ae2002406c850f00fa1cdc0104009805648fc00e81c70032001c2b880090cda158c03b8189034219d42e6803f25da000406f80030456039c013802d0182088c1e6965901e6272c03580b90e721f3c02340098b9a001c01f802b25da48fc00e8089038e000c06f8009003200042b88011005e1bf43338673021659d42b1806b00fa01dc1158027005a086c357809100a900be015923f038e006400385cd007e4bb4000822b004e00b401780c1021a0872017c0b7043900b61158105027e03041fe840703020b2c9a0402ba47e071c00c8007007e15c4026804900f601e406c81970b9a027c09f95630c7e199c33693f3043a488c3d0401da47e001c015804d032e0072015c007007e48fc976802b003b071c00e402b800e00fc976923f02a200649e4857101be000c0b7894903a200ec03589cb049a00ac96a97c5004e037428782591b5a022c377402b82de04a4012806510be00868f295628033012c2b8923f000e004406f80d92d5600840cb81c7003a006401f811f0006002404c858300fe10e414d802d00ae0d4c2f1829d1b82308c6dc87c10f410086044868f0c860076067853f0359001e008923f000e03e200cc09900a1001e91f8011007a006400380030ae248fc00880df0132160c03f807d030e05c4074805b02b2579c0a986710a0e1ab431a87ab006601aa00cc007000648fc00880df0132160c1b982a300fe013403e853d02b219c431a81670d5a00cc05c4007800648fc0ff40058106070c16681de80075134045806f0112000c00280071156196403786ad10e6006400dc0df037d006621c80110b0601fc1c690f106a6154c2574007800a000c0318198800b0a740168005000601bc0008125011206fc2bb804b00b603a40b7807d009a037c37e80ab01b6001c17898e9284a03f410380d50061001e001806f011a096c28085b8800b0a7421c8533005a011400880050146000c03785770002049414a86ad00a21a1c4c58021015a1d4c06f86fd2dd61c6457386710f36074c52380c501e20dcc06a805902be0e7408c86d4800b00ac02840039a12032c001944d016a062c2bf4003818a0004a2680030d12001c2bb80190fb6048c793873b0e8a1ccc00d846f090e0a740308fb70dfa05cc1ce8473242e07ec33a8004803700042bb800700321f6c09187330e8a1cec79380c500de000c344801b003a007c37e92170f0a001446b876d00fa081200ec7db0aee001c091873b01a9006e1e783df01c205f200cc0070aee048c001801d00020064062806f0d12001c3a484ff0e8a1ccc793802f0dfa001400d8089123a11bc32698a303e900be06a801e800b01bc00885770dfa022400d80710976014c002839d008200d403040059bba37446f68def005e086430c800480a701c418e8fb7006b47944928b5d1c3100be6e883a31be1007e00f8010803b0064062806f0022597400e874924b2485c37e801f890e010c34b837f11020a94688401d800e15dc0914019800e15dc0634003800e15dc0638003000e15dc008944d018a028404586590d6a0a5402886872dd619c4057815f105e048c1b98719050616f40a440038d12001c2bb8001002201bca2680c5090e028414e806105da5bac23981730a3602bc417812301e23edc1ce80a108e61c64a26829d00c200bc23786bb00221a243a28733029247942de85cd03e2035c2f98443096e299c2f18a931bbe0d9c00140078032) (q (ReplayFast.packedGroup 3 0xc0078007011601ac00588a50196145a002c00701be02e400280750006037c22385830252012c0428439036a030c3504005b11604e4002800903ae050403a9797061a03341b5400b8006001c06f800f0152167c281804f0cb2160405281cb0809001e0018007001e00260d2802302cd001e004923d0116000c0058017001200444e582950d461ad4003888f002a03144cf80ef0976333c11580951952042c092818d0e86004a00ac011002e1a8c447800700160054047800905ca272c00c867100be18cc00d8075000a116c2338ca906ae325a00dc6a30022042c3568bab037e548c06f989a8033004400b86a3111e) (ReplayFast.packedGroup 1 0x196022c00280df0d0e48f4001800501be022c3438c61000206bc0069226800b000c0848007001202e401481bf0012004404c80048013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39791 : (runProg 6 (evenMask 217) (s39791,get4 s39791 0) p39791).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4069 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h4 h8 h68 h85 h98 h104 h108
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s39791 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2768,(R Z7017 u108 108),(R u1 Z5 1)⟩,⟨Z796,Z3294,Z796,Z796⟩,⟨(R u91 Z1425 91),Z4948,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2227,Z5709,Z2227,Z2227⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z2866,Z7229,(R (R Z348 u69 69) u72 72)⟩,⟨(R u27 Z945 27),Z3460,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1548,Z5085,Z1548,Z1548⟩,⟨Z2378,Z5859,Z2378,Z2378⟩⟩,⟨⟨(R u27 Z522 27),(R u121 Z2975 121),(R Z7467 u104 104),(R u27 Z522 27)⟩,⟨(R u85 Z1123 85),Z3706,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u98 Z1753 98),Z5325,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6322 u108 108),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨Z697,Z3192,(R Z7711 u104 104),Z697⟩,⟨(R Z1248 u72 72),Z3866,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u37 Z1960 37),Z5457,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2652,Z6920,Z2652,Z2652⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2794,Z7034,(R u65 Z25 65)⟩,⟨(R Z827 u72 72),Z3312,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1483,Z4966,Z1483,Z1483⟩,⟨Z2243,Z5751,Z2243,Z2243⟩⟩,⟨⟨(R u8 Z369 8),Z2887,(R Z7269 u104 104),(R u8 Z369 8)⟩,⟨(R u4 Z999 4),Z3538,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R u91 Z1580 91),Z5125,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2407,Z6043,Z2407,Z2407⟩⟩,⟨⟨(R u4 Z583 4),Z3052,(R Z7540 u104 104),(R u4 Z583 4)⟩,⟨Z1139,Z3750,Z1139,Z1139⟩,⟨(R Z1814 u97 97),Z5360,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2559,Z6486,Z2559,Z2559⟩⟩,⟨⟨Z713,Z3209,(R (R Z7798 u104 104) u108 108),Z713⟩,⟨Z1330,Z4107,Z1330,Z1330⟩,⟨(R u8 Z2021 8),Z5490,(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨Z2668,Z6941,Z2668,Z2668⟩⟩⟩,⟨⟨⟨Z88,Z2817,(R Z7111 u108 108),Z88⟩,⟨Z898,Z3353,Z898,Z898⟩,⟨Z1512,Z5017,Z1512,Z1512⟩,⟨(R u101 Z2311 101),Z5774,(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩,⟨⟨Z455,(R u57 Z2917 57),(R Z7345 u104 104),Z455⟩,⟨(R Z1038 u68 68),Z3596,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1626,Z5169,Z1626,Z1626⟩,⟨Z2433,Z6082,Z2433,Z2433⟩⟩,⟨⟨Z647,Z3105,(R (R Z7660 u104 104) u108 108),Z647⟩,⟨(R u85 Z1187 85),Z3794,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1873 37),Z5381,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2582,(R Z6618 u104 104),Z2582,Z2582⟩⟩,⟨⟨Z747,Z3258,(R Z7814 u104 104),Z747⟩,⟨(R u27 Z1371 27),Z4363,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2133,Z5562,Z2133,Z2133⟩,⟨Z2685,(R Z6974 u104 104),Z2685,Z2685⟩⟩⟩,⟨⟨⟨Z247,Z2847,(R Z7148 u104 104),Z247⟩,⟨Z922,Z3413,Z922,Z922⟩,⟨Z1532,Z5043,Z1532,Z1532⟩,⟨Z2353,Z5799,Z2353,Z2353⟩⟩,⟨⟨Z495,(R u121 Z2943 121),Z7428,Z495⟩,⟨(R u85 (R Z1093 u69 69) 85),Z3645,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1648,Z5213,Z1648,Z1648⟩,⟨Z2449,Z6154,Z2449,Z2449⟩⟩,⟨⟨Z678,Z3166,Z7677,Z678⟩,⟨Z1216,Z3828,Z1216,Z1216⟩,⟨(R u101 Z1901 101),Z5412,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2623,Z6897,Z2623,Z2623⟩⟩,⟨⟨Z770,Z3276,Z770,Z770⟩,⟨(R u91 Z1392 91),Z4715,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2172,Z5631,Z2172,Z2172⟩,⟨(R u101 Z2729 101),(R Z7001 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2774,(R Z7021 u108 108),(R u1 Z9 1)⟩,⟨Z806,Z3299,Z806,Z806⟩,⟨(R u91 Z1429 91),Z4953,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2231,Z5716,Z2231,Z2231⟩⟩,⟨⟨(R u8 (R u4 Z354 4) 8),Z2871,Z7233,(R u8 (R u4 Z354 4) 8)⟩,⟨(R u91 Z964 91),Z3469,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1552,Z5090,Z1552,Z1552⟩,⟨Z2382,Z5870,Z2382,Z2382⟩⟩,⟨⟨(R u91 Z546 91),(R u121 Z2979 121),Z7478,(R u91 Z546 91)⟩,⟨(R u85 Z1127 85),Z3719,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5342,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R (R Z2487 u104 104) u108 108),Z6358,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨Z701,Z3197,(R (R Z7769 u104 104) u108 108),Z701⟩,⟨(R Z1252 u72 72),Z3875,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u37 Z1970 37),Z5465,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2656,Z6926,Z2656,Z2656⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z2800,(R Z7045 u104 104),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z859 65),Z3316,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1500,Z4984,Z1500,Z1500⟩,⟨Z2249,Z5760,Z2249,Z2249⟩⟩,⟨⟨(R u8 Z373 8),Z2894,Z7295,(R u8 Z373 8)⟩,⟨(R u4 Z1005 4),Z3566,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u91 Z1590 91),Z5146,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2415,Z6056,Z2415,Z2415⟩⟩,⟨⟨(R Z612 u68 68),Z3073,(R Z7544 u104 104),(R Z612 u68 68)⟩,⟨Z1148,Z3756,Z1148,Z1148⟩,⟨Z1823,Z5364,Z1823,Z1823⟩,⟨(R Z2565 u34 34),(R Z6503 u104 104),(R Z2565 u34 34),(R Z2565 u34 34)⟩⟩,⟨⟨Z717,Z3220,(R (R Z7802 u104 104) u108 108),Z717⟩,⟨Z1347,Z4173,Z1347,Z1347⟩,⟨Z2032,Z5496,Z2032,Z2032⟩,⟨Z2673,Z6945,Z2673,Z2673⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2829,Z7117,(R u65 Z125 65)⟩,⟨Z905,Z3372,Z905,Z905⟩,⟨Z1516,Z5021,Z1516,Z1516⟩,⟨(R u101 Z2320 101),Z5779,(R u101 Z2320 101),(R u101 Z2320 101)⟩⟩,⟨⟨Z472,(R u121 Z2930 121),(R Z7371 u104 104),Z472⟩,⟨(R u85 Z1069 85),Z3602,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1630,Z5176,Z1630,Z1630⟩,⟨Z2437,Z6090,Z2437,Z2437⟩⟩,⟨⟨Z663,(R u57 Z3117 57),(R Z7664 u104 104),Z663⟩,⟨Z1193,Z3810,Z1193,Z1193⟩,⟨(R u37 Z1879 37),Z5387,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u98 Z2586 98),(R Z6626 u104 104),(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨Z753,Z3263,(R Z7818 u108 108),Z753⟩,⟨(R u91 Z1379 91),Z4563,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2142 u34 34),Z5591,(R Z2142 u34 34),(R Z2142 u34 34)⟩,⟨Z2689,Z6978,Z2689,Z2689⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z2854,(R Z7154 u108 108),(R (R Z294 u69 69) u72 72)⟩,⟨Z926,Z3420,Z926,Z926⟩,⟨Z1536,Z5055,Z1536,Z1536⟩,⟨Z2358,Z5822,Z2358,Z2358⟩⟩,⟨⟨Z499,(R u57 Z2947 57),Z7432,Z499⟩,⟨Z1107,Z3661,Z1107,Z1107⟩,⟨Z1652,Z5276,Z1652,Z1652⟩,⟨Z2453,Z6186,Z2453,Z2453⟩⟩,⟨⟨Z682,Z3174,(R Z7697 u104 104),Z682⟩,⟨(R u8 Z1221 8),Z3835,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u37 Z1909 37),Z5416,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2632,Z6902,Z2632,Z2632⟩⟩,⟨⟨Z777,Z3280,Z777,Z777⟩,⟨(R u27 Z1396 27),Z4917,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2181,Z5636,Z2181,Z2181⟩,⟨(R u101 Z2738 101),Z7005,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z2778,Z7025,(R u1 Z13 1)⟩,⟨Z813,Z3303,Z813,Z813⟩,⟨(R Z1468 u21 21),Z4957,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2235,Z5735,Z2235,Z2235⟩⟩,⟨⟨(R u8 (R u4 Z359 4) 8),Z2875,(R Z7240 u104 104),(R u8 (R u4 Z359 4) 8)⟩,⟨(R u91 Z973 91),Z3493,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u27 Z1559 27),Z5101,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2389,Z6029,Z2389,Z2389⟩⟩,⟨⟨(R u91 Z555 91),(R u57 (R u27 Z3003 27) 57),(R Z7504 u104 104),(R u91 Z555 91)⟩,⟨(R u85 Z1131 85),Z3729,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1765,Z5348,Z1765,Z1765⟩,⟨(R u121 Z2523 121),Z6458,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z705,Z3201,(R Z7773 u104 104),Z705⟩,⟨(R u57 (R u27 Z1267 27) 57),Z3881,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z1974 37),Z5470,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2660,Z6930,Z2660,Z2660⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2804,Z7070,(R u1 Z41 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z3323,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1504,Z4988,Z1504,Z1504⟩,⟨(R u37 Z2284 37),Z5765,(R u37 Z2284 37),(R u37 Z2284 37)⟩⟩,⟨⟨(R u1 Z415 1),Z2903,Z7334,(R u1 Z415 1)⟩,⟨Z1019,Z3572,Z1019,Z1019⟩,⟨(R u91 Z1597 91),Z5153,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2421,Z6068,Z2421,Z2421⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3077,Z7637,(R (R Z616 u68 68) u108 108)⟩,⟨(R u85 Z1176 85),Z3762,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u4 Z1827 4),Z5370,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2571,(R (R Z6602 u104 104) u108 108),Z2571,Z2571⟩⟩,⟨⟨Z722,Z3234,(R Z7806 u104 104),Z722⟩,⟨Z1354,Z4237,Z1354,Z1354⟩,⟨(R u121 Z2096 121),Z5505,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2677,(R Z6952 u108 108),Z2677,Z2677⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2834,Z7123,(R u65 Z130 65)⟩,⟨Z909,Z3378,Z909,Z909⟩,⟨Z1520,Z5032,Z1520,Z1520⟩,⟨Z2332,Z5784,Z2332,Z2332⟩⟩,⟨⟨Z481,(R u121 Z2934 121),(R Z7375 u104 104),Z481⟩,⟨(R u85 Z1075 85),Z3614,(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨Z1640,Z5189,Z1640,Z1640⟩,⟨Z2441,Z6100,Z2441,Z2441⟩⟩,⟨⟨(R Z669 u69 69),(R u121 Z3137 121),(R Z7668 u108 108),(R Z669 u69 69)⟩,⟨Z1206,Z3816,Z1206,Z1206⟩,⟨(R u37 Z1883 37),Z5399,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2595,Z6887,Z2595,Z2595⟩⟩,⟨⟨Z758,Z3268,Z758,Z758⟩,⟨(R u91 Z1383 91),Z4585,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u98 Z2152 98),Z5604,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨Z2693,Z6983,Z2693,Z2693⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z2858,(R Z7181 u108 108),(R Z298 u69 69)⟩,⟨Z930,Z3441,Z930,Z930⟩,⟨Z1540,Z5074,Z1540,Z1540⟩,⟨Z2366,Z5848,Z2366,Z2366⟩⟩,⟨⟨Z505,(R u57 Z2951 57),Z7441,Z505⟩,⟨Z1111,Z3668,Z1111,Z1111⟩,⟨Z1656,Z5315,Z1656,Z1656⟩,⟨Z2459,(R Z6264 u104 104),Z2459,Z2459⟩⟩,⟨⟨Z687,Z3179,Z7703,Z687⟩,⟨Z1231,Z3854,Z1231,Z1231⟩,⟨(R u101 (R u98 Z1936 98) 101),Z5433,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨Z2644,(R Z6909 u104 104),Z2644,Z2644⟩⟩,⟨⟨Z783,Z3284,Z783,Z783⟩,⟨(R u27 Z1400 27),Z4937,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2214,Z5649,Z2214,Z2214⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7009 u104 104) u108 108),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2786,Z7030,(R u1 Z18 1)⟩,⟨Z822,Z3308,Z822,Z822⟩,⟨(R u85 Z1475 85),Z4962,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2239,Z5747,Z2239,Z2239⟩⟩,⟨⟨(R u8 (R u4 Z365 4) 8),Z2879,(R (R Z7265 u104 104) u108 108),(R u8 (R u4 Z365 4) 8)⟩,⟨Z985,Z3512,Z985,Z985⟩,⟨(R u27 Z1566 27),Z5115,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2401,Z6038,Z2401,Z2401⟩⟩,⟨⟨Z565,(R u121 (R u91 Z3029 91) 121),(R Z7514 u104 104),Z565⟩,⟨Z1135,Z3745,Z1135,Z1135⟩,⟨Z1808,Z5352,Z1808,Z1808⟩,⟨Z2541,Z6470,Z2541,Z2541⟩⟩,⟨⟨Z709,Z3205,Z7789,Z709⟩,⟨(R u121 (R u91 Z1296 91) 121),Z3891,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z1998 101),Z5477,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2664,Z6937,Z2664,Z2664⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z2808,(R Z7087 u104 104),(R u98 (R u65 Z68 65) 98)⟩,⟨Z887,Z3339,Z887,Z887⟩,⟨Z1508,Z5013,Z1508,Z1508⟩,⟨Z2299,Z5770,Z2299,Z2299⟩⟩,⟨⟨(R u65 Z441 65),(R Z2910 u104 104),Z7338,(R u65 Z441 65)⟩,⟨Z1030,Z3589,Z1030,Z1030⟩,⟨Z1620,Z5158,Z1620,Z1620⟩,⟨Z2429,(R Z6072 u104 104),Z2429,Z2429⟩⟩,⟨⟨Z640,Z3100,(R Z7652 u104 104),Z640⟩,⟨Z1182,Z3780,Z1182,Z1182⟩,⟨(R u4 Z1837 4),Z5376,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2578,(R Z6610 u104 104),Z2578,Z2578⟩⟩,⟨⟨Z735,Z3246,(R Z7810 u104 104),Z735⟩,⟨Z1358,Z4271,Z1358,Z1358⟩,⟨(R u121 Z2109 121),Z5543,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2681,Z6956,Z2681,Z2681⟩⟩⟩,⟨⟨⟨(R u4 Z165 4),Z2840,Z7140,(R u4 Z165 4)⟩,⟨Z916,Z3385,Z916,Z916⟩,⟨Z1527,Z5038,Z1527,Z1527⟩,⟨Z2348,Z5788,Z2348,Z2348⟩⟩,⟨⟨Z485,(R u121 Z2939 121),Z7423,Z485⟩,⟨(R u85 Z1086 85),Z3619,(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨Z1644,Z5193,Z1644,Z1644⟩,⟨Z2445,Z6122,Z2445,Z2445⟩⟩,⟨⟨Z674,(R u121 Z3144 121),(R Z7672 u108 108),Z674⟩,⟨Z1210,Z3822,Z1210,Z1210⟩,⟨(R u101 Z1891 101),Z5404,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2615,(R Z6893 u104 104),Z2615,Z2615⟩⟩,⟨⟨Z764,Z3272,Z764,Z764⟩,⟨(R u91 Z1388 91),Z4659,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u98 Z2163 98),Z5615,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨Z2698,Z6988,Z2698,Z2698⟩⟩⟩,⟨⟨⟨Z343,Z2862,Z7203,Z343⟩,⟨Z934,Z3447,Z934,Z934⟩,⟨Z1544,Z5078,Z1544,Z1544⟩,⟨Z2371,Z5852,Z2371,Z2371⟩⟩,⟨⟨Z510,(R u57 Z2955 57),(R Z7463 u104 104),Z510⟩,⟨Z1115,Z3691,Z1115,Z1115⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5321,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2465,(R Z6317 u104 104),Z2465,Z2465⟩⟩,⟨⟨Z691,Z3183,(R Z7707 u104 104),Z691⟩,⟨Z1238,Z3861,Z1238,Z1238⟩,⟨(R u101 Z1940 101),Z5444,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2648,Z6913,Z2648,Z2648⟩⟩,⟨⟨Z789,Z3290,Z789,Z789⟩,⟨(R u91 Z1421 91),Z4942,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2221 u108 108),Z5671,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2764,(R Z7013 u104 104),Z2764,Z2764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2769,(R Z7018 u108 108),(R u1 Z6 1)⟩,⟨(R u8 Z797 8),Z3295,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u91 Z1426 91),Z4950,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2228,Z5710,Z2228,Z2228⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z2867,(R Z7230 u104 104),(R (R Z349 u69 69) u72 72)⟩,⟨(R u27 Z951 27),Z3462,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1549,Z5086,Z1549,Z1549⟩,⟨Z2379,Z5863,Z2379,Z2379⟩⟩,⟨⟨(R u27 Z531 27),(R u121 Z2976 121),(R Z7469 u108 108),(R u27 Z531 27)⟩,⟨(R u85 Z1124 85),Z3708,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u98 Z1754 98),Z5326,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R Z2484 u108 108),Z6326,(R Z2484 u108 108),(R Z2484 u108 108)⟩⟩,⟨⟨Z698,Z3193,(R Z7714 u108 108),Z698⟩,⟨Z1249,Z3868,Z1249,Z1249⟩,⟨(R u37 Z1961 37),Z5461,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2653,Z6923,Z2653,Z2653⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2795,Z7035,(R u65 Z26 65)⟩,⟨(R Z828 u72 72),Z3313,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u85 Z1487 85),Z4971,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2245,Z5752,Z2245,Z2245⟩⟩,⟨⟨(R u8 (R u4 Z370 4) 8),Z2889,(R Z7270 u104 104),(R u8 (R u4 Z370 4) 8)⟩,⟨(R u4 Z1001 4),Z3546,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨(R u91 Z1584 91),Z5127,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2409,Z6044,Z2409,Z2409⟩⟩,⟨⟨Z588,Z3066,(R Z7541 u104 104),Z588⟩,⟨Z1140,Z3752,Z1140,Z1140⟩,⟨(R Z1815 u97 97),Z5361,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2562 u34 34),Z6500,(R Z2562 u34 34),(R Z2562 u34 34)⟩⟩,⟨⟨Z714,Z3210,(R (R Z7799 u104 104) u108 108),Z714⟩,⟨Z1331,Z4139,Z1331,Z1331⟩,⟨(R u8 Z2027 8),Z5491,(R u8 Z2027 8),(R u8 Z2027 8)⟩,⟨Z2670,Z6942,Z2670,Z2670⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z2823,Z7112,(R u4 (R u1 Z89 1) 4)⟩,⟨Z901,Z3355,Z901,Z901⟩,⟨Z1513,Z5018,Z1513,Z1513⟩,⟨(R u101 Z2313 101),Z5775,(R u101 Z2313 101),(R u101 Z2313 101)⟩⟩,⟨⟨Z459,(R u57 Z2918 57),Z7350,Z459⟩,⟨(R Z1039 u68 68),Z3598,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1627,Z5171,Z1627,Z1627⟩,⟨Z2434,Z6084,Z2434,Z2434⟩⟩,⟨⟨Z654,(R u57 Z3106 57),(R Z7661 u104 104),Z654⟩,⟨(R u85 Z1188 85),Z3795,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1874 37),Z5382,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨(R u98 Z2583 98),(R Z6620 u104 104),(R u98 Z2583 98),(R u98 Z2583 98)⟩⟩,⟨⟨Z749,Z3259,(R Z7815 u104 104),Z749⟩,⟨(R u27 Z1372 27),Z4463,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2139 u34 34),Z5569,(R Z2139 u34 34),(R Z2139 u34 34)⟩,⟨Z2686,(R Z6975 u108 108),Z2686,Z2686⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z2850,(R Z7149 u104 104),(R u8 Z261 8)⟩,⟨Z923,Z3415,Z923,Z923⟩,⟨Z1533,Z5051,Z1533,Z1533⟩,⟨Z2354,Z5813,Z2354,Z2354⟩⟩,⟨⟨Z496,(R u121 Z2944 121),Z7429,Z496⟩,⟨(R u85 (R Z1094 u69 69) 85),Z3647,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1649,Z5215,Z1649,Z1649⟩,⟨Z2450,Z6158,Z2450,Z2450⟩⟩,⟨⟨Z679,Z3169,Z7682,Z679⟩,⟨(R u8 Z1218 8),Z3829,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z5413,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,⟨Z2626,Z6898,Z2626,Z2626⟩⟩,⟨⟨Z771,Z3277,Z771,Z771⟩,⟨(R u91 Z1393 91),Z4908,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2175,Z5632,Z2175,Z2175⟩,⟨(R u101 Z2732 101),(R Z7002 u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2775,Z7022,(R u1 Z10 1)⟩,⟨Z807,Z3300,Z807,Z807⟩,⟨(R u91 Z1430 91),Z4954,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2232,Z5725,Z2232,Z2232⟩⟩,⟨⟨(R u8 Z355 8),Z2872,Z7235,(R u8 Z355 8)⟩,⟨(R u91 Z967 91),Z3488,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1553,Z5091,Z1553,Z1553⟩,⟨Z2385,Z5871,Z2385,Z2385⟩⟩,⟨⟨(R u91 Z548 91),(R u121 Z2980 121),Z7482,(R u91 Z548 91)⟩,⟨(R u85 Z1128 85),Z3725,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5345,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u57 Z2490 57),(R Z6370 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z702,Z3198,(R Z7770 u104 104),Z702⟩,⟨(R Z1253 u72 72),Z3876,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u37 Z1971 37),Z5467,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2657,Z6927,Z2657,Z2657⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z2801,Z7053,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u85 (R u65 Z862 65) 85),Z3317,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1501,Z4985,Z1501,Z1501⟩,⟨Z2276,Z5761,Z2276,Z2276⟩⟩,⟨⟨Z406,Z2896,(R Z7299 u104 104),Z406⟩,⟨(R u4 Z1008 4),Z3568,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨(R u91 Z1591 91),Z5147,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2416,Z6065,Z2416,Z2416⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3074,(R Z7545 u104 104),(R (R Z613 u68 68) u108 108)⟩,⟨(R Z1169 u21 21),Z3757,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1824,Z5365,Z1824,Z1824⟩,⟨(R Z2567 u34 34),(R Z6504 u104 104),(R Z2567 u34 34),(R Z2567 u34 34)⟩⟩,⟨⟨Z718,Z3225,(R Z7803 u104 104),Z718⟩,⟨Z1349,Z4175,Z1349,Z1349⟩,⟨(R u57 Z2067 57),Z5499,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2674,Z6947,Z2674,Z2674⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2830,Z7119,(R u65 Z126 65)⟩,⟨Z906,Z3373,Z906,Z906⟩,⟨Z1517,Z5022,Z1517,Z1517⟩,⟨(R u101 Z2322 101),Z5780,(R u101 Z2322 101),(R u101 Z2322 101)⟩⟩,⟨⟨Z475,(R u121 Z2931 121),(R Z7372 u104 104),Z475⟩,⟨(R u85 Z1070 85),Z3603,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1631,Z5177,Z1631,Z1631⟩,⟨Z2438,Z6092,Z2438,Z2438⟩⟩,⟨⟨(R Z665 u69 69),(R u57 Z3118 57),(R Z7665 u104 104),(R Z665 u69 69)⟩,⟨Z1194,Z3811,Z1194,Z1194⟩,⟨(R u37 Z1880 37),Z5389,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u98 Z2587 98),Z6884,(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨Z754,Z3264,(R Z7822 u108 108),Z754⟩,⟨(R u91 Z1380 91),Z4573,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2143 u34 34),Z5596,(R Z2143 u34 34),(R Z2143 u34 34)⟩,⟨Z2690,Z6979,Z2690,Z2690⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z2855,Z7162,(R (R Z295 u69 69) u72 72)⟩,⟨Z927,Z3433,Z927,Z927⟩,⟨Z1537,Z5065,Z1537,Z1537⟩,⟨Z2361,Z5834,Z2361,Z2361⟩⟩,⟨⟨Z500,(R u57 Z2948 57),Z7433,Z500⟩,⟨Z1108,Z3663,Z1108,Z1108⟩,⟨Z1653,Z5294,Z1653,Z1653⟩,⟨Z2454,(R Z6202 u104 104),Z2454,Z2454⟩⟩,⟨⟨Z683,Z3175,Z7699,Z683⟩,⟨Z1223,Z3837,Z1223,Z1223⟩,⟨(R u37 Z1913 37),Z5417,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2639,Z6903,Z2639,Z2639⟩⟩,⟨⟨Z778,Z3281,Z778,Z778⟩,⟨(R u27 Z1397 27),Z4919,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2188,Z5637,Z2188,Z2188⟩,⟨(R u101 Z2740 101),Z7006,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2779,Z7027,(R u1 Z15 1)⟩,⟨Z815,Z3304,Z815,Z815⟩,⟨(R Z1469 u21 21),Z4958,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2236,Z5736,Z2236,Z2236⟩⟩,⟨⟨(R u8 (R u4 Z360 4) 8),Z2876,Z7244,(R u8 (R u4 Z360 4) 8)⟩,⟨(R u91 Z977 91),Z3495,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u27 Z1560 27),Z5104,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2390,Z6030,Z2390,Z2390⟩⟩,⟨⟨(R u91 Z557 91),(R u57 (R u27 Z3012 27) 57),Z7506,(R u91 Z557 91)⟩,⟨Z1132,Z3739,Z1132,Z1132⟩,⟨Z1786,Z5349,Z1786,Z1786⟩,⟨(R u121 Z2525 121),(R Z6462 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z706,Z3202,(R Z7774 u104 104),Z706⟩,⟨(R u121 (R u91 Z1284 91) 121),Z3882,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z1995 101),Z5472,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2661,Z6932,Z2661,Z2661⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2805,Z7073,(R u1 Z43 1)⟩,⟨Z883,Z3326,Z883,Z883⟩,⟨Z1505,Z4990,Z1505,Z1505⟩,⟨(R u37 Z2285 37),Z5766,(R u37 Z2285 37),(R u37 Z2285 37)⟩⟩,⟨⟨(R u1 Z424 1),(R Z2906 u104 104),(R Z7335 u104 104),(R u1 Z424 1)⟩,⟨Z1022,Z3574,Z1022,Z1022⟩,⟨(R u91 Z1598 91),Z5154,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2424,(R Z6069 u104 104),Z2424,Z2424⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3089,Z7638,(R (R Z617 u68 68) u108 108)⟩,⟨(R u85 Z1177 85),Z3763,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u4 Z1828 4),Z5371,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u98 Z2573 98),(R (R Z6604 u104 104) u108 108),(R u98 Z2573 98),(R u98 Z2573 98)⟩⟩,⟨⟨Z723,Z3239,(R Z7807 u104 104),Z723⟩,⟨Z1355,Z4261,Z1355,Z1355⟩,⟨(R u121 Z2100 121),Z5506,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2678,Z6953,Z2678,Z2678⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z2836,Z7125,(R Z139 u68 68)⟩,⟨Z911,Z3380,Z911,Z911⟩,⟨Z1524,Z5033,Z1524,Z1524⟩,⟨Z2341,Z5785,Z2341,Z2341⟩⟩,⟨⟨Z482,(R u121 Z2935 121),(R Z7376 u104 104),Z482⟩,⟨(R u85 Z1077 85),Z3615,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1641,Z5190,Z1641,Z1641⟩,⟨Z2442,Z6102,Z2442,Z2442⟩⟩,⟨⟨(R Z670 u69 69),(R u121 Z3138 121),(R Z7669 u108 108),(R Z670 u69 69)⟩,⟨(R u8 Z1207 8),Z3817,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u37 Z1885 37),Z5400,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2600,Z6889,Z2600,Z2600⟩⟩,⟨⟨Z759,Z3269,Z759,Z759⟩,⟨(R u91 Z1384 91),Z4587,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u98 Z2160 98),Z5606,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2694,(R Z6984 u104 104),Z2694,Z2694⟩⟩⟩,⟨⟨⟨Z300,Z2859,Z7190,Z300⟩,⟨Z931,Z3443,Z931,Z931⟩,⟨Z1541,Z5075,Z1541,Z1541⟩,⟨Z2367,Z5849,Z2367,Z2367⟩⟩,⟨⟨Z506,(R u57 Z2952 57),(R Z7453 u104 104),Z506⟩,⟨Z1112,Z3670,Z1112,Z1112⟩,⟨Z1657,Z5316,Z1657,Z1657⟩,⟨Z2460,Z6294,Z2460,Z2460⟩⟩,⟨⟨Z688,Z3180,Z7704,Z688⟩,⟨Z1232,Z3858,Z1232,Z1232⟩,⟨(R u101 (R u98 Z1937 98) 101),Z5436,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,⟨Z2645,(R Z6910 u108 108),Z2645,Z2645⟩⟩,⟨⟨Z784,Z3285,Z784,Z784⟩,⟨(R u27 Z1401 27),Z4939,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2217 u108 108),Z5656,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2753,(R Z7010 u104 104),Z2753,Z2753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2788,Z7031,(R u65 Z19 65)⟩,⟨(R Z824 u72 72),Z3309,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1476,Z4963,Z1476,Z1476⟩,⟨Z2240,Z5748,Z2240,Z2240⟩⟩,⟨⟨(R u8 (R u4 Z366 4) 8),Z2884,(R Z7266 u104 104),(R u8 (R u4 Z366 4) 8)⟩,⟨Z989,Z3515,Z989,Z989⟩,⟨(R u27 Z1570 27),Z5116,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2403,Z6040,Z2403,Z2403⟩⟩,⟨⟨(R u4 Z576 4),(R u121 (R u91 Z3038 91) 121),Z7519,(R u4 Z576 4)⟩,⟨Z1136,Z3746,Z1136,Z1136⟩,⟨Z1811,Z5353,Z1811,Z1811⟩,⟨Z2548,Z6474,Z2548,Z2548⟩⟩,⟨⟨Z710,Z3206,Z7794,Z710⟩,⟨Z1307,Z3892,Z1307,Z1307⟩,⟨(R u101 Z1999 101),Z5478,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2665,(R Z6938 u104 104),Z2665,Z2665⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2811,Z7107,(R u65 Z69 65)⟩,⟨Z888,Z3341,Z888,Z888⟩,⟨Z1509,Z5014,Z1509,Z1509⟩,⟨(R u101 Z2304 101),Z5771,(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩,⟨⟨(R u65 Z443 65),(R Z2911 u104 104),Z7340,(R u65 Z443 65)⟩,⟨Z1033,Z3591,Z1033,Z1033⟩,⟨Z1621,Z5161,Z1621,Z1621⟩,⟨Z2430,(R Z6074 u108 108),Z2430,Z2430⟩⟩,⟨⟨Z642,(R Z3101 u108 108),(R Z7653 u108 108),Z642⟩,⟨Z1183,Z3784,Z1183,Z1183⟩,⟨(R u4 Z1838 4),Z5377,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u98 Z2579 98),(R Z6612 u104 104),(R u98 Z2579 98),(R u98 Z2579 98)⟩⟩,⟨⟨Z738,Z3247,(R Z7811 u104 104),Z738⟩,⟨(R u27 Z1363 27),Z4279,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2112 u97 97),Z5544,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2682,Z6957,Z2682,Z2682⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z2841,(R (R Z7145 u104 104) u108 108),(R u37 (R u1 Z201 1) 37)⟩,⟨Z918,Z3388,Z918,Z918⟩,⟨Z1528,Z5039,Z1528,Z1528⟩,⟨Z2350,Z5789,Z2350,Z2350⟩⟩,⟨⟨Z486,(R u121 Z2940 121),Z7425,Z486⟩,⟨(R u85 (R Z1089 u69 69) 85),Z3620,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1645,Z5196,Z1645,Z1645⟩,⟨Z2446,Z6126,Z2446,Z2446⟩⟩,⟨⟨Z675,(R u121 Z3150 121),Z7673,Z675⟩,⟨(R u8 Z1211 8),Z3823,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u101 Z1892 101),Z5405,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2616,(R Z6894 u108 108),Z2616,Z2616⟩⟩,⟨⟨Z765,Z3273,Z765,Z765⟩,⟨(R u91 Z1389 91),Z4671,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2166 u108 108),Z5616,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2699,Z6989,Z2699,Z2699⟩⟩⟩,⟨⟨⟨Z345,Z2863,(R Z7207 u104 104),Z345⟩,⟨Z935,Z3449,Z935,Z935⟩,⟨Z1545,Z5081,Z1545,Z1545⟩,⟨Z2374,Z5853,Z2374,Z2374⟩⟩,⟨⟨Z511,(R u57 Z2956 57),(R Z7464 u104 104),Z511⟩,⟨(R Z1116 u21 21),Z3692,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5322,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2471,(R Z6318 u104 104),Z2471,Z2471⟩⟩,⟨⟨Z692,Z3184,(R Z7708 u104 104),Z692⟩,⟨Z1240,Z3862,Z1240,Z1240⟩,⟨(R u101 Z1941 101),Z5447,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2649,Z6914,Z2649,Z2649⟩⟩,⟨⟨(R u8 Z791 8),Z3291,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u91 Z1422 91),Z4943,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2222,Z5689,Z2222,Z2222⟩,⟨Z2765,(R Z7014 u104 104),Z2765,Z2765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2771,(R Z7019 u108 108),(R u1 Z7 1)⟩,⟨Z800,Z3297,Z800,Z800⟩,⟨(R u91 Z1427 91),Z4951,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2229,Z5712,Z2229,Z2229⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z2868,(R Z7231 u108 108),(R (R Z350 u69 69) u72 72)⟩,⟨(R u27 Z954 27),Z3463,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1550,Z5087,Z1550,Z1550⟩,⟨Z2380,Z5864,Z2380,Z2380⟩⟩,⟨⟨(R u91 Z541 91),(R u121 Z2977 121),(R Z7473 u108 108),(R u91 Z541 91)⟩,⟨(R u85 Z1125 85),Z3713,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u98 Z1758 98),Z5340,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R Z2485 u104 104),Z6330,(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨Z699,Z3194,(R Z7715 u108 108),Z699⟩,⟨(R Z1250 u72 72),Z3873,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u37 Z1962 37),Z5462,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2654,(R Z6924 u104 104),Z2654,Z2654⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2796,Z7036,(R u65 Z31 65)⟩,⟨(R Z829 u72 72),Z3314,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u85 Z1493 85),Z4980,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2247,Z5754,Z2247,Z2247⟩⟩,⟨⟨(R u8 (R u4 Z371 4) 8),Z2890,(R Z7271 u104 104),(R u8 (R u4 Z371 4) 8)⟩,⟨Z1002,Z3563,Z1002,Z1002⟩,⟨(R u91 Z1585 91),Z5139,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2411,Z6046,Z2411,Z2411⟩⟩,⟨⟨Z592,Z3069,(R Z7542 u104 104),Z592⟩,⟨Z1141,Z3753,Z1141,Z1141⟩,⟨(R Z1817 u97 97),Z5362,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2563,(R Z6501 u104 104),Z2563,Z2563⟩⟩,⟨⟨Z715,Z3211,(R (R Z7800 u104 104) u108 108),Z715⟩,⟨Z1332,Z4155,Z1332,Z1332⟩,⟨(R u8 Z2030 8),Z5493,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2671,Z6943,Z2671,Z2671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z2824,Z7113,(R u4 (R u1 Z92 1) 4)⟩,⟨Z903,Z3357,Z903,Z903⟩,⟨Z1514,Z5019,Z1514,Z1514⟩,⟨(R u101 Z2316 101),Z5776,(R u101 Z2316 101),(R u101 Z2316 101)⟩⟩,⟨⟨Z462,(R u57 Z2924 57),(R Z7362 u104 104),Z462⟩,⟨(R Z1040 u68 68),Z3599,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1628,Z5174,Z1628,Z1628⟩,⟨Z2435,Z6086,Z2435,Z2435⟩⟩,⟨⟨Z656,(R u57 Z3111 57),(R Z7662 u104 104),Z656⟩,⟨(R u85 Z1189 85),Z3797,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1875 37),Z5383,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u98 Z2584 98),(R Z6622 u104 104),(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨Z751,Z3260,(R Z7816 u104 104),Z751⟩,⟨(R u27 Z1377 27),Z4515,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2140,Z5582,Z2140,Z2140⟩,⟨Z2687,Z6976,Z2687,Z2687⟩⟩⟩,⟨⟨⟨Z272,Z2852,(R Z7150 u104 104),Z272⟩,⟨Z924,Z3417,Z924,Z924⟩,⟨Z1534,Z5052,Z1534,Z1534⟩,⟨Z2355,Z5819,Z2355,Z2355⟩⟩,⟨⟨Z497,(R u121 Z2945 121),Z7430,Z497⟩,⟨Z1095,Z3649,Z1095,Z1095⟩,⟨Z1650,Z5219,Z1650,Z1650⟩,⟨Z2451,Z6162,Z2451,Z2451⟩⟩,⟨⟨Z680,Z3172,Z7683,Z680⟩,⟨Z1219,Z3830,Z1219,Z1219⟩,⟨(R u37 Z1907 37),Z5414,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2627,Z6899,Z2627,Z2627⟩⟩,⟨⟨Z773,Z3278,Z773,Z773⟩,⟨Z1394,Z4910,Z1394,Z1394⟩,⟨Z2177,Z5634,Z2177,Z2177⟩,⟨(R u101 Z2734 101),Z7003,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2776,Z7023,(R u1 Z11 1)⟩,⟨Z809,Z3301,Z809,Z809⟩,⟨Z1446,Z4955,Z1446,Z1446⟩,⟨Z2233,Z5729,Z2233,Z2233⟩⟩,⟨⟨(R u8 Z356 8),Z2873,Z7236,(R u8 Z356 8)⟩,⟨(R u91 Z970 91),Z3489,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u27 Z1554 27),Z5092,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2386,Z5872,Z2386,Z2386⟩⟩,⟨⟨(R u91 Z550 91),(R u121 Z2981 121),Z7484,(R u91 Z550 91)⟩,⟨(R u85 Z1129 85),Z3726,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5346,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u121 Z2516 121),Z6390,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z703,Z3199,(R Z7771 u104 104),Z703⟩,⟨Z1254,Z3879,Z1254,Z1254⟩,⟨(R u37 Z1972 37),Z5468,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2658,Z6928,Z2658,Z2658⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z2802,Z7056,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z866 65),Z3319,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1502,Z4986,Z1502,Z1502⟩,⟨(R u37 Z2278 37),Z5763,(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩,⟨⟨(R u1 Z408 1),Z2898,(R Z7312 u104 104),(R u1 Z408 1)⟩,⟨Z1011,Z3569,Z1011,Z1011⟩,⟨(R u91 Z1592 91),Z5148,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2418,Z6066,Z2418,Z2418⟩⟩,⟨⟨(R Z614 u108 108),Z3075,(R Z7635 u104 104),(R Z614 u108 108)⟩,⟨Z1173,Z3758,Z1173,Z1173⟩,⟨(R u4 Z1825 4),Z5366,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2568,(R Z6570 u104 104),Z2568,Z2568⟩⟩,⟨⟨Z719,Z3231,(R Z7804 u104 104),Z719⟩,⟨Z1350,Z4179,Z1350,Z1350⟩,⟨Z2086,Z5503,Z2086,Z2086⟩,⟨Z2675,Z6950,Z2675,Z2675⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2831,(R Z7120 u104 104),(R u65 Z127 65)⟩,⟨Z907,Z3375,Z907,Z907⟩,⟨Z1518,Z5026,Z1518,Z1518⟩,⟨Z2325,Z5782,Z2325,Z2325⟩⟩,⟨⟨Z478,(R u121 Z2932 121),(R Z7373 u104 104),Z478⟩,⟨(R u85 Z1072 85),Z3604,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1632,Z5187,Z1632,Z1632⟩,⟨Z2439,Z6094,Z2439,Z2439⟩⟩,⟨⟨(R Z666 u69 69),(R u121 Z3132 121),(R Z7666 u104 104),(R Z666 u69 69)⟩,⟨Z1199,Z3813,Z1199,Z1199⟩,⟨(R u37 Z1881 37),Z5390,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2589,Z6885,Z2589,Z2589⟩⟩,⟨⟨Z755,Z3265,(R Z7826 u108 108),Z755⟩,⟨(R u91 Z1381 91),Z4575,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u98 Z2148 98),Z5599,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2691,Z6980,Z2691,Z2691⟩⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z2856,Z7165,(R (R Z296 u69 69) u72 72)⟩,⟨Z928,Z3434,Z928,Z928⟩,⟨Z1538,Z5066,Z1538,Z1538⟩,⟨Z2362,Z5840,Z2362,Z2362⟩⟩,⟨⟨Z501,(R u57 Z2949 57),Z7435,Z501⟩,⟨Z1109,Z3665,Z1109,Z1109⟩,⟨Z1654,Z5309,Z1654,Z1654⟩,⟨Z2455,Z6246,Z2455,Z2455⟩⟩,⟨⟨Z684,Z3176,Z7700,Z684⟩,⟨Z1228,Z3840,Z1228,Z1228⟩,⟨(R u37 Z1914 37),Z5431,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2641,Z6905,Z2641,Z2641⟩⟩,⟨⟨(R u8 Z779 8),Z3282,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u27 Z1398 27),Z4921,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2193,Z5647,Z2193,Z2193⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7007,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2780,Z7028,(R u1 Z16 1)⟩,⟨Z816,Z3305,Z816,Z816⟩,⟨Z1470,Z4959,Z1470,Z1470⟩,⟨Z2237,Z5737,Z2237,Z2237⟩⟩,⟨⟨(R u8 Z363 8),Z2877,Z7245,(R u8 Z363 8)⟩,⟨(R u91 Z979 91),Z3496,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u27 Z1564 27),Z5111,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2391,Z6031,Z2391,Z2391⟩⟩,⟨⟨(R u91 Z558 91),(R u57 (R u27 Z3014 27) 57),Z7508,(R u91 Z558 91)⟩,⟨Z1133,Z3742,Z1133,Z1133⟩,⟨Z1787,Z5350,Z1787,Z1787⟩,⟨(R u121 Z2529 121),(R Z6464 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z707,Z3203,(R Z7775 u104 104),Z707⟩,⟨(R u121 (R u91 Z1293 91) 121),Z3886,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z1996 101),Z5473,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2662,Z6934,Z2662,Z2662⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2806,(R Z7074 u104 104),(R u65 Z66 65)⟩,⟨Z884,Z3327,Z884,Z884⟩,⟨Z1506,Z5003,Z1506,Z1506⟩,⟨(R u37 Z2291 37),Z5767,(R u37 Z2291 37),(R u37 Z2291 37)⟩⟩,⟨⟨(R u65 Z434 65),(R Z2908 u104 104),(R Z7336 u108 108),(R u65 Z434 65)⟩,⟨Z1026,Z3575,Z1026,Z1026⟩,⟨Z1606,Z5155,Z1606,Z1606⟩,⟨Z2427,(R Z6070 u104 104),Z2427,Z2427⟩⟩,⟨⟨Z618,Z3096,Z7640,Z618⟩,⟨(R u85 Z1178 85),Z3764,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1835,Z5372,Z1835,Z1835⟩,⟨Z2574,(R Z6606 u104 104),Z2574,Z2574⟩⟩,⟨⟨Z724,Z3240,(R Z7808 u104 104),Z724⟩,⟨Z1356,Z4263,Z1356,Z1356⟩,⟨(R u121 Z2102 121),Z5507,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2679,Z6954,Z2679,Z2679⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z2837,Z7127,(R u8 (R u4 Z158 4) 8)⟩,⟨Z913,Z3382,Z913,Z913⟩,⟨Z1525,Z5035,Z1525,Z1525⟩,⟨Z2342,Z5786,Z2342,Z2342⟩⟩,⟨⟨Z483,(R u121 Z2937 121),Z7399,Z483⟩,⟨(R u85 Z1079 85),Z3616,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1642,Z5191,Z1642,Z1642⟩,⟨Z2443,Z6110,Z2443,Z2443⟩⟩,⟨⟨Z671,(R u121 Z3142 121),(R Z7670 u108 108),Z671⟩,⟨Z1208,Z3818,Z1208,Z1208⟩,⟨(R u37 Z1888 37),Z5401,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2601,Z6890,Z2601,Z2601⟩⟩,⟨⟨Z760,Z3270,Z760,Z760⟩,⟨(R u91 Z1385 91),Z4633,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u98 Z2161 98),Z5612,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨Z2695,(R Z6985 u108 108),Z2695,Z2695⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z2860,(R Z7194 u104 104),(R u8 Z308 8)⟩,⟨Z932,Z3445,Z932,Z932⟩,⟨Z1542,Z5076,Z1542,Z1542⟩,⟨Z2368,Z5850,Z2368,Z2368⟩⟩,⟨⟨Z507,(R u57 Z2953 57),(R (R Z7461 u104 104) u108 108),Z507⟩,⟨Z1113,Z3689,Z1113,Z1113⟩,⟨Z1658,Z5317,Z1658,Z1658⟩,⟨Z2461,Z6302,Z2461,Z2461⟩⟩,⟨⟨Z689,Z3181,(R (R Z7705 u104 104) u108 108),Z689⟩,⟨Z1234,Z3859,Z1234,Z1234⟩,⟨(R u101 (R u98 Z1938 98) 101),Z5441,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,⟨Z2646,Z6911,Z2646,Z2646⟩⟩,⟨⟨(R u8 Z785 8),Z3288,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u27 Z1403 27),Z4940,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2219 u108 108),Z5661,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2754,(R Z7011 u104 104),Z2754,Z2754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2790,Z7032,(R u65 Z21 65)⟩,⟨(R Z825 u72 72),Z3310,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u85 Z1481 85),Z4964,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2241,Z5749,Z2241,Z2241⟩⟩,⟨⟨(R u8 Z367 8),Z2885,(R Z7267 u104 104),(R u8 Z367 8)⟩,⟨(R u4 Z992 4),Z3531,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R u27 Z1571 27),Z5123,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2404,Z6041,Z2404,Z2404⟩⟩,⟨⟨Z578,(R u121 (R u91 Z3040 91) 121),(R Z7531 u104 104),Z578⟩,⟨Z1137,Z3747,Z1137,Z1137⟩,⟨(R Z1812 u97 97),Z5356,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2552,Z6478,Z2552,Z2552⟩⟩,⟨⟨Z711,Z3207,Z7795,Z711⟩,⟨Z1324,Z4069,Z1324,Z1324⟩,⟨(R u101 Z2000 101),Z5484,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2666,(R Z6939 u108 108),Z2666,Z2666⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z2813,Z7109,(R u98 (R u65 Z70 65) 98)⟩,⟨Z894,Z3351,Z894,Z894⟩,⟨Z1510,Z5015,Z1510,Z1510⟩,⟨(R u101 Z2307 101),Z5772,(R u101 Z2307 101),(R u101 Z2307 101)⟩⟩,⟨⟨(R u65 Z447 65),(R u57 Z2915 57),Z7341,(R u65 Z447 65)⟩,⟨(R Z1036 u68 68),Z3593,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1622,Z5165,Z1622,Z1622⟩,⟨Z2431,(R Z6076 u108 108),Z2431,Z2431⟩⟩,⟨⟨Z643,(R Z3102 u108 108),Z7654,Z643⟩,⟨Z1184,Z3787,Z1184,Z1184⟩,⟨(R u98 Z1847 98),Z5378,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2580,(R Z6614 u104 104),Z2580,Z2580⟩⟩,⟨⟨Z739,Z3251,(R Z7812 u104 104),Z739⟩,⟨(R u27 Z1364 27),Z4301,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2117,Z5546,Z2117,Z2117⟩,⟨Z2683,Z6971,Z2683,Z2683⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z2842,(R Z7146 u104 104),(R u37 (R u1 Z207 1) 37)⟩,⟨Z920,Z3390,Z920,Z920⟩,⟨Z1529,Z5040,Z1529,Z1529⟩,⟨Z2351,Z5793,Z2351,Z2351⟩⟩,⟨⟨Z488,(R u121 Z2941 121),(R Z7426 u104 104),Z488⟩,⟨(R u85 (R Z1091 u69 69) 85),Z3642,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1646,Z5197,Z1646,Z1646⟩,⟨Z2447,(R Z6138 u104 104),Z2447,Z2447⟩⟩,⟨⟨Z676,Z3158,Z7675,Z676⟩,⟨Z1212,Z3824,Z1212,Z1212⟩,⟨(R u101 Z1895 101),Z5408,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2618,Z6895,Z2618,Z2618⟩⟩,⟨⟨Z766,Z3274,Z766,Z766⟩,⟨(R u91 Z1390 91),Z4711,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2170,Z5621,Z2170,Z2170⟩,⟨Z2700,Z6990,Z2700,Z2700⟩⟩⟩,⟨⟨⟨Z346,Z2864,Z7213,Z346⟩,⟨Z936,Z3452,Z936,Z936⟩,⟨Z1546,Z5082,Z1546,Z1546⟩,⟨Z2376,Z5854,Z2376,Z2376⟩⟩,⟨⟨Z512,(R u121 Z2973 121),(R Z7465 u104 104),Z512⟩,⟨(R Z1119 u21 21),Z3694,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u98 Z1749 98),Z5323,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2477,(R Z6319 u104 104),Z2477,Z2477⟩⟩,⟨⟨Z694,Z3187,(R Z7709 u104 104),Z694⟩,⟨Z1242,Z3863,Z1242,Z1242⟩,⟨Z1958,Z5452,Z1958,Z1958⟩,⟨Z2650,Z6915,Z2650,Z2650⟩⟩,⟨⟨(R u8 Z792 8),Z3292,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u91 Z1423 91),Z4944,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2224,Z5691,Z2224,Z2224⟩,⟨Z2766,(R Z7015 u104 104),Z2766,Z2766⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2772,(R Z7020 u108 108),(R u1 Z8 1)⟩,⟨Z804,Z3298,Z804,Z804⟩,⟨(R u91 Z1428 91),Z4952,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2230,Z5714,Z2230,Z2230⟩⟩,⟨⟨(R Z352 u69 69),Z2870,Z7232,(R Z352 u69 69)⟩,⟨(R u27 Z956 27),Z3465,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨Z1551,Z5089,Z1551,Z1551⟩,⟨Z2381,Z5869,Z2381,Z2381⟩⟩,⟨⟨(R u91 Z544 91),(R u121 Z2978 121),Z7474,(R u91 Z544 91)⟩,⟨(R u85 Z1126 85),Z3716,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5341,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R (R Z2486 u104 104) u108 108),Z6354,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨Z700,Z3196,Z7720,Z700⟩,⟨(R Z1251 u72 72),Z3874,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u37 Z1969 37),Z5463,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2655,(R Z6925 u108 108),Z2655,Z2655⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z2797,Z7041,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z830,Z3315,Z830,Z830⟩,⟨Z1496,Z4981,Z1496,Z1496⟩,⟨Z2248,Z5759,Z2248,Z2248⟩⟩,⟨⟨(R u8 (R u4 Z372 4) 8),Z2892,(R Z7272 u108 108),(R u8 (R u4 Z372 4) 8)⟩,⟨(R u4 Z1003 4),Z3564,(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R u91 Z1586 91),Z5144,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2413,Z6054,Z2413,Z2413⟩⟩,⟨⟨Z603,Z3072,(R Z7543 u104 104),Z603⟩,⟨Z1147,Z3754,Z1147,Z1147⟩,⟨Z1818,Z5363,Z1818,Z1818⟩,⟨(R Z2564 u34 34),(R Z6502 u104 104),(R Z2564 u34 34),(R Z2564 u34 34)⟩⟩,⟨⟨Z716,Z3219,(R (R Z7801 u104 104) u108 108),Z716⟩,⟨Z1345,Z4163,Z1345,Z1345⟩,⟨(R u8 Z2031 8),Z5494,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2672,Z6944,Z2672,Z2672⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2827,Z7114,(R u1 Z101 1)⟩,⟨Z904,Z3359,Z904,Z904⟩,⟨Z1515,Z5020,Z1515,Z1515⟩,⟨(R u101 Z2317 101),Z5778,(R u101 Z2317 101),(R u101 Z2317 101)⟩⟩,⟨⟨Z471,(R u57 Z2929 57),(R (R Z7370 u104 104) u108 108),Z471⟩,⟨(R Z1041 u68 68),Z3601,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1629,Z5175,Z1629,Z1629⟩,⟨Z2436,Z6088,Z2436,Z2436⟩⟩,⟨⟨Z660,(R u57 Z3112 57),(R Z7663 u104 104),Z660⟩,⟨(R u85 Z1190 85),Z3799,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z1876 37),Z5385,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2585,(R Z6624 u104 104),Z2585,Z2585⟩⟩,⟨⟨Z752,Z3262,(R Z7817 u104 104),Z752⟩,⟨(R u91 Z1378 91),Z4537,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2141 u34 34),Z5587,(R Z2141 u34 34),(R Z2141 u34 34)⟩,⟨Z2688,Z6977,Z2688,Z2688⟩⟩⟩,⟨⟨⟨Z293,Z2853,(R Z7151 u104 104),Z293⟩,⟨Z925,Z3418,Z925,Z925⟩,⟨Z1535,Z5053,Z1535,Z1535⟩,⟨Z2356,Z5820,Z2356,Z2356⟩⟩,⟨⟨Z498,Z2946,Z7431,Z498⟩,⟨Z1106,Z3651,Z1106,Z1106⟩,⟨Z1651,Z5237,Z1651,Z1651⟩,⟨Z2452,Z6166,Z2452,Z2452⟩⟩,⟨⟨Z681,Z3173,Z7685,Z681⟩,⟨(R u8 Z1220 8),Z3833,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u37 Z1908 37),Z5415,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2630,Z6900,Z2630,Z2630⟩⟩,⟨⟨Z776,Z3279,Z776,Z776⟩,⟨(R u27 Z1395 27),Z4914,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2179,Z5635,Z2179,Z2179⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7004,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2777,Z7024,(R u1 Z12 1)⟩,⟨Z810,Z3302,Z810,Z810⟩,⟨Z1447,Z4956,Z1447,Z1447⟩,⟨Z2234,Z5734,Z2234,Z2234⟩⟩,⟨⟨(R u8 (R u4 Z358 4) 8),Z2874,Z7237,(R u8 (R u4 Z358 4) 8)⟩,⟨(R u91 Z971 91),Z3491,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u27 Z1558 27),Z5100,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2388,Z5907,Z2388,Z2388⟩⟩,⟨⟨(R u91 Z554 91),(R u121 Z2982 121),Z7501,(R u91 Z554 91)⟩,⟨(R u85 Z1130 85),Z3727,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5347,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u121 Z2519 121),Z6450,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z704,Z3200,(R Z7772 u104 104),Z704⟩,⟨(R u57 (R u27 Z1258 27) 57),Z3880,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z1973 37),Z5469,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2659,Z6929,Z2659,Z2659⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2803,(R Z7060 u104 104),(R u1 Z40 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z3321,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1503,Z4987,Z1503,Z1503⟩,⟨(R u37 Z2281 37),Z5764,(R u37 Z2281 37),(R u37 Z2281 37)⟩⟩,⟨⟨(R u1 Z411 1),Z2900,Z7332,(R u1 Z411 1)⟩,⟨Z1016,Z3570,Z1016,Z1016⟩,⟨(R u91 Z1596 91),Z5150,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2420,Z6067,Z2420,Z2420⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3076,(R Z7636 u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u85 Z1175 85),Z3760,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1826,Z5369,Z1826,Z1826⟩,⟨(R u98 Z2570 98),(R Z6572 u104 104),(R u98 Z2570 98),(R u98 Z2570 98)⟩⟩,⟨⟨Z720,Z3233,(R Z7805 u104 104),Z720⟩,⟨Z1352,Z4187,Z1352,Z1352⟩,⟨(R u121 Z2093 121),Z5504,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2676,(R Z6951 u104 104),Z2676,Z2676⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2832,(R Z7121 u108 108),(R u65 Z129 65)⟩,⟨Z908,Z3376,Z908,Z908⟩,⟨Z1519,Z5029,Z1519,Z1519⟩,⟨Z2329,Z5783,Z2329,Z2329⟩⟩,⟨⟨Z480,(R u121 Z2933 121),(R Z7374 u104 104),Z480⟩,⟨(R u85 Z1073 85),Z3613,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1635,Z5188,Z1635,Z1635⟩,⟨Z2440,Z6098,Z2440,Z2440⟩⟩,⟨⟨(R Z668 u69 69),(R u121 Z3136 121),(R Z7667 u108 108),(R Z668 u69 69)⟩,⟨Z1201,Z3814,Z1201,Z1201⟩,⟨(R u37 Z1882 37),Z5394,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2594,Z6886,Z2594,Z2594⟩⟩,⟨⟨Z757,Z3266,Z7836,Z757⟩,⟨(R u91 Z1382 91),Z4583,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2150,Z5601,Z2150,Z2150⟩,⟨Z2692,Z6981,Z2692,Z2692⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z2857,(R Z7180 u104 104),(R (R Z297 u69 69) u72 72)⟩,⟨Z929,Z3437,Z929,Z929⟩,⟨Z1539,Z5072,Z1539,Z1539⟩,⟨Z2365,Z5847,Z2365,Z2365⟩⟩,⟨⟨Z504,(R u57 Z2950 57),(R Z7436 u104 104),Z504⟩,⟨Z1110,Z3666,Z1110,Z1110⟩,⟨Z1655,Z5314,Z1655,Z1655⟩,⟨Z2458,(R Z6262 u104 104),Z2458,Z2458⟩⟩,⟨⟨Z685,Z3178,Z7702,Z685⟩,⟨Z1229,Z3841,Z1229,Z1229⟩,⟨(R u37 Z1915 37),Z5432,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2642,Z6908,Z2642,Z2642⟩⟩,⟨⟨Z780,Z3283,Z780,Z780⟩,⟨(R u27 Z1399 27),Z4922,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2207,Z5648,Z2207,Z2207⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7008,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2784,Z7029,(R u1 Z17 1)⟩,⟨Z819,Z3307,Z819,Z819⟩,⟨(R Z1473 u21 21),Z4960,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2238,Z5743,Z2238,Z2238⟩⟩,⟨⟨(R u8 (R u4 Z364 4) 8),Z2878,(R Z7257 u104 104),(R u8 (R u4 Z364 4) 8)⟩,⟨(R u91 Z980 91),Z3510,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u27 Z1565 27),Z5113,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2392,Z6032,Z2392,Z2392⟩⟩,⟨⟨Z560,(R u57 (R u27 Z3015 27) 57),Z7509,Z560⟩,⟨Z1134,Z3743,Z1134,Z1134⟩,⟨Z1788,Z5351,Z1788,Z1788⟩,⟨(R Z2537 u97 97),(R Z6466 u108 108),(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨Z708,Z3204,Z7788,Z708⟩,⟨(R u121 (R u91 Z1295 91) 121),Z3890,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z1997 101),Z5474,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2663,Z6935,Z2663,Z2663⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2807,Z7079,(R u65 Z67 65)⟩,⟨Z885,Z3337,Z885,Z885⟩,⟨Z1507,Z5008,Z1507,Z1507⟩,⟨(R u37 Z2294 37),Z5769,(R u37 Z2294 37),(R u37 Z2294 37)⟩⟩,⟨⟨(R u65 Z437 65),(R Z2909 u104 104),Z7337,(R u65 Z437 65)⟩,⟨Z1028,Z3579,Z1028,Z1028⟩,⟨Z1615,Z5156,Z1615,Z1615⟩,⟨Z2428,(R Z6071 u104 104),Z2428,Z2428⟩⟩,⟨⟨Z621,(R Z3099 u108 108),Z7642,Z621⟩,⟨Z1180,Z3778,Z1180,Z1180⟩,⟨(R u4 Z1836 4),Z5374,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u98 Z2577 98),(R Z6608 u104 104),(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨Z728,Z3245,(R Z7809 u104 104),Z728⟩,⟨Z1357,Z4269,Z1357,Z1357⟩,⟨(R u121 Z2106 121),Z5508,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2680,Z6955,Z2680,Z2680⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z2839,(R Z7137 u104 104),(R u8 (R u4 Z160 4) 8)⟩,⟨Z914,Z3384,Z914,Z914⟩,⟨Z1526,Z5036,Z1526,Z1526⟩,⟨Z2345,Z5787,Z2345,Z2345⟩⟩,⟨⟨Z484,(R u121 Z2938 121),(R Z7403 u104 104),Z484⟩,⟨(R u85 Z1083 85),Z3617,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1643,Z5192,Z1643,Z1643⟩,⟨Z2444,Z6114,Z2444,Z2444⟩⟩,⟨⟨Z672,(R u121 Z3143 121),(R Z7671 u108 108),Z672⟩,⟨(R u8 Z1209 8),Z3821,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z1889 101),Z5402,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2613,Z6892,Z2613,Z2613⟩⟩,⟨⟨Z761,Z3271,Z761,Z761⟩,⟨(R u91 Z1387 91),Z4657,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2162,Z5613,Z2162,Z2162⟩,⟨Z2696,Z6987,Z2696,Z2696⟩⟩⟩,⟨⟨⟨Z326,Z2861,Z7196,Z326⟩,⟨Z933,Z3446,Z933,Z933⟩,⟨Z1543,Z5077,Z1543,Z1543⟩,⟨Z2369,Z5851,Z2369,Z2369⟩⟩,⟨⟨Z508,(R u57 Z2954 57),(R Z7462 u104 104),Z508⟩,⟨Z1114,Z3690,Z1114,Z1114⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5320,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2464,Z6314,Z2464,Z2464⟩⟩,⟨⟨Z690,Z3182,(R Z7706 u104 104),Z690⟩,⟨Z1236,Z3860,Z1236,Z1236⟩,⟨(R u101 Z1939 101),Z5443,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2647,Z6912,Z2647,Z2647⟩⟩,⟨⟨Z787,Z3289,Z787,Z787⟩,⟨(R u27 Z1404 27),Z4941,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2220 u108 108),Z5667,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2757,(R Z7012 u104 104),Z2757,Z2757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2792,Z7033,(R u65 Z22 65)⟩,⟨Z826,Z3311,Z826,Z826⟩,⟨(R u85 Z1482 85),Z4965,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2242,Z5750,Z2242,Z2242⟩⟩,⟨⟨(R u8 Z368 8),Z2886,(R Z7268 u104 104),(R u8 Z368 8)⟩,⟨(R u4 Z995 4),Z3536,(R u4 Z995 4),(R u4 Z995 4)⟩,⟨(R u27 Z1572 27),Z5124,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2406,Z6042,Z2406,Z2406⟩⟩,⟨⟨(R u4 Z580 4),(R u121 (R u91 Z3041 91) 121),(R (R Z7539 u104 104) u108 108),(R u4 Z580 4)⟩,⟨Z1138,Z3749,Z1138,Z1138⟩,⟨(R Z1813 u97 97),Z5357,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2554,Z6482,Z2554,Z2554⟩⟩,⟨⟨Z712,Z3208,(R (R Z7797 u104 104) u108 108),Z712⟩,⟨Z1329,Z4087,Z1329,Z1329⟩,⟨(R Z2009 u104 104),Z5485,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2667,Z6940,Z2667,Z2667⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z2815,(R Z7110 u104 104),(R u98 (R u65 Z71 65) 98)⟩,⟨Z896,Z3352,Z896,Z896⟩,⟨Z1511,Z5016,Z1511,Z1511⟩,⟨(R u101 Z2310 101),Z5773,(R u101 Z2310 101),(R u101 Z2310 101)⟩⟩,⟨⟨(R u65 Z450 65),(R u57 Z2916 57),Z7342,(R u65 Z450 65)⟩,⟨Z1037,Z3595,Z1037,Z1037⟩,⟨Z1623,Z5168,Z1623,Z1623⟩,⟨Z2432,Z6078,Z2432,Z2432⟩⟩,⟨⟨Z644,(R Z3103 u108 108),Z7658,Z644⟩,⟨(R u85 Z1186 85),Z3793,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z5379,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨(R u98 Z2581 98),(R Z6616 u104 104),(R u98 Z2581 98),(R u98 Z2581 98)⟩⟩,⟨⟨Z745,Z3257,(R Z7813 u104 104),Z745⟩,⟨(R u27 Z1365 27),Z4303,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2130,Z5550,Z2130,Z2130⟩,⟨Z2684,Z6973,Z2684,Z2684⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z2845,(R Z7147 u104 104),(R u37 (R u1 Z212 1) 37)⟩,⟨Z921,Z3412,Z921,Z921⟩,⟨Z1531,Z5041,Z1531,Z1531⟩,⟨Z2352,Z5798,Z2352,Z2352⟩⟩,⟨⟨Z489,(R u121 Z2942 121),(R Z7427 u108 108),Z489⟩,⟨(R u85 (R Z1092 u69 69) 85),Z3644,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1647,Z5206,Z1647,Z1647⟩,⟨Z2448,(R Z6140 u104 104),Z2448,Z2448⟩⟩,⟨⟨Z677,Z3160,Z7676,Z677⟩,⟨(R u8 Z1215 8),Z3826,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u101 Z1896 101),Z5409,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2621,Z6896,Z2621,Z2621⟩⟩,⟨⟨Z768,Z3275,Z768,Z768⟩,⟨(R u91 Z1391 91),Z4713,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2171,Z5628,Z2171,Z2171⟩,⟨(R u37 Z2703 37),Z6991,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z2865,Z7227,(R (R Z347 u69 69) u72 72)⟩,⟨(R u27 Z941 27),Z3456,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1547,Z5084,Z1547,Z1547⟩,⟨Z2377,Z5857,Z2377,Z2377⟩⟩,⟨⟨(R u27 Z518 27),(R u121 Z2974 121),(R Z7466 u104 104),(R u27 Z518 27)⟩,⟨(R u85 Z1122 85),Z3701,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u98 Z1752 98),Z5324,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6320 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨Z695,Z3188,(R Z7710 u104 104),Z695⟩,⟨Z1245,Z3864,Z1245,Z1245⟩,⟨(R u37 Z1959 37),Z5454,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2651,Z6917,Z2651,Z2651⟩⟩,⟨⟨Z793,Z3293,Z793,Z793⟩,⟨(R u91 Z1424 91),Z4945,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2226,Z5704,Z2226,Z2226⟩,⟨Z2767,(R Z7016 u108 108),Z2767,Z2767⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39791 ok39791)
