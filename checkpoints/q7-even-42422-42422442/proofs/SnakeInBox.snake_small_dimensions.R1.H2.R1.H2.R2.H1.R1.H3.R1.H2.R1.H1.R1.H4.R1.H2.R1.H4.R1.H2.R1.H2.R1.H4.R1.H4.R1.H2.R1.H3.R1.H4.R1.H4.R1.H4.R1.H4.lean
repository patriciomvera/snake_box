import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s15573 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8855446045267516456984) (lf 57349) (lf 57349)) (lf 66524816023577) (lf 1941613) (lf 3244417)) (node (node (lf 3691192343) (lf 100059853570102) (lf 3691192343) (lf 3691192343)) (lf 57729796874311) (lf 16443547861) (lf 136352529055788)) (node (node (lf 12282355879) (lf 765686706262409224) (lf 12282355879) (lf 12282355879)) (lf 134154915848402) (lf 17249018097) (lf 1008889885857349648)) (node (lf 131404458762415) (lf 1892581) (lf 3178821) (lf 1117024657037197328))) (node (node (node (lf 1105927) (lf 1008893184392511518) (lf 1105927) (lf 1105927)) (lf 11585104751532957909018) (lf 132507191861423) (lf 131952334995472)) (node (node (lf 101165338640520) (lf 131948912050234) (lf 101165338640520) (lf 101165338640520)) (lf 15772278987) (lf 113643749955258445950943320) (lf 123158389325882)) (node (node (lf 15637717129) (lf 7674647250169005228040) (lf 15637717129) (lf 15637717129)) (lf 1777753) (lf 3359007) (lf 95660598984720)) (node (lf 62125695688749) (lf 7852564517) (lf 3424599) (lf 900803493190008856))) (node (node (node (lf 13490004103) (lf 1116988373152940076) (lf 13490004103) (lf 13490004103)) (lf 12819292319) (lf 111225898279995991730552880) (lf 900827138058944536)) (node (node (lf 2080579601) (lf 1080980466318344256) (lf 2080579601) (lf 2080579601)) (lf 1071971074416656526) (lf 2056435) (lf 10939760704)) (node (node (lf 26941055131685) (lf 855780690384781332) (lf 26941055131685) (lf 26941055131685)) (lf 16711950553) (lf 3195179) (lf 100059450884112)) (node (lf 11289920815357025861650) (lf 15638257831) (lf 3211625) (lf 8264961083723387158552))) (node (node (node (lf 26939175854089) (lf 1117015860944044076) (lf 26939175854089) (lf 26939175854089)) (lf 11953940559313576148996) (lf 9445818464107210014896) (lf 900827138461597726)) (node (node (lf 1368227) (lf 950352989393338382) (lf 1368227) (lf 1368227)) (lf 132505178595529) (lf 140754267586750) (lf 1117015865977405536)) (node (node (lf 25841409253391) (lf 9445777894319919530026) (lf 25841409253391) (lf 25841409253391)) (lf 16778936522) (lf 3408183) (lf 116553870213136)) (node (lf 34638441930791) (lf 16712081641) (lf 3408249) (lf 1116976278525181976)))) (node (node (node (node (lf 155655) (lf 1080947481775046680) (lf 155655) (lf 155655)) (lf 1405189058732695576) (lf 16175177957) (lf 107212584452112)) (node (node (lf 10671562903) (lf 1008906378532094006) (lf 10671562903) (lf 10671562903)) (lf 57729259970569) (lf 8121147495) (lf 107214061174830)) (node (node (lf 8486322024707295297670) (lf 7674593206973476683784) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 103367511432038938879508502) (lf 3162371) (lf 86864371630096)) (node (lf 105015105904783) (lf 1925351) (lf 3293511) (lf 711652307900809240))) (node (node (node (lf 10134560903) (lf 1008893184392560670) (lf 10134560903) (lf 10134560903)) (lf 35738356244527) (lf 16040911023) (lf 10939760656)) (node (node (lf 118759605084296) (lf 1117015860944044090) (lf 118759605084296) (lf 118759605084296)) (lf 1712325) (lf 113643749955258445145505848) (lf 109964249595968)) (node (node (lf 828759099600830600) (lf 7674728314962298044424) (lf 828759099600830600) (lf 828759099600830600)) (lf 5973385241) (lf 3244321) (lf 109955994976272)) (node (lf 35737416605713) (lf 15638241477) (lf 3391835) (lf 6715398552731947221016))) (node (node (node (lf 1171471) (lf 1116992771199516716) (lf 1171471) (lf 1171471)) (lf 70922862583865) (lf 132507192107217) (lf 1008913529116033048)) (node (node (lf 6509813777) (lf 1117015860944044096) (lf 6509813777) (lf 6509813777)) (lf 62127843434569) (lf 14020102025499227619436) (lf 1080973874818842696)) (node (node (lf 11068532859376786292772) (lf 6789167522324991524902) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 16711884953) (lf 3359023) (lf 1008906378532012048)) (node (lf 1515699) (lf 66528037642313) (lf 3162479) (lf 83567179153432))) (node (node (node (lf 3288473609) (lf 819750793585803310) (lf 3288473609) (lf 3288473609)) (lf 15369576645) (lf 1990771) (lf 1008895937332641822)) (node (node (lf 1315075282931302404) (lf 950356289807319082) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 1080987069898670280) (lf 2105473) (lf 131952335093872)) (node (node (lf 61027123585063) (lf 8560145030894435418160) (lf 61027123585063) (lf 61027123585063)) (lf 794719) (lf 3359035) (lf 8322023440)) (node (lf 93696104730989123407855638) (lf 1925227) (lf 3506553) (lf 8265042148516679974936)))) (node (node (node (node (lf 1335431) (lf 1008893184392396830) (lf 1335431) (lf 1335431)) (lf 12416639129) (lf 62129856897071) (lf 107214597963792)) (node (node (lf 12282159251) (lf 8265096208204882935862) (lf 12282159251) (lf 12282159251)) (lf 99135754527527676485861384) (lf 16577880247) (lf 107214598045750)) (node (node (lf 15637733541) (lf 8560054936911655288840) (lf 15637733541) (lf 15637733541)) (lf 1777815) (lf 3285391) (lf 86865713807376)) (node (lf 131404458746023) (lf 1925315) (lf 3359055) (lf 8264852997332330070040))) (node (node (node (lf 13356032135) (lf 8265042151815214858270) (lf 13356032135) (lf 13356032135)) (lf 35738356146207) (lf 62129856946281) (lf 819744752580083736)) (node (node (lf 1302559) (lf 1080973869248479296) (lf 1302559) (lf 1302559)) (lf 1695823) (lf 9445854497302812360920) (lf 123151745286179)) (node (node (lf 32438747504683) (lf 8781587002582412951560) (lf 32438747504683) (lf 32438747504683)) (lf 8120901705) (lf 3260709) (lf 8321859600)) (node (lf 11215908654132681342992) (lf 15369543845) (lf 3440993) (lf 8264925054926368129048))) (node (node (node (lf 96217938911367) (lf 113254932676652) (lf 96217938911367) (lf 96217938911367)) (lf 11806492703664705568816) (lf 132507191877809) (lf 1116999920173121560)) (node (node (lf 6510092313) (lf 136347764326464) (lf 6510092313) (lf 6510092313)) (lf 62127843434513) (lf 14020102025498824900700) (lf 1008919579315667022)) (node (node (lf 34637904994347) (lf 6789194546121779052586) (lf 34637904994347) (lf 34637904994347)) (lf 679963) (lf 3522863) (lf 4295442448)) (node (lf 1515685) (lf 13282196226605860044872) (lf 3408241) (lf 1080947480969297944))) (node (node (node (lf 3422724115) (lf 1080959575597252654) (lf 3422724115) (lf 3422724115)) (lf 5302198343) (lf 2007157) (lf 1116982328389730334)) (node (node (lf 1368103) (lf 950367284923760682) (lf 1368103) (lf 1368103)) (lf 1990867) (lf 70926889525345) (lf 83565836697616)) (node (node (lf 97318524510375) (lf 9445795912016963928112) (lf 97318524510375) (lf 97318524510375)) (lf 15101264080) (lf 3162431) (lf 954876376337989648)) (node (lf 9076653869361651925158) (lf 16846266603) (lf 3375485) (lf 7822347312344609701912)))) (node (node (node (node (lf 2483101701) (lf 819741997492781086) (lf 2483101701) (lf 2483101701)) (lf 16711622809) (lf 16175194347) (lf 109962102112272)) (node (node (lf 1677893641) (lf 109955995140154) (lf 1677893641) (lf 1677893641)) (lf 8560262138234951729288) (lf 70926621122665) (lf 1008913531129298998)) (node (node (lf 12416589989) (lf 7674638242969750470664) (lf 12416589989) (lf 12416589989)) (lf 2023623) (lf 3408145) (lf 1008893184392282128)) (node (lf 8781505959783715651726) (lf 7852597349) (lf 3391829) (lf 783709901133545496))) (node (node (node (lf 9740205143286557491204) (lf 1008893186271871006) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 96111964126363120197550110) (lf 62129722695761) (lf 83567178965016)) (node (node (lf 12751986838) (lf 1008919572671742016) (lf 12751986838) (lf 12751986838)) (lf 100949364644900102929432590) (lf 9445854497302006923448) (lf 131952334995520)) (node (node (lf 11678343330) (lf 9003074032256896827400) (lf 11678343330) (lf 11678343330)) (lf 14564368585) (lf 3211559) (lf 954858784151683088)) (node (lf 1466419) (lf 7047274535) (lf 3162467) (lf 819738699360550936))) (node (node (node (lf 113260302033030) (lf 136347495432236) (lf 113260302033030) (lf 113260302033030)) (lf 1630403) (lf 141303419347121) (lf 107212987383838)) (node (node (lf 319523) (lf 1117015861212676192) (lf 319523) (lf 319523)) (lf 62128917192721) (lf 17248936127) (lf 1008922877850550356)) (node (node (lf 26941189316623) (lf 8560118005998136262698) (lf 26941189316623) (lf 26941189316623)) (lf 104576584825608356753915930) (lf 3195187) (lf 136347495383056)) (node (lf 1499191) (lf 136905372803301) (lf 3506545) (lf 927825091357048856))) (node (node (node (lf 1243006692703223812) (lf 9150593962542034059310) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 15503794375) (lf 13724918087124272316500) (lf 10939269164)) (node (node (lf 10847144912193109418018) (lf 1071972721200316458) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 102762974726248130400632900) (lf 70926621089857) (lf 83567178874896)) (node (lf 105015240155303) (lf 876645) (lf 3440961) (lf 116556554731536)) (node (lf 1515577) (lf 16040943819) (lf 3473789) (lf 927825094444171288))))) (node (node (node (node (node (lf 90117) (lf 9150593950447406153752) (lf 90117) (lf 90117)) (lf 1405158271937331224) (lf 68727060930605) (lf 83565232717840)) (node (node (lf 3691241495) (lf 1008906378532044854) (lf 3691241495) (lf 3691241495)) (lf 57729259986953) (lf 1117027414004498644) (lf 10939760684)) (node (node (lf 15503581351) (lf 936823494652624904) (lf 15503581351) (lf 15503581351)) (lf 134154714497220) (lf 17249018081) (lf 1080947480969019408)) (node (lf 131403519221903) (lf 1925349) (lf 3195205) (lf 131949717749776))) (node (node (node (lf 2617319431) (lf 900806791725056030) (lf 2617319431) (lf 2617319431)) (lf 11585104751532957843482) (lf 16040943823) (lf 131954482479120)) (node (node (lf 118757524684936) (lf 136347495432250) (lf 118757524684936) (lf 118757524684936)) (lf 1663173) (lf 113643749955258445950943288) (lf 136352529055802)) (node (node (lf 12416589961) (lf 7674674271766769500168) (lf 12416589961) (lf 12416589961)) (lf 6510288981) (lf 3408159) (lf 100059182366736)) (node (lf 35737416622097) (lf 6778560549) (lf 3473751) (lf 1008889885857513496))) (node (node (node (lf 13490135177) (lf 100059853537324) (lf 13490135177) (lf 13490135177)) (lf 12819226783) (lf 111225898279994892218925104) (lf 927848735823216664)) (node (node (lf 4362330137) (lf 1117009263874179136) (lf 4362330137) (lf 4362330137)) (lf 1071970524325265550) (lf 2056427) (lf 13087244352)) (node (node (lf 59926672416811) (lf 1062950674377408532) (lf 59926672416811) (lf 59926672416811)) (lf 15101272217) (lf 3244331) (lf 100059853537296)) (node (lf 12282388627) (lf 16040911015) (lf 3228009) (lf 8855256894083166552088))) (node (node (node (lf 3288473615) (lf 123153624596524) (lf 3288473615) (lf 3288473615)) (lf 97926681115941660810297348) (lf 8892402629997261095088) (lf 927831144039825438)) (node (node (lf 1400995) (lf 116009885581332) (lf 1400995) (lf 1400995)) (lf 15101206729) (lf 140754267521214) (lf 123156242071648)) (node (node (lf 61026049810471) (lf 7231925414389403238448) (lf 61026049810471) (lf 61026049810471)) (lf 6510321749) (lf 3178809) (lf 123151745286160)) (node (lf 65425170178103) (lf 16175145161) (lf 3424633) (lf 83571205734424)))) (node (node (node (node (lf 548875) (lf 1116976278794076184) (lf 548875) (lf 548875)) (lf 1515703) (lf 131957302051044) (lf 107212987154448)) (node (node (lf 10268893319) (lf 1080963973643763766) (lf 10268893319) (lf 10268893319)) (lf 57729796874249) (lf 8121147447) (lf 1008913530592428078)) (node (node (lf 11879637157) (lf 6494019600652427411464) (lf 11879637157) (lf 11879637157)) (lf 1777875) (lf 3187075) (lf 783713199668314128)) (node (lf 131404458746027) (lf 1892547) (lf 3424585) (lf 711652308303462424))) (node (node (node (lf 11208302727) (lf 1080950779504230430) (lf 11208302727) (lf 11208302727)) (lf 35738356244511) (lf 16040714415) (lf 13087244304)) (node (node (lf 3959676955) (lf 123153624596538) (lf 3959676955) (lf 3959676955)) (lf 1941713) (lf 113643749955257345633878072) (lf 113262784528448)) (node (node (lf 1044936280432230564) (lf 9002893888271801679880) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 6510288969) (lf 3178789) (lf 116553870049296)) (node (lf 62126769446957) (lf 16443613413) (lf 3318163) (lf 783709901938868248))) (node (node (node (lf 25840603766799) (lf 4295442476) (lf 25840603766799) (lf 25840603766799)) (lf 4362592305) (lf 132507192107185) (lf 1080953530968047640)) (node (node (lf 6510092319) (lf 123153624596544) (lf 6510092319) (lf 6510092319)) (lf 44535523123217) (lf 14020102025499227619420) (lf 1117002671837872200)) (node (node (lf 1351139265060642858) (lf 7231916401692590342182) (lf 1351139265060642858) (lf 1351139265060642858)) (lf 1007709) (lf 3408175) (lf 1080963973643681808)) (node (lf 1466533) (lf 13282196226605860044900) (lf 3244399) (lf 900803493190123544))) (node (node (node (lf 5435957257) (lf 8264961095818015064110) (lf 5435957257) (lf 5435957257)) (lf 15369674949) (lf 7852679219) (lf 1008913529518686238)) (node (node (lf 1315106069726666786) (lf 950357389318963242) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 696403) (lf 70926889590897) (lf 131954482577520)) (node (node (lf 91276186993368266130636814) (lf 8707718983484380266544) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 778319) (lf 3391803) (lf 954873077803057168)) (node (lf 93696104730989123407757334) (lf 7315742763) (lf 3539321) (lf 8855337958876459368472)))) (node (node (node (node (lf 1597575) (lf 6715398556030482104350) (lf 1597575) (lf 1597575)) (lf 1515673) (lf 62129856700463) (lf 13086703632)) (node (node (lf 10671546503) (lf 8855446061760190873654) (lf 10671546503) (lf 10671546503)) (lf 114912455598217) (lf 2023655) (lf 900827140072210486)) (node (node (lf 12416589991) (lf 8707628889501600137224) (lf 12416589991) (lf 12416589991)) (lf 1728711) (lf 3514795) (lf 900806791724777488)) (node (lf 131403384938639) (lf 1925283) (lf 3457359) (lf 8855148807692109463576))) (node (node (node (lf 1122313) (lf 8265096195010743402526) (lf 1122313) (lf 1122313)) (lf 34638576148527) (lf 62129856946225) (lf 878301993096364056)) (node (node (lf 4228112399) (lf 1117002666804314176) (lf 4228112399) (lf 4228112399)) (lf 61028331806791) (lf 9445854497302812360888) (lf 123156241842240)) (node (node (lf 90068884532267570048622626) (lf 9002947931467330224136) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (lf 5973286937) (lf 3309861) (lf 819750793317302288)) (node (lf 11216124835161333678124) (lf 1892455) (lf 3473761) (lf 9150368770466037219352))) (node (node (node (lf 113810124955783) (lf 116553870213164) (lf 113810124955783) (lf 113810124955783)) (lf 565315) (lf 132507057856721) (lf 107212585271320)) (node (node (lf 6510092305) (lf 1117002667073142856) (lf 6510092305) (lf 6510092305)) (lf 62128917192777) (lf 17249034479) (lf 1117005970372755534)) (node (node (lf 26941189349391) (lf 7231916403891613597738) (lf 26941189349391) (lf 26941189349391)) (lf 1007691) (lf 3178801) (lf 116553870163984)) (node (lf 2007225) (lf 13282196226605860028488) (lf 3441009) (lf 1116976278525132824))) (node (node (node (lf 115460667523219) (lf 1116988373153087534) (lf 115460667523219) (lf 115460667523219)) (lf 6912860231) (lf 68727597867093) (lf 1116999920575774750)) (node (node (lf 30239724199943) (lf 950373881993625642) (lf 30239724199943) (lf 30239724199943)) (lf 1728659) (lf 70926889525313) (lf 783709901133381648)) (node (node (lf 105015240155307) (lf 8707908135768241799218) (lf 105015240155307) (lf 105015240155307)) (lf 17181712600) (lf 3350935) (lf 1008922871206674448)) (node (lf 9076653869361651925142) (lf 15906726091) (lf 3391869) (lf 8265069170114444247064)))) (node (node (node (node (lf 2483200005) (lf 819741997895434270) (lf 2483200005) (lf 2483200005)) (lf 34638576115755) (lf 16175194343) (lf 109964249595920)) (node (node (lf 3825410069) (lf 113254932676666) (lf 3825410069) (lf 3825410069)) (lf 8560262142083443769480) (lf 70926621122617) (lf 13086752826)) (node (node (lf 11879620745) (lf 8707655911099364409352) (lf 11879620745) (lf 11879620745)) (lf 1630359) (lf 3178773) (lf 1080950779503951888)) (node (lf 1450033) (lf 7047258149) (lf 3490133) (lf 819738698689380376))) (node (node (node (lf 9740205143287027277830) (lf 1080950780309930014) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 11732417495893667069982) (lf 62129722695729) (lf 89620398735384)) (node (node (lf 12751986830) (lf 1117005965339246656) (lf 12751986830) (lf 12751986830)) (lf 131405666967695) (lf 9445854496202495295672) (lf 131954482479168)) (node (node (lf 128654538793122) (lf 9002776797980024717326) (lf 128654538793122) (lf 128654538793122)) (lf 16711885013) (lf 3227943) (lf 1008901980485435408)) (node (lf 63225878470707) (lf 7449927719) (lf 3260771) (lf 7379517368183718068248))) (node (node (node (lf 113261375774854) (lf 8322023468) (lf 113261375774854) (lf 113261375774854)) (lf 1663171) (lf 141303419314353) (lf 89620801388574)) (node (node (lf 352291) (lf 1117024657305698416) (lf 352291) (lf 352291)) (lf 14027448521) (lf 16846282943) (lf 1080980471888609364)) (node (node (lf 61026184060967) (lf 9002839863767970807850) (lf 61026184060967) (lf 61026184060967)) (lf 1728715) (lf 3227955) (lf 8321974288)) (node (lf 34638441930803) (lf 16712016101) (lf 3178869) (lf 954846689523925016))) (node (node (node (lf 10182981044251920580612) (lf 1008901982364893230) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 15503843527) (lf 16712114419) (lf 13086752812)) (node (node (lf 10847144907794593103878) (lf 1098994318964588586) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 102762974726248130400632852) (lf 70926620958785) (lf 900803493189845008)) (node (lf 97318524477583) (lf 876647) (lf 3506497) (lf 1080987063388209168)) (node (lf 35737953558553) (lf 16040943787) (lf 3506557) (lf 8265096191712208519192))))) (node (node (node (node (node (lf 155653) (lf 1008889887736987672) (lf 155653) (lf 155653)) (lf 1405189058732695606) (lf 68726792429613) (lf 89620398407696)) (node (node (lf 3691175943) (lf 900819985864589366) (lf 3691175943) (lf 3691175943)) (lf 57729796874309) (lf 2023543) (lf 13087244332)) (node (node (lf 15503646887) (lf 1062924286098046984) (lf 15503646887) (lf 15503646887)) (lf 974937) (lf 17248952545) (lf 1116976278524854288)) (node (lf 105015105904807) (lf 1876163) (lf 3260741) (lf 136347764326416))) (node (node (node (lf 2617368583) (lf 927828389891932190) (lf 2617368583) (lf 2617368583)) (lf 1564735) (lf 16040943791) (lf 136350381572112)) (node (node (lf 118759605084310) (lf 8322023482) (lf 118759605084310) (lf 118759605084310)) (lf 1941707) (lf 113643749955258445950812216) (lf 13087244346)) (node (node (lf 15637881009) (lf 8707691939896383438856) (lf 15637881009) (lf 15637881009)) (lf 5973385289) (lf 3440927) (lf 3892674576)) (node (lf 62126769446959) (lf 15906709733) (lf 3490135) (lf 1116976278525018136))) (node (node (node (lf 109961364447366) (lf 1008906378532012076) (lf 109961364447366) (lf 109961364447366)) (lf 105015575691422) (lf 132507192107241) (lf 954870333587488792)) (node (node (lf 6509813785) (lf 116556554731584) (lf 6509813785) (lf 6509813785)) (lf 1712209) (lf 70926889558125) (lf 954873085252239432)) (node (node (lf 59926403964965) (lf 1099008059235991572) (lf 59926403964965) (lf 59926403964965)) (lf 16711885001) (lf 3260715) (lf 900819985864507408)) (node (lf 16308953267) (lf 9076870068535266164902) (lf 3309929) (lf 9150404799263056248856))) (node (node (node (lf 5435957263) (lf 131949717749804) (lf 5435957263) (lf 5435957263)) (lf 11953940565910645915652) (lf 9445818464107209818288) (lf 927848736225869854)) (node (node (lf 1466531) (lf 950352990869733412) (lf 1466531) (lf 1466531)) (lf 16174948553) (lf 140753999085758) (lf 123158389555296)) (node (node (lf 61026049810447) (lf 9002812845468741419056) (lf 61026049810447) (lf 61026049810447)) (lf 8389402717) (lf 3211577) (lf 131948912050192)) (node (lf 34638307680295) (lf 16712016073) (lf 3449251) (lf 7600959361861928157208)))) (node (node (node (node (lf 77978150488493595035746308) (lf 783713199668428830) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12416639129) (lf 1957999) (lf 13086588944)) (node (node (lf 12282175639) (lf 1116992771199598646) (lf 12282175639) (lf 12282175639)) (lf 99135754527527676485877828) (lf 2040055) (lf 107214597996598)) (node (node (lf 12416508069) (lf 6789167505832317108232) (lf 12416508069) (lf 12416508069)) (lf 1777863) (lf 3219847) (lf 819741997224149008)) (node (lf 131403384971407) (lf 1892515) (lf 3457353) (lf 7379409281792660979736))) (node (node (node (lf 13355786375) (lf 1116979577060065310) (lf 13355786375) (lf 13355786375)) (lf 35738356211759) (lf 8855513644349823500462) (lf 734173610880778264)) (node (node (lf 3959644179) (lf 954873077803057216) (lf 3959644179) (lf 3959644179)) (lf 1941701) (lf 141303956283625) (lf 116559171977280)) (node (node (lf 1044936279761125512) (lf 8560226073697495678984) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 8120967257) (lf 3195173) (lf 123151745122320)) (node (lf 62125695672337) (lf 15906676933) (lf 3375457) (lf 783709902341521432))) (node (node (node (lf 43432789811215) (lf 123151745237036) (lf 43432789811215) (lf 43432789811215)) (lf 4362543153) (lf 132507192074417) (lf 1080971123154092056)) (node (node (lf 4362280977) (lf 1117024657037197376) (lf 4362280977) (lf 4362280977)) (lf 62128917192783) (lf 14020102025499227553884) (lf 109964250021960)) (node (node (lf 1433647) (lf 9002803832771928522790) (lf 1433647) (lf 1433647)) (lf 778267) (lf 3457327) (lf 1116992771199516688)) (node (lf 2007219) (lf 13282160193960349040712) (lf 3285391) (lf 954846689523875864))) (node (node (node (lf 5436219409) (lf 954858784151830574) (lf 5436219409) (lf 5436219409)) (lf 1026937276696404162) (lf 16443662515) (lf 1080953531370700830)) (node (node (lf 1315106069256880132) (lf 950360687853895722) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 1745107) (lf 70926889590881) (lf 136352529088632)) (node (node (lf 91277957943850287122169894) (lf 8781505959779352690736) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 778271) (lf 3473723) (lf 1008916274136809488)) (node (lf 105015642841255) (lf 7449960491) (lf 3187075) (lf 9150485864056349065240)))) (node (node (node (node (lf 106663500726406) (lf 783713200473751582) (lf 106663500726406) (lf 106663500726406)) (lf 2039993) (lf 13503521126143666995278) (lf 10939269136)) (node (node (lf 12282224791) (lf 9150593966940080570422) (lf 12282224791) (lf 12282224791)) (lf 128106595131529) (lf 2023607) (lf 927848737836482614)) (node (node (lf 11879637129) (lf 9002776794681489833992) (lf 11879637129) (lf 11879637129)) (lf 2023635) (lf 3178761) (lf 927828389891653648)) (node (lf 131404458745999) (lf 1990851) (lf 3490127) (lf 9150296712871999160344))) (node (node (node (lf 40133852274697) (lf 8855446048566051340318) (lf 40133852274697) (lf 40133852274697)) (lf 34638576148511) (lf 62129856913457) (lf 89620398686232)) (node (node (lf 86441664369572064459407374) (lf 109959484866624) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 100948774286038799349235726) (lf 9445854497302812229816) (lf 123151745310784)) (node (node (lf 90068884478223274941366282) (lf 9445669789237164769288) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 8120901657) (lf 3326245) (lf 95661404307472)) (node (lf 16174686383) (lf 7449944167) (lf 3490145) (lf 783709906368053272))) (node (node (node (lf 113811198828687) (lf 123151745286188) (lf 113811198828687) (lf 113811198828687)) (lf 581699) (lf 132507057856689) (lf 89620801224734)) (node (node (lf 1297071879068254224) (lf 9150666047623862812768) (lf 1297071879068254224) (lf 1297071879068254224)) (lf 53331750363153) (lf 17249034431) (lf 113262784905294)) (node (node (lf 61026184060971) (lf 9002803834970951778346) (lf 61026184060971) (lf 61026184060971)) (lf 614427) (lf 3211569) (lf 123151745237008)) (node (lf 2007205) (lf 136905372803303) (lf 3457393) (lf 83571205685272))) (node (node (node (lf 46730922074131) (lf 95665833639982) (lf 46730922074131) (lf 46730922074131)) (lf 98531217785703672605851654) (lf 66528306045013) (lf 89620801880094)) (node (node (lf 56628540203047) (lf 1044951123436044330) (lf 56628540203047) (lf 56628540203047)) (lf 1744981) (lf 70926889394241) (lf 819738698689216528)) (node (node (lf 97318524510351) (lf 8707908139066776682552) (lf 97318524510351) (lf 97318524510351)) (lf 17181712592) (lf 3375425) (lf 1080980466318344208)) (node (lf 9076626847213796245654) (lf 15906726059) (lf 3416479) (lf 8855364980474223640600)))) (node (node (node (node (lf 4630683653) (lf 8264961087021922041886) (lf 4630683653) (lf 4630683653)) (lf 11584834533905444192282) (lf 16175194319) (lf 123156241842192)) (node (node (lf 31337759285257) (lf 116553870213178) (lf 31337759285257) (lf 31337759285257)) (lf 7181295691) (lf 66528306077753) (lf 113262784528442)) (node (node (lf 15637815461) (lf 9002803816279254106120) (lf 15637815461) (lf 15637815461)) (lf 2023575) (lf 3227925) (lf 1116979577059786768)) (node (lf 35737416622125) (lf 7315693605) (lf 3359063) (lf 83566776385560))) (node (node (node (lf 9740205143287027277828) (lf 95661806960684) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 105015642808479) (lf 70926084153393) (lf 83567380529176)) (node (node (lf 104464276177038) (lf 113258019799104) (lf 104464276177038) (lf 104464276177038)) (lf 1071971074416656582) (lf 2056315) (lf 136350381572160)) (node (node (lf 15704875170) (lf 9003056021156922195982) (lf 15704875170) (lf 15704875170)) (lf 14564368537) (lf 3260711) (lf 1116988373152940048)) (node (lf 11289920815357227327522) (lf 16577798375) (lf 3309923) (lf 7600878297068635340824))) (node (node (node (lf 113261375897743) (lf 1008922871206674476) (lf 113261375897743) (lf 113261375897743)) (lf 1613893) (lf 141303419117745) (lf 107212987432990)) (node (node (lf 417827) (lf 950352988990685192) (lf 417827) (lf 417827)) (lf 15101206735) (lf 16577847487) (lf 1117009268907638868)) (node (node (lf 61027123601455) (lf 9445561721537805353002) (lf 61027123601455) (lf 61027123601455)) (lf 2056403) (lf 3277107) (lf 109955995140112)) (node (lf 31339772796967) (lf 15638241481) (lf 3277173) (lf 1008889885857677336))) (node (node (node (lf 1243039678052057092) (lf 1080959576402952238) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 1646665) (lf 16712114405) (lf 123156241842220)) (node (node (lf 10847144912192639614982) (lf 1153037514493132842) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1098997070630109380) (lf 70926084087873) (lf 927825091356721168)) (node (lf 131403519221927) (lf 942183) (lf 3522881) (lf 1117015860944044048)) (node (lf 66524816023607) (lf 16846250155) (lf 3539325) (lf 8855392002071987912728))))) (node (node (node (node (node (lf 90119) (lf 9150666008041444212760) (lf 90119) (lf 90119)) (lf 1405189058262908952) (lf 16175177963) (lf 83567380201488)) (node (node (lf 10268893331) (lf 927841584031465526) (lf 10268893331) (lf 10268893331)) (lf 44535120437257) (lf 8121147507) (lf 878301994572759086)) (node (node (lf 15503515783) (lf 7674584199774221926408) (lf 15503515783) (lf 15503515783)) (lf 974919) (lf 141303889133792) (lf 83571205406736)) (node (lf 131403384971431) (lf 1876131) (lf 3293509) (lf 711652306961285144))) (node (node (node (lf 9597689991) (lf 954849988058808350) (lf 9597689991) (lf 9597689991)) (lf 35738356244535) (lf 16040911055) (lf 136352529055760)) (node (node (lf 972878684850667656) (lf 1008922871206674490) (lf 972878684850667656) (lf 972878684850667656)) (lf 15906513093) (lf 113643491687329514818043960) (lf 109962102112320)) (node (node (lf 15637815433) (lf 7674701293364533772296) (lf 15637815433) (lf 15637815433)) (lf 8120901717) (lf 3473695) (lf 4295327760)) (node (lf 62125695688721) (lf 16443580645) (lf 3359067) (lf 83571205570584))) (node (node (node (lf 2885804043) (lf 1080963973643681836) (lf 2885804043) (lf 2885804043)) (lf 35738356228145) (lf 141303419363565) (lf 1008895936929988632)) (node (node (lf 4362330129) (lf 1080987063388209216) (lf 4362330129) (lf 4362330129)) (lf 53331750412361) (lf 114852675792889672658419804) (lf 1008916280780783688)) (node (node (lf 59926672416805) (lf 6789167521225479897124) (lf 59926672416805) (lf 59926672416805)) (lf 14564270233) (lf 3457325) (lf 954863182198259728)) (node (lf 1089971177395601554) (lf 1908841) (lf 3342697) (lf 819738703387082776))) (node (node (node (lf 44533509398543) (lf 136347764326444) (lf 44533509398543) (lf 44533509398543)) (lf 14295834821) (lf 9445818464106941382832) (lf 954870333990141982)) (node (node (lf 1351717) (lf 950352991003951142) (lf 1351717) (lf 1351717)) (lf 16175079633) (lf 137455464202430) (lf 1117024662070427760)) (node (node (lf 34637770711055) (lf 7231979457584931782704) (lf 34637770711055) (lf 34637770711055)) (lf 8389369941) (lf 3277113) (lf 136347495432208)) (node (lf 30239992635415) (lf 9150666052579048063176) (lf 3473785) (lf 7822320290746845429784)))) (node (node (node (node (lf 1204359) (lf 86865713922078) (lf 1204359) (lf 1204359)) (lf 16711622839) (lf 62129856929839) (lf 100066497314832)) (node (node (lf 10671546515) (lf 100063880151094) (lf 10671546515) (lf 10671546515)) (lf 99135754527527676485877768) (lf 2023667) (lf 100066497396790)) (node (node (lf 11208532105) (lf 7674611221371986198536) (lf 11208532105) (lf 11208532105)) (lf 2023641) (lf 3252619) (lf 86865311154192)) (node (lf 105015105872015) (lf 1990891) (lf 3490121) (lf 7822131139562495524888))) (node (node (node (lf 11208351879) (lf 86869740617758) (lf 11208351879) (lf 11208351879)) (lf 35738356211743) (lf 1974385) (lf 878288798956634136)) (node (node (lf 3959644171) (lf 1008916274136809536) (lf 3959644171) (lf 3959644171)) (lf 129756332376260) (lf 136905641238745) (lf 116561319460928)) (node (node (lf 1044936280432214152) (lf 8707800026287440527368) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 6510288921) (lf 3227941) (lf 136347495268368)) (node (lf 62126769446929) (lf 16443547845) (lf 3408225) (lf 7822203197156533583896))) (node (node (node (lf 43433863553039) (lf 109955995140140) (lf 43433863553039) (lf 43433863553039)) (lf 8657575993) (lf 141303419363505) (lf 1116982327987077144)) (node (node (lf 6509764625) (lf 131949717749824) (lf 6509764625) (lf 6509764625)) (lf 53331750412305) (lf 14020088513050675347548) (lf 954876383787122766)) (node (node (lf 26941189349415) (lf 8707908129171172032550) (lf 26941189349415) (lf 26941189349415)) (lf 680011) (lf 3506479) (lf 100063880069136)) (node (lf 16443138213) (lf 13282196222757368004680) (lf 3375473) (lf 1008889885857628184))) (node (node (node (lf 10035389090457605750792) (lf 1008901980485582894) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1630279) (lf 9224480056519836713138) (lf 1080971123556745246)) (node (node (lf 10773348923200854310916) (lf 950363986388828202) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1728707) (lf 70926889590849) (lf 711652306021711888)) (node (node (lf 91277957943850287122169870) (lf 9002866888664269963312) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 106390194929471084095537232) (lf 3522875) (lf 109959484866576)) (node (lf 7010591510958326464662) (lf 7181262891) (lf 3219847) (lf 900803496679899160)))) (node (node (node (node (lf 1409359877) (lf 8264925058224903012382) (lf 1409359877) (lf 1409359877)) (lf 16711622809) (lf 13503521126143666995246) (lf 13086752784)) (node (node (lf 1253401) (lf 1008906380411404342) (lf 1253401) (lf 1253401)) (lf 8560262142083443769540) (lf 2039929) (lf 1008906383028650038)) (node (node (lf 15637815463) (lf 9445498652451324379144) (lf 15637815463) (lf 15637815463)) (lf 1728663) (lf 3293449) (lf 954849988058529808)) (node (lf 8781505959783715651750) (lf 8929278100447367282850) (lf 3539279) (lf 711652312329994264))) (node (node (node (lf 9739988966106397196292) (lf 9150593953745941037086) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 34638576082975) (lf 70926084202545) (lf 107212584730648)) (node (node (lf 10671538318) (lf 954876376337989696) (lf 10671538318) (lf 10671538318)) (lf 100949364644900102929465358) (lf 9187586568371679461560) (lf 123158389325888)) (node (node (lf 90068884532267569981440010) (lf 9003056017858387312648) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 15101272277) (lf 3162407) (lf 95661806960656)) (node (lf 16107577518) (lf 7047274567) (lf 3514795) (lf 819738698957897752))) (node (node (node (lf 95668115988614) (lf 131948912050220) (lf 95668115988614) (lf 95668115988614)) (lf 1614019) (lf 141303419347153) (lf 107212987269150)) (node (node (lf 303139) (lf 1080987064193646688) (lf 303139) (lf 303139)) (lf 62127843385361) (lf 17249001711) (lf 1008922875703066708)) (node (node (lf 34637904994343) (lf 9445525692740786323498) (lf 34637904994343) (lf 34637904994343)) (lf 1007643) (lf 3162419) (lf 131948912001040)) (node (lf 134152768077988) (lf 16712016103) (lf 3482023) (lf 900803493190172696))) (node (node (node (lf 46730922074117) (lf 8265096203806836424750) (lf 46730922074117) (lf 46730922074117)) (lf 13893181639) (lf 13724936103172250681444) (lf 107212987924510)) (node (node (lf 10846928735012479320070) (lf 1062965521945559082) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 64327135043605) (lf 70926621089889) (lf 83566776221712)) (node (lf 131403519221931) (lf 843877) (lf 3408193) (lf 1117009263874179088)) (node (lf 9076653869361651826838) (lf 16846282987) (lf 3441021) (lf 9150512885654113337368)))) (node (node (node (node (lf 4630814725) (lf 86865714036766) (lf 4630814725) (lf 4630814725)) (lf 11585104751532957909034) (lf 16175194287) (lf 123158389325840)) (node (node (lf 3825410057) (lf 123151745286202) (lf 3825410057) (lf 3825410057)) (lf 1695947) (lf 70926621024313) (lf 116561319460922)) (node (node (lf 15637880997) (lf 9445525674049088651272) (lf 15637880997) (lf 15637880997)) (lf 1108004269683425430) (lf 3277077) (lf 86869740339216)) (node (lf 26941189365777) (lf 7852564549) (lf 3408215) (lf 83567179038744))) (node (node (node (lf 10268778631) (lf 1080959575597105196) (lf 10268778631) (lf 10268778631)) (lf 12819292335) (lf 111225898279995991998988336) (lf 107212584779800)) (node (node (lf 104464276177038) (lf 1008922871206674496) (lf 104464276177038) (lf 104464276177038)) (lf 936862535504150670) (lf 8389615675) (lf 136352529055808)) (node (node (lf 128654538793122) (lf 828755793682972692) (lf 128654538793122) (lf 128654538793122)) (lf 15101272265) (lf 3162411) (lf 95665833492496)) (node (lf 11289920813158002606098) (lf 15638257863) (lf 3178857) (lf 7822239225953552613400))) (node (node (node (lf 1140973577) (lf 1080987063388209196) (lf 1140973577) (lf 1140973577)) (lf 55531042054213) (lf 9445818464107210014928) (lf 900809546275553310)) (node (node (lf 1351843) (lf 950373879711924232) (lf 1351843) (lf 1351843)) (lf 16174948559) (lf 140754267586798) (lf 1080987066810892384)) (node (node (lf 34637770743847) (lf 9445669807928862441514) (lf 34637770743847) (lf 34637770743847)) (lf 2056395) (lf 3359031) (lf 113254932676624)) (node (lf 65424767508531) (lf 136905372803273) (lf 3252619) (lf 1080947480969347096))) (node (node (node (lf 1237015) (lf 1116988373421981742) (lf 1237015) (lf 1237015)) (lf 57729259987013) (lf 16712114389) (lf 123158389325868)) (node (node (lf 88859811120685952352403462) (lf 7674485120582419595272) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 118761551708356) (lf 14167680478939081080896) (lf 954846689523597328)) (node (lf 105015240155279) (lf 106994141370981130044981282) (lf 3547567) (lf 123153624596496)) (node (lf 66524279136281) (lf 15772246187) (lf 3383707) (lf 9150539907251877609496))))))
set_option maxRecDepth 524288 in
private def p15573 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x6c076483f805e04222dfc1c912460924104849b0b7d20f606b85630ace17b42e685370a6203e407b8377000203b22edc07b120e051448781710271170e0e48923093a16fe0e689328b0b0fb40ae4553926223fc0b2c3ed02ca10f6023813481d301ec48380d701d1058647f80fb804a058406b858501f60ddc1bd80eb087a154a2c2c0d70a6e14e42f685ef0a56150407583790aa503a607580e9073a043449745578392248c4bb82028aa7011c0b0813482bb058c1dd815c8a1f035c07443e5868a0f9425b414382e205cc4848143124d142e2f6852b01d912ee1bd80fe850b0a14494443d932614aa1d6c07b120e24cc1d0840b075a0e944948285125910ee2d5858687a30a941b042f585460d82103c2f702af26bc49741558a86177c29780ea82a703941c4838f0212003c0e340db829a03940aa8109001e00bc0e388ff071e054c06d4155829a0e241e1813f12620554487414f81ca01ec4838141028e243c099c997125d047e00d8902821b01ec483801f135d036e09f890e80f7036c1bd8157040e01ec0a781d91346143c490407b823e055c48780db07da24c41f5892f06f60444496810d124601ec10389190396075449089330a1e12740ed8927032210f441f8841088e12ca06dc55306fa0ddc08f8111125a04344918157121e036c1038919039607544908903126601c424e813302a2053c49381d9087606fc2ab850b0b7e176c17a83d08267047c0868923022224b40ea8933093a072c4908553076a24c403d8207123204cc4938191049a20f2259c4b3061e12ea099c11f021a248c0ab890f01b601ec1038919048e26840ed8133040a266c29f4553839624842a9814f03b2143e0ab890f01b60754481893300e211ac2c2850e8aa7072c490811f022224b40ab890f01b601ec0ea8903126611ac1cc850f0a1614fc2dc813500160dfa287c11f021a248c088892d093a0e642df85db079e0bd623c827d05e914362ef85c2829f047c0ab890f040e246406f814e8877047c0ab890f040e24640aa8931022210f4496414f82aa054c49888ff078600bc4be411f83a2055c103814f1212243c06d8923023e072c49081dd01f214e4286855902ae243c06d890300e206fc235899e82bb036c29b853f01f6001c09a411f86fa081c0ab814f1212243c06d843b03962484481811f00e2001c0ae45098182080a21dc9090876248a231c931032a23fa08fc157040e053c484890f01b601ec1bd837d077204d449685410a86047c286850f124614e42ad81dd131e03da1ffc3ed126105760df899101ed0036284800c82af081c48c80df03a2248c0ab8247124e07540e5890312662484038846b01ba057448489ab03ba06fc2ac850d0a7203e41dd8931031602a20aec1d11246081c48c8157048e0574493415782ae249c1ff890902bb06140ae443b83ba26521ffc0d902ae249c0e8892300f6081c48c815d029a062c0c488ff07fe14dc2858553036626e4219415d81be04e20abc1d11246081c48c80df1376142c29b815d121203640ab81e1028603e41dd898882bb0574231807b040e246406f843b108e26d408089bc8877044449682071232037c21d8435125e24c41fa8187027526d641f8101108d118e0e8892303b626520aec9bb0a1614dc4da81d11246081c48c83f507f624c4231815d0222242406c81e1077603e24ddc07b040e246406f8553137610bc0d9814d137b05744c449bb80f6081c06f8857137210cc1fd813c9373037c4cb49b781b207740de43ff829a050c012892707fe03ea4dac0df027926c606c814d01f203ec0f28025124e062447f43ff8776062c4984143829a03640f080f901ee0eec0128931031a23fa03dc2071232037c46f890300f6007449482ad028501ee103891901be237c03d8143925e050c487839f87fe04f41fe836080f7240c0ea81cb03a224cc490892313620ab4494839f00f609924d9c06311fd26c617b89af855a24a2132c253073e0bdc13245858a16155c0df45818bda155a288c4c108dd01ee038846b01ba16042c2850b0a22155c28f85dd037e11e40ff807a935b17bc2aa49ab829a081c48c80df02b626224d4c5ed0a6d269e287853a934b0fac099443d887a136449a43f387e20fcc1b049a3921e24640a7815103da249a103c10b040d268610d8994840f081c4cfc1d5126505a60af8169121d2676288855c82d305340b48988933717b42b1499982fe06da17ac2f505ee24a41d8c257076209b24cbc3f50279081e4848207132b072c49049938bda14fa103c1191246077406c846b120601c40df85570a16158c08e892d093a25dc10349918a7217bc2ac498f801206fa4c6c1730271262e2ef852e87ff0ffc09e4989815224c24c3c33706e1261606d802502c203ea290c5ff0a4124ae01183b901f50a16129801f04ca0984495828505ee240a4c1c6fb0eba030c389492b92660a1449549818bc617942bc458d8bae16320a7c9091232053c487497f8f1a1e4c1e487948b330bb419b831e857f0a7c15f43f9877203f21fbc3f907ee0d821e9c5f50b310f461e9837707a1165606f80e10259144e289859481530fec09f40a181520c44050497d832604224bdc043053125e619a81ff094920de4bc897b106e031c3be497b8196034c38e4979905a2324064876692ef240c04d8922886724c449784331231) (q (ReplayFast.packedGroup 6 0xc490821b121e038c46f839e800b002c493814d0006248403d890701ae003c49983a108d6001c10d890f02ea05c40bb88ff121224c401281e5077603fc29b85390bda17bc2958559037e0014076400780062484007893308d601ec483800b124e053406b8031121e001c484817b01b623fc02381370a86177c2ad81bd03b6044c49140078062243c0018921001e24cc235807b120e002c493814d01ae07940de855d0b9a14f42a2811f11fe060c49883ed0776001a08fc047004a12ec09b403180062484007893308d601ec483800b124e053406b817502e205dc47f89091262079401283bb037a264407f400f80f6241c018800f07460e740ab403187d20dec08f8931006224bc1d5844b0815047e1f483ed121e0436071813c81b705c40be83ff121d003e00589270006248400780db03ca24240be8931076a045c49640db8016249c0a68003124201ec48380d701b624c40bb817d0306243c48488ff0436009402381370a86177c29d80f681b70df40058927029a000c490807b120e035c1dd890902e205ec48788ff0436011c09b85430bbe156c0de40318016249c0a68003124201ec48380d702ee05f40c1890f121223fc06d81e5004a150c4d380fe801f003c497800b124e0534001892100f6241c46f80310bde150406d890f01c60e7a06dc0d7043605144d240318a72003c497803103a6248a018c00b124e0534001892100f6241c06b8143121e086c0a281551349003e0058927029a000c490807b120e035c08683ab001e24b4018890f0436036c484817b11fe011c09b85430bbe14bc03d890701f7035c07640db8016249c0018921021a053403d890701ae079414280f88063002c493814d0006248403d890701ae05d40b8817707ea23fc4848931081600940f2842f07f214ec2ef85cb082d003e22a83ab08160fc446f83d0800f03fc0038136801701ec48380d7001624240bc81850322063c48c890f126223fc0a0815d02c9002e03d8907001e243c018892f028a002a018c0310017003c005890e8063003c487807b120e050448c817f030223fc49883bb130a14dc2f6852b00f6241c06b810d01da0e8c4d7400f8006248403d890701c605cc0c5891912620eec4d885370bda14ac07481470265002e074852b0bda01ec483858501f6118a001c07b001e0724094800b01d214b42f785c10a5617b429f800f12320724072807b120e035c001892703da036c0a88153029e04fc47f890f008e059409a893106f20dec1f583c3125e042408f8031057e10b20a8c003124e002c074852b0bda14fc03d890701ae06140c8818f0aa6243a0a7c163025d000e0e4892300f6003c48c815103b2036c123800b01d214b42f7855503620394001812f02c626ca005c00f029e2462001c00f123205440ec80db0392248c123807b120e035c074852b0a5a14cc2f685ef0b5614fc2aa8587036606c40c3890f040a23fc0c989310866002c1f68435086e04d44968935000612b449982ad02c2240a102c00f00c624620c3c00f01ca061c4cb843282a30724491800f1232091c03d890701ca035c0a8814d040a243c0c38997125e10cc1ce81470366081c075420582a205340e48923001e2464123807b120e0504074852b0a5a14cc2f685ef0b5614fc2b285550b0e08140d981b1092e002c0c989b2801710bc48c807b120e050406b893108660fb421a8135125a000c00583c1074a0f9c13e82ad12520e8c1304169854a0af20a8c00f123205a448781510392248c123807b120e0504074852d0bde15540d88565040614ac2f68571018208ea103c9ad0a59058e1e0883e82bb150c2ef852f01d1047e0e48923085e111c2228935125a127c1e5400f823e072449180e500f6241c4c6890f001e051449781cd108e24cc29685330bde16ac2b28587075a24d424d815c82c30994494415d924625dc1278208801f039408f898d121e01ec483800f02f205fc0b08908801f003c0ae8930801f072403d800f036e1134096400f823e039403d890701ae07b408b83c3125a042426c839b0b86003c49a80eb038e14c4481846908da173449985dd08ee11e4262820682bb039408f898d121e01ec48380d702ba23fc0b285430bbe14bc423415d81ca047c4c6890f03920574017890902c625dc050879882bb047c072898d121e06dc21783ed00f6241c06b805b056210f4497839d01d614ac2f685c902ba24240f684150766042221ec1c91246116422a8935125a093c24f8859039a12ca1f9c3f502750a1628585368493123418f416981ca04e208fc07b124e05a40e4812d050a0fcc49781c9124624b40e68933093a01ec483839b023e14ac2f6853f087a14b42f785c1036e113c49a84b30492216221ec07b120e035c0a6817102f6243c47f83eb0879113e03d8907073610bc22783cb076a24c21f9c07b120e249c0b4892d0736047c29985ab0b0e073422d83ad91be11641f983ac850b01ec483892702d224b41cd811f0a6616ac2c381c9025a03942ed892f039a0ab4142445b924e072449a8169125a01ec483839b023e14b42f7856512ee16fa08fc07b120e035c08f80ec82d3072449180e500f6241c08b890903c205a441e845b126a09242ab445b88b625f403d890701ae03e407b83bb004a24c447f8183036d25f629b85ed0a56211e03d890701ae073449989030742) (ReplayFast.packedGroup 6 0x98e1ee8269052d036e131853d09d2099406d442787c212ca211c42708460e5a29ec0db04c614f429fc343130e0aa417f453d81b6098c1a1853d06e50d6625f83588a7b214c42d82630786213c06d834306e20b74428827106d60b9c42b832505d6064429d8843101e020c281885908e60f2424584a1085310a42f4453b811214de10980a48a5f088423cc4790bf9098e06d82630cf219ec296c33d0a3f022c10980a5010e0052248c21301410fe619e8004814709dc15e408b807e022c051428d88c60e7c14643df807e022c248426387be13a41fc885501b619e433d885b09da098c42c421986920f8410c84b880a3014400a442d882a02dc121805a87bf10b4427885507be0b5439343df90b60fe442a885306c60c8c1b785af00f6147c1ef885a8a3f036c33c867b08e6216410bc349042e0a1219dc50106750a1624682848a3b123426f43f990aa10b4427885705a6214c1b1832301b6216c27881550b62118c1fc8859079211cc26384ab006607e405043f987f2203c06d85178112142e1a4821901490fe61fc885480c30ae403084408a130f6c1cb44c7873e118c285449186920864053447f811202da216c0db10aa010c06d83470146022440783f981921c9a1f8c21701410fb6015812a87d70b9c1ba42a385da0d8415182fe81b71c9c3cf80cf10aa036c162849108fe0dd206dc79f01b60ccc1fc884e81b7036c3cf8727019e2154148c2e707e1036e393879f019e215442b80db10a60bb419b837309d20fe44278035085a21641e483eb07da179c2c6829104ba0bfa216c0db08590fe6393879f019e0f0c42a40db90ae1e7c39380cf10aa216c06d834110b213ac1fc40db8e4e1e7c067885506e613a442d85090e4e1e7c06780db10a90f661ec84c68a1321641fcc47307da0fe42f043ed8f3e1c9c060880f10b60fb41ff80b90482210a1fcc07b07f11246162872705b20b5c42a8491109d0c7618e80b889230cfc1b843f986ce0f7a0f9c095092a09040f94309804e0112147c3190971071624881c507f1070e184858d051d024604881c286f707fc1bd43ed862202541f685088a2309c415a450b88e605461e4815087570eac205450987fe210a26cc5130bb112ee04780148387070c039449b853e0af223fc50510ad10b6180885287ef023c03943d587ee10b20abc4f702ad0c1e08081f6851b1284183828c87a30d4c26642e182020702142c50107a1098e1a483d4840b0d9410240318a0200c20dfc2e1050903de06c80f681bb03740df40f981b203e2130c25304c103ae129826281af035c07542b586d60ad217dc2eb05f50be617582f886df0da41b740b586da02d215cc36b05710ade1b582b688f315fc2b744298b6e10a223bc5b70b1d11be2ef851c88db17bc2c1446b8bde14b2234c5d70a8d10ce2f2843288c717942f144358bea10d21acc5ff06b1116e2ff856888b317fc2a444558ae6171a13ac5ab04e9113e2d58516888f17342b344458b9a147a21ec5ed087900362f6800c86ff16ec1bf443d8b720dfa21bc5bd06fd0d662d38358886b16a41ac43098b460c22219c5a1061110a62d28308884b167c18442758b1209d220bc3b901fb036407e415586d2055220ac08901710ffe24589788153038c054426d84ae09b21fcc2f108dd01ce179807282130384084413981c604e2181c2ed06050bfe17682fe8277038c09d41c781ca071a1e1c33f0785050e247814287eb0cfc1b943f389d2054a1f8c50506e9047e26184c1083600c408f84b28677123425c430186760bb423f830087db11cc42982ed07d50f7e1ef84ca87d711c418043e98306148a1efc4bf10950afe15f858a87b3099c2fd43d5891a085c1e8c4b5097211ec01843c385c60dc2102c32d09da081426543b58bc212820dec20d03790eb64c08250873f17942c5437b891612a21bcc271051d0bf622185e3057f17942e942b1891a12d2142c277029d099e2db859a84cb0d0c1b9424b8bfe1642123c0e307e5001617680048477175c2ea42398afe1542103c5d70a99002e106800a840b12940edc1db0be507c603d857683df0a7c1b041ed883e141a0b2c2ed02c9076e2fa85e0838307bc18e81f082a3054425041bd811a06ce19e80a483270bac23982fa83230d0c0c5c08d041a02920c3c095048202e20c2c1e9044215840c1c5f50ad505f62ff855e82ef10940b8417584e205ce2ff859d061105c62478493072d059619e830082c715fc2be41618bae164a0aec33102af0f24254415586560b4c1b7415386820dca0a8c307051d053e20e82bc828b130c260839682870bc4288414185da0c0209fc2ed05f904f62db85b4826f090c09ac41f09c900c61ec8030826710942148396823f11ec23e839681ff12fc26540ef8832106c1cb40ed868a0f7c25c40e98682036e281837280f717d42f9404781120292018c48d07aa0e5c261841909bd003e2da85b70bd1002e046849503e5001e246847f067612d2002c26705fd000e03d8907000a24640018141028e243c49780e3132d000e0078007000a24640058927029a000c49080311246076c12380e90a5614b42f685ef0ae2159428482388063001c001892100f6241c06b81d312660e842358903003601c4018400f800a246400589270496003a018c0ef03821604295400f800a24640a681b1040e03a2003c00b124e))) (q (q (ReplayFast.packedGroup 6 0x1e22ebc0db019a0344396456186561e2c2b087dc85430a8416144b5935216042ad837d01b902d60558083046a02d2253c473094d0ff61a484b482770ff409d4219891a140410c45c190ea13c4438454786ca13c423644c78646151a030c2d100c10c9619284c6817b0b2c05e411f8a02047a146c33105190a3e186828e8943107425045a5835a036a2a0c7e309e21f7a29fc8d109e22332250c29f05be1a1c24d445789421d7416c88b08893115c22444a185aa0b4c3b2448f84021eda236c4bf08061332160c29f058110de14f843682d30aac0b4444388da17020a8c03502a10b6e20181ad0885028e14f82db01451226098816e829f0a7c16f814e837f0a7c0df4143828603ba243c20b0db910a624784e087df00641ce80fa871307f410087c084630eb40ae422f845e08c21bdc41309b10d6619a81ff091610a212fc4e109be107c12241e98712102a0c2c027002900f61938540801700f40c283430016031c24b8371058a16941e186ed0a7e097c24581fd01060d6412885750af205f423181e903720dec0ae86190c3601ca1bdc6210c4601ca1acc3430dda0f0c0cd82130a6e022c1c68087002a188c0d5860c84bf1c8c3a587450e8e06ac20183c908e6175c1a54185807a002c06580c70e92187c30e848b03fa08bc0418755015612fc0c280b1837201ce10980a1007e01cc00a403d80160dec06180c701621bd43cb829103fa08bc1e1870313060f2433c81ab0b1d002e01e8191019600f40de80c7092e02c4251836708e61d5439680ab045612fc07f85f108b6002c11181310e7500f61bd81d90186031c05886070c060f0c14886f713061c0c055822b097e0cc41e487970f321bfc175836701fe17c42fd85f708b60d641338463044608841f782fb05f21284038825f0912121c01e80dc8f33261c17f82c504ba163c1a784030bee0d2a3cbc47108e6164437f437b81860dea393c727034606943c147278e7e06bc43e41ed833a06a439f400b847e07b400584bd03720882240c47301fd07b624a823f03d908c6118886884d7120413583028ddb0b9c1b846dd8202125411f81f683270d9c0c9468786260d8233dc331079209c417584288cf30eb4182467586ce03fa2c9c2dd0b26126a2ffc2dd06e1003e1b2832d001d136622084d9057117d62fa82d105ae1f922fac6fb05921bf22f9c7eb0fea0b2c38145ef835e1cca17ec3c909160bf22f6c1f104a1154624585508bd30f241b145e7892a08fc27345e5892a08fc09a4435886a148a252c48b03fa12922f1c3a507cd177e23984ca8bbb12040a041ed89c207b427345db870a0e2c1f343bd877a0f9a1c6c387071a038406f83e70255176601380568893112426f45c98baa17222ebc4930bf1064e1938192871f251404c893887070e0c1c784828bab026c04f89048b9b04c40a545cb892a13922e4c943013224921acc36d06b10fb61f6812e84f309e41e243ed87da011210fc09b043d171e23881648b8b04c411145c383b60c122dfc1a503561e622dec1a5035620322ddc25103e20d2a17ec2fd095116e606088228b6f20bc3f180c10ed10c7e12c82ef063d16d63ef85ab905603043b24073810e01ca2d4c30b062e02922d3c0e501c207d22bfc0cb01a61c7a255c0c70efd128e25180c701a620ca251c71706ff032c3b9403d933a0dfa01dc03b000200f2182c4a3060a12aa1acc0ab06b10c1e193857e842308fc24a808d04220c1a2d2c22b045e1d022d1c6750cee00522d0c0430921167e0d582508b3b11c42c8459b8f2e031c3834593861a0dc22c8c337028108f604a823d0171163e37880c70f0d15260d4825086570cac1bdc0c701961c02195c79101a61bba0abc32b02ad0d8e19a837a86af0d8c1ab44e3866a1522249c23b0885123e249848f028a03bc271458d8b1a13d427686be8b1b1b0c27d86ec84930bbc12c83490491162e2c5868904661a422c5c229044e1a1a2c4c5450bf5161e12b82ff866e0bfa2c2c2570add160e19283310db915fe239821e8afb0f2415f45738ca20f24320457184ae09641a3829887c70d1c12b825907c625ea2b7c33d05fd15ae12d82ef06c115a612d8259029d159e09380a08acb030c335450989f213dc35b42bf85920de415f844287b3140428e435786460dba10fc36707b20bea10ec21f06ae0872268c3d70a1113260d68564869713241a584d08acb100c21f456181921be22afc8cb105e03143f140d981b224aa071c0e3021a0e4400a455d818620422a9c01b0796154c07d455b804603f2163c34909710a5613882c7056909b614a83a904d9149e19582c706dd0ede195836506dd0d3e19883c9051909d6008801302e1095619b837280a7014c00a416184aa0edc13a85c5079902f629381610a4a0db4026827108660d3c15a400586720012049c08f012602f22acc17109c9155e05c808f0127024c00a417789c205dc271455388aa14d2047c08f0171154625281db09a1153622785c48977024c25d4549864e0cc43f34429885212a20bac36b02e9070e1b5827103850efe02a80ba831b04e4086818d0986139a1dec3bf077a0c7a2a3c36305f5151609e836e801f1294007836e8a87178403d84ca8a8311cc252411f891a138408f84e48a7b0f04084443b85be119221bc42105830b7c16043dd87b612ca134c14509bd098621b843b04c1) (ReplayFast.packedGroup 6 0x132c04a85fb0bee0cfc23b846302a21aa204ac335073e1214245831f01821a4404a865c81c7038c35f439f899601ec1da4061876e1aec12486b706f2095c03084130d1210c435d86bf0a121adc16883570b5a148429e821107061a4432e804d0169018635d86bf0a121adc1bc82d107c61abc1ab85ad0b6216cc125839f0476018435484af0c7e010c2b883c70b4a1102257c0cf0d6d0f8e35b825707c501861688331079209c403044318d5e0f8e2b7853c876f0edc35b850504ca18fc00980c10cba04de1b9830f062204dc25743b784920de416784310a7a0f8c35486c30d7e095c27684bf076e16bc03d856f0bbe1aba218c3650d85092612484310a7614f429f454d8a02179229fc0e904921ada29ec0cf0c7d14ee1248616886303a412486170862032435b451f81921972218c5170cb9092629d851f0862092406386088493022c124853b0a3e031c30f453b849210c428b80e90c91147e124866b0862022c31742498492144606580d30c150926218824909ef034c30442498112092211ec095002608f4257c05b016d10d606680c30c15109e2468426886303a406880cd0c3d109e280813686f310d41bc80e90da50de621a843106f2190c3558257040212bc332869d0daa061c34a848b05fe109a257c3790c86030c355443586f2190c21a86aa88630de432186ab086210d606886d088631aac07486d309de1b52213c6cf081700f423985e100f619d21bcc37901161b421bcc6d506f21b4c12b856f0d9e11cc355800b0cca061c34e8695097e122c0fe820486f31aac124808901961992035c06b051600ea030c06106f10fce094853d025d0f3e0fd81fd0f490d66175835886ff0f3c3d3837f0e610f3e06d87310116034c431439181160f0c3d080db019a1ca21c0c32708e61542163c391058e13a406d8265019a036c1c087a509de1e9a1c8c0db07021cbc2778730871b02ac21a80b487030fcc163c38101b6102c1c682c709d20f3c21342c78702036c1c683cf08161a0c34282c7095e0a12163c3810722036c1c684e9091a0f3c16384308723218c1c0c381072212d63d1837f0e590e4625a8391070219fc33e8216896b102c06d431d84860c7409b43918722036a218c0d10f4d102e205886309fa2192205c4f30dd90f3e10a821301b60f3c277873109de03343d343cf81b60e1c3d243ab866202f21c9c0d30e5d0e4627a84ef10c10e3643184fb10cd0e1e066872e870313d406d437b80e212d21a1c3cf0a9a00e20ebc1d70b3d0c6e16585108437222c10d87c30116224c069874a8437222c066874a83830bfc154898683230d1425c40bf81ca03840e040318062117a02ac24300aa139c1af82c3063602fa043c0870a15057e29f84ed09ee233a086c215084d022e3cf819101c60d0c29d83430a6e022c043810d018e18943138014821b19c4339801481c7064407182650a0a0d0c3cf853b021a002c29b808b010e031c314862b002904362d0819b04ca13a43cc834305ba14dc248808b010e00cc10d815f021a168a0afc15f0cda0052086c3310792043400a866306f61952086c10d0cca0dee20182be8437198432f801483e30f2433c41d783e211b20c8c21b0322038c132850501b6084c2d08491022a075c1bd80e5070e0e4c35386b90d821a3c20583c9080625cc4ba81dd129d0dee07182650a0a124401983430a6e021c04585a101b6086c0cd879f04ca13a43cc82dd002a161436186bb0d521aac2c1822f880615f210dc3430f3e1af435f851e83af04942b34199809e0dea0cbc74f00161c320afc6eb0cde002c373410d8d021a14005865681c70d0c045834304ca1e6428280e303221e7c10985a10a6e12442d48047071a021c15480150ade0e141ca839104b6120c0e3810d03ae043c1b084d509a6065c0af86bb0b4a185a0afc72702be002c063862682bf16f433740e384ca14141a1879f0f32064410985a10a6e1244154808b008e021c16e856f04260e341d582ab01c600541c283950bb6120c0e381d7021e15ac26a84d30332057c10d8381045e162c34d438192820e0417b86da8757016402d8383848610520afc96512aa25340af896e845f08bc1c188190452204a1c1c227045a20521c0c96912da10c44b5422f845608ba10dc95312c6259c0af894a83d30e040f441e587060eaa0afc21b02be07944344527811a0224122444388ba06da1bfc0cd01b5057609d80a909bd03ae00b839905120bdc0758443079d0296052876082af12fc2e240a582ba1c5c3bc8157030e02943a9415d86fe055e3bc81570e2e03a4005877682af03a43bb82910eea13e40c3877902ae1d4a018c03109820f620abc74702ae1ddc0fe822702ba167c395415d8af2118c3a381570eee122c0fe80a502ba0f0c3b5415781d202963f2877306ca13d43a382270946034437f8089082a0294285830d068e1ddc3b581fd0916090c39c87eb04a215e42bd8463027a055c2938775029e1dc23f5c19d0e551f963b980d104261bfa297c4bf0a5e132a3cfc50304c91e661a1837084c310241cb425384a609823cbc2ad06051bb627a885e8dbb1634343c6b70dca13bc37046198c321a1c43c84ef10dd1a1e27a84ed10e5186643f887b09f621d2007c4ed001d002e277800a8c1b0e6c07d44b583ba12d2303c02700b5163e2c780cd0c07030c384407980e2)) (q (ReplayFast.packedGroup 6 0x23d400088e5002e002447480df05da0c5418b830b07620a4c479818503aa23840e881cb021e23ec25b806711da23ac0fa88e7093a07743a640178002239400b81d111d9005e00b88f511ba000447281f911c602741858317014e0bb418a81d511f612dc24e87ff05ee23c400c83b0802f000447288dd001223a40fc8315062e0c2c08881cb11c6029c47381f511d6005c04e837b0046077428a85630f3600dc0d4820280330c4c185801b0531002600488dd0002239400c88e3002e042c08c811d11ce23b447a80230772007c4788289007214544d480fd03ba073c475401f8046000447288e3002e0bb41d8827d039e00e419888ea8033006447d401b85520a6a00cc00111ca006408c88ec8033002446e88e3002e000447282ed013a042c08e88e711ea008c1dc8399093a03ac47883b104fa0d0a004c00102362392000c021003e0e8400d800111da00ac46e8019024a23d401280fb0a6a1154004800111da006c08988e7024a23d401588dd003e0e8400c80fb0a5626a406c814d036d002621780088057006c000812311d900961dc811311cd008600f800111da006c1ae831509be13840c088fd08e20c4c18581b708961144226812311ee23cc47a84b111ba0a6c26284990516234a00fc8fb0002074c476401b800223b400d81d311f5006e474801b028e23dc15688f1003e0e8400088ed01f614c422281c911d6238c03882f700f9006e1bf80210742000447680d70a621114471801b004a0724475402591c6036c038807900fa11cc1c3402180020854476401f803e0ab44784009879a117414588f2800307e400088e7001216a4471809b022a2374010801b062a0c2c08b88f50c1a14cc227806b11e6110c47e84b9049e127c3f04021862e05ec0bc88e1016e23bc02f80b30ddd0026474824d0012237404f806911ba006447481f901ce04bc01588f707de051c2998025089e008401b402b8002239c1e08019055a0e9447883a301f614c42998447089e082401d849704fa0a1c1f3845311e500960fc80e70a1e14c423584470aaa080c0d881d9029a0fca004c00111ce038417782f300560052000c2f105e600040ec81dd038e23aa000c1670a5616044d4800101e207e407381e1032a002446e855b077623e4012835311d100960cd81288013065409388e900da03e407b837d0012009406e88e111d603940c2406d862a0c5c0ac815b11c223e4013818500b60aec2d388f300da183a0cac14d01f203dc1dd802511f2065447041e181e20d7447a83b9082e03e40108025029a238402d812b094206da0b3c1e102cd000600081e187460e7447882ad11ed0006000853908d6059e07d801b11c5000647781e105da059c2c0852b0002105c07e88f506ee03ec00f801911e209b446e400185da000401180fb0c1a23741d188f504da23c20b3c8ef03c20d741ad81f701f2156c0a6816711ba238412b85d883ef23bc0f0831503f20c5c07881f706fa0d6447580dd136e002407b8229046e0c5c05c881a86b30c540fc831701e207dc17882f3038d0d4e22681b6830b0bbc1798184867f0c2c1b0433186f6145202bc01300ad0c9618c84dd05790c7e19384a682bb12540ae42e38ad201620cfc1a3033e036a0a8c33102a10b2e2758324852f17d42f94039813a00e212bc361062e02e2124c4eb12e108f641780e3904e11cc41640558856015204ac243077d0186239830480b3016434d8061018e184a030c06101c6016431b823d0d4202542b584bd0d3608040c386a50b0e1a34277869f09160d9c2398543007908f602c869b047a038e071809580b21962030c09500b21a840748060847b034431b409580b2184c069869a80c31a8c02cc06100b20254124823d019a095c33580e30c91095e1e18058847b016404a823c8493031c11ec3c30c3d01fe03f8480812b018404a81db81a213da04ac06100260254288413786ce0c9c25f84ef08e60e7a03fc1db0079016612b813700c2092402c86cb0d9213e404586410d960cd42c386cd0d8a030c23986750cc217dc0c38463094a1a4a02cc13700c20de4138808b04920dac0098059047a15ac2c3829700b6090c05c831100fe0dcc27482cb0c12194c328864d0c8a18cc0d7857308e607f41138678859713a406686270c46029430883c906b10a5e05b80bb062213541b940598116004c02282490bb60de41ca838500b2161c2418297018619cc33b860b0cde199c01a83c908e624da14bc395070a120c2ed86090ca61944317864d0c8a01342b98473127904de0308257011604dc21a8609018e18ba09bc505002604da12bc06104ae1b1c069861a84af095c14b801300b6018406880d30a2202ec3048527016d0a5e030825701a2034c28883830c11095e12b8296856b08a42e2429784921b841bc827100c2187c16582e3063e0a5c2ba857908b6092c23182b506aa0d4c19f82110d32122c0fe86e50b0a00f436c433f8d1608a42e2867e852f187c12486e100260a5c345805b04520cfc0fe8699011a031c05b866a852f0e0c14b433f8a9219fa18fc049009a11fc33542e3819a192212bc0610492095c27d8686852f031c33542578b1a1b82071c013012b022421640618c2e09241bc83b70d760184071863f0d7e095c12c8095078e0f24354833f05c60a5a04ac6bf0d8613ac2c386af08e60d9c25f833505a2) (ReplayFast.packedGroup 6 0x22c281806109d20784030808b0b6e070403080db080606b404585030a0a13a40f8826305560f0c00185b884c717240e980c1047a0e3a118c0c1105907c63f0817707860d2c3eb85f905ae0f2424941e181b61da43b386f90ea212fc20183c303021d7405283c9031306240bd41cb86d619ea080c2e1039604020a6c0050fad018613081e10a0a140c04584e900c2002437b86f10e0a09a40d58403030e1bd40fe822700d616ec2ce80a48013022c27481af04c6061c0a683910f4a1e743cd8009046105362748263030e06bc045840304ee05341e1825b0382138c2fa826d08e604842fb8463094a07c2136c4e30f7e1f9c0fe82fc829b061c27486370c6a1edc0a6806b04da1f3213bc403035e022c274864f0fa60f0c12d81c10fee17d43ff836708da17e411d843f082601443d942638116098c2018277097e05a400583c312fe1e3416b82db0ba201ec0bd834b0b3a1e3a13bc7d300161e22030c26103c2140c04584e900c2061c06680ef0e5e1c943918009091601fc0b1c1c1014903be20183c3038202941b3827708da17dc2fe846302c603bc100847300d60c141e4874481df1d3407781fb0b3d09de3ac8741040201aa030c2610a06078428284e9019a180c1e1827d08060604052836708da17dc23180c30e3a063410080608303060413b427d8eb2002c38742778b22074c2e4426183c21414281808b04ee1f4404588070c9619341308187043607f4245807f04da1ff213bc1e10a0a140c06686230c421d5c3c0820101861c6c0c3821b091601fc052826d866e0a8c26a855680070b5c01a8003036e2462118c227091608c20f8c7c50c621ef43dd805101661ea206ec74d0e8a03740f84269823a1c12131c7a500161e1a130c7930016201a12dc29f0bfe164c269833e83c3022c12d81e10a0603343c2425b83c2140c4054259819a06ca0f0c1c106fe141427481e10786138c12bc18704ae096406682010eb61dbc3a785e9044e17ac0b1859e84b303343c1425790121f5438387ef0f8e0f240fe8167044e17ac0b1854884a704c4126c035033e242a0f0c1e1036508b62028252841309fc0b9420386ce0e7a0f0c0cd0b35076605c831106e106ce38f80c30e0d05ee1b385de822304440b4c0cd018e1e52088c70501861c72017c44b02f605a401740e181c2041408840fd83b206cc07e81e0836706cc3b141f78fba07fc44441eb857a0c9413d826882bf1cdc39d84f50e7d05460af815083c313cc3bf41b389e21da209ac1eb03c1019e033849b063204d2096c045025904ee246813a82bf057c0d988c909e623620d9c4f9036506660cc88c883d707ac27984fd0dc507ae35984f10d81078637486df09ea1ae2017c02f00b504ee09d84de81b3036441541d98ef603f43b2415f89fa057a0d9c4eb119506c625d80b6834706c40d141518366054446a84f511b5054627d8150820b130c0a28559020a040c12241d1847e172a0e7c30d061e0f1413441c78eca1e0427787828367057c46341b183621e1427d877e836313bc27a877c83471da43b384ed0ec506663be80cd10050656437873b019a1ec20c8c0c10ecd0636389871d07921c6a087c8a9021e21e20c4c4730b8503a606180c7023a03a43824185818620d20c0c2ff054e261a0bfc3370bfd05e614685f682ef1f6c23987e082e3012418d4167891607f425441178822103c21e40df822e037a0adc473028d05660dc821c82a313e427788d6810b03cc04281ea829b07f4247414b891601fa0a3c1fd075a1292059c2d1079202ca03ec07d055d04fe24581fd00fd04ce38781210e3d01fe1b3807e80631404018412186ce0482097c017031904a620d8419083a01641cb412385ae054203fc4ef00fd01ae1b38380806301ac018412189de120208ec70700161bba08cc16503a606ca08bc227045a1cd200dc01b0779008e12180228227074c2c8406780ce05fc21b411182e21122038c25904b601c2011c02302ed043e0988860821709540524101820204b205fc23f0bce02fc07340fd89fa13d43c140f9858a117a07bc5f908d2052a077c74d044e1d62047c08f034606a4420408f8e7a0674397405184860254047805900a1007e12d801e81d70044022859481cf10ac02c813281cb051428e40df8e8208a439940dd834a17ba06cc0d909fa13d441d40d9907213cc41a40d7887e173c2e8824b00f60f4415b40a3814609dc1318422816709c40594057897e015a010c021085102ce0d38198814f0cb427e8365097e09442bb85790af601ec231813d099a12a421c836e813711e40ab409388e20ff203ec40704c101c6161805880db031c052406b84b2096c15e805880a30144049406980d2026404d890c80d3240404f893e80cf108421d4063891a064202fc2d90b11015e0ab840308b617c4267403b85ba0dd201bc561006e00ec06780c1105100ee2b080cd006d002600483cf109100e64ad895d0932256201bc561006e03440618718806f1d8c0628710805700ac27c84eb10e900ae43984f310fd00962e084f509fa21f2011c4c1098604cc2ac40218982130c0778558803f096402c8057083a0b0a00dc3a9074e04fa00cc31909c9005e0c48138801308041e7879a800300044728017024200044728017001223a406f818511c2018c00088e503aa23ec00c88f105da238c17b80a48033)))) (q (q (ReplayFast.packedGroup 6 0x10240e7405f88e211cc0b288be808b11c40b2823c805b08d4055804b005a055a020c5fb05aa151201ec36500be151a00cc41d0032053a016c3e9016900a60d68248804f24340e98914803706740a340098012099400481530036009c3b386f90ed200241fa80db07d60dd412a8765058a100c3ae8765079213ac3a884bf014a01ac0c4809d060d009e00481530036009c382811d0036009c382870709de00241fa86fb06ea0dcc17383370dee1c0c05284bf079206240fe81870de9009e013802904b213bc0884029804e006c0d9800907ea0fac088800902160804005827d031a12fc0c4402780120dd4173801b004e071c27984f90f09009e00d800906e60c4405c8243044a0cdc052832106ea0b9c0c383f5004e00a439780ef0f0100a61008473005203bc06e8721034a051a014c7570296086a013c78504ae0dfa00dc00902a6006c014802d007a1e2c01387d900120fd43eb82710fc20f2416b87e309d602cc3d687c901b601340d682db09b2173c206852103a202d43dc403d80120fd400d80290fae1f84016837506e60b7418880b90fb2090c3d680b309d61f8a016c009003600a41f587de805300240a98029003600f40b4800907ea006c014803d004e00b42fa83c90b36031c01e80450f1201040e0878e808304842fc823b05b61e1a01ec04500120fd41ba8373030e0b1416e831106420cdc05c80b7007a089412180490081011627c84f3101501060d780410f7a1fdc3fc815b0fe101060d7804110161ffc3d983670826035c20187a480830f2405987ab0f6a1ebc3d4848b026d00f63f787ed0f761f2c09f87e6805b031c3c640298052006c004815300120fac016403b820a073a016c80909de201a014c00902a6006c004802d018e0024014402d86ea0dcc0c382e7066e086c40488070fa21ff4015c48b03fa102a014c3eb0f25006e0048153005600a4066801b030213ac118402b8012054c00d80cd005200ac01a802703020ccc06d81ad08060304416857d104900ae00483f50b7100a60168035005200241b983110172089405b804906820cdc190837505ba0b14066801b030e090c01581a7007613ac45d88a304e2104c15c85970472122406d403b91a222f4462888f07920bac040848b038500b6014800906e60d04066801b07ea22cc27588b4805300241b98311017202dc01480cd003600b401a842f01b626640d6891e805b00241b98341066e03341fa88b3115a061c442889903fe122c20588b4804f002401d401b80360a4406685aa803700241fa837506e600a4173830f062202dc05c8243025e06dc06688b1114221c412980da8013006c00484e901b61414281808b0fc21be43ef8027066e164417f8005029a17fc238825d052e0182013c00901b6006c04585050fbe140c27481628037140c00480db0a0a00b404b803d006613a4020809f066e16442ee8113000a009c0ea804504ea0c2400d831909ae0a840cd8191066a03043b2875d045e1d7a04fc0410012027c0c8406b8eca1d443ae806b0149027e02083c3005a14140608009007a00cc27487650ea21d7405284bf02f617dc12d80bb0ebd024607f834b08062282020c00901b600f404b80290a0a00b4274882b105a1c4420180410b220bfc002847104ba027c4114041905a197432d823d069617ec2fb847708c6048c1ff8823103602440208014805b00f404b802903960026281808b005a0024134802d0116140c088808b005a09641008335005a022c074800904c2140c282803d006613a42c7827d0356100c25f83c30e26063415f81890e2a05fc0524009819a0984016808b0a061414004859a804f00140138044805b00f4045802987860042013c029005a1662008c01100260112008c0450022009c0d840bb85920b2a04fc34b07920b5c0bc406b859612fc2fb817a80370bb402283ed0052006a030c3c902e100f628181c10a0a01ac0c3808b00c216d4282808b01760f0c271806b030e018406d803d03f213a40b181cb080607640f485e303ca040404f81b7047e038a080c0a50ea211cc25f821e813f06b404f40e3820206da04fc0c1013e038c48e41d980c2036c03581870396100c2ea803c83971da40c0c0c1105d01ae030806b01b505c63f187d705b60d3c2e9406b8a0a018401e80bb011601ac1e184e90382096c271817103fe223c3a18885110e100c0d683c9006a0afa0b8c4e30fc61f5c3e481770f721f6c25f83c90916080a035c06b0fbd058e37c87e3035a100c0f840bb80c21414466876701b606b41e188b305ae00f4274808b11a2228c3f08403097e0ccc001818105ba230c45d80c105d60d9c1b58271105a13340c385f10bee17e4446845b049608ec04084c90866104c0f181df10e60884121835502e202ea035c1ff043500f628180610a0a13a40f0818700d6233c466821b091600f40e088c0807b0d9c239803d0bc201ec07f88a080d707840c3850300c213a40e587690ece1d0c0b1806b0806036a0e5c1c100c2022c0ec87e303c2061c44780810a06234424588c509d20f0c12d88b5039622f20ecc1c109d20184281808b03c2061c06d840304c606b428283c304b607642e481d3071e09b435e88b300a200d40db891a84db11cc35688ad116e0144059886c83b30aac15281d906e2135419f42638fc21f6c03587b883c3022c03085050b6a) (q (ReplayFast.packedGroup 6 0x1400488cb105e03243b440058012001400b800f1152034c3ac400f801e006420a8383011204e423f8017000a0024047801b007e034c39e8131006500fe1c180890272105423f8009021e00ce00084910a6e181c18681ef029e1354016c1b712ad006e1c1808f0272061c27984f50c32225408782130922093c4a8893f022a049c08d894912b2251c07a839b0aa5006600b80050012066406880d30e09005e002800f114600244648767002e022423f83830232230c1918019007a00cc4664019801e005c1c1847f011200240198150802f00143b380091192033c3f0400f801220dc002c02d000a022405c8225030e0e0c08c8017065a006400780d3014a11cc01f874100361cd201fc473065a04842f885f701a6116c23184a50c221ccc307805e801f022405b838302320cb40078059113a00f401988c0801f022405b8383030e003c2fd832d06ca04f41b785a1092200fc29b8457061a01060a7805a801f11cc1b2817b01fe024425e87511102122c250889b0c0e0b3c05081f9001d00b6016800b002e001400c80090082034c3878197097e07f4245840b040a171c2514041805a002c00b800500121254046820d037a08442d3851101a6128c387870b026608a4098807a805b005c002801900820cb40228059019200b202cc0a50c2a185c2964045865a0114016c5a100590116239836501921d443a186150c2e02ac11a80588083005c19680050032062c0de8211068e00b4064804508e60292016c365005a1c440208822808b0d9406487370ea208dc07f80ab013500b640f804501fd005e0028019002e022405c8383030e08940168119001201b43aa8883114e06a4193815a80db01b40048877014a224436b86d9026207f42a4806f80de15d2036c4bf00120c9c23983670bbe17c42fb845b08c6129434c886b0d2e017e098806c805b002444f84bf001221bc09886b70d66022405c8225016e046445f83670bbe009c2f8805308b605641fb4017800a006402f8009005a002c4108817026219a4335807d024214b400b407d8012208411486690cd601ee2f8806f88b601b6058821c805b0024414886f113e02ac11b84bf0ec6055c016845b111217c40de817b117d017e0048019000a017c00588210cd219ac108881d03fa122c03f852d1065017e00486b30d6e20a444f80ab0422222411a805f0a5a22fa033c1cd00e5017e004805f113e1adc359836700b302c4297401780da20ca002c017000a01bc0268019002e001402c80d301a212fc0c3832d06ca076c30280df0dea1bcc0fe848b033a01fc10280a704a2029423887030af215ec17685570606118c09e879705ea059c1b784d509b60f1c07c4059800a013400b8243012a0164033406f81a2034c37b406781a2034c3028556800b013400b80190012019c03784bf0012061c1c4807b0f62192432387010f8208a4098848b0a9201fc2ba87fb08b6092c00282b5043a1fa41aa81b903620fdc024805306361fca03dc4bf0012061c1c48335032a0334114819d0262187c30e874904a2122c04081470aea15e403f847108b6118c052814106060ad41b182ed0aae0ce409c82f5069a0d44008876d09aa05cc141891680df1f3c035c0cd0ea9019e0268243002e002404a805900ce0334323855680cf18742ab406186ca151c1668588802f005c00c8061009a019c02e84bf030e01ac30a86170df21cdc3a18131091607fc102840b08e2029417680050606155c008813905ea0aa43cb806909aa136c232812508bd01ae0c380cf0c7e18ec3d687b90262067c035847102ee0bb40a683030aae0b5409c82f5055213544af406b8466122c25f832d06ca03fc10285f10bf6116422d813d043a0dbc0ee806580ca05aa033c0090a0e01740db832d00ce1d9439b8403026206844ab824712e1019e01e80cf0fbd0186026809500b2090c00b80610c760142030c0cf0c2a155a02ec7c90053033c3a840178012227c3ee86b70d6600643b1802900ba21bc0988037002e061c44481f70916102c45f82ed000a155c008813909aa01a417a81d3060500a60048763113e006428388c7080606b402e81b710de00a4098824712ad017600486b70d6601341218556809b002401b4019801213b427786dd02a213a40d180170032012e044847f070600ce013814f061a14da013c60709210066004801700be227c41480ab003221bc098802d046e067c0258157111215b40c58495011a08340ae8207061a05ac07881f5029e073402e893a8033002402f889f0d661ac42f288890916020c00c88b9009a009c05a88bf07f20eac4574019883e006414f82df03d61024033402786ce0c9c1758083046a122c055836d097e013405a838d0a46149405e829d03060f4c03d84330442064c17c84cf04e606ec00e822c802f002444f86b30fba00dc0c381f7063a21bc0988017117e001413588af002204e401a824d121a074c0e4812502861e5c18182a908bd005e0048037030e07dc3ee86b308e6009c20e80190582053c0df829f05be128400b827b115e00440f584c1006a24541d7807c804f11cc004889f030e222418e886f0466067c040848b066a1acc45c802703260f4c0194027813204e40d88607004d00ce027836b05d61acc2f085190a96109418f816f02d609bc13883c7081a0acc07888af00de0b94019845f0536) (ReplayFast.packedGroup 6 0x34428b86f08033034c06884f500aa1bc405286f70dfa0c8c030401581a216fa008c3e10021000e000800b000a0e4a000c0030002036c10c800480070004001808d01b6142c0024003803a000400580090426000c46488cb0d661adc46388891052123418080db113e22fc25f80ab046a0d9c00a85f108b602c41104015897e100c00c846c80070074001865b01921852001c01d00460004001808707be0052011c51f0c2d007600085170005006626784e90125001e1078007017d00361058495090e08fc006400180020132008c20b092a140408680ed01d60cec2a6847b08fa007c0948018801b0b8418881cd096d00060c38000800f11ec0e24003800a036a000c00d000613a400580091192232c35986b7111208542468007117e0d9c00084b3097211c423d847d002220a4163889f015608d400c812901ce231c02b886e803300ec28e40118012003400588c9042a000c274800100c622bc24684b90966075423e847b08e20a3c3ee8007117e0ca4465836705d6222404086b70d66008c44f886f097e08cc1638131002210bc09484ff027603940e786010766262c28680190802133c0a785f10bf622e422d826702ea087417d81df00ee251c3068958803310bc23081150ec600d44898911080a0f2a008c6b3042a12cc23e86b7004d000600680090fba000441480c10ec50006004800d001623241f0800309d20f6c35986b707ae03940a28023113e21bc16380a902620002006c05d001a000c2748215091a0024008801d08f611f40ea801907c203b412f80eb098604a42728245036a04ac233846101c2063c038401d801e00662a0801909e2157a00cc0c501b1004600182c7001a13a410a848d00221f8c31f863b09e21f7c1f0810d01da109c08f8285051e11ec23e81d50fae1eb411281290262073c07883ed03361be40a787d9009e05ac2a5854f0306144c0ab835505290046001800d09d208542468009003211ec23e81d500220f84076842701d604a400e801380260e2c084812c803b13a4213813b07c2123407680eb06760b1c0e783ed022a109c00e813100d1007600480cf02bd004623e847b058e13a409a801d09e21b0c01180250262009c3618010803b13a423e847b058e1aec011802502620074013c21500c6008c0db83ec803b1aec008c3d709a2051407283fb00030004008401989d20854004800f09660ac409a83d707b60c2c01e84f10d86008c0a280e5002307bc1ea400d8032000e00e800b0012232446587dd111208540408301113e22fc175832906ce0044238847b08fa03fc2f885fb0bf2099c23482fb05f201dc03a800d000600da006c45b08b2036c00486b10d6a1acc43782330262055c10e834d015e06ec00688c707c214040948063027600ac457400d880606840a483a301f614ac00680f3022e05b2001c48d00121adc3598243084e039c01184e7000612b40a2810304f1004600480370012232c00588c9060222fc1b380db113e003c463846d0bf211a4201848d042a0f94001886f03421732001c009118e22bc06d87dd00aa1d8c17481ad0022000a00ec01d0f9200a400ec01d004d00ae4ae896103be0822013c0270fc5007606d800506020d9425f802b005e18f431c87ad0f721f6c01c813104660c8c2f885fb08b2116c09e8267044608741b780af015a02ac01f8471098e0be400e80790a3611bc006852901e603540cf8064805f036c002802b06ca123410a832f008a11c423d847d01fe17ec09e836f019e0b14019803d07c2140407682e306760a3c0758311023e04a4122803108ce073c01780b680670cbc217806100660d1430b861501461d7a022c48d042a0f9400780db006600f6067876480670cbc1b285470bf604f422b836e80570d94180802b0c761f6c19180390bf604f41b782c5007e11ec23e80e7007a1f7c0da8032807b00f437c403f891a08541f2800f0fae0b4c3ef403986ca151c07f87df08e2003a015c009065e033c015803680670f8428084668057123421380550eca01843af400f8a020432005c02b092e003c019800b001200e439680c70036090420a4039842600241bf8845091607f4426872d00fe031c42e801b067a011a015c0090016125c00784b48017125c00780db06fe002c06980390e120b1c0c3808902321c8c392802b014900e606980d10de100ce24b800f01b5009e0678768803700244084019858e001600780050012236446880d30f09003e00780050012006401381ed00660da419684fb0afe022423f8415030e046409c8049044a034c3ad873f0e9e029409881fd0916051c175801b04a211d421785750af215ec22c817d08b6118c09e816b02de021410e84a906ae079c219828105660582019c005001e009c0f6801900121b8c372877f10f622ac1148131018e20e409c8187112e07f4019806f04a100ce004887b115604c437286e309d2084c2488951024e019c01c402780320e0c01380050afe003a013c005001e0064004877f0706031c41c4019801e001400c8027005b034c3834027803203440074019800a003c0048805002f03343bf400f801e001445286c30d8200243b4801700321f8c23f8383027221d4098819f0036009c029814f07ee0c340e480468037141c0164019800a1da400480cf1195005e007800902a2012c00480050ed2232c06787e2801f))) (q (q (ReplayFast.packedGroup 4 0x159200ac4f3001215740618833103a0d9c11381fb03ad002e25f800500060004004800b0602145c3d187fb1002100c1b384f3099a17e42348019002a1ec200cc0090f46100c0d585cc802b0014004800b0006145c32380508017000400480cd01fa0004066800300121dec0c380050602000c00080cd097e00242eb874900160294201822703f60d9c2f684cc8023085423e83dc801706ac0d7872c800b000c0058009000a2182006c501091a08541f0801101da03aa001c00100060054010800c8023085c280848d042a004400783e10031008606580d10a02123410a82190022003c1f0862f0c5a006612f847d0676008426d803a801b003400a857f0001003600a8001001a032c069870e801b000400a80030196034c384804d07e21c6c27a83650a8e17ec09e815500861c4a003c00d07ae0f6c0a28006802b000400180150046145c00c40238a2e034406986f709ea0d9400e84270a02145c2468215001e0f84076847108f611f40ea801301d60cec07f812900420c4419081cf0bf60f6407280b7027a0d7c083836f058a07ac02d401d841e07cc0e6800e802b0054001851700020066068802c802b000c28b800101a2034c381800101a6034400185170602123400c8015003a1bdc27a83650a2e1bcc23685f908d2100c2e6401d81a6) (ReplayFast.packedGroup 3 0xc0358000800f0014003800b0a02123410a8219001e0f8400680ed03aa007c0da83ec80170014003801d084e145c280848d042a003c1f0801101da0cec147847b03aa03ac009812901ca0c440e78107008202da003c00500060004004800b000e005441a8009018e1dea00ac4f3060212fc2468009002a08ac05580c70e5a128c1b3846d0be2116c11081b9018e0cac30e861f00e5005610a8301001219ac3c8801b0cd220cc1a485a106ce1c64418846d05ae17e411d82db078e019c25b4007801600140018001060200240c2800909e6005400c80c3003619a441981ab0806001c1b3881708da04c407b40198012)) (q (ReplayFast.packedGroup 1 0x2c4028517095620e2005c0070012000c00b8000800f000400180070012002c4108009018e1d52005c007000a000c004800b0a2e1f3a005c009000e) (ReplayFast.packedGroup 0 0x6001c0048001000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15573 : (runProg 6 (evenMask 217) (s15573,get4 s15573 0) p15573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  intro h16 h70 h78 h84 h90 h94 h102 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u102 (R u78 (R u70 Z282 70) 78) 102)
  have u72 := (R u102 (R u78 (R u70 Z288 70) 78) 102)
  have u66 := (R u102 (R u78 (R u70 Z291 70) 78) 102)
  have u86 := (R u102 (R u78 (R u70 Z293 70) 78) 102)
  have u14 := (R u78 Z671 78)
  have u77 := (R u94 (R u78 (R u70 Z705 70) 78) 94)
  have u80 := (R u94 (R u78 (R u70 Z711 70) 78) 94)
  have u74 := (R u94 (R u78 (R u70 Z714 70) 78) 94)
  have u110 := (R u94 (R u78 (R u70 Z717 70) 78) 94)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u94 (R u90 (R u78 Z1551 78) 90) 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u126 := (R u94 (R u90 (R u78 Z1564 78) 90) 94)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s15573 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5047,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1432,Z2734,Z3889⟩,⟨⟨(R u43 Z522 43),(R (R Z5653 u93 93) u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,Z1843,(R u90 Z2992 90),(R Z4360 u86 86)⟩,⟨⟨(R u84 Z967 84),(R Z6751 u74 74),(R u84 Z967 84),(R u84 Z967 84)⟩,(R (R Z2204 u74 74) u110 110),(R u127 Z3295 127),(R Z4746 u72 72)⟩,⟨Z1183,(R u113 Z2506 113),Z3632,(R Z4898 u72 72)⟩⟩,⟨⟨⟨Z88,(R Z5263 u93 93),Z88,Z88⟩,(R Z1489 u30 30),Z2823,(R Z4034 u72 72)⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R (R Z5713 u93 93) u96 96),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,(R u109 Z1930 109),Z3073,(R Z4536 u93 93)⟩,⟨⟨(R u84 Z1031 84),Z6833,(R u84 Z1031 84),(R u84 Z1031 84)⟩,Z2242,Z3460,(R (R Z4799 u72 72) u86 86)⟩,⟨Z1205,(R u49 Z2531 49),Z3719,(R Z4957 u86 86)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z5428 u86 86),(R u84 Z177 84),(R u84 Z177 84)⟩,(R u127 Z1617 127),Z2865,Z4088⟩,⟨⟨(R u16 Z782 16),(R Z5775 u96 96),(R u16 Z782 16),(R u16 Z782 16)⟩,(R Z2046 u111 111),(R u127 (R u109 Z3143 109) 127),(R (R Z4582 u96 96) u126 126)⟩,⟨⟨Z1096,(R Z7230 u74 74),Z1096,Z1096⟩,(R u107 Z2274 107),Z3519,(R (R Z4838 u72 72) u93 93)⟩,⟨(R Z1279 u26 26),(R u113 Z2605 113),Z3794,Z4997⟩⟩,⟨⟨⟨Z359,(R Z5500 u86 86),Z359,Z359⟩,(R Z1754 u38 38),Z2888,Z4220⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6118,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2081,(R u127 (R Z3260 u111 111) 127),Z4700⟩,⟨⟨Z1160,Z7626,Z1160,Z1160⟩,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),Z3574,(R (R Z4862 u72 72) u96 96)⟩,⟨Z1365,(R u84 Z2672 84),Z3859,(R Z5018 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5052 u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1439 u20 20) u26 26),(R u102 Z2772 102),(R Z3976 u72 72)⟩,⟨⟨(R u107 Z545 107),(R Z5667 u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1853,(R u43 Z3007 43),(R Z4384 u96 96)⟩,⟨⟨Z988,Z6800,Z988,Z988⟩,(R u43 Z2225 43),Z3317,(R (R Z4769 u72 72) u86 86)⟩,⟨Z1188,(R u113 Z2511 113),Z3649,(R Z4926 u93 93)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5272 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1574,(R u127 Z2831 127),(R (R Z4042 u72 72) u126 126)⟩,⟨⟨(R (R Z617 u74 74) u80 80),(R Z5744 u93 93),(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,(R u102 (R u70 Z1982 70) 102),Z3077,(R Z4556 u96 96)⟩,⟨⟨(R u84 Z1036 84),Z6863,(R u84 Z1036 84),(R u84 Z1036 84)⟩,(R u43 Z2246 43),Z3471,(R (R Z4804 u72 72) u86 86)⟩,⟨Z1215,(R u113 Z2551 113),Z3735,Z4967⟩⟩,⟨⟨⟨Z300,(R Z5451 u86 86),Z300,Z300⟩,Z1632,Z2869,Z4104⟩,⟨⟨(R u16 Z786 16),(R Z5780 u96 96),(R u16 Z786 16),(R u16 Z786 16)⟩,Z2055,(R Z3180 u30 30),Z4608⟩,⟨⟨(R Z1117 u30 30),Z7491,(R Z1117 u30 30),(R Z1117 u30 30)⟩,(R u107 Z2278 107),Z3536,(R Z4844 u72 72)⟩,⟨(R u94 (R u90 Z1334 90) 94),Z2645,Z3818,(R (R Z5002 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u16 Z370 16),(R Z5521 u93 93),(R u16 Z370 16),(R u16 Z370 16)⟩,(R u102 Z1769 102),Z2893,Z4234⟩,⟨⟨(R (R Z904 u20 20) u26 26),Z6402,(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,(R Z2100 u72 72),Z3264,(R Z4714 u126 126)⟩,⟨⟨Z1166,Z7662,Z1166,Z1166⟩,(R u45 (R u43 Z2383 43) 45),Z3589,(R (R (R Z4866 u72 72) u96 96) u126 126)⟩,⟨Z1383,Z2681,Z3863,Z5024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5217 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z1447 84),Z2794,(R Z4004 u72 72)⟩,⟨⟨(R u107 Z554 107),Z5693,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1863,(R u107 Z3041 107),(R Z4476 u96 96)⟩,⟨⟨(R u84 Z1019 84),Z6813,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u107 Z2230 107),Z3324,(R (R Z4774 u72 72) u96 96)⟩,⟨Z1192,(R u113 Z2516 113),Z3680,Z4932⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5280,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1580,Z2841,Z4074⟩,⟨⟨Z724,(R Z5757 u96 96),Z724,Z724⟩,Z1996,Z3099,(R Z4569 u96 96)⟩,⟨⟨Z1044,Z6871,Z1044,Z1044⟩,(R u43 Z2250 43),Z3493,(R (R (R Z4811 u72 72) u86 86) u126 126)⟩,⟨(R Z1222 u20 20),(R u113 Z2558 113),Z3760,Z4974⟩⟩,⟨⟨⟨Z343,(R (R Z5466 u86 86) u96 96),Z343,Z343⟩,(R Z1647 u30 30),Z2876,Z4112⟩,⟨⟨(R u16 Z796 16),(R (R Z5786 u96 96) u126 126),(R u16 Z796 16),(R u16 Z796 16)⟩,Z2059,(R Z3184 u30 30),Z4656⟩,⟨⟨Z1150,Z7568,Z1150,Z1150⟩,(R u45 Z2308 45),Z3543,(R (R (R Z4849 u72 72) u93 93) u96 96)⟩,⟨(R u94 (R u90 Z1344 90) 94),(R Z2653 u20 20),Z3827,(R Z5008 u93 93)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R Z5547 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u43 Z1789 43),Z2946,Z4242⟩,⟨⟨Z936,Z6422,Z936,Z936⟩,(R u109 (R u107 Z2140 107) 109),Z3278,(R (R Z4736 u72 72) u86 86)⟩,⟨⟨Z1175,Z7684,Z1175,Z1175⟩,(R (R (R Z2483 u80 80) u110 110) u111 111),Z3606,(R Z4883 u72 72)⟩,⟨Z1408,(R u113 Z2712 113),Z3873,Z5036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5247 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z1459 84),(R u127 Z2815 127),(R Z4014 u72 72)⟩,⟨⟨(R u16 Z576 16),(R (R Z5708 u93 93) u96 96),(R u16 Z576 16),(R u16 Z576 16)⟩,Z1887,Z3063,Z4496⟩,⟨⟨(R u84 Z1026 84),Z6823,(R u84 Z1026 84),(R u84 Z1026 84)⟩,(R u107 Z2238 107),Z3393,(R Z4779 u72 72)⟩,⟨Z1198,(R u49 Z2524 49),Z3708,(R Z4952 u86 86)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5305 u126 126),(R Z165 u20 20),(R Z165 u20 20)⟩,Z1593,Z2852,(R Z4081 u96 96)⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u111 111),(R Z5769 u96 96),(R (R (R Z773 u77 77) u80 80) u111 111),(R (R (R Z773 u77 77) u80 80) u111 111)⟩,Z2021,Z3103,(R Z4574 u96 96)⟩,⟨⟨(R (R (R Z1089 u69 69) u86 86) u93 93),Z6879,(R (R (R Z1089 u69 69) u86 86) u93 93),(R (R (R Z1089 u69 69) u86 86) u93 93)⟩,(R u107 Z2270 107),Z3500,(R Z4820 u72 72)⟩,⟨Z1254,(R u49 Z2579 49),Z3765,(R Z4992 u96 96)⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),(R (R Z5470 u86 86) u96 96),(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,(R u113 (R u65 Z1720 65) 113),Z2881,(R Z4212 u93 93)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5866 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2069,(R u127 Z3246 127),Z4676⟩,⟨⟨Z1154,Z7592,Z1154,Z1154⟩,(R u45 Z2312 45),Z3555,(R (R Z4856 u72 72) u93 93)⟩,⟨Z1360,Z2665,Z3831,(R Z5014 u96 96)⟩⟩,⟨⟨⟨(R (R Z480 u14 14) u26 26),Z5578,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,(R u107 Z1818 107),(R Z2970 u26 26),(R (R Z4330 u86 86) u96 96)⟩,⟨⟨(R Z958 u20 20),Z6438,(R Z958 u20 20),(R Z958 u20 20)⟩,Z2176,Z3282,(R (R Z4741 u72 72) u96 96)⟩,⟨Z1179,(R u49 Z2491 49),Z3616,(R (R Z4892 u72 72) u126 126)⟩,⟨Z1413,(R u113 Z2719 113),Z3877,(R Z5040 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5048,(R u1 Z4 1),(R u1 Z4 1)⟩,(R (R Z1434 u20 20) u26 26),Z2749,(R Z3973 u72 72)⟩,⟨⟨(R u43 Z531 43),(R Z5658 u93 93),(R u43 Z531 43),(R u43 Z531 43)⟩,Z1847,(R Z2993 u126 126),(R (R Z4362 u86 86) u126 126)⟩,⟨⟨(R u84 Z969 84),(R Z6758 u74 74),(R u84 Z969 84),(R u84 Z969 84)⟩,(R (R Z2206 u74 74) u110 110),(R u127 Z3296 127),(R Z4747 u72 72)⟩,⟨Z1184,(R u113 Z2507 113),Z3633,(R (R Z4899 u72 72) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5268 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1490 u30 30),(R u127 Z2827 127),(R Z4036 u72 72)⟩,⟨⟨(R (R Z613 u74 74) u80 80),(R (R Z5714 u93 93) u96 96),(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,(R u102 (R u70 Z1976 70) 102),Z3074,(R Z4544 u93 93)⟩,⟨⟨(R u84 Z1032 84),Z6842,(R u84 Z1032 84),(R u84 Z1032 84)⟩,(R u43 Z2243 43),Z3462,(R (R Z4801 u72 72) u86 86)⟩,⟨Z1209,(R u49 Z2532 49),Z3721,(R Z4961 u86 86)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z5444 u86 86) u96 96),(R u84 Z187 84),(R u84 Z187 84)⟩,(R u127 Z1618 127),Z2866,Z4096⟩,⟨⟨(R u16 Z783 16),(R Z5776 u96 96),(R u16 Z783 16),(R u16 Z783 16)⟩,(R Z2048 u111 111),(R u127 (R u109 Z3145 109) 127),(R (R Z4584 u96 96) u126 126)⟩,⟨⟨Z1099,(R Z7253 u74 74),Z1099,Z1099⟩,(R u107 Z2275 107),Z3521,(R (R Z4839 u72 72) u96 96)⟩,⟨(R u90 Z1283 90),(R u113 Z2614 113),Z3795,Z4998⟩⟩,⟨⟨⟨(R u16 Z361 16),(R (R Z5501 u86 86) u126 126),(R u16 Z361 16),(R u16 Z361 16)⟩,Z1755,Z2889,Z4226⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6182 u74 74),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u102 Z2086 102),(R u127 (R Z3261 u111 111) 127),(R Z4702 u126 126)⟩,⟨⟨Z1161,Z7636,Z1161,Z1161⟩,(R u45 Z2330 45),Z3581,(R (R Z4863 u72 72) u96 96)⟩,⟨Z1367,(R u84 Z2673 84),Z3860,(R (R Z5019 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5054 u126 126),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u90 (R u84 Z1441 84) 90),(R (R Z2782 u86 86) u126 126),(R Z3984 u72 72)⟩,⟨⟨(R u107 Z547 107),(R Z5668 u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,Z1856,(R u43 Z3009 43),Z4404⟩,⟨⟨(R u84 Z1016 84),Z6806,(R u84 Z1016 84),(R u84 Z1016 84)⟩,(R u107 Z2226 107),Z3318,(R Z4770 u72 72)⟩,⟨Z1189,(R u113 Z2513 113),Z3654,(R Z4927 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5273 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1575,(R u127 Z2833 127),(R (R Z4044 u72 72) u126 126)⟩,⟨⟨(R u45 Z634 45),(R (R Z5745 u93 93) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,(R u102 (R u70 Z1985 70) 102),Z3078,(R Z4564 u96 96)⟩,⟨⟨(R u84 Z1037 84),Z6867,(R u84 Z1037 84),(R u84 Z1037 84)⟩,(R u43 Z2247 43),Z3488,(R (R Z4807 u72 72) u86 86)⟩,⟨Z1216,(R u113 Z2553 113),Z3756,(R Z4968 u93 93)⟩⟩,⟨⟨⟨Z308,(R (R (R Z5454 u86 86) u93 93) u96 96),Z308,Z308⟩,(R u16 Z1633 16),Z2870,Z4106⟩,⟨⟨(R u16 Z787 16),(R (R Z5781 u96 96) u126 126),(R u16 Z787 16),(R u16 Z787 16)⟩,Z2056,(R Z3181 u30 30),Z4612⟩,⟨⟨(R (R Z1119 u6 6) u30 30),Z7505,(R (R Z1119 u6 6) u30 30),(R (R Z1119 u6 6) u30 30)⟩,(R u45 Z2300 45),Z3538,(R Z4845 u72 72)⟩,⟨(R u94 (R u90 Z1338 90) 94),(R Z2650 u20 20),Z3821,(R Z5003 u93 93)⟩⟩,⟨⟨⟨(R u16 Z371 16),Z5527,(R u16 Z371 16),(R u16 Z371 16)⟩,(R u102 Z1774 102),(R u49 Z2902 49),Z4236⟩,⟨⟨(R (R Z905 u20 20) u26 26),Z6406,(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,(R u45 (R u43 Z2103 43) 45),Z3275,(R Z4716 u126 126)⟩,⟨⟨Z1169,Z7663,Z1169,Z1169⟩,(R u45 (R u43 Z2393 43) 45),Z3591,(R Z4870 u72 72)⟩,⟨Z1385,(R u49 Z2688 49),Z3864,Z5025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5223,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u90 (R u84 Z1453 84) 90),Z2797,(R (R Z4008 u72 72) u93 93)⟩,⟨⟨(R u107 Z556 107),Z5698,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1876,(R u127 (R u107 Z3042 107) 127),Z4480⟩,⟨⟨(R u84 Z1020 84),Z6814,(R u84 Z1020 84),(R u84 Z1020 84)⟩,(R u107 Z2232 107),Z3337,(R Z4775 u72 72)⟩,⟨Z1193,(R u113 Z2517 113),Z3684,Z4933⟩⟩,⟨⟨⟨Z141,Z5298,Z141,Z141⟩,Z1583,Z2844,Z4076⟩,⟨⟨(R u16 Z732 16),(R Z5758 u96 96),(R u16 Z732 16),(R u16 Z732 16)⟩,Z2002,Z3100,(R Z4570 u96 96)⟩,⟨⟨Z1064,Z6872,Z1064,Z1064⟩,(R u43 Z2251 43),Z3495,(R Z4814 u72 72)⟩,⟨(R Z1223 u20 20),Z2575,Z3761,Z4976⟩⟩,⟨⟨⟨Z344,(R (R Z5467 u86 86) u96 96),Z344,Z344⟩,(R u49 (R u1 Z1688 1) 49),Z2878,(R Z4116 u126 126)⟩,⟨⟨(R u16 Z797 16),(R Z5814 u126 126),(R u16 Z797 16),(R u16 Z797 16)⟩,Z2066,(R u127 Z3239 127),Z4664⟩,⟨⟨Z1151,Z7571,Z1151,Z1151⟩,(R u45 Z2309 45),Z3545,(R (R Z4853 u72 72) u93 93)⟩,⟨(R u94 (R u90 Z1346 90) 94),(R Z2654 u20 20),Z3828,(R Z5009 u93 93)⟩⟩,⟨⟨⟨(R (R Z455 u74 74) u77 77),(R Z5548 u96 96),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,(R u43 Z1801 43),Z2958,Z4244⟩,⟨⟨Z953,Z6426,Z953,Z953⟩,(R u109 (R u107 Z2141 107) 109),Z3279,(R Z4737 u72 72)⟩,⟨⟨Z1176,Z7723,Z1176,Z1176⟩,(R (R (R Z2484 u80 80) u110 110) u111 111),Z3613,(R Z4889 u72 72)⟩,⟨Z1409,(R u113 Z2713 113),Z3874,Z5037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z5248 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1477,(R u127 Z2818 127),(R Z4016 u72 72)⟩,⟨⟨(R u16 Z577 16),(R (R Z5710 u93 93) u96 96),(R u16 Z577 16),(R u16 Z577 16)⟩,Z1888,Z3065,(R (R Z4516 u93 93) u96 96)⟩,⟨⟨(R u84 Z1027 84),Z6825,(R u84 Z1027 84),(R u84 Z1027 84)⟩,(R u107 Z2239 107),Z3412,(R Z4780 u72 72)⟩,⟨Z1201,(R u49 Z2526 49),Z3713,(R Z4954 u86 86)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5308 u126 126),(R Z166 u20 20),(R Z166 u20 20)⟩,(R Z1597 u63 63),Z2853,(R Z4082 u96 96)⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u111 111),(R Z5771 u96 96),(R (R (R Z774 u77 77) u80 80) u111 111),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,Z2032,Z3104,(R Z4576 u96 96)⟩,⟨⟨(R (R Z1091 u69 69) u86 86),Z7105,(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,(R u107 Z2271 107),Z3501,(R Z4821 u72 72)⟩,⟨Z1267,(R u49 Z2588 49),Z3771,Z4993⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),(R (R (R Z5471 u86 86) u96 96) u126 126),(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,(R u113 (R u65 Z1723 65) 113),Z2884,(R Z4214 u96 96)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5869 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u102 Z2076 102),(R u127 Z3252 127),Z4680⟩,⟨⟨Z1155,Z7595,Z1155,Z1155⟩,(R u109 Z2322 109),Z3557,(R (R (R Z4857 u72 72) u93 93) u126 126)⟩,⟨Z1361,(R u84 Z2669 84),Z3842,(R Z5015 u96 96)⟩⟩,⟨⟨⟨(R Z483 u26 26),(R Z5579 u126 126),(R Z483 u26 26),(R Z483 u26 26)⟩,(R u107 Z1827 107),(R u90 Z2976 90),(R (R Z4332 u86 86) u96 96)⟩,⟨⟨(R Z959 u20 20),Z6442,(R Z959 u20 20),(R Z959 u20 20)⟩,Z2178,Z3283,(R Z4742 u72 72)⟩,⟨Z1180,(R u49 Z2495 49),Z3618,(R Z4894 u72 72)⟩,⟨Z1419,(R u113 Z2720 113),Z3878,Z5042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5049 u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1435 u20 20) u26 26),Z2752,(R Z3974 u72 72)⟩,⟨⟨(R u43 Z532 43),(R Z5663 u96 96),(R u43 Z532 43),(R u43 Z532 43)⟩,Z1849,Z2999,(R (R Z4364 u86 86) u126 126)⟩,⟨⟨(R u84 Z971 84),(R Z6760 u74 74),(R u84 Z971 84),(R u84 Z971 84)⟩,(R u43 Z2213 43),(R u127 Z3298 127),(R Z4748 u72 72)⟩,⟨Z1185,(R u113 Z2509 113),Z3637,(R (R Z4901 u72 72) u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5270 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1572,(R u127 Z2828 127),(R Z4038 u72 72)⟩,⟨⟨(R (R Z614 u74 74) u80 80),(R (R (R Z5715 u93 93) u96 96) u126 126),(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,(R u102 (R u70 Z1979 70) 102),Z3075,(R (R Z4548 u93 93) u126 126)⟩,⟨⟨(R u84 Z1033 84),Z6844,(R u84 Z1033 84),(R u84 Z1033 84)⟩,(R u43 Z2244 43),Z3463,(R (R (R Z4802 u72 72) u86 86) u93 93)⟩,⟨Z1210,(R u113 Z2549 113),Z3722,(R Z4963 u86 86)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),(R Z5449 u86 86),(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,(R (R Z1619 u93 93) u96 96),Z2867,Z4100⟩,⟨⟨(R u16 Z784 16),(R (R Z5777 u96 96) u126 126),(R u16 Z784 16),(R u16 Z784 16)⟩,Z2049,Z3169,Z4600⟩,⟨⟨Z1102,(R Z7288 u74 74),Z1102,Z1102⟩,(R u107 Z2276 107),Z3522,(R Z4840 u72 72)⟩,⟨(R u90 Z1284 90),Z2626,Z3799,Z4999⟩⟩,⟨⟨⟨(R u16 Z362 16),(R (R Z5504 u86 86) u126 126),(R u16 Z362 16),(R u16 Z362 16)⟩,(R Z1756 u38 38),Z2890,Z4228⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6298,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u102 Z2087 102),(R u127 (R Z3262 u111 111) 127),(R Z4704 u126 126)⟩,⟨⟨Z1164,Z7641,Z1164,Z1164⟩,(R u45 Z2332 45),Z3582,(R (R Z4864 u72 72) u96 96)⟩,⟨Z1371,(R u84 Z2674 84),Z3861,Z5022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5208 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u90 Z1442 90),Z2787,(R (R Z3992 u72 72) u86 86)⟩,⟨⟨(R u107 Z548 107),(R Z5669 u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1858,(R u127 (R u107 Z3031 107) 127),(R Z4472 u93 93)⟩,⟨⟨(R u84 Z1017 84),Z6808,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u107 Z2228 107),Z3320,(R Z4772 u72 72)⟩,⟨Z1190,(R u113 Z2514 113),Z3656,Z4928⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5274 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1577,Z2836,Z4054⟩,⟨⟨(R u45 Z637 45),(R Z5755 u96 96),(R u45 Z637 45),(R u45 Z637 45)⟩,(R u102 (R u70 Z1988 70) 102),Z3089,(R Z4566 u96 96)⟩,⟨⟨(R u84 Z1039 84),Z6869,(R u84 Z1039 84),(R u84 Z1039 84)⟩,(R u43 Z2248 43),Z3489,(R (R Z4808 u72 72) u86 86)⟩,⟨Z1217,(R u113 Z2554 113),Z3758,(R Z4969 u96 96)⟩⟩,⟨⟨⟨Z309,(R (R Z5459 u86 86) u93 93),Z309,Z309⟩,(R u16 Z1642 16),Z2873,Z4108⟩,⟨⟨(R u16 Z794 16),(R Z5783 u96 96),(R u16 Z794 16),(R u16 Z794 16)⟩,Z2057,(R Z3182 u30 30),(R Z4616 u126 126)⟩,⟨⟨Z1148,Z7510,Z1148,Z1148⟩,(R u45 Z2305 45),Z3540,(R Z4846 u72 72)⟩,⟨(R u94 (R u90 Z1340 90) 94),(R Z2651 u20 20),Z3823,(R Z5006 u93 93)⟩⟩,⟨⟨⟨(R u16 Z373 16),(R Z5545 u96 96),(R u16 Z373 16),(R u16 Z373 16)⟩,(R Z1781 u66 66),(R u113 Z2928 113),Z4238⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z6410,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,(R u109 (R u107 Z2129 107) 109),Z3276,(R Z4724 u126 126)⟩,⟨⟨Z1170,Z7664,Z1170,Z1170⟩,(R u45 (R u43 Z2395 43) 45),Z3594,(R Z4871 u72 72)⟩,⟨Z1397,(R u49 Z2694 49),Z3866,Z5026⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z5224 u93 93),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R u90 (R u84 Z1454 84) 90),(R Z2808 u63 63),(R (R Z4010 u72 72) u96 96)⟩,⟨⟨(R u107 Z557 107),Z5699,(R u107 Z557 107),(R u107 Z557 107)⟩,Z1879,(R u127 (R u107 Z3044 107) 127),Z4488⟩,⟨⟨(R u84 Z1021 84),Z6816,(R u84 Z1021 84),(R u84 Z1021 84)⟩,(R u107 Z2233 107),Z3351,(R Z4777 u72 72)⟩,⟨Z1194,(R u113 Z2518 113),Z3686,Z4934⟩⟩,⟨⟨⟨Z159,Z5303,Z159,Z159⟩,Z1584,Z2847,(R Z4078 u93 93)⟩,⟨⟨Z750,(R (R Z5759 u96 96) u126 126),Z750,Z750⟩,Z2018,Z3101,(R Z4571 u96 96)⟩,⟨⟨Z1065,Z6873,Z1065,Z1065⟩,(R u43 Z2252 43),Z3496,(R (R Z4815 u72 72) u93 93)⟩,⟨(R u84 Z1234 84),(R u49 Z2576 49),Z3762,(R Z4977 u126 126)⟩⟩,⟨⟨⟨Z346,(R (R Z5468 u86 86) u96 96),Z346,Z346⟩,(R u49 (R u1 Z1694 1) 49),Z2879,(R Z4194 u86 86)⟩,⟨⟨(R u16 (R Z798 u14 14) 16),Z5863,(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,Z2067,(R u127 Z3241 127),(R Z4668 u126 126)⟩,⟨⟨Z1152,Z7576,Z1152,Z1152⟩,(R u45 Z2310 45),Z3546,(R (R Z4854 u72 72) u93 93)⟩,⟨(R u94 (R u90 Z1351 90) 94),Z2659,Z3829,(R (R Z5010 u93 93) u126 126)⟩⟩,⟨⟨⟨Z463,(R (R Z5549 u96 96) u126 126),Z463,Z463⟩,Z1807,Z2960,(R Z4246 u126 126)⟩,⟨⟨Z954,Z6430,Z954,Z954⟩,Z2155,Z3280,(R Z4739 u72 72)⟩,⟨⟨Z1177,Z7759,Z1177,Z1177⟩,(R (R (R Z2485 u80 80) u110 110) u111 111),Z3614,(R Z4890 u72 72)⟩,⟨Z1410,(R u113 Z2714 113),Z3875,Z5038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5253,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1487 u30 30),(R u127 Z2821 127),(R Z4030 u72 72)⟩,⟨⟨Z579,(R (R Z5711 u93 93) u96 96),Z579,Z579⟩,(R u45 Z1904 45),Z3067,(R Z4528 u93 93)⟩,⟨⟨(R u84 Z1028 84),Z6827,(R u84 Z1028 84),(R u84 Z1028 84)⟩,(R u107 Z2240 107),Z3415,(R Z4781 u72 72)⟩,⟨Z1203,(R u49 Z2529 49),Z3716,(R (R Z4955 u86 86) u93 93)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z5421 u86 86) u96 96),(R Z167 u20 20),(R Z167 u20 20)⟩,Z1615,Z2858,(R Z4083 u96 96)⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R Z5772 u96 96) u126 126),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,(R Z2043 u111 111),Z3105,(R Z4578 u96 96)⟩,⟨⟨(R (R (R Z1093 u69 69) u86 86) u93 93),Z7165,(R (R (R Z1093 u69 69) u86 86) u93 93),(R (R (R Z1093 u69 69) u86 86) u93 93)⟩,(R u107 Z2272 107),Z3503,(R Z4823 u72 72)⟩,⟨(R Z1276 u26 26),(R u113 Z2603 113),Z3773,Z4995⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),(R Z5494 u86 86),(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,Z1731,Z2886,(R Z4216 u96 96)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5978,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u102 Z2077 102),(R u127 Z3255 127),Z4684⟩,⟨⟨Z1157,Z7596,Z1157,Z1157⟩,(R u109 Z2323 109),Z3559,(R (R Z4859 u72 72) u96 96)⟩,⟨Z1362,(R u84 Z2670 84),Z3847,(R Z5016 u96 96)⟩⟩,⟨⟨⟨(R (R Z484 u14 14) u26 26),(R Z5582 u126 126),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,Z1837,(R u90 Z2987 90),(R Z4350 u86 86)⟩,⟨⟨(R Z960 u20 20),Z6446,(R Z960 u20 20),(R Z960 u20 20)⟩,(R Z2202 u110 110),Z3284,(R Z4744 u72 72)⟩,⟨Z1181,(R u49 Z2496 49),Z3619,(R Z4895 u72 72)⟩,⟨Z1420,(R u113 Z2725 113),Z3879,Z5043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5051,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1437 u20 20) u26 26),(R u102 Z2763 102),(R Z3975 u72 72)⟩,⟨⟨(R u107 Z542 107),(R Z5665 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1850,(R u43 Z3002 43),Z4376⟩,⟨⟨(R u84 Z972 84),Z6787,(R u84 Z972 84),(R u84 Z972 84)⟩,(R u43 Z2222 43),(R (R Z3316 u96 96) u126 126),(R (R Z4749 u72 72) u126 126)⟩,⟨Z1187,(R u113 Z2510 113),Z3639,(R Z4922 u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5271 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1573,(R u127 Z2830 127),(R Z4040 u72 72)⟩,⟨⟨(R Z615 u74 74),(R Z5738 u93 93),(R Z615 u74 74),(R Z615 u74 74)⟩,(R u102 Z1981 102),Z3076,(R Z4554 u96 96)⟩,⟨⟨(R u84 Z1034 84),Z6857,(R u84 Z1034 84),(R u84 Z1034 84)⟩,(R u43 Z2245 43),Z3464,(R (R (R Z4803 u72 72) u86 86) u96 96)⟩,⟨Z1211,(R u113 Z2550 113),Z3733,(R (R Z4964 u86 86) u126 126)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5450 u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1630,Z2868,Z4102⟩,⟨⟨(R u16 Z785 16),(R Z5779 u96 96),(R u16 Z785 16),(R u16 Z785 16)⟩,Z2054,Z3179,Z4604⟩,⟨⟨Z1108,Z7413,Z1108,Z1108⟩,(R u107 Z2277 107),Z3531,(R Z4843 u72 72)⟩,⟨(R Z1306 u93 93),Z2628,Z3800,(R Z5000 u126 126)⟩⟩,⟨⟨⟨Z363,(R (R Z5506 u86 86) u126 126),Z363,Z363⟩,(R u102 Z1768 102),Z2891,Z4232⟩,⟨⟨Z883,Z6350,Z883,Z883⟩,(R u102 Z2089 102),(R u127 (R Z3263 u111 111) 127),Z4712⟩,⟨⟨Z1165,Z7660,Z1165,Z1165⟩,(R u45 Z2335 45),Z3585,(R (R Z4865 u72 72) u96 96)⟩,⟨Z1374,Z2675,Z3862,Z5023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5212 u86 86) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u90 Z1443 90),Z2791,(R Z4002 u72 72)⟩,⟨⟨(R u107 Z551 107),(R (R Z5670 u96 96) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1862,(R u127 (R u107 Z3037 107) 127),(R Z4474 u96 96)⟩,⟨⟨(R u84 Z1018 84),Z6812,(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u107 Z2229 107),Z3322,(R (R Z4773 u72 72) u93 93)⟩,⟨Z1191,(R u113 Z2515 113),Z3658,Z4931⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5275 u96 96) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1578,Z2840,Z4056⟩,⟨⟨(R u45 Z638 45),(R Z5756 u96 96),(R u45 Z638 45),(R u45 Z638 45)⟩,(R (R u102 Z1990 102) u110 110),Z3092,(R Z4568 u96 96)⟩,⟨⟨(R u84 Z1041 84),Z6870,(R u84 Z1041 84),(R u84 Z1041 84)⟩,(R u43 Z2249 43),Z3491,(R (R Z4810 u72 72) u86 86)⟩,⟨Z1221,(R u113 Z2556 113),Z3759,Z4973⟩⟩,⟨⟨⟨Z310,(R (R Z5464 u86 86) u96 96),Z310,Z310⟩,(R u16 Z1644 16),Z2875,Z4110⟩,⟨⟨(R u16 Z795 16),(R (R Z5784 u96 96) u126 126),(R u16 Z795 16),(R u16 Z795 16)⟩,Z2058,(R Z3183 u30 30),Z4652⟩,⟨⟨Z1149,Z7557,Z1149,Z1149⟩,(R u45 Z2306 45),Z3542,(R (R Z4847 u72 72) u126 126)⟩,⟨(R u90 Z1342 90),(R Z2652 u20 20),Z3826,(R Z5007 u93 93)⟩⟩,⟨⟨⟨(R Z376 u6 6),(R Z5546 u96 96),(R Z376 u6 6),(R Z376 u6 6)⟩,Z1784,Z2942,Z4240⟩,⟨⟨(R Z908 u26 26),Z6418,(R Z908 u26 26),(R Z908 u26 26)⟩,(R u109 (R u107 Z2139 107) 109),Z3277,(R Z4734 u72 72)⟩,⟨⟨Z1172,Z7665,Z1172,Z1172⟩,Z2456,Z3596,(R (R Z4874 u72 72) u126 126)⟩,⟨Z1407,(R u49 Z2700 49),Z3868,(R Z5027 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5230,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u90 Z1455 90),(R Z2809 u63 63),(R (R Z4012 u72 72) u96 96)⟩,⟨⟨Z565,(R Z5700 u126 126),Z565,Z565⟩,Z1884,Z3052,Z4494⟩,⟨⟨(R u84 Z1022 84),Z6817,(R u84 Z1022 84),(R u84 Z1022 84)⟩,(R u107 Z2234 107),Z3357,(R Z4778 u72 72)⟩,⟨Z1196,(R u113 Z2521 113),Z3688,(R Z4935 u126 126)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5304,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1586,Z2849,(R Z4080 u93 93)⟩,⟨⟨(R (R (R Z772 u77 77) u80 80) u111 111),(R Z5768 u96 96),(R (R (R Z772 u77 77) u80 80) u111 111),(R (R (R Z772 u77 77) u80 80) u111 111)⟩,Z2020,Z3102,(R Z4572 u96 96)⟩,⟨⟨Z1068,Z6876,Z1068,Z1068⟩,(R u107 Z2269 107),Z3498,(R (R Z4816 u72 72) u96 96)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u96 96),(R u49 Z2578 49),Z3763,(R Z4991 u93 93)⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z5469 u86 86) u96 96),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,(R u113 (R u65 Z1714 65) 113),Z2880,(R Z4196 u86 86)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5864 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2068,(R u127 Z3242 127),Z4674⟩,⟨⟨Z1153,Z7577,Z1153,Z1153⟩,(R u45 Z2311 45),Z3553,(R (R Z4855 u72 72) u93 93)⟩,⟨(R u90 (R Z1357 u74 74) 90),(R u84 Z2663 84),Z3830,(R Z5012 u96 96)⟩⟩,⟨⟨⟨Z474,Z5572,Z474,Z474⟩,(R u107 Z1815 107),(R Z2968 u26 26),(R Z4248 u126 126)⟩,⟨⟨(R Z957 u20 20),Z6434,(R Z957 u20 20),(R Z957 u20 20)⟩,Z2175,Z3281,(R (R Z4740 u72 72) u93 93)⟩,⟨Z1178,(R u49 Z2490 49),Z3615,(R Z4891 u72 72)⟩,⟨Z1411,(R u113 Z2718 113),Z3876,Z5039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z5258 u93 93) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1488 u30 30),(R u127 Z2822 127),(R Z4032 u72 72)⟩,⟨⟨(R u16 Z582 16),(R (R Z5712 u93 93) u96 96),(R u16 Z582 16),(R u16 Z582 16)⟩,(R u109 (R u102 Z1918 102) 109),Z3070,(R Z4532 u93 93)⟩,⟨⟨(R u84 Z1030 84),Z6828,(R u84 Z1030 84),(R u84 Z1030 84)⟩,(R (R u107 Z2241 107) u111 111),Z3417,(R (R Z4782 u72 72) u126 126)⟩,⟨Z1204,(R u49 Z2530 49),Z3718,(R (R Z4956 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z5427 u86 86),(R u84 Z175 84),(R u84 Z175 84)⟩,(R u127 Z1616 127),Z2864,(R Z4084 u96 96)⟩,⟨⟨(R (R Z776 u77 77) u111 111),(R Z5774 u96 96),(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,(R Z2044 u111 111),(R u45 Z3115 45),(R Z4580 u96 96)⟩,⟨⟨(R (R Z1094 u69 69) u93 93),(R Z7217 u74 74),(R (R Z1094 u69 69) u93 93),(R (R Z1094 u69 69) u93 93)⟩,(R u107 Z2273 107),Z3517,(R (R Z4824 u72 72) u126 126)⟩,⟨(R Z1278 u26 26),(R u113 Z2604 113),Z3793,Z4996⟩⟩,⟨⟨⟨(R u16 Z358 16),(R Z5499 u86 86),(R u16 Z358 16),(R u16 Z358 16)⟩,Z1745,Z2887,Z4218⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6006,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u102 Z2078 102),(R u127 (R Z3258 u111 111) 127),Z4694⟩,⟨⟨Z1159,Z7622,Z1159,Z1159⟩,(R u109 Z2325 109),Z3572,(R (R Z4861 u72 72) u96 96)⟩,⟨Z1364,Z2671,Z3854,(R Z5017 u96 96)⟩⟩,⟨⟨⟨Z512,(R Z5584 u126 126),Z512,Z512⟩,Z1840,(R u90 Z2988 90),(R Z4352 u86 86)⟩,⟨⟨Z962,Z6742,Z962,Z962⟩,(R (R Z2203 u74 74) u110 110),(R Z3289 u63 63),(R Z4745 u72 72)⟩,⟨Z1182,(R u49 Z2505 49),Z3620,(R (R Z4896 u72 72) u126 126)⟩,⟨Z1423,(R u113 Z2726 113),Z3881,Z5044⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15573 ok15573)
