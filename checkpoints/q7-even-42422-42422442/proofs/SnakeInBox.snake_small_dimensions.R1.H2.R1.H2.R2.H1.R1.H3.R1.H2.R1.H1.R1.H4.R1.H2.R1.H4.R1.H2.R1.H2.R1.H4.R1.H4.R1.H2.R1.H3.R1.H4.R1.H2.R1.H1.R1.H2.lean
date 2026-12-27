import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s29105 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293521) (lf 1098968477622763556) (lf 57349)) (node (lf 15704875170) (lf 918844288233209928) (lf 15704875170) (lf 15704875170)) (node (lf 1695823) (lf 4295344172) (lf 1695823) (lf 1695823)) (node (lf 62129722466349) (lf 9372026976508780085344) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 110510650499205) (lf 878285499884830736) (lf 6789203556619568693296) (lf 110510650499205)) (node (lf 32439284441139) (lf 9150341744470226436112) (lf 32439284441139) (lf 32439284441139)) (node (lf 8265082710607389065360) (lf 1144050653250650156) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1085497268139327664) (lf 1044951125180874820) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1466515) (lf 107213658357800) (lf 1466515) (lf 1466515)) (node (lf 66524816023577) (lf 9371864802941729341456) (lf 66524816023577) (lf 66524816023577)) (node (lf 1007699) (lf 1080980466318344244) (lf 1007699) (lf 1007699)) (node (lf 2089211) (lf 8707800026287440527368) (lf 2089211) (lf 2089211))) (node (node (lf 1026913085091496068) (lf 13086752820) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 6912811079) (lf 1080947480969347096) (lf 6912811079) (lf 6912811079)) (node (lf 16443547813) (lf 954875276826345536) (lf 16443547813) (lf 16443547813)) (node (lf 3211559) (lf 130850474541068) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597579) (lf 3473761) (lf 801732001727397926) (lf 1597579)) (node (lf 26941189349391) (lf 1144026466477916236) (lf 26941189349391) (lf 26941189349391)) (node (lf 936862535504150670) (lf 100059450884140) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 61029808201775) (lf 116010288283660) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 11476787339) (lf 79169334018064) (lf 9003074054247129382960) (lf 11476787339)) (node (lf 1387172460663054386) (lf 79168729890832) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 16443416773) (lf 113254932676654) (lf 16443416773) (lf 16443416773)) (node (lf 136905641320661) (lf 882780298318807048) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1237139) (lf 107214597963820) (lf 1237139) (lf 1237139)) (node (lf 11585104751532957909034) (lf 6715371531134182948888) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1843297) (lf 1116992771199598646) (lf 1843297) (lf 1843297)) (node (lf 140204310388927) (lf 882795691481792524) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1035927981061849222) (lf 139648916504628) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135164195684672269221896) (lf 8855392002071987912728) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908841) (lf 1144037459110920256) (lf 1908841) (lf 1908841)) (node (lf 3391797) (lf 6494019616045590200356) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1105927) (lf 3244397) (lf 9002803834970951778346) (lf 1105927)) (node (lf 91277957943850287122169894) (lf 1080987063388209187) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535388905489) (lf 109955995140140) (lf 44535388905489) (lf 44535388905489)) (node (lf 1144045712696983758) (lf 116009483632676) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 9731956871) (lf 1116982327450206224) (lf 1062947377185128498) (lf 9731956871)) (node (lf 105015777091751) (lf 1116971880478572560) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728663) (lf 1080987063388209198) (lf 1728663) (lf 1728663)) (node (lf 16712130743) (lf 6494001586253917896712) (lf 16712130743) (lf 16712130743))) (node (node (lf 972878684850667656) (lf 123156241842220) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 17047216310) (lf 1143997876691894296) (lf 17047216310) (lf 17047216310)) (node (lf 1876163) (lf 116553870213178) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 1062942977795899404) (lf 3293443) (lf 3293443))) (node (node (lf 57727112224777) (lf 1144014371850010678) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262138234951729288) (lf 927833887449907240) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789404841) (lf 9150666034429723279432) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473723) (lf 8707655926492527198244) (lf 3473723) (lf 3473723)))) (node (node (node (lf 22541666230281) (lf 3506553) (lf 828755798514925610) (lf 22541666230281)) (node (lf 62125695672361) (lf 6715299469142098378768) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178595529) (lf 1117004865827602476) (lf 132505178595529) (lf 132505178595529)) (node (lf 111225898279995991730552880) (lf 1071972721200316458) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 5435957261) (lf 89620398735384) (lf 1071971069114302544) (lf 5435957261)) (node (lf 31339772813337) (lf 927820693310537744) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101272277) (lf 112155286831156) (lf 15101272277) (lf 15101272277)) (node (lf 113643491687329514818043960) (lf 8560081958509419560968) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 417827) (lf 109964249595950) (lf 417827) (lf 417827)) (node (lf 46734412161093) (lf 819738699360550936) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 1117005965339246650) (lf 7047258181) (lf 7047258181)) (node (lf 3358995) (lf 882806686598234124) (lf 3358995) (lf 3358995))) (node (node (lf 128104447385737) (lf 139651063988282) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162629) (lf 1144006672785080360) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052578913616040) (lf 9372062994310682837068) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3293511) (lf 828752499980042276) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 8707628905994274553894) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 1080973872671359048) (lf 26941055131685) (lf 26941055131685)) (node (lf 100948774286038799349235726) (lf 116553870065708) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726093) (lf 950349690455752712) (lf 15906726093) (lf 15906726093))) (node (node (lf 110512261177481) (lf 79169333870608) (lf 801737499285536816) (lf 110512261177481)) (node (lf 63225878454323) (lf 79168729874448) (lf 63225878454323) (lf 63225878454323)) (node (lf 696403) (lf 116553870114862) (lf 696403) (lf 696403)) (node (lf 16443662515) (lf 1062965524495695952) (lf 16443662515) (lf 16443662515))) (node (node (lf 1253509) (lf 92369915953192) (lf 1253509) (lf 1253509)) (node (lf 136901614297257) (lf 8265096187314162008080) (lf 136901614297257) (lf 136901614297257)) (node (lf 1007643) (lf 1117015860944044084) (lf 1007643) (lf 1007643)) (node (lf 17114816747) (lf 8781695088973470040072) (lf 17114816747) (lf 17114816747))) (node (node (lf 30239724216359) (lf 113260637044788) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512007) (lf 7600959361861928157208) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 1144026463994478656) (lf 7047274535) (lf 7047274535)) (node (lf 3162411) (lf 738668412804562958) (lf 3162411) (lf 3162411)))) (node (node (node (lf 872488965) (lf 3162467) (lf 828753599491670054) (lf 872488965)) (node (lf 34637904994319) (lf 1008919579315667022) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523156041) (lf 927841584031383596) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203907735787) (lf 129756532932620) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 42334217707533) (lf 918813493921603600) (lf 7231952437086679138354) (lf 42334217707533)) (node (lf 34638441930791) (lf 1080943082922688528) (lf 34638441930791) (lf 34638441930791)) (node (lf 974937) (lf 136347495432238) (lf 974937) (lf 974937)) (node (lf 136905641205973) (lf 7674485120582419595272) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12282159239) (lf 10939269164) (lf 12282159239) (lf 12282159239)) (node (lf 35738356244535) (lf 83565971079192) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101264080) (lf 9150503894947532996662) (lf 15101264080) (lf 15101264080)) (node (lf 70927023808609) (lf 1071946878649925644) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 22542605918217) (lf 100066497396790) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 9150593950447406153752) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642313) (lf 7600977402648716738632) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359031) (lf 7674611236765148987428) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617368583) (lf 3342703) (lf 7674647268860702900266) (lf 2617368583)) (node (lf 26941189365801) (lf 1117015863829921888) (lf 26941189365801) (lf 26941189365801)) (node (lf 62128917192777) (lf 123151745286188) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913489) (lf 950373881725190182) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13892706439) (lf 1143993478645571600) (lf 936849886153408568) (lf 13892706439)) (node (lf 105015642841239) (lf 7822239221555506102288) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108004269683425430) (lf 1144046255204073518) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 17114783927) (lf 8560036922513145774088) (lf 17114783927) (lf 17114783927))) (node (node (lf 1228942) (lf 131954482479148) (lf 1228942) (lf 1228942)) (node (lf 8657575999) (lf 1116976278525034520) (lf 8657575999) (lf 8657575999)) (node (lf 1892547) (lf 139646432968762) (lf 1892547) (lf 1892547)) (node (lf 3514795) (lf 801737494051029004) (lf 3514795) (lf 3514795))) (node (node (lf 97318121824421) (lf 112163272884282) (lf 97318121824421) (lf 97318121824421)) (node (lf 5302231115) (lf 1144006672784916520) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388489) (lf 8265069198701746569292) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375425) (lf 7231925407792333471780) (lf 3375425) (lf 3375425)))) (node (node (node (lf 79790579942186610048679940) (lf 3416479) (lf 8707800044979138199594) (lf 79790579942186610048679940)) (node (lf 35737416572945) (lf 7526956208386795044880) (lf 35737416572945) (lf 35737416572945)) (node (lf 132505178595473) (lf 1080977167783411756) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192107185) (lf 950360688256548912) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 97316511015049) (lf 927831143637172248) (lf 1099008060041363564) (lf 97316511015049)) (node (lf 66524816023607) (lf 1116971880478670864) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101272265) (lf 131948912050228) (lf 15101272265) (lf 15101272265)) (node (lf 136905641238713) (lf 6789203534629336137736) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1466531) (lf 123156241842222) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 9371765728147973521432) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 1080987063388209210) (lf 7315693605) (lf 7315693605)) (node (lf 3424537) (lf 1098979471933243404) (lf 3424537) (lf 3424537))) (node (node (lf 128105521160329) (lf 113262784528448) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928551661581) (lf 9150503887250951602216) (lf 59928551661581) (lf 59928551661581)) (node (lf 109412288176133265261412394) (lf 9371900865823608832078) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3457353) (lf 8560226089090658467876) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1335429) (lf 3473751) (lf 6789194543922755797030) (lf 1335429)) (node (lf 59926403964965) (lf 927853686511222860) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405666967755) (lf 139646432821292) (lf 131405666967755) (lf 131405666967755)) (node (lf 15906676941) (lf 950373879711924232) (lf 15906676941) (lf 15906676941))) (node (node (lf 7379454313395251101828) (lf 107212047810576) (lf 8707691961886615994416) (lf 7379454313395251101828)) (node (lf 1089971177395601554) (lf 927820693310373904) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1728659) (lf 139646432870446) (lf 1728659) (lf 1728659)) (node (lf 9224480056519836713138) (lf 1071984262045827155) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 1008913530189774888) (lf 1237015) (lf 1237015)) (node (lf 136351858475176) (lf 8855446040869469945872) (lf 136351858475176) (lf 136351858475176)) (node (lf 2056395) (lf 1008906378532044854) (lf 2056395) (lf 2056395)) (node (lf 16779215084) (lf 1098953084459974664) (lf 16779215084) (lf 16779215084))) (node (node (lf 88859811084653856798556166) (lf 123151745187875) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259987013) (lf 9371846792941266337816) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 1117005965339246656) (lf 16577798375) (lf 16577798375)) (node (lf 3359023) (lf 6494001601647080685604) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630618117) (lf 3342691) (lf 1098969577134391334) (lf 4630618117)) (node (lf 25841409253391) (lf 1144027568137027662) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412361) (lf 1144014369366392876) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735759) (lf 950356289404665892) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1171471) (lf 954852740864573456) (lf 9002839868166017318962) (lf 1171471)) (node (lf 93696104730989123407855654) (lf 79168729939984) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 974871) (lf 1080976068271767598) (lf 974871) (lf 974871)) (node (lf 8523817079) (lf 6567779555349635563528) (lf 8523817079) (lf 8523817079))) (node (node (lf 10330573028832560988168) (lf 109964249595948) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 69823350956087) (lf 83567179038744) (lf 69823350956087) (lf 69823350956087)) (node (lf 843877) (lf 8855446061760190873654) (lf 843877) (lf 843877)) (node (lf 70927023611969) (lf 936839987327189004) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 31338833174537) (lf 954863187500105782) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107668906181) (lf 9372062965723380514840) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807751488355205487820872) (lf 9371864833728054919240) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3506487) (lf 9002776810074652622884) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355786375) (lf 3506545) (lf 9002812842170206535722) (lf 13355786375)) (node (lf 35737416622121) (lf 1117024659922944112) (lf 35737416622121) (lf 35737416622121)) (node (lf 101553901283135817486237712) (lf 918844280247222316) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129722695761) (lf 828755795495026730) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1140973581) (lf 107212584615960) (lf 1062950675720011832) (lf 1140973581)) (node (lf 105015642742935) (lf 79169132642320) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901717) (lf 1008906378532012084) (lf 8120901717) (lf 8120901717)) (node (lf 70926621139049) (lf 6789167505832317108232) (lf 70926621139049) (lf 70926621139049))) (node (node (lf 4362280977) (lf 139651063988268) (lf 4362280977) (lf 4362280977)) (node (lf 11806492703664705568816) (lf 900803493190074392) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1925283) (lf 1080973869248479290) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 1062946276330831884) (lf 3293449) (lf 3293449))) (node (node (lf 97318121824393) (lf 123156241842234) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893214411) (lf 1008898681950601256) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803241) (lf 8855392030659290234956) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506497) (lf 9002812838871671652388) (lf 3506497) (lf 3506497)))) (node (node (node (lf 79791760605869320014209030) (lf 3441023) (lf 8781695107665167712298) (lf 79791760605869320014209030)) (node (lf 91880723694654925561987088) (lf 9150269686876188377104) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 132506252353741) (lf 1080980466318344236) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856721) (lf 828760193541537842) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 96766755192968) (lf 1008913529116033048) (lf 96766755192968) (lf 96766755192968)) (node (lf 35737953542185) (lf 8265042144118633463824) (lf 35737953542185) (lf 35737953542185)) (node (lf 14564270233) (lf 954873077803057204) (lf 14564270233) (lf 14564270233)) (node (lf 1121531563521933496) (lf 801715509052981256) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 55528894341157) (lf 136350381572142) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377247941) (lf 1080947480969297944) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 918844280247222336) (lf 15906709733) (lf 15906709733)) (node (lf 3244321) (lf 1071971067906097164) (lf 3244321) (lf 3244321))) (node (node (lf 8560118009301034107016) (lf 123158389325888) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 100344827939109294114897932) (lf 8855446054063609479208) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726059) (lf 9150666037728258162766) (lf 15906726059) (lf 15906726059)) (node (lf 3457357) (lf 8707908128071660404772) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 6789203551122010554406) (lf 1335431)) (node (lf 59926672416781) (lf 1008918479804039244) (lf 59926672416781) (lf 59926672416781)) (node (lf 113813078204559) (lf 113254932578348) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826572574799) (lf 116007604584456) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1006739467) (lf 79169333968912) (lf 8560226095687728234544) (lf 1006739467)) (node (lf 64325255864371) (lf 1116971880478507024) (lf 64325255864371) (lf 64325255864371)) (node (lf 12544308438262711230546) (lf 123151745237038) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 66528305913909) (lf 134154579607668) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10268893331) (lf 10939121708) (lf 10268893331) (lf 10268893331)) (node (lf 136351858360472) (lf 9372026932528314974224) (lf 136351858360472) (lf 136351858360472)) (node (lf 6241820749) (lf 927841584031465526) (lf 6241820749) (lf 6241820749)) (node (lf 115457138711704186634616894) (lf 792723697592205324) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 819747502366670982) (lf 131952334995508) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 44535120437257) (lf 9371864807339775852568) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 1117009263874179136) (lf 16040911015) (lf 16040911015)) (node (lf 3506479) (lf 8560036937906308562980) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221568645) (lf 3309929) (lf 7674638261661448142890) (lf 13221568645)) (node (lf 34637770711055) (lf 1080980471888609364) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750412305) (lf 123151745237036) (lf 53331750412305) (lf 53331750412305)) (node (lf 1144046262788374758) (lf 950373881590972452) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 9961593105863934074890) (lf 1008885487811190800) (lf 936846587618525234) (lf 9961593105863934074890)) (node (lf 105015777091763) (lf 927820693310439440) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023641) (lf 1117005965339246638) (lf 2023641) (lf 2023641)) (node (lf 7986798647) (lf 8560027915313891016712) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416393353) (lf 113262784528428) (lf 12416393353) (lf 12416393353)) (node (lf 69823216705583) (lf 954846689523761176) (lf 69823216705583) (lf 69823216705583)) (node (lf 106994141370981130044981282) (lf 9372062982216054931510) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 70926084087873) (lf 828755793682972684) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 26940786647049) (lf 1008913531129298998) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035209) (lf 92362869407784) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751488355205487591464) (lf 9150539933640156676168) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3277113) (lf 7010555471708161441828) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208417415) (lf 3408249) (lf 8560118005998136262698) (lf 11208417415)) (node (lf 62126769446959) (lf 1144050657881211000) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709085573325) (lf 1117002666804314156) (lf 123709085573325) (lf 123709085573325)) (node (lf 70926084153425) (lf 950367284923760682) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 3288473615) (lf 819744752580083736) (lf 1062957272789778500) (lf 3288473615)) (node (lf 9076653868811560468630) (lf 1080943082922786832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288921) (lf 112155286782004) (lf 6510288921) (lf 6510288921)) (node (lf 70926621024345) (lf 8781415865796572561416) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 158333969563664) (lf 10939220014) (lf 158333969563664) (lf 158333969563664)) (node (lf 1614019) (lf 1008889885857579032) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 1080976068271767610) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293453) (lf 936846584397053964) (lf 3293453) (lf 3293453))) (node (node (lf 97318121808009) (lf 131954482479162) (lf 97318121808009) (lf 97318121808009)) (node (lf 13893197963) (lf 900812289283194920) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579048063144) (lf 9150593979034708475980) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3195205) (lf 8560118002699601379364) (lf 3195205) (lf 3195205)))) (node (node (node (lf 92919001325703) (lf 3244417) (lf 9003074050948594499626) (lf 92919001325703)) (node (lf 16107577512) (lf 756683906530738192) (lf 16107577512) (lf 16107577512)) (node (lf 123709085524113) (lf 1117015860944044076) (lf 123709085524113) (lf 123709085524113)) (node (lf 1085498367919587536) (lf 1098994319501459506) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 936845489248256136) (lf 1116999920173121560) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 66524279119913) (lf 7822338300747308433424) (lf 66524279119913) (lf 66524279119913)) (node (lf 761931) (lf 1008918473160097844) (lf 761931) (lf 761931)) (node (lf 1121530463204868280) (lf 7674701293364533772296) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 88255274414891845003001860) (lf 100066497314868) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670170696942895236) (lf 918817891968090136) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 1080973869248479296) (lf 16443613413) (lf 16443613413)) (node (lf 3260709) (lf 127551939608588) (lf 3260709) (lf 3260709))) (node (node (lf 58827831894059) (lf 136352529055808) (lf 58827831894059) (lf 58827831894059)) (node (lf 114362968260804) (lf 9372026945722454507560) (lf 114362968260804) (lf 114362968260804)) (node (lf 16846250155) (lf 9150666041026793046100) (lf 16846250155) (lf 16846250155)) (node (lf 3457359) (lf 8781713118765142343716) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 90117) (lf 3375445) (lf 6494019617145101828134) (lf 90117)) (node (lf 128654337392778) (lf 927851487487967304) (lf 128654337392778) (lf 128654337392778)) (node (lf 61028331806791) (lf 109955994992684) (lf 61028331806791) (lf 61028331806791)) (node (lf 13429734148749317144620) (lf 9372063005305799114848) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 110511187370117) (lf 89619861700624) (lf 7674647272159237783600) (lf 110511187370117)) (node (lf 30240126951443) (lf 79167924568080) (lf 30240126951443) (lf 30240126951443)) (node (lf 8855446076609906966672) (lf 100059182432302) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1990771) (lf 1062965523690389572) (lf 1990771) (lf 1990771))) (node (node (lf 12013723795) (lf 92369915854888) (lf 12013723795) (lf 12013723795)) (node (lf 66524279021593) (lf 7822347307946563190800) (lf 66524279021593) (lf 66524279021593)) (node (lf 679963) (lf 1117009263874179124) (lf 679963) (lf 679963)) (node (lf 2056435) (lf 8781587002582412951560) (lf 2056435) (lf 2056435))) (node (node (lf 1026913085091496068) (lf 109962102112308) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 98531217785703672605851654) (lf 1116976278525181976) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369543845) (lf 1008918473160097856) (lf 15369543845) (lf 15369543845)) (node (lf 3227943) (lf 134149009473548) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335443) (lf 3490145) (lf 7674674288259443916838) (lf 1335443)) (node (lf 61026184060971) (lf 1144026468625399884) (lf 61026184060971) (lf 61026184060971)) (node (lf 1071971074416623758) (lf 100059853537324) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 69826438094895) (lf 116011630624780) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 13624270987) (lf 107212047908880) (lf 1062946277673500720) (lf 13624270987)) (node (lf 1387172460663054372) (lf 79169132544016) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 1098997070630109380) (lf 116553870213166) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16443662549) (lf 936823494652559368) (lf 16443662549) (lf 16443662549))) (node (node (lf 12282159251) (lf 10939220012) (lf 12282159251) (lf 12282159251)) (node (lf 11585104751532957909018) (lf 756688304577249304) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8657838161) (lf 1144014369366474806) (lf 8657838161) (lf 8657838161)) (node (lf 140204511772910) (lf 936838887815544844) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 1384489) (lf 139651063988276) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485877768) (lf 9150539907251877609496) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642343) (lf 1117024657037197376) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424565) (lf 6567806592340562624548) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1006706695) (lf 3162479) (lf 792727001495896106) (lf 1006706695)) (node (lf 91277957943850287122169870) (lf 1080987066810892384) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192781) (lf 112155286831148) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 950352991003951142) (lf 1974385) (lf 1974385))) (node (node (lf 113809185431687) (lf 1116971880478695440) (lf 1098976174204158002) (lf 113809185431687)) (node (lf 105015777091735) (lf 1143993478645448720) (lf 105015777091735) (lf 105015777091735)) (node (lf 2023623) (lf 1117015860944044078) (lf 2023623) (lf 2023623)) (node (lf 17114783987) (lf 6567788562548890320904) (lf 17114783987) (lf 17114783987))) (node (node (lf 3959644179) (lf 123151745310764) (lf 3959644179) (lf 3959644179)) (node (lf 35738356228145) (lf 83566373748760) (lf 35738356228145) (lf 35738356228145)) (node (lf 1876131) (lf 123151745286202) (lf 1876131) (lf 1876131)) (node (lf 3326211) (lf 1071950177184858124) (lf 3326211) (lf 3326211))) (node (node (lf 31339370061833) (lf 10939269178) (lf 31339370061833) (lf 31339370061833)) (node (lf 8560262142083443769480) (lf 1008898681950535720) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835915945) (lf 9372026963314640552008) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522875) (lf 9002803831672416895012) (lf 3522875) (lf 3522875)))) (node (node (node (lf 40133852274697) (lf 3539321) (lf 855777396279197738) (lf 40133852274697)) (node (lf 35737416605713) (lf 684626312090026000) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912858284177) (lf 1144026463994478636) (lf 114912858284177) (lf 114912858284177)) (node (lf 111225898279994892218925104) (lf 1098994318964588586) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 3288473609) (lf 107212584779800) (lf 1098992666878574672) (lf 3288473609)) (node (lf 66524279136309) (lf 954842291477413904) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564368585) (lf 113254932676660) (lf 14564368585) (lf 14564368585)) (node (lf 113643749955258445145505848) (lf 8707655911099364409352) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1351843) (lf 112163272884270) (lf 1351843) (lf 1351843)) (node (lf 55531042054213) (lf 8264961083723387158552) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047258149) (lf 1008922871206674490) (lf 7047258149) (lf 7047258149)) (node (lf 3326231) (lf 936849882931986444) (lf 3326231) (lf 3326231))) (node (node (lf 101716705222793) (lf 109964249595968) (lf 101716705222793) (lf 101716705222793)) (node (lf 44535388872717) (lf 8265042157312772997160) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 8265096221399022469198) (lf 7449976939) (lf 7449976939)) (node (lf 3375433) (lf 7674728330355460833316) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 9002776811174164250662) (lf 1106053)) (node (lf 26941055131661) (lf 1080973874818842696) (lf 26941055131661) (lf 26941055131661)) (node (lf 100949364644900102929465358) (lf 123151745138732) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177957) (lf 950352988990685192) (lf 16175177957) (lf 16175177957))) (node (node (lf 110512261243017) (lf 107212047761424) (lf 7231952435987167510576) (lf 110512261243017)) (node (lf 63225878470707) (lf 79169132527632) (lf 63225878470707) (lf 63225878470707)) (node (lf 1745107) (lf 123151745187886) (lf 1745107) (lf 1745107)) (node (lf 16846348531) (lf 1071972723750453328) (lf 16846348531) (lf 16846348531))) (node (node (lf 1745049) (lf 92369916002344) (lf 1745049) (lf 1745049)) (node (lf 136901614297241) (lf 8855391997673941401616) (lf 136901614297241) (lf 136901614297241)) (node (lf 104576584825608356753915930) (lf 1144037459110920244) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056437) (lf 1044909888931430408) (lf 2056437) (lf 2056437))) (node (node (lf 30239724199943) (lf 113262784528436) (lf 30239724199943) (lf 30239724199943)) (node (lf 15503843527) (lf 7822320290746845429784) (lf 15503843527) (lf 15503843527)) (node (lf 7449927751) (lf 954876376337989696) (lf 7449927751) (lf 7449927751)) (node (lf 3195179) (lf 6789167509130851991566) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483101701) (lf 3195235) (lf 8560226090190170095654) (lf 2483101701)) (node (lf 61027123601455) (lf 1080977173353726030) (lf 61027123601455) (lf 61027123601455)) (node (lf 53331750412365) (lf 1008906378532012076) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192090831) (lf 14161018892) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 9887652990688889487364) (lf 918841536031588368) (lf 7674674294856513683506) (lf 9887652990688889487364)) (node (lf 30239992635415) (lf 1116971880478523408) (lf 30239992635415) (lf 30239992635415)) (node (lf 729111) (lf 139646432968750) (lf 729111) (lf 729111)) (node (lf 16443547861) (lf 6125057697579801018376) (lf 16443547861) (lf 16443547861))) (node (node (lf 1253401) (lf 4496818220) (lf 1253401) (lf 1253401)) (node (lf 35738356244527) (lf 83566373732376) (lf 35738356244527) (lf 35738356244527)) (node (lf 1843416) (lf 8265069186607118663734) (lf 1843416) (lf 1843416)) (node (lf 70927023808577) (lf 1098968476816801804) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 57727112241189) (lf 107214598045750) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035271) (lf 9371954879332323426328) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642281) (lf 7822338331533634011208) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408183) (lf 8560054952304818077732) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9597689991) (lf 3375473) (lf 8560090984400371990570) (lf 9597689991)) (node (lf 35737416622125) (lf 1117015865977405536) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750363153) (lf 131948912050220) (lf 53331750363153) (lf 53331750363153)) (node (lf 70926084202577) (lf 116009617850406) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 927820697673220230) (lf 1144021517400522768) (lf 8707908139066776682552) (lf 927820697673220230)) (node (lf 135802505322675) (lf 8264961079325340647440) (lf 135802505322675) (lf 135802505322675)) (node (lf 1777753) (lf 1144050653250650158) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 8781397851398063046664) (lf 16577781943) (lf 16577781943))) (node (node (lf 1556630) (lf 136350381572140) (lf 1556630) (lf 1556630)) (node (lf 70922862534705) (lf 819738698689445912) (lf 70922862534705) (lf 70922862534705)) (node (lf 1892515) (lf 918844280247222330) (lf 1892515) (lf 1892515)) (node (lf 3547567) (lf 828759092217905164) (lf 3547567) (lf 3547567))) (node (node (lf 101716168335525) (lf 113262784528442) (lf 101716168335525) (lf 101716168335525)) (node (lf 7181279307) (lf 92362466770984) (lf 7181279307) (lf 7181279307)) (node (lf 136904835899561) (lf 8855365009061525962828) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408193) (lf 7674647265562168016932) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79791760533807327459983364) (lf 3359103) (lf 8781587021274110623786) (lf 79791760533807327459983364)) (node (lf 62126769446953) (lf 7822104113566684741648) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709085556937) (lf 1117005965339246636) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074449) (lf 950373882396278832) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 114908697059465) (lf 927848735823216664) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772715033) (lf 1143993478645547024) (lf 31339772715033) (lf 31339772715033)) (node (lf 16711950553) (lf 136347495432244) (lf 16711950553) (lf 16711950553)) (node (lf 136905641107641) (lf 7674647250169005228040) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1351717) (lf 123158389325870) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 900803493190123544) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 1117015860944044090) (lf 7852564549) (lf 7852564549)) (node (lf 3473689) (lf 101163660148748) (lf 3473689) (lf 3473689))) (node (node (lf 6789194545579406164104) (lf 116559171977280) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 100344827939109294114947140) (lf 8265069178910537269288) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 8855446074954330406990) (lf 16040960235) (lf 16040960235)) (node (lf 3375437) (lf 8707800041680603316260) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 7674638259462424887334) (lf 1597573)) (node (lf 59926403964941) (lf 954875282128011340) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912858300559) (lf 3892740140) (lf 114912858300559) (lf 114912858300559)) (node (lf 1080994218402152652) (lf 936823495659749384) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7379454317793297612932) (lf 819744752043212816) (lf 8781478938181588418608) (lf 7379454317793297612932)) (node (lf 133052920774802) (lf 954842291477250064) (lf 133052920774802) (lf 133052920774802)) (node (lf 1744981) (lf 100059853537326) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 127557509841000) (lf 2007157) (lf 2007157))) (node (node (lf 3691192343) (lf 1116985077504344104) (lf 3691192343) (lf 3691192343)) (node (lf 136351858475160) (lf 9150593946049359642640) (lf 136351858475160) (lf 136351858475160)) (node (lf 16778936522) (lf 1080963973643714614) (lf 16778936522) (lf 16778936522)) (node (lf 2089087) (lf 1062927584632881164) (lf 2089087) (lf 2089087))) (node (node (lf 88859811120682653817520134) (lf 123156241842228) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 40136939708425) (lf 7822338305145354944536) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 1144027563506122816) (lf 15638257863) (lf 15638257863)) (node (lf 3408175) (lf 6567788577942053109796) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4630814725) (lf 3178857) (lf 6567833617236861780010) (lf 4630814725)) (node (lf 61026049810471) (lf 1008922875703066708) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843434569) (lf 4295442476) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203773485263) (lf 950357388916310052) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 43433863553039) (lf 954870333050617872) (lf 828760196561436722) (lf 43433863553039)) (node (lf 93696104730989123407855638) (lf 79169132593168) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038938879508502) (lf 1144026463994478638) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8121147447) (lf 6789140484234552836104) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893321) (lf 112161125400620) (lf 10268893321) (lf 10268893321)) (node (lf 69823350956079) (lf 900803493190008856) (lf 69823350956079) (lf 69823350956079)) (node (lf 876645) (lf 9150593966940080570422) (lf 876645) (lf 876645)) (node (lf 70926621089889) (lf 1062940778772611084) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 57728185999399) (lf 954870335600754742) (lf 57728185999399) (lf 57728185999399)) (node (lf 119310502109321) (lf 92362064101416) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807751488355205487820840) (lf 8265069196502723313736) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522871) (lf 765702105196740644) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10134610055) (lf 3277173) (lf 801734200750653482) (lf 10134610055)) (node (lf 26941189333009) (lf 1117024662070427760) (lf 26941189333009) (lf 26941189333009)) (node (lf 101553901350691461298487312) (lf 927851479636181036) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129722695729) (lf 950360687853895722) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 26939175854093) (lf 89620398587928) (lf 1098979472739041336) (lf 26939175854093)) (node (lf 135802505322663) (lf 918813493921529872) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385241) (lf 1080963973643681844) (lf 5973385241) (lf 5973385241)) (node (lf 70926621122665) (lf 7231889363602151653384) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 6509764625) (lf 10939170862) (lf 6509764625) (lf 6509764625)) (node (lf 565315) (lf 918817891967991832) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 1117002666804314170) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 1098975073886666764) (lf 3326217) (lf 3326217))) (node (node (lf 128104984289447) (lf 123151745310778) (lf 128104984289447) (lf 128104984289447)) (node (lf 15772262603) (lf 1116985074618105896) (lf 15772262603) (lf 15772262603)) (node (lf 132506789159081) (lf 9150539935839179931724) (lf 132506789159081) (lf 132506789159081)) (node (lf 3522881) (lf 801730902215770148) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79791760605869320014209028) (lf 3473791) (lf 9003056036550084984874) (lf 79791760605869320014209028)) (node (lf 91882494649641645491191848) (lf 9371630615761105649680) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 123709085556881) (lf 1117009263874179116) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057856689) (lf 950360688390766642) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 114358941237384) (lf 1080953530968047640) (lf 114358941237384) (lf 114358941237384)) (node (lf 35737953542169) (lf 8855337954478412857360) (lf 35737953542169) (lf 35737953542169)) (node (lf 16711884953) (lf 1008916274136809524) (lf 16711884953) (lf 16711884953)) (node (lf 1121531563521802424) (lf 7674674271766769500168) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 88253503491431971867082756) (lf 136352529055790) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172896167502018) (lf 1116976278525132824) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 927851479636181056) (lf 16443580645) (lf 16443580645)) (node (lf 3178789) (lf 1098992666072973324) (lf 3178789) (lf 3178789))) (node (node (lf 32438747504683) (lf 131952334995520) (lf 32438747504683) (lf 32438747504683)) (node (lf 130306155323595) (lf 9150593959243499175976) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846282987) (lf 9372026966613175435342) (lf 16846282987) (lf 16846282987)) (node (lf 3359055) (lf 8781695104366632828964) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 7674647266661679644710) (lf 1597575)) (node (lf 59926403915789) (lf 1080976071694614604) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405532717199) (lf 123151745187884) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826572574767) (lf 74775381401608) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 2885787659) (lf 107212047859728) (lf 9002947953457562779696) (lf 2885787659)) (node (lf 64324987412517) (lf 1143993478645383184) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308436063486623812) (lf 136347495383086) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 64328208916533) (lf 738665108095467528) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 1253527) (lf 13086605356) (lf 1253527) (lf 1253527)) (node (lf 34638576050203) (lf 9372062961325334003728) (lf 34638576050203) (lf 34638576050203)) (node (lf 794719) (lf 954863182198341686) (lf 794719) (lf 794719)) (node (lf 115457138711704186097745982) (lf 801730896981164044) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1035927981128999074) (lf 131954482479156) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 57729259970569) (lf 8855364980474223640600) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 1144030862041055296) (lf 16577781927) (lf 16577781927)) (node (lf 3522863) (lf 8707610890496253411364) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1351813) (lf 3342697) (lf 8560081977201117233194) (lf 1351813)) (node (lf 61027123585063) (lf 1117009268907638868) (lf 61027123585063) (lf 61027123585063)) (node (lf 62127843434513) (lf 131948912001068) (lf 62127843434513) (lf 62127843434513)) (node (lf 1080995317913796814) (lf 1062965521542905892) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 9961593105863934074886) (lf 1008913528579162128) (lf 9003056040948131495986) (lf 9961593105863934074886)) (node (lf 101717107957927) (lf 954842291477315600) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777815) (lf 1008922871206674478) (lf 1777815) (lf 1777815)) (node (lf 16712130803) (lf 8707601867903835865096) (lf 16712130803) (lf 16712130803))) (node (node (lf 14563877001) (lf 116559171977260) (lf 14563877001) (lf 14563877001)) (node (lf 69823216672815) (lf 1008889885857513496) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892581) (lf 109955995140154) (lf 1892581) (lf 1892581)) (node (lf 14167680482238152966240) (lf 855777391849848844) (lf 14167680482238152966240) (lf 14167680482238152966240))) (node (node (lf 57727649128485) (lf 1080963977066709046) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262142083443769540) (lf 92363272060968) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751488355205353373736) (lf 8855446071655795523656) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3359035) (lf 7231916400593078714404) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 3424633) (lf 8707691958588081111082) (lf 13356032135)) (node (lf 62125695688721) (lf 684626311150501904) (lf 62125695688721) (lf 62125695688721)) (node (lf 132505178595533) (lf 1144024264971190316) (lf 132505178595533) (lf 132505178595533)) (node (lf 70926084153393) (lf 950373881993625642) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1140957193) (lf 878301993096364056) (lf 1071964472044535876) (lf 1140957193)) (node (lf 1515577) (lf 1116971880478621712) (lf 1515577) (lf 1515577)) (node (lf 8120901705) (lf 123151745237044) (lf 8120901705) (lf 8120901705)) (node (lf 70926621024313) (lf 765686712033951752) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 303139) (lf 13086703662) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 1080947480969248792) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 1144026463994478650) (lf 1876069) (lf 1876069)) (node (lf 3326221) (lf 1062947375842476044) (lf 3326221) (lf 3326221))) (node (node (lf 128104984289445) (lf 136350381572154) (lf 128104984289445) (lf 128104984289445)) (node (lf 15772246155) (lf 1008898681950699560) (lf 15772246155) (lf 15772246155)) (node (lf 8855486620552901755048) (lf 9371954907919625748556) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3227973) (lf 8707691955289546227748) (lf 3227973) (lf 3227973)))) (node (node (node (lf 110511187370119) (lf 89619861889040) (lf 1062942979138617386) (lf 110511187370119)) (node (lf 16107577488) (lf 7822176171160722800656) (lf 16107577488) (lf 16107577488)) (node (lf 132505178546321) (lf 1144037459110920236) (lf 132505178546321) (lf 132505178546321)) (node (lf 1085498367919587504) (lf 116010423156786) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 114361021636744) (lf 1144003925751349272) (lf 114361021636744) (lf 114361021636744)) (node (lf 66524279119897) (lf 8265060158517142978576) (lf 66524279119897) (lf 66524279119897)) (node (lf 1007709) (lf 1117004865827602484) (lf 1007709) (lf 1007709)) (node (lf 2056315) (lf 7674728314962298044424) (lf 2056315) (lf 2056315))) (node (node (lf 88255274414894044026257412) (lf 10939220020) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670172895966150788) (lf 927825091357048856) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 1117002666804314176) (lf 15906676933) (lf 15906676933)) (node (lf 3309861) (lf 1071986461069115404) (lf 3309861) (lf 3309861))) (node (node (lf 90068884532267570048622626) (lf 139648916504640) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 129756332400842) (lf 3490037804) (lf 129756332400842) (lf 129756332400842)) (node (lf 15772246187) (lf 9372026969911710318676) (lf 15772246187) (lf 15772246187)) (node (lf 3490127) (lf 9003074047650059616292) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 90119) (lf 3391829) (lf 6567806593440074252326) (lf 90119)) (node (lf 128654337392778) (lf 954873085252239432) (lf 128654337392778) (lf 128654337392778)) (node (lf 61028331806735) (lf 112155286683692) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429720636300764741676) (lf 9372063014101892137072) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 92919001391241) (lf 107212047745040) (lf 8707664940288851722288) (lf 92919001391241)) (node (lf 63225610018867) (lf 79168327221264) (lf 63225610018867) (lf 63225610018867)) (node (lf 8855446076609906933904) (lf 4295393326) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7852679219) (lf 116011631116356) (lf 7852679219) (lf 7852679219))) (node (node (lf 1253523) (lf 92369915904040) (lf 1253523) (lf 1253523)) (node (lf 94300641436780481776877608) (lf 9150512881256066826256) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1007691) (lf 1144030862041055284) (lf 1007691) (lf 1007691)) (node (lf 2056427) (lf 9002947931467330224136) (lf 2056427) (lf 2056427))) (node (node (lf 125355399856260) (lf 109964249595956) (lf 125355399856260) (lf 125355399856260)) (node (lf 13893181639) (lf 1143997876692058136) (lf 13893181639) (lf 13893181639)) (node (lf 9003074085041038983332) (lf 1080976068271767616) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3309863) (lf 6567779558648170446862) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3514795) (lf 8560118003799113007142) (lf 1597587)) (node (lf 26941189316623) (lf 954876383787122766) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071970524325265550) (lf 900819985864507436) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 110621361578709332567834670) (lf 116012436029452) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 13624500363) (lf 900799095143686160) (lf 1071953476928258096) (lf 13624500363)) (node (lf 1499191) (lf 954842291477266448) (lf 1499191) (lf 1499191)) (node (lf 778329) (lf 123151745286190) (lf 778329) (lf 778329)) (node (lf 16712114405) (lf 1062924286097981448) (lf 16712114405) (lf 16712114405))) (node (node (lf 1237127) (lf 13086703660) (lf 1237127) (lf 1237127)) (node (lf 11585104751532957843482) (lf 8855193843688383250456) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 106390194929471084095537232) (lf 8265042165009354391606) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 140204511772862) (lf 1044925280483049484) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 26940786663461) (lf 100066497347638) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485861384) (lf 9371900836136794882072) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642341) (lf 1144046255204073536) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506485) (lf 6789167521225479897124) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 6789203553321033809962) (lf 2617319431)) (node (lf 91277957943850287122137102) (lf 1080987063388209219) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53331750395921) (lf 113254932676652) (lf 53331750395921) (lf 53331750395921)) (node (lf 70926084202605) (lf 950356289538883622) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 13892722831) (lf 1116999919636250640) (lf 8707746009480191049784) (lf 13892722831)) (node (lf 135802505339063) (lf 819734300911386640) (lf 135802505339063) (lf 135802505339063)) (node (lf 1630359) (lf 1144037459110920238) (lf 1630359) (lf 1630359)) (node (lf 16577880247) (lf 6789149491433807593480) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959644171) (lf 123158389325868) (lf 3959644171) (lf 3959644171)) (node (lf 70922862583865) (lf 83567179055128) (lf 70922862583865) (lf 70922862583865)) (node (lf 1925351) (lf 131948912050234) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 1098971775351734284) (lf 3350935) (lf 3350935))) (node (node (lf 57727649128457) (lf 13086752826) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262142083443753096) (lf 1080956277062205480) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108608430249) (lf 9372062992111659581512) (lf 128108608430249) (lf 128108608430249)) (node (lf 3162431) (lf 792723702961012772) (lf 3162431) (lf 3162431)))) (node (node (node (lf 40134926016521) (lf 3187075) (lf 8707746001783609655338) (lf 40134926016521)) (node (lf 62126769446957) (lf 684626312492679184) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353743) (lf 954876376337989676) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107241) (lf 116009886285866) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5435957257) (lf 900827138058944536) (lf 1062977063999078504) (lf 5435957257)) (node (lf 35737953558569) (lf 1008885487811166224) (lf 35737953558569) (lf 35737953558569)) (node (lf 16711885013) (lf 116553870213172) (lf 16711885013) (lf 16711885013)) (node (lf 113643749955257345633878072) (lf 8781442887394336833544) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1368227) (lf 116559171977262) (lf 1368227) (lf 1368227)) (node (lf 46734143692805) (lf 8855256894083166552088) (lf 46734143692805) (lf 46734143692805)) (node (lf 7852630117) (lf 1080980466318344250) (lf 7852630117) (lf 7852630117)) (node (lf 3375385) (lf 1044936275599491084) (lf 3375385) (lf 3375385))) (node (node (lf 128105521225897) (lf 112163272884288) (lf 128105521225897) (lf 128105521225897)) (node (lf 59928820162573) (lf 9150485872852442087464) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742763) (lf 8855392031758801862734) (lf 7315742763) (lf 7315742763)) (node (lf 3408201) (lf 8707745998485074772004) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 765703204708368422) (lf 1138821)) (node (lf 59926672416811) (lf 1117002671837872200) (lf 59926672416811) (lf 59926672416811)) (node (lf 100949364644900102929432590) (lf 131948911902764) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057823949) (lf 950367282642059272) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 6198790635083801870468) (lf 89619861766160) (lf 7674674293757002055728) (lf 6198790635083801870468)) (node (lf 100067571941522) (lf 900799095143497744) (lf 100067571941522) (lf 100067571941522)) (node (lf 1728707) (lf 131948911951918) (lf 1728707) (lf 1728707)) (node (lf 16577880243) (lf 1098994321514725456) (lf 16577880243) (lf 16577880243))) (node (node (lf 1745029) (lf 107213658521640) (lf 1745029) (lf 1745029)) (node (lf 136901614182553) (lf 9150539902853831098384) (lf 136901614182553) (lf 136901614182553)) (node (lf 1728715) (lf 1144046255204073524) (lf 1728715) (lf 1728715)) (node (lf 2056429) (lf 1062924287440945160) (lf 2056429) (lf 2056429))) (node (node (lf 88858040197222780681601030) (lf 116559171977268) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486430125394151096454) (lf 8855337958876459368472) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927719) (lf 1008919572671742016) (lf 7449927719) (lf 7449927719)) (node (lf 3244331) (lf 801718807587864590) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630585349) (lf 3228003) (lf 8781695105466144456742) (lf 4630585349)) (node (lf 61026184060943) (lf 1117005968225271886) (lf 61026184060943) (lf 61026184060943)) (node (lf 62127843434573) (lf 1080963973643681836) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203907735783) (lf 950350791846445092) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9887797105876965343236) (lf 927820693310562320) (lf 8560118010396182773810) (lf 9887797105876965343236)) (node (lf 65424633258023) (lf 1143993478645399568) (lf 65424633258023) (lf 65424633258023)) (node (lf 974919) (lf 1008916274136809518) (lf 974919) (lf 974919)) (node (lf 1117027414004498644) (lf 6272631650169745866760) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1677910025) (lf 13086752812) (lf 1677910025) (lf 1677910025)) (node (lf 69823350956091) (lf 819738698689380376) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843408) (lf 9150512902146787754038) (lf 1843408) (lf 1843408)) (node (lf 70927023743073) (lf 90168543707148) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 26940786663433) (lf 927841589735833654) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035269) (lf 9150666008041444212760) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129453998121) (lf 8265060189303468556360) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424567) (lf 8707628904894762926116) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134560903) (lf 3457393) (lf 8707664936990316838954) (lf 10134560903)) (node (lf 26941189365777) (lf 1144037461594194016) (lf 26941189365777) (lf 26941189365777)) (node (lf 62127843385361) (lf 136347495432236) (lf 62127843385361) (lf 62127843385361)) (node (lf 70926084202545) (lf 950356289807319082) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1187857) (lf 878294296514854936) (lf 1044936277210497080) (lf 1187857)) (node (lf 100617327796375) (lf 8855256889685120040976) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288981) (lf 100059853537332) (lf 6510288981) (lf 6510288981)) (node (lf 9372063017957968363702) (lf 747672313524437000) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1556622) (lf 136352529055788) (lf 1556622) (lf 1556622)) (node (lf 8657575993) (lf 83566776451096) (lf 8657575993) (lf 8657575993)) (node (lf 1990891) (lf 927851479636181050) (lf 1990891) (lf 1990891)) (node (lf 3178761) (lf 855780690384781324) (lf 3178761) (lf 3178761))) (node (node (lf 128104447402149) (lf 116559171977274) (lf 128104447402149) (lf 128104447402149)) (node (lf 5167996939) (lf 1008898681950552104) (lf 5167996939) (lf 5167996939)) (node (lf 128108474212521) (lf 9371873843126332932172) (lf 128108474212521) (lf 128108474212521)) (node (lf 3440961) (lf 8560090981101837107236) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 9002947950159027896362) (lf 79791760605864921497911300)) (node (lf 62125695639569) (lf 8264825971336519286800) (lf 62125695639569) (lf 62125695639569)) (node (lf 132505178579145) (lf 1144027563506122796) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074417) (lf 1044951123838697520) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 114910844559503) (lf 954870333587488792) (lf 114910844559503) (lf 114910844559503)) (node (lf 66524279136297) (lf 7527172381168909221904) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101272217) (lf 139646432968756) (lf 15101272217) (lf 15101272217)) (node (lf 136904835801273) (lf 8560090965708674318344) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 29140078370853) (lf 131952334995502) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907840344261) (lf 927825091356999704) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564517) (lf 1144037459110920250) (lf 7852564517) (lf 7852564517)) (node (lf 3490073) (lf 107760730013708) (lf 3490073) (lf 3490073))) (node (node (lf 8560081976655523119240) (lf 116561319460928) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100344237589254090412032012) (lf 9150512894450206359592) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846266603) (lf 9150593980134220103758) (lf 16846266603) (lf 16846266603)) (node (lf 3391821) (lf 9002947946860493013028) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1138823) (lf 3539287) (lf 8560081975002093977638) (lf 1138823)) (node (lf 26941055082509) (lf 954875284275494988) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405666967751) (lf 4295393324) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 1044951121154342920) (lf 1957999) (lf 1957999))) (node (node (lf 7379454317793767399558) (lf 819734301515366416) (lf 9002839867066505691184) (lf 7379454317793767399558)) (node (lf 1089971177395601554) (lf 1008885487811002384) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762974726248130400632900) (lf 1008906378532012078) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528306159669) (lf 129756533096556) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 3691175943) (lf 1116999921246863400) (lf 3691175943) (lf 3691175943)) (node (lf 1116994424628641944) (lf 9371954874934276915216) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 6510321749) (lf 1116992771199549494) (lf 6510321749) (lf 6510321749)) (node (lf 70927023726655) (lf 747687700647411724) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 88859811120685952352403462) (lf 123151745310772) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259986953) (lf 8855355973274968883224) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 1008922871206674496) (lf 15638257831) (lf 15638257831)) (node (lf 3440943) (lf 6789149506826970382372) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1122437) (lf 3211625) (lf 6789194546121779052586) (lf 1122437)) (node (lf 34637770743823) (lf 1008922877850550356) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535523123217) (lf 112155286781996) (lf 44535523123217) (lf 44535523123217)) (node (lf 140203773452495) (lf 950360687451242532) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 9961448974183116652550) (lf 1008885487810928656) (lf 882803392089980978) (lf 9961448974183116652550)) (node (lf 93696104730989123407757334) (lf 900799095143563280) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777875) (lf 954876376337989678) (lf 1777875) (lf 1777875)) (node (lf 7986896951) (lf 7231862342004387381256) (lf 7986896951) (lf 7986896951))) (node (node (lf 12416393367) (lf 112163272884268) (lf 12416393367) (lf 12416393367)) (node (lf 34638576148527) (lf 918817891967926296) (lf 34638576148527) (lf 34638576148527)) (node (lf 876647) (lf 9150666024534118629430) (lf 876647) (lf 876647)) (node (lf 70926621089857) (lf 792726996127137804) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 57727112241161) (lf 1008906383028650038) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 92362466754600) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807456308923179341512744) (lf 8855365006862502707272) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178809) (lf 6567833613938326896676) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11208351879) (lf 3252619) (lf 7231952432688632627242) (lf 11208351879)) (node (lf 62125695688745) (lf 1144046259834699888) (lf 62125695688745) (lf 62125695688745)) (node (lf 101553901350691461298454544) (lf 1008916274136809516) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 70926084186193) (lf 828755796300333098) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 26939175854089) (lf 107212584632344) (lf 936856483223175236) (lf 26939175854089)) (node (lf 9076626847213796245654) (lf 954842291477364752) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288969) (lf 1116992771199516724) (lf 6510288969) (lf 6510288969)) (node (lf 70926621122617) (lf 7674611221371986198536) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 6510092313) (lf 13086654510) (lf 6510092313) (lf 6510092313)) (node (lf 581699) (lf 927825091356950552) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 927853678659469370) (lf 1990819) (lf 1990819)) (node (lf 3195149) (lf 96765613572108) (lf 3195149) (lf 3195149))) (node (node (lf 128104447402121) (lf 123158389325882) (lf 128104447402121) (lf 128104447402121)) (node (lf 13758980235) (lf 819747495453573160) (lf 13758980235) (lf 13758980235)) (node (lf 136904835670185) (lf 9371900864724097204300) (lf 136904835670185) (lf 136904835670185)) (node (lf 3547567) (lf 7231952429390097743908) (lf 3547567) (lf 3547567)))) (node (node (node (lf 84122371432583) (lf 3506559) (lf 1044928580629102634) (lf 84122371432583)) (node (lf 132503030800529) (lf 756683905188560912) (lf 132503030800529) (lf 132503030800529)) (node (lf 132505178579089) (lf 1144030862041055276) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057660081) (lf 950373882530496562) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 936845489248256136) (lf 1080971123154092056) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 66524816023605) (lf 9150485859658302554128) (lf 66524816023605) (lf 66524816023605)) (node (lf 9150593986187708924056) (lf 1117002666804314164) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 9187586568371679461560) (lf 8707691939896383438856) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 88255274414894044227608610) (lf 139648916504622) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 7822338331541218279556) (lf 1143997876692008984) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 954873077803057216) (lf 15638241477) (lf 15638241477)) (node (lf 3195173) (lf 1062977062656868364) (lf 3195173) (lf 3195173))) (node (node (lf 25841543503883) (lf 131954482479168) (lf 25841543503883) (lf 25841543503883)) (node (lf 130305886871749) (lf 9371954888128416448552) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943819) (lf 9372062995410194464846) (lf 16040943819) (lf 16040943819)) (node (lf 3408207) (lf 9003056033251550101540) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204363) (lf 3408225) (lf 8560090982201348735014) (lf 1204363)) (node (lf 26941189349415) (lf 1080976073842098252) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405532684431) (lf 131948911951916) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856700463) (lf 116009482878988) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 2885804043) (lf 79169132453904) (lf 936845488106897456) (lf 2885804043)) (node (lf 64325255864357) (lf 79168327237648) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564368581) (lf 109955995140142) (lf 14564368581) (lf 14564368581)) (node (lf 13724918087124272316468) (lf 765686706262343688) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10268893319) (lf 10939170860) (lf 10268893319) (lf 10268893319)) (node (lf 67624193450027) (lf 756688303235072024) (lf 67624193450027) (lf 67624193450027)) (node (lf 778319) (lf 1008906378532094006) (lf 778319) (lf 778319)) (node (lf 115457138711701987074490430) (lf 828752495148040204) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1035920284480454790) (lf 136350381572148) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729796874249) (lf 9150512885654113337368) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 1080987063388209216) (lf 15503777959) (lf 15503777959)) (node (lf 3211569) (lf 8781397866791225835556) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1613957) (lf 3539307) (lf 8707655929791062081578) (lf 1613957)) (node (lf 61026049777679) (lf 1144030864524427348) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750395977) (lf 136347495383084) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144046262788374734) (lf 1071972720797663268) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 9731956875) (lf 1080943082922860560) (lf 1044932978675613746) (lf 9731956875)) (node (lf 101717107957911) (lf 1008885487811067920) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728711) (lf 1080980466318344238) (lf 1728711) (lf 1728711)) (node (lf 17114800375) (lf 8781388844198808289288) (lf 17114800375) (lf 17114800375))) (node (node (lf 14564139161) (lf 116561319460908) (lf 14564139161) (lf 14564139161)) (node (lf 11732696719620923899950) (lf 1080947480969183256) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 1925349) (lf 112155286831162) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 936842186350477324) (lf 3162371) (lf 3162371))) (node (node (lf 31338833158153) (lf 1080971125167358006) (lf 31338833158153) (lf 31338833158153)) (node (lf 7969930299079227113608) (lf 900812289283031080) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803303) (lf 9150593976835685220424) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391803) (lf 7674638258362913259556) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122313) (lf 3449251) (lf 8781478934883053535274) (lf 1122313)) (node (lf 35737416605737) (lf 684626311284719632) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912858316945) (lf 1008918473160097836) (lf 114912858316945) (lf 114912858316945)) (node (lf 111225898279995991999184976) (lf 1044951123436044330) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 44531361882121) (lf 89620398686232) (lf 1098986069808808004) (lf 44531361882121)) (node (lf 35737953558581) (lf 900799095143661584) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973286937) (lf 131948912001076) (lf 5973286937) (lf 5973286937)) (node (lf 113643749955258445950943288) (lf 6789194527430081380360) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 319523) (lf 10939269166) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 1116976278525083672) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 1008919572671742010) (lf 7315726437) (lf 7315726437)) (node (lf 3244303) (lf 1098976173398310924) (lf 3244303) (lf 3244303))) (node (node (lf 101716168319113) (lf 136352529055802) (lf 101716168319113) (lf 101716168319113)) (node (lf 8634004080183119200394) (lf 1080956277062369320) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150634525732254580904) (lf 9150666036628746534988) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3293509) (lf 8781478931584518651940) (lf 3293509) (lf 3293509)))) (node (node (node (lf 110512261111943) (lf 734170311808974864) (lf 1071950178393374762) (lf 110512261111943)) (node (lf 131953274978448) (lf 8264898028930557345808) (lf 131953274978448) (lf 131953274978448)) (node (lf 132506252353681) (lf 1117024657037197356) (lf 132506252353681) (lf 132506252353681)) (node (lf 8892402629997261095088) (lf 1098994319904112696) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10109185075051814371347) (lf 1144021517937393688) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 35737953443865) (lf 8855355968876922372112) (lf 35737953443865) (lf 35737953443865)) (node (lf 761883) (lf 1008919572671742004) (lf 761883) (lf 761883)) (node (lf 8523833403) (lf 8560172030501967134728) (lf 8523833403) (lf 8523833403))) (node (node (lf 92370051022980) (lf 13086703668) (lf 92370051022980) (lf 92370051022980)) (node (lf 1630279) (lf 954846689523925016) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 1144024264971190336) (lf 15906676901) (lf 15906676901)) (node (lf 3326245) (lf 1099008059235991564) (lf 3326245) (lf 3326245))) (node (node (lf 90068884478223274941366282) (lf 139651063988288) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129756131049668) (lf 100059182383148) (lf 129756131049668) (lf 129756131049668)) (node (lf 9224444023324234301610) (lf 9372062998708729348180) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539279) (lf 1062939680603734052) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 548875) (lf 3473749) (lf 6789167522324991524902) (lf 548875)) (node (lf 128654337392778) (lf 1008916280780783688) (lf 128654337392778) (lf 128654337392778)) (node (lf 100949364644900102929465414) (lf 113254932529196) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177963) (lf 116007603634184) (lf 16175177963) (lf 16175177963))) (node (node (lf 110511187435657) (lf 89619861717008) (lf 9002812845468741419056) (lf 110511187435657)) (node (lf 32439150206995) (lf 819734300642869264) (lf 32439150206995) (lf 32439150206995)) (node (lf 8855446076609772716176) (lf 113254932578350) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16577896691) (lf 1044951125986181200) (lf 16577896691) (lf 16577896691))) (node (node (lf 1745043) (lf 819747502097350696) (lf 1745043) (lf 1745043)) (node (lf 101717107875993) (lf 9371873810140984098832) (lf 101717107875993) (lf 101717107875993)) (node (lf 614427) (lf 1080987063388209204) (lf 614427) (lf 614427)) (node (lf 17114816755) (lf 936823497874341896) (lf 17114816755) (lf 17114816755))) (node (node (lf 1368103) (lf 112161125400628) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 7527172385566955733016) (lf 15503794375) (lf 15503794375)) (node (lf 7449944167) (lf 1117004865827602496) (lf 7449944167) (lf 7449944167)) (node (lf 3326247) (lf 6789140487533087719438) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 8707691956389057855526) (lf 7158066364012550996100)) (node (lf 61026184060967) (lf 1008919577168183374) (lf 61026184060967) (lf 61026184060967)) (node (lf 1712209) (lf 918834384642424876) (lf 1712209) (lf 1712209)) (node (lf 110620845065368920025317422) (lf 127557509644300) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 111062084075659) (lf 900827137522073616) (lf 1098975074692530224) (lf 111062084075659)) (node (lf 31339772796967) (lf 1008885487811018768) (lf 31339772796967) (lf 31339772796967)) (node (lf 729159) (lf 131948912050222) (lf 729159) (lf 729159)) (node (lf 16712114389) (lf 74775380721672) (lf 16712114389) (lf 16712114389))) (node (node (lf 1499287) (lf 4295327779) (lf 1499287) (lf 1499287)) (node (lf 1564735) (lf 9150341748868272947224) (lf 1564735) (lf 1564735)) (node (lf 15101264080) (lf 9150485880549023481910) (lf 15101264080) (lf 15101264080)) (node (lf 70927023808625) (lf 1062939679260966924) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 31338833174565) (lf 107214597996598) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147973) (lf 8855446045267516456984) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129454227529) (lf 1144050653250650176) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522869) (lf 7010528450110397169700) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4764803079) (lf 3309935) (lf 7010564482205951082538) (lf 4764803079)) (node (lf 1450033) (lf 1080987068958376032) (lf 1450033) (lf 1450033)) (node (lf 62127843418129) (lf 116553870213164) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856946225) (lf 950360687585460262) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13892706443) (lf 1144003925214478352) (lf 8560226100085774745656) (lf 13892706443)) (node (lf 105015642841255) (lf 819734301314039824) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023575) (lf 1117024657037197358) (lf 2023575) (lf 2023575)) (node (lf 17114783975) (lf 7674593206973476683784) (lf 17114783975) (lf 17114783975))) (node (node (lf 12819030159) (lf 131952334995500) (lf 12819030159) (lf 12819030159)) (node (lf 4362592305) (lf 1080947480969199640) (lf 4362592305) (lf 4362592305)) (node (lf 1990887) (lf 136347495432250) (lf 1990887) (lf 1990887)) (node (lf 3482023) (lf 93467078639628) (lf 3482023) (lf 3482023))) (node (node (lf 57728185999369) (lf 109964249595962) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663051) (lf 1116985074618040360) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 7822347340931912024140) (lf 136905372803301) (lf 136905372803301)) (node (lf 3350935) (lf 6789203550022498926628) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926082057) (lf 3219847) (lf 882798994043469866) (lf 40134926082057)) (node (lf 62125695672337) (lf 7379382255796850196496) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085573265) (lf 1008919572671741996) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192107217) (lf 950357389721616432) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5436219409) (lf 918841536568459288) (lf 1071984263253835880) (lf 5436219409)) (node (lf 35737953558553) (lf 1080943082922835984) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564368537) (lf 123151745286196) (lf 14564368537) (lf 14564368537)) (node (lf 136905775456441) (lf 792708309798223880) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1400995) (lf 116561319460910) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 9150404799263056248856) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 1117009263874179130) (lf 7315693637) (lf 7315693637)) (node (lf 3408153) (lf 1062950674377408524) (lf 3408153) (lf 3408153))) (node (node (lf 128104984289417) (lf 113260637044800) (lf 128104984289417) (lf 128104984289417)) (node (lf 59929625468997) (lf 8265060171711282511912) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449960491) (lf 9150539936938691559502) (lf 7449960491) (lf 7449960491)) (node (lf 3424585) (lf 882795695508586532) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 6567833615037838524454) (lf 1204357)) (node (lf 24741897609229) (lf 1144024269602144328) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644899552838074382) (lf 136347495284780) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175177933) (lf 936823494854443016) (lf 16175177933) (lf 16175177933))) (node (node (lf 7379382255801213173892) (lf 79169333919760) (lf 8560118009296671146032) (lf 7379382255801213173892)) (node (lf 133053122240674) (lf 918813493921415184) (lf 133053122240674) (lf 133053122240674)) (node (lf 1990867) (lf 136347495333934) (lf 1990867) (lf 1990867)) (node (lf 16846315699) (lf 116012436422736) (lf 16846315699) (lf 16846315699))) (node (node (lf 116558434287748) (lf 1008898686447255592) (lf 116558434287748) (lf 116558434287748)) (node (lf 101717040758936) (lf 9371900831738748370960) (lf 101717040758936) (lf 101717040758936)) (node (lf 2056403) (lf 1144050653250650164) (lf 2056403) (lf 2056403)) (node (lf 2007277) (lf 1071931486695702536) (lf 2007277) (lf 2007277))) (node (node (lf 88859811120685952419553314) (lf 116561319460916) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1646665) (lf 9150485864056349065240) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 1080977167783411776) (lf 16040927463) (lf 16040927463)) (node (lf 3326251) (lf 6272640672762163413028) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483134469) (lf 3309923) (lf 1062940780115361830) (lf 2483134469)) (node (lf 34637770743847) (lf 1117005970372755534) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535523155985) (lf 1116992771199516716) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507192058063) (lf 950352990869733412) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9887797121270329483268) (lf 927848735286345744) (lf 8707691962986127622194) (lf 9887797121270329483268)) (node (lf 93694038668630720082395158) (lf 819734300642934800) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 581655) (lf 1008918473160097838) (lf 581655) (lf 581655)) (node (lf 2023543) (lf 6493992579054663139336) (lf 2023543) (lf 2023543))) (node (node (lf 3825410057) (lf 109962102112300) (lf 3825410057) (lf 3825410057)) (node (lf 35738356211759) (lf 83566776385560) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101264080) (lf 8265096208204882935862) (lf 15101264080) (lf 15101264080)) (node (lf 70927023743041) (lf 828753594659684364) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 57727649128487) (lf 927848737836482614) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912455598217) (lf 9372026936926361485336) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500509225) (lf 8855355999663247949896) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473719) (lf 8781415881189735350308) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11208302727) (lf 3482023) (lf 8781451913285289263146) (lf 11208302727)) (node (lf 62125695688749) (lf 1144037463741677664) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192721) (lf 139646432968748) (lf 62128917192721) (lf 62128917192721)) (node (lf 70926084186217) (lf 950357389318963242) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9346855575561) (lf 89620398571544) (lf 9003074058645175894072) (lf 9346855575561)) (node (lf 135801968418983) (lf 9150404794865009737744) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973385289) (lf 918834384642424884) (lf 5973385289) (lf 5973385289)) (node (lf 2039929) (lf 6494019600652427411464) (lf 2039929) (lf 2039929))) (node (node (lf 12751913102) (lf 139648916504620) (lf 12751913102) (lf 12751913102)) (node (lf 8657575985) (lf 83567179104280) (lf 8657575985) (lf 8657575985)) (node (lf 1925315) (lf 1008916274136809530) (lf 1925315) (lf 1925315)) (node (lf 3211529) (lf 936845484885409804) (lf 3211529) (lf 3211529))) (node (node (lf 101716705222823) (lf 116561319460922) (lf 101716705222823) (lf 101716705222823)) (node (lf 7181295691) (lf 92363272126504) (lf 7181295691) (lf 7181295691)) (node (lf 136905372803273) (lf 8265096220299510841420) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473729) (lf 8707664933691781955620) (lf 3473729) (lf 3473729)))) (node (node (node (lf 79791760605869319544422404) (lf 3408255) (lf 8707908131370195288106) (lf 79791760605869319544422404)) (node (lf 62126769446929) (lf 8855121781696298680336) (lf 62126769446929) (lf 62126769446929)) (node (lf 114912724066449) (lf 1008922871206674476) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507191877809) (lf 116010288939056) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 114910844559497) (lf 1008895936929988632) (lf 114910844559497) (lf 114910844559497)) (node (lf 66524279136281) (lf 7822320286348798918672) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711885001) (lf 927851479636181044) (lf 16711885001) (lf 16711885001)) (node (lf 1121531563521933528) (lf 9002812823478508863496) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 29140078338053) (lf 131954482479150) (lf 29140078338053) (lf 29140078338053)) (node (lf 125908377215173) (lf 954846689523875864) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 1117024657037197370) (lf 6778560549) (lf 6778560549)) (node (lf 3522841) (lf 1062963868517138444) (lf 3522841) (lf 3522841))) (node (node (lf 8560118005452542083208) (lf 123156241842240) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100344827885064449117683724) (lf 9150539916047970631720) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726091) (lf 9371954909019137376334) (lf 15906726091) (lf 15906726091)) (node (lf 3440973) (lf 936838891037130788) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 792724802472640550) (lf 1204359)) (node (lf 59926672416805) (lf 1008918477656555596) (lf 59926672416805) (lf 59926672416805)) (node (lf 131405666967695) (lf 112155286732844) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856929839) (lf 1062965519663857672) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7379454317793767399556) (lf 89619861815312) (lf 828759097049808944) (lf 7379454317793767399556)) (node (lf 31339638579237) (lf 1080943082922672144) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544200349672429731908) (lf 1080963973643681838) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 64329148440629) (lf 130856044724334) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10256632912558071889926) (lf 1144006675268616232) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1116994424628641944) (lf 9150666003643397701648) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 6510321741) (lf 900819985864589366) (lf 6510321741) (lf 6510321741)) (node (lf 115457138711704186634747998) (lf 765702099425329164) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 127005875314855) (lf 123158389325876) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874309) (lf 9150503878454858579992) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 1080980466318344256) (lf 16040911047) (lf 16040911047)) (node (lf 3457327) (lf 7674593222366639472676) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11074084997) (lf 3260777) (lf 7010555475006696325162) (lf 11074084997)) (node (lf 61026049810447) (lf 1080980469741125716) (lf 61026049810447) (lf 61026049810447)) (node (lf 62128917192783) (lf 113254932627500) (lf 62128917192783) (lf 62128917192783)) (node (lf 9372026984762366017742) (lf 950367284521107492) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 81605370723237347941498886) (lf 1008895936393117712) (lf 8560226096787239862322) (lf 81605370723237347941498886)) (node (lf 93696104730988573316399126) (lf 918813493921480720) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777863) (lf 1008919572671741998) (lf 1777863) (lf 1777863)) (node (lf 8523800631) (lf 7674584199774221926408) (lf 8523800631) (lf 8523800631))) (node (node (lf 101715094462601) (lf 113260637044780) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823216705591) (lf 927825091356885016) (lf 69823216705591) (lf 69823216705591)) (node (lf 942187) (lf 9372026953419035902006) (lf 942187) (lf 942187)) (node (lf 70926620958785) (lf 801734195516096524) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 31339370061861) (lf 1008906378532118582) (lf 31339370061861) (lf 31339370061861)) (node (lf 128107668971721) (lf 819747494782402600) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807751456828358694338600) (lf 8265096218100487585864) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3211577) (lf 6789194542823244169252) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13355835527) (lf 3375481) (lf 7674674290458467172394) (lf 13355835527)) (node (lf 35737416622097) (lf 1144050655733727352) (lf 35737416622097) (lf 35737416622097)) (node (lf 114912858317001) (lf 1080973869248479276) (lf 114912858317001) (lf 114912858317001)) (node (lf 70926084186161) (lf 950363986388828202) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 44531361898505) (lf 89620398637080) (lf 1044942874280263748) (lf 44531361898505)) (node (lf 9076653869361651826838) (lf 1008885487811117072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120967257) (lf 4295442484) (lf 8120967257) (lf 8120967257)) (node (lf 66528306077753) (lf 8707628889501600137224) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6510092305) (lf 100066497314862) (lf 6510092305) (lf 6510092305)) (node (lf 614467) (lf 954846689523826712) (lf 614467) (lf 614467)) (node (lf 1597603) (lf 1008918473160097850) (lf 1597603) (lf 1597603)) (node (lf 3244301) (lf 828760191729549324) (lf 3244301) (lf 3244301))) (node (node (lf 101716705222821) (lf 131952334995514) (lf 101716705222821) (lf 101716705222821)) (node (lf 15772278987) (lf 9150404808059149271080) (lf 15772278987) (lf 15772278987)) (node (lf 9150666052579048063176) (lf 8855446073854818779212) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3178821) (lf 7674674287159932289060) (lf 3178821) (lf 3178821)))) (node (node (node (lf 92918464454791) (lf 3539327) (lf 8781713122063677227050) (lf 92918464454791)) (node (lf 11879645328) (lf 756683905725431824) (lf 11879645328) (lf 11879645328)) (node (lf 132506252353737) (lf 1080987063388209196) (lf 132506252353737) (lf 132506252353737)) (node (lf 132506789224625) (lf 1044951123972915250) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 114361021636750) (lf 1116982327987077144) (lf 114361021636750) (lf 114361021636750)) (node (lf 31339638497305) (lf 9371846788543219826704) (lf 31339638497305) (lf 31339638497305)) (node (lf 778333) (lf 954875276826345524) (lf 778333) (lf 778333)) (node (lf 1121531562716496056) (lf 828737106817253384) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 88255274378863047984037892) (lf 139651063988270) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 900803493190172696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 1008916274136809536) (lf 15638241445) (lf 15638241445)) (node (lf 3227941) (lf 1099005860212703244) (lf 3227941) (lf 3227941))) (node (node (lf 58827026571307) (lf 136350381572160) (lf 58827026571307) (lf 58827026571307)) (node (lf 1062963875027697860) (lf 9150666016837537234984) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040943787) (lf 8855446078252865290324) (lf 16040943787) (lf 16040943787)) (node (lf 3440975) (lf 1044925282094219300) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1335435) (lf 3440993) (lf 8707664934791293583398) (lf 1335435)) (node (lf 34637904994347) (lf 1117004870861127756) (lf 34637904994347) (lf 34637904994347)) (node (lf 1071971074416656582) (lf 136347495333932) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 61030076637231) (lf 116009885581324) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 5033517067) (lf 89619861864464) (lf 1044931879163985968) (lf 5033517067)) (node (lf 1387139475112869924) (lf 819734300642885648) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 16443449557) (lf 112155286831150) (lf 16443449557) (lf 16443449557)) (node (lf 16712114419) (lf 828737101985054728) (lf 16712114419) (lf 16712114419))) (node (node (lf 12282175639) (lf 100066497314860) (lf 12282175639) (lf 12282175639)) (node (lf 11584834533905444192282) (lf 756688303771942936) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1040479) (lf 1080963973643763766) (lf 1040479) (lf 1040479)) (node (lf 115457101795695841518534718) (lf 855774093314916364) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8486322021408760414342) (lf 136352529055796) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135754527527676485877828) (lf 9371873814539030609944) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076870068535266164902) (lf 1117015860944044096) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375413) (lf 747687706687225892) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221798021) (lf 3178861) (lf 8781442906086034505770) (lf 13221798021)) (node (lf 91276186993368266130636814) (lf 1144030866671910996) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62127843418185) (lf 139646432919596) (lf 62127843418185) (lf 62127843418185)) (node (lf 1144046262788341966) (lf 1098994318561935396) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 113809185431691) (lf 1080971122617221136) (lf 9003074055346641010738) (lf 113809185431691)) (node (lf 135802102669491) (lf 1080943082922737680) (lf 135802102669491) (lf 135802102669491)) (node (lf 2023635) (lf 1144030862041055278) (lf 2023635) (lf 2023635)) (node (lf 16712130791) (lf 738665114269679624) (lf 16712130791) (lf 16712130791))) (node (node (lf 119309428007049) (lf 123151745122339) (lf 119309428007049) (lf 119309428007049)) (node (lf 17114325175) (lf 1116976278525018136) (lf 17114325175) (lf 17114325175)) (node (lf 1990885) (lf 113254932676666) (lf 1990885) (lf 1990885)) (node (lf 3252619) (lf 1044928579017981964) (lf 3252619) (lf 3252619))) (node (node (lf 57728185999397) (lf 1116992774085738550) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560226109437932765320) (lf 918826688060948520) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789404873) (lf 9371954905720602493000) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440955) (lf 8560081973902582349860) (lf 3440955) (lf 3440955)))) (node (node (node (lf 40133852209157) (lf 3473785) (lf 9002839863767970807850) (lf 40133852209157)) (node (lf 26941055115281) (lf 684626311687372816) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709085573321) (lf 1080976068271767596) (lf 123709085573321) (lf 123709085573321)) (node (lf 111225898279995991998988336) (lf 1062965521945559082) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 3288473613) (lf 107212584730648) (lf 9003056057440805912656) (lf 3288473613)) (node (lf 31339772813353) (lf 918813493921579024) (lf 31339772813353) (lf 31339772813353)) (node (lf 8120901657) (lf 109955995140148) (lf 8120901657) (lf 8120901657)) (node (lf 113643749955258445950812216) (lf 7674638242969750470664) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 352291) (lf 13086752814) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 1143997876691959832) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 1080977167783411770) (lf 7852597349) (lf 7852597349)) (node (lf 3293455) (lf 97865125216268) (lf 3293455) (lf 3293455))) (node (node (lf 128105521160357) (lf 139648916504634) (lf 128105521160357) (lf 128105521160357)) (node (lf 1679437) (lf 1116985074618204200) (lf 1679437) (lf 1679437)) (node (lf 9150666052579047833768) (lf 9372026965513663807564) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3342661) (lf 9002839860469435924516) (lf 3342661) (lf 3342661)))) (node (node (node (lf 92918464454789) (lf 684626312694005776) (lf 1098971776157646890) (lf 92918464454789)) (node (lf 131953274978448) (lf 8855193839290336739344) (lf 131953274978448) (lf 131953274978448)) (node (lf 8855446076609906966728) (lf 1144046255204073516) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1085498367650955440) (lf 950373883738456132) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1237139) (lf 92369915838504) (lf 1237139) (lf 1237139)) (node (lf 66524816023593) (lf 9150503874056812068880) (lf 66524816023593) (lf 66524816023593)) (node (lf 680011) (lf 1008922871206674484) (lf 680011) (lf 680011)) (node (lf 8255266875) (lf 8560226073697495678984) (lf 8255266875) (lf 8255266875))) (node (node (lf 125355601207458) (lf 10939269172) (lf 125355601207458) (lf 125355601207458)) (node (lf 5302198343) (lf 1008889885857677336) (lf 5302198343) (lf 5302198343)) (node (lf 16443547845) (lf 927853678659469376) (lf 16443547845) (lf 16443547845)) (node (lf 3162407) (lf 129750962896908) (lf 3162407) (lf 3162407))) (node (node (lf 11476942986) (lf 918844286085726280) (lf 11476942986) (lf 11476942986)) (node (lf 129756332400836) (lf 3892690988) (lf 129756332400836) (lf 129756332400836)) (node (lf 1941613) (lf 9150666047623862812768) (lf 1941613) (lf 1941613)) (node (lf 3211601) (lf 1071946879858491428) (lf 3211601) (lf 3211601)))))))
set_option maxRecDepth 524288 in
private def p29105 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x175437a431582d21a24148423b839e09e2117c1ab1d8d08160e7819e815745740b480f51d6e056c89882a505720aec77c8ec7225202ac77f85630b1206ac0bb877310ca1dfc0c9818f009208bc11d8ea922563b52055c169229a0c540f2912922620afc15e915d02d203d475b8e110ada040475182930a7e151c2a685530d1e144c8b08efb06a645941c7916307be0ffc1ea83670ce61f7c102827f0f8e3b54066875b013602aa8b1c69303ca38448b391630bb1459e18584ef0992128c1c2810f001a0f728b2c69303ca176c8b1c6730e2145863498e11074e00f41bb8ccf90621c420bdcccf02f545760b480f51d6e457476a915f841e3a8a8aec0f51d6e452e70891391d46086c780876f8e1a144a29ac389004d0c5676f80f51d6e14d40d28ec703460aec0b481bb1dfe16540cf805900b6005c70882910a7e1a3426486ed062a13c42ee45358a6a0aec0b4914b0a8e1dbc0d0514b82d20aec147512f8e260d02887c1690a8a15340d08017052908860b482210447005400e81a10a8e0a52110c1690446068400b8055052a3aa42a68221221d088e2a28599040e3c0c1118ed48a6b3b7c0b48ec7225e3b7c07a8eb702b614d4432877322ba452c6678176a29703d475b856d1e0a03d475b8569229544a607a8eb7199f00bc75145359d8e3b7c89887890efe05a407a8eb702b60a94667818d0a6a163400280491e063aa48ae81fd22523b528aec0f51d6e0854751513182d20404146510f840e3b52667c0f51d6e056c15282bb1d8e06940c7476f802e0a32378c4e30991196e02d819e839b00f488741858de212e437c40f58cb603d43b781cd226206146678c1d0d02456e2be90ec8cb703d46678edf0ede073432d8efea2ab01540d040f59d4603d46679111030a455476f475590ce1d5239ec73d0011455607d80df153943b60b190ec90630fd4289476f82c605fc4188ccf22aa3b7a3a5c74b0edd456628883fa8307058c0c1483f8a7220fc4328828830715dc0c1515782c6060a1bdc35906f5453e02d84c8a25b21144294831830a060477d82270afa3c0475183ff07d2305a3c7c0550339160e433879c844f058c0bf418582fa058c0c28ef322ae453c775418582c644b4782878f03be3bfc2af81cb1d8e16240d18831044e333c0b18289050200ec0c2857d0b063c0477d835301ea3b5488885e5031e14e43c08867105503d6877803b02c608148ac80f4a29b3c148a0c101228144ce432877e906305843c7d1511dd5089e113817d82c600ec0be478382c616040bf4227a2a23bac11391571de5089e01d913103be3bfc0e58ec70b12089c8a88eeb02c606142ad857d0b0616047808efb1e0a0d4c342878f01ea3b5239fc73f0f0503d60b181850b063bec2be8f01199e3b7c75183ff07d244cc07a478f83f617943c787458a721d144185131999e3b7c898914d1da944c60b19159007644c28accccf1dbe058c006818522ab3a8c2be82191e01089e8a88eeb199e058c1139111039645547794227999e3b7c0b191571de6072c1138ec6a2af058c8aac2991e0a44b601d8581030908ae1ad8057083a165c1c64229845608a489651538142080a8a8c163229f00ec08081850a7e0a4a0fdc5e503f5196e32d8f068bdb17b42f78512a29b082c751478b8f02219c3c5514b8e1e3c0211cc22f1daa08ec11c912ca26f058c0c2512782c6449a89ac1630aee05fa667c1630076333c780857d0309333e75185ff007644fc0b1818502fa44dc29f85770b0616040e48efb07fe0fa489a8f051de63bfc36b8cfb1d8e3bac1538ccf22931b0416a84bb0de9451e1ac837b004e45161ea83faa287005c1c4810f09e20f0a3acc8190eb11f6e3ab88550fb545063448292a27f00ec0eb913d82c605f20c0c163007e160c0c04841908244ee42a8776a27317ec0528204a26f00ec0be818503ae14fc2c08ef31e0a0a64775913582020a4a899c0a1126644c60c2853d040520b639f882d0a7144be8888227844a089c896cea922573c0c894c0a10c7d449e146828f001e14fc0c240f59d46091c75480f501a62a3a294c4e10a5144960af804904620642891c57b0e21448602285890321447e0b48101004d44766bd8b8f05e633d288dc4b5223302942895117896a028c28947e98be2081a3a4c85b10ba1f323a3c85f10c21d1c3a487e90eda0e8c88ac4af0261444e42787e8a2233b1c76f821d1da93ae627484790a51178606081488bbf178429d85de8d9b096c1268c4a8d1706bc0d28eb8876313ac29543a787620e9c26445f98bf2080a1e2c4c90a261a2c2ac87090d990efe1e284b7077d443e1ac84a10afe0dea886c1630b0606122f9c5f50be6144a885c3d70a2617cc212510989e20502883c81d0b7721a440245b98b7614c42dc43ed87920fb23fdc7490ff54416274845f0a4d440e1c283d108ae1082235c46b0a4d44061e883f68c7f17dc103463d8c7e151431e50ff861613cc0a047ff8fb2219c3ff46038bca180a87ec5870bce189a87dc5730bad43e630486110ab143de16e832921eb0a0415950f3822604c2878c08b0781335614082a089ef137c17786de894b122425284f709312d9e5b38cd51a420b846754b6797062d9c16e8b5c99ab0bcc1738cd4a1df154429e90ed80760612875c10105213c860ad81769d6b3ad4017802b1d413ad679080291d69) (q (ReplayFast.packedGroup 6 0x3c2475e81ab1d9543d63f984089e0f21b43f94f0384d609a454b4f0180c201945994ef98a3e1ac477c47e982ce1fa277dc6f3030a12fc35f86bb0ae2144c2f78558963b0cec58e4ef98c36198438e831510953b5635e83e71d8f1bbc32682209d5311b41ff459b8916166a751c5af09b601941bf84350745384e330884d909e21325e4c4bb098e1bca5e3c60f0e212f0e28987110f12183c1ee4bbd8d7e16f43774bbb8b561b8a5dcc36f09452ed635e8724976709ac1288c0c8f371f543cd4b1d83120ad253ac8731203213c3cb48ff89320aa615486de8fbb0f4428946838b521982167c08722110aa62dd8858851f1a0c1678bc7024e052c5dd833f17921ac439582a917860a3c58e8151060229d475c8bbd0fba14b2147c683024e052c193833f1792147c1678bc70d622eec3958bb90dfa1c64435886d0f922ecc47f8901051e29d412b835105ea2ed2707c2f518271a6436f4bfb85660c8c5e5c7ab0f7b21a43de4bc590da1ea25e0c4ed0a552efe18a8856901b21b440684b2976f1b0c363855890ab11dc429c4e90a4d1f4e3ea87d2908b21cc411c84f0ff1205e3e483508fbb0b3c5e384db084e11f42338473178a2f045df85a90a3a0dfc1e486e310ae21b43f984070c3a2eca341c2a917861a0c5db82cf178e2eec174852b0a5a12ec2768149163a0c5c0a88a7508fa03b45e28bb304b2425a154cbbb11fe240415447c58c1e1ee623a83fa8d070b3c5e38bbb0e6a1cdc5e28bc30a5614b4276847d0d062c723dbc6b305c643d23dac47d0a591ece26d85a90dc51eb626a84490a49108e23484228f3b11c4293478d8b8e15643c4c6070e0a1c423bfc53d0bb51dde42e87ac8ed321743b447758d7e1db635d85588e13041c013468382a229d20fdc1fb10d5196e08d86528caf046c18586538682052a326c48f0e0e1a422cec0c50841166e1b584a28b0711741e883f88a6f0f1c1fe45338916128a298c8251045142e2f58665000d025e1c484c8812b025400580968443171c11043e78d7a1a7c35287010e460d2e314862d0ab10d1617082b2868704942f0433d817a052218ec7d50f650c6e27785cf0ded0c56436886a860b147c35b83310e310b3e47f890117760ec45e182a982aa055c58e8a75052b046c147c5e1029202f4139c109020a009a138c385078508e61d28235900a08a643487e4844b201443487668447163c39142218d7a16f42ac87090c521c8a10fc69f0d4a1562103c823104a21820fdc86d0f91074e1ed851282ef13943794033806605da0dbc06d0efe21943a6418d8b3a166c264417b8d921c920bac3150d1200942ac417382ca167432d40d390c202ae412876c813f15c42ec40078ae2184a001c0ab1de603d475b81751dbe06dc00181eb000e44448b28bca800f001c1148ea8800f000c76380ab1de605d476f82251e0e3a8c1a58006800745948ae81730ef22114429877310ca1e240ba8edf01563bcc0b480f51d6e056c0018ef9058e0884887817b013e081c7548ed5013a45340fe8f030a6614dc2cc81a1002e0a543448f0722c23c12001d16522ba05cc3ba88670f3a02ac77980f51d6e05d476f81b702d20d0c00182a5044209c475180d31d52027e02a81bf03e20662003d16501563bcc07a8eb702ea3b7c0db8222800702ac77981751dbe0d0c8b280f51d6e06dc0e98ed50412087c0b9877510ce1e741398003031a3c0a001c0ab1de603d475b81751dbe06dc0e98ed5043e0d0c104916502e61dd4433879d04e6190c3db83050d9e1dec40c87dd0ee621943e2878902d2056c7098e111c1e18542cc82351e0215a432985e503f6195c77f81fd06360c740018007013e027475481bf059a0b3c19e87130d6218e438b853d10de175c434838f074e205c77d850b07ce0d9a11ac59902ea3b7c0e98ed5043e02ac779834301ea3adc10481b722ca05cc3ba88670f3a09cc321877310ca1f142f586390e260cf20e9c0ab1de605d476f834322ca03d475b81b703a608a47548ea3044708540698173044609c2114c169014207fa111c5830ee9074e0ba8edf02d208a20dfc59522a906363268f0682e702ac77980f51d6e05d476f81b702e505d68b280f51d6e3a8c017817501563bcc0b4815b020245041498f050d0615b40bc8779108a214c8b08f0682f705a4111417582ea02ac77980f51d6e069c0df8ec722c63bfa0bac0f51d6e3be40bd818d1dfe02ac0d191651de645745fd8c13066a0cac0ba8f06831f17c4100418d834645940558ef302d203d475b81d31d8e0aa411c818d1e0e0d14895417b9df208d40558ef301ea3adc0d38ec7037e3bfc2ca817b1e02063c33985710bb613bc0b4870f0de61a34167828e846b03d475b85311daa457c11a453182d203d475b914b046b45945da418f8ce615c42ca81d30bb106360ad87b50f722194422877f0ef2063c0c68531000205e20bdc0f51d6e15a48b280ab1de605a40ad81a3034e3b1c2ca91291d52459c8b48ed50bca027411a81fd0f1a21543bb817aa2d307fc00a819ca2cf03d475b821b1d4545960558ef301ea3adc14e91411e09458e0b482c70b2a074c0cd514182d245028b0c6d50d3945362f38237013a07f2894c59503a61e3a0b9c0f51d6e056c8948172851b05a4146512b81563bcc0b483050daa45320bac15b0ac61b6c0ba83050eea219c3db468f89de) (ReplayFast.packedGroup 6 0x2c420440d996620ec462684df01b20a3c62585ab0e4e313c38083a5151609fc030826d0ece0ee6274852a874b3ae4295852d188212e4270842708ce11cc0338723188e3114621861506c214741bf83c9080e45541d240d996620a3c1d88c4d07721ed4545806110aa310404a85af1c363c2c29684271d46119423886770fc631146218f0110da0dfc1e480d921e90ee61d88c4d16620a3c62585ab0bbe2a2c13f806104da3c04773909f09d20ee429345df989a0a3c62585ab125a14ac75c852d09c231042ef8473188e019c7858c4306c21be486b4767812a177c77046f980720dd20bfcb31051e31240bf87f902a62a2c3d491810a461be46208067100a308c1758766900b1be462084d90a36460c0938c4f029202c40628c01188a188c1bf840d0fe621b43f18803074643342d081848ecf0a3c37c8c4100ce0d0c4948c230ece12ec0a48c010332062481180eb1d891d9e08984d9125224b4098876710d22014866918f8de606145de86bb0f1946063d48b311892054c545828f231e0d0c598828f23220c6c8c0519186860a3c49486c10d7e308c0cf9029031230023d4cc491662054c5458343051e24a462587a90e5a313c60a918305ee308c13c8c010332095480847a996620a3c3d4918f85ee30523d4cc491662054c5458343051e1ea48c0cc4100ce3bdc849c03501251ea662481531516424c61181131896444426c851b051e13bc864846f1886145c292881b103a21b443487a9100a460462786bd219a1bca849cc4b051e460c0938149018a300413c863d188a095430e9092a3031adc58e8c008df324a449684ef0b9e11ec37b86f9097e130c35f86bb077615fc2ac860723014626193814a8ff305fc3fc8c48a30b044c8c2515f870e1322231c38508c60f0a888c43722be4442435c017021d1fe616d8b3109b2146c147886b1882019c8c4830f2306313c0a985231516049c0a4814b016203141938c331802311437e87f8a31745ac5e38376a3132cc44358c410a360c3c0a98a8b024e460c0a4814b189e02c4062832718661bf46008c450c4610c41bf871b108a10323fcc62306fe10343f987f910da213c3b28873026212c438f486b8a362cc4435830f0d82460c627872d189645c486681530a4620145458869024e05240a587f510de02c406283271866300462286fd0c461034256871ea30317cc33c517b8e5a313a435cb3109b2146c0a98a8b061e049c0a4918302961b0405880c5189e0c9c6198c01188a1bf4311871b10d621cc436884f1006206c3fc90cd22e2312c21b852509f2102a8b8c4ef229b173c37750cd89b21a4c3538c47212f122428a849891ff0cf4013417f863205fa335cbbf0dbd0696213846d08c245c4621417f989205fc25c81a50cd613d20d2cc4d1892138c623828f16620c0c0d287331896054c54583432311069628a8489051e2cc418184d9182a461c0d2417f966231240bf917a834b1a6447f417f851e313418189292316311c5dc817f229a312c2d58733219a3f842ec8595205206a40d28ef7212e0ee413f80e9222243228a6c9292316311c5dc817f09160a3c18184d90a36054c5458343230e11ec8c08fe11866463c43687a910d64534627870102f630046118189066a044c15a514d8dfa453438c518f8606215c3b286e3038206ac0989029022206340ce4bb989161aac5dc42238d8e088a8c6c6ab0d460d2a8c5c28f06061364244851502a62a2c60a83430d321264402886910b2461c37086df0b56312c8c4c47b2301461e35886b3189e461661191838e0205ea8c0c28f12521ca42918c4f0e0205ec600819918460624811517f8d3230528bdcc4922fe311c5988929125a19ac2638153151645761a1833d204b0434384466b851e2cc462683030916310403384d902a62a2c1a1810d01263bdc8bd8c4d051e31042d7851b12521ca42918c4f0e021c8c0bd85130c5a30040ce8c23078e1acc0c4915d0cd640928bfcb31051e31040338c4d0b5e0c0c26c84890a2a305434c8499100a21a442c87670dc212c4098517d8c0e2eda8bdcc4d051e31042d78c4b0bbe1ccc8665179870a13228bbc5a1077508a61bf83ed074208a43f651758502308a8b9c235073d030605e80c1004d45c61f68c448e931d241a8516f8fa60d428b6c1fb06a145ae38287030ab140460c490108fcf21743f34e6d8c1639b28b4d155073d39b630385588eff10a462e44158dc6215c0dfc86d0a3e21ac38c4173851e308c60081891896095413c8929188211242d69013037e13242cb841502e618ec3bf9014837f39b472281bf0291404e735901302e613228b3c6fd0a3e0cdc35b8718a2cb1b0418586f68cbb197420385ff0a6d458e1c284630b39458635986e2a2bf0314622417b867e05ea8aec70108463114620837f189a0a3c2d7915d0c2a101c3f9886d10ae1f8c37083a30d260174388866901f54576147870112521c8c36486c7184630040cd81890622408a211c631018a1c8c2618422a2ab3c1c3f144978912125a8a6c3391801128e251859b06de184a8a5c37f07451e5e427879704893a8e42a846518823a8c622512b8d7a1bca888c443089210dc6218c4122063112887c6bd189d1d0600488190e81384e3948c4e90bf1b8c30c8e1310bd202641288089e030a3c04a8f011dcd3b2e28984c90826028c02b80ca9d7b))) (q (q (ReplayFast.packedGroup 6 0xf2c1a180d908fe13bc2ea8e77188e043408386a7004e0cf4779c4c70ddd39de06c84010796000c23f85d509de2cc46248c4b1d6e310c1e48c330a2e136424484931cee0df41e0835f007a125c087880301fe3c1c0a480b1081539de75b84d90a36101c73b87f50fee308c2dd8113219a1d8435786ee87972cc46248c150686000c494892d08de117423a8c41188a312c1bf8c331d6e39dc61182e10796311c245810d020e009c1ea80bd014e3bae2898ec58e0a080273bc127230605240a58c4f01620c9c39686fd0cbb1034422871a8797312428a8b3100061174622847518963adc619846f18820dfc60a84d901b224a449683cb0e5a313c35e8527230a460c3808327184644c460082810cba1d944018497219a1c4432683f321f2144c2e18e77073604c232ecbc50f763c1c1578407081a141c282823106490f2e28a837f09b2149440d881d103e208478383150b761da442683cb092e04c41af839b0cb93ade30e8c008fc31f840a44ea3892e16ec40e85249c3714641b09173092d21463fd88509c27311c5d9c4e10a55216e090802690930d0c09388fe8b4f12ec0a443cb822212c48c28c4f0296186439683270e39017e088814880072cc402f80030796169c62640039662017c00185a785f63052001cc491662017c16d80d9125a31342d38343182a0b8461186c1024e460c0a4833d189e02c40628c01188a188c001807f0112310488f837f05aa10340ea87f50b7643340c2400380060a5c07a45a7966204bc02fc52d00bd0f2e275852e80bf03645988929125a312402f8c4d07960d0c2d38c47021a20440838ef3004e022405e8c4101ee09d40f38c4b0b52431a2d3c4d90a2a305434c8499101616ec3a5881d026214948c28e12879724a4496805d0b4e311c1a183ca90770f2420448118686043408380270626049c19e45a79892145402e805f189a2cc426c80d9182a1a6424c85bb103a149439980fd18950f3629291070931017e62480d9125224b402f8343079a311c27286a7021a041c01380bd067a03cc07b84c703ce078c37a43cd9662305426c80d9125a124c28a83cd00fe0224620810f003a12440908149016203140748c4518020dfc2d38c4b0ba21a04386870f1785169e26c861d081a1fdc7838769103604c4292918522f50f3606c8b311de6000c07a83090536308c24c8225102108d611a83a080bf01746248929125a0d0c02f8c47079704340838027017a03ca02fc05d01b2017c07ec27501f502be2cc81a080bf2cc426c851501b2017441d852509123054096892b124e312c3968c4f0d7a460c293870118460c9c3918c33050202bc6218849092e200c4038bc522261fc415982af095a1ae435a804510b6310402f839f0b4e193c1f58507079a0f2c07e874090b713bc2ea83c308c612f41c387578be618ea057c05d019a068c1ef80fb226242ac7ac81d703ca00a40578fcb216e1d5c2b1913b1e4120ee40d881d1e0e16ec24b835f109220ec6218c410b060fe442d80f3188a0f1c3f0c0b108111d063a087e0963b1bf438c438387061f82436c57506ed00fe01f910c90d318c4433c7010e4521961e4840690bb00f41bb485b86fa0dfc62280c5109f0f44210484986be0d8441d8c4090870fcc289483d8c32101a41dc5d5077d1d663bd8759015d20be1c283ba9057014426441238246009a3f5c3eb080e3c1c3f5465d8a3a1972414c03d228d1e362de878c8947122c25148258e4e3be23a3c4dd0e8d20660059142902b1adc58e417582d205d2409c2dd19a9204626990f2901f0974781468b84ba2eca019c56f0065063e0b3818e835b06b434546cd84ae1b323eac1b5224106460ae8190832b05740ca41fd82be07f21b3c35306cd0da61a983688937122424d44098a3a102224cc4890931125624484948a4b146c29247198a3e1c6238dc51f0e351c5e28f87168e3f147c38f440f8a3a103a206c51d0819101e28e840688171474205417982b605e23e1c7d50f851e9e3ea87a68e8720943a147ad90ce1eb23ecc8670fb11fc642787f08ec321743b0480590ba216a3d1c85d0f451fb643487ec8f4321a43d040fd90da03f23ddc86d0f751e4643687908f8f1f1c42448018f8e20ea3efc7c70fbd0e0e40c83828ff32064400475f90321d7a3a8c8190ea114e643285388e7b219439e47f390ca210a2f4c83d0bd114e641485388fc320bc29c47ad905614e2259c81109651d8e40a84b28ec3203c2594743902612ca1c1c7e10705045e3b1811681fb1d8407e40098e8600220c9c15d03251ea628d87ac8b37138c2cd478f8236052a38ec51f0e3913de35984f68ecf13cc8b246f982ce454a348c1650f1d17e60b385f88c7f059c31f437386b20dca1bcc35906f119362478690833f05940cf41a182ca06820ffc16703fd06760b2819c833705940cd419982ca06621eec35d07b90dd61ac837486ef0d641bb438d86b60e32100c1670401080e0b3820281eb03d475b400380063baa149c16905250a460b482908bbf05a487545ab823e43fa293c701176911ae361864c874b0594894420582ce44e20e3c4e908d505fe27985a1038e06d40e081c5077e0f0c0c084c507120e1c7eb8fbd1f2e43fc10240d9851e05fc1d88c4d01b2215462087b5151614ac29684bb084e3a8c23284710fc63114621886d0a3a0dfc1e481490fe6) (ReplayFast.packedGroup 6 0x118462283c91d96313434c913b09321ca44018c4f178a3c1c08d878f029204a419380b11866308c75b87b69d9713c4186831b0dcf131c0a0427f9252000c0d285d3188e05fc621810909e2145426683c3077e0df41c2835f06f6311424b860b08560f244018f07080e185433c417f8c1e11b40bf426d904620820d2c00309e2311c28a84cd051e09b40848c15227a09fc21381a5189a44ec3948c4f023604a41888140834b310c2308c45079211ec5458427000630542788515099a24a449685ab0b9e308c16f86e707820d7c0e6849722e2200c40386af0d7a30cc5e28f070fe2313c19b8281034a0acc0688eb7895e1022373c4c3097a0e241c3917104e61a9410f916b03a509fe621800309e2311c28a84cd125224b413f8c4d05f21a6424c88030b763c1c42c86e70b4217242df86e106f645ac35784ad0d620ef462783850e46311430a882988562192373cc43000613c41e183bf070a0734622842b1e0a3fb40e090de84ff173c1e183bf098607348b8426d851e311c00189290c1e11b460a817f0b42173c626869905f212642dd8859230e1b820bfc105077e20641b688288107312c6248c4716622a2c227808322a5048e08d8002810731246258b311516113c0018929125a05fc0918083011601ec147827f04da046c0a486e70906031c13946e7925224b40018e6b027209cc8468c15227a028c7de8513053a1c2c84d4123989205fc6258b311516113c0018929125a046c0a49109061a042489e812309060ebe06380c904e505fe6258b311516113c00184f1125224b408d814902fe012c045828f04fe09b437383af027209cc1ea83fd0e1e1c3477d46e7800624a44968e6b04e60f5422bc76f07f505fe0018b31023605240588c4b1516113c27885ab184644241868109051e09fc60a913d04da048c22b8c451d6e05fc3968c4f0e021af47658c3322620a04733417f8a2a1334292881b103a208478385bb109a103424b866106fa43ca091cc4b1516000c884830d051e09b413f85ab09e224a40918fbd02fe06a484c86e72025458608e8272a2ab0e142415153989a1ccc89dc4cd079a3052598c003125224b414a42358bd6184a094c33f0295000e0018a8b1662454c094913b076221546268c410a5614b403184e1084e11c46238c430a3245fc11a51539662136426f8c4907623132094d13b176604a2429c82310e61c72094d13b07623134625885300062a2c5988c470772310403185a90472310c09487270a5614b462784b90976116438087230292311430a80b106fe4552094cc4b10a6311c89d83b918822cc40018a8b00c60ec462685a90472310c0948c4f0a5612ec0a480b122a6048c22c8c4506fe18648aac3a322aa10328a9c04b228f00d404741298762000c2958701025212d425c851308b21c8c1e983f30c761c4429d85470d5908e61b085190472125a8a1c2a9093144ee0018a8b1662054c624513982260b8409851298a3e044c35b874310ea1c5a85bd0b710e5214e21380031516113c2268c4910a63102890c407108a1c5a88fc0c9029108d62388465188631141b0837f046a1252888c51107f9443e0cb86cb0b3d43d62ea85cb06ed025e35890f480a7014c04b510da2d6144a883c4d9079943fe30d871aa1eb186438b50f386be16841e050eb87a6156286bd0f907a60fda866c5050e2d04a66258a8b0a5e13a4620844d0251431e2ac83d70c56107a85bc82308151cf639e8772a13b12bc1d04f038dfa1ac439487189e0317cc20d83dc9dbf0bbc8b04e718e5a443c37b4e1387aa0fe2424c37f08111eb62d987ad10691c2601c837482532a2c600827b0d9a4272091ca8b180209ec3668ede81b304a4091400381b2000c231c4270a590366001842701b23124384827508c6310c21e842b1882311404480c501f1118e06c87091892000c2138929125a21246208431188a09d407d807700fe118a424c0d90e1209d40018427011203ea408d10709291c2662480032222312a231c3d10b060fec07b860d017e1c241bc405f811213bc2ea846280072cc4001805f08e611e423e8467188631046258c4509ba0dfc4088c4d0b52386c70948118762017a3b5c845080d0fae1b0849707d60f2e3f8880680bf000c5988c4909b20f2c02e80eb00be05240a68127064e308c3b58c4d05de04c43b28c15178a1edc619476b9662312400183cb01d605240938c23029a0c9c09084bb00be03640448c4100fe017426c8c15021e0b843538c33026214cc14087650ed60d7c5e29113056612b41d043cb80062cc462484d90796313460a8c3310223114234845d018a312c621805f029205343998517024e0c9c2928c2310362f143db48119662312400183cb189a30cc60a82fb09b2146c06c881108f611d413a8c41188603c41bf8517079202c420487f71e0e206c2928729230e313c8c291830ec2308c1899131050239c2408cb3118920f2c626892d125230cc60a82fb09b2312c39983cd188e043440881071092308c77cd1311cef0a0485943cd8a2a1a641e643cb80060f2c62280c50292053426084c7024e0d0438087230822144a1e5cb311892000c61983cb1886305406c83c91cee174423d8275188203c41bf80b1081230043fa87f70f4216ec3bb90cd030a0b6c1848c2302260a0419a829f055e05ac0c381ec9cef100449689290006)) (q (ReplayFast.packedGroup 6 0x1c5a3f7c18d03410496262812508420f6401347ed8bde0f723b5c62306fe0f243b5871e80ff45d403f44b38812208c25940c18ae207b203fc0c1029901de03f8077004d1df606280f681f3022407c43ed8b6a20043be439f86c20dfc28a8b3107da1fbc3f687e7103a0e7c3698524a35f1bf40df51ad8a9a1ab28cdc089233546563589194a2cb459c18e9164a2eb04840a54cd5893245d466a51ab8b6a01b48d4c7511071469e1e4840a90b7049442d483d887e0f241bf883c9bd3119c2964b8b89a2136c5c54cbf9bd2187465f486190c21b8a8d2c6150e45468e239852ca3431534309519f87ba144a1e5c51906c20f2a39ec0470e7940468088498a33b3d4c1079040a173438c85c829b1fdd466e2e9847b077d466682090430da640ea435c209042a3d12431c00b10d5209601d880d8b0244da370c5a91049164e6468cdd03e630721cac00d003a043a1c8c4890722200c40585bb101a1d2c42c8131072a1b82252c03d06f50fae28c83c91c36193c1f543938e3a2efc37143918912129424d839302621d943a5880d10c60e421c9c3930736203442b86e0876f146424c43ab876e0eac26445918b261644264519785022b2a8cac7292321464e1408ada837f06fc292508384b6420a8c8c5152285461e08987b6a30b040408751818d3214648a1517f86c2125a103c2070a4945f634685dea2f71194296431d863a21da8bac8090f4945ce238852ca2cb0cdc3db5153870a11841e1514581160c1c08f9108a2771b0418d41bf837e206a3b6d171177a1db2886c60f07ed4406136840ca1ff13bc2e783baa1e716540d050df801a023a84dc4cf07d5426630d871ca0271bf419c87189ec719cc0c24eef92820f9a1c8c3910dc1313e318841e989b0ce487f4c498d621b7a623c5c50b9a1562622c5eb0ab1310e2ea86f69883310459c84d918dd310626984cd167530ce2e88184984718d4319855886ef15ec1bb4c15818e05220b9c5a909b61ac428f83c906fe186420387f7104605cc43985010e2d3006058814881070e34264400380062f0404143cb892a0f2c1f84b318a320fb41e5849482e720143f387610dc60e8c08882db02e50346068840890c31d0c4304a8b8d6e1d84438492d9ec60a7479149298afe0dca493c3d507f91836307860b06ed161617186de8107000c085808282e701740a04123870a107a041c60d02e6020c6208c49188e14542668003125224b460a85850932200c783892702460e046268729189e1c0460087230d92308c8098c328e0b182c8be438189e63c14186892b0d4a131c25f86bf0282087c8b5807903a609ca091c927188e14542668585093216ec42c88031e0e3054620828f0246313439485af05f2313c370870118021abc391412380060a3c6238515099a161424c8927100e444c60a8105188224a449684f30702143c381870518660a4c7778c4306c22cc45458065024631141d0821f06fa1afc2644eef8e06000c08282931866144460a860f0f722a2c032870b188b000c2798929125a463c09c830b22ea3bba493cc41124e000a1c0cc470a2a13342c28499100e444c4018f0700063104494892d0702310c1b08b31151601941d0837f023605241d78c448703000c0848c41125224b430787110d4a0de41c083fd188a0f1c1ea837f081209cc058811d029116160018c15021231046238929125a1a4c34c8c4d09e63c148c78bbd051e44f4185913121321444381916b0f1a182c2c2835f06ea0fec24b847508b6201c5458c45222601941bf8427074142663c487110c16156435d864c9803000c494892d0c2a18c46228c0106fe103405982951515423630784750d01404e14082e32023202c3d382a09e0b13cc186918e9df715fc1bc4ea386fe2192495c4f30ba20c3437b460d82e6020c6208c49188e14542668003125631347388c431d4612642dd881d0a4a109c2258431151618346224ea3a2fe311a738c515099a10f41b08ea28187030c013492b9882311c28a84cd12561a4c35284990b7620742928431087a3114621860f0702312e01e83789257000c2798bbd125224b40828109231e3054619830d02720c2c147913d18460a341408ef11fa606a40cd9020924f109c2258431087a2a2c6228c430c1b0f44084858307f618341bc483f8b060f44366c3790af60fea302c05503410e0622d910086c71af437b4173810631046248c47189611248a98c49010631046258449000624a449684f306c61cb462787010d7a1c8c5988a8b023605ec0b98c331846300413d830d0d9a44ac73891410b86305410f82810c66121484143639892020c6208c4716622a2c2668c4b0a2a1ea440e85bb092e0d8462184990d260d8c1af8821109a207c3f3800309e611244958929124e24b460a8697023630043668381051e0c348958141189e01e430d82730cbe0f542d6c5ff07f90e062d680650746198c33083810bc620fc3024ecb8e0209fe35e872282ff103406a86608253172c2ac4083810631246238003125224b40bf8087011601ec545828f04fe3134099813904e6305417c8eb71886111489d8729189e04a460082770332308c12990109d6f183c236914484ff24a4496800300f6173c099813904e6061418d81490d4a12fc35f80a32219069608d814882ff311c28a84cd000624a40d285d3182a05fc621827f084e) (ReplayFast.packedGroup 6 0x4a161e4842b0c463aac38e52838856470a061c57d226d02fe05f80c2a2af16048ab46f183e641821c2c3850de1460617d9180a50307cc821481189ae145c34c8810876f1a641db4ef9888a10ac58143cd9df227cc6ce89f502160a546748d97079a2b9a77ccb810d9e4a0468f82ef19d20c4c77c8d44a50336745c081270a2e054c0a5814915ce351406292810856363a940c4d7064e0cfc8ef8da4a4ff03140a45155878245541df43cd888a0f3293ec57b094916163598584902310f41b088110a4949ee21e81be95e710f457952798d32126293bc1f30649128e27184a28f9f0964195861d06a2198442687cea4eb0bd41808b50a4e709641328b28a34b1abc8d25271901e098c147426b84d60994147525987920dfc92c526f840614f489b526d86b61234264526b8a26122c1ca519f803a12448cf52698c02197a933cf8305363d7a932d1c7044e1604388523d82d2059416a4c13897e123c14982d490bf047c91e81408bb3021c2ec92368dcb33fc0ab8aba80e7134460940718d62217a000c071000201ca36ec6dd09521b9211cc43f0b5208e2931c85724c30c546e5525f8c321c7442291a6a4bb047c042830702810aa626d851906c21a64154525b8a260d741ee8bc3235b14f48d652598d621bf430c9120a4af14641b084df0f6621642dd8496a4ab09941a852538d921b0c148518189be4602928c4bb0a5d03e623d80f8a49f098c1a845018a0220822d3c5a70a5d45fe28c917ea32b135c8ca43cd89ae0f3211cc4cf0471386e2678e1a9b6b36a46da51e5886e4792926c12102913b7e26f8ede9b971cac926482f8a2a20ba190c57f0641016602c8dcaa39f00dc8e74b8b89be2e2a0adc0a103fd00ce0ad80329773138c5dc524d8dfa0cb4410524b8c3246e438d48218d621c62331c7a90892208442686628de3122c37842a985521252924c431248f0dfc20352458a263c060518f008fd70f243f55243879247aa920c48d06b613cc35e84c89d831bf4760523f89b2134c51a523d89720b522ecc5490a8217740dd85d8a02b13942994f9d89c214ca784c35d0a9e0d6c2a48467202911e61ac835b0a921504274847907760ef404485d89d7b3c2475e81b503823e7291dc46f245548e61ac835d07f9477e35891aea02b18e420f4ff388de0fe27ccc63908493c26784902d03523fca764d1df148d06ee23d922a835b06ec80a81ad1f3206e4764523786b20d6c27883c0a46b11d48865233a462416c10b9034a46308241089090a1e313c41ac835b0ba643c2917c42721fe4434916d22d085610f4501522d942210c4500510d86b20d74886522b86b20d6c04384f1077948a62348c4ea44f489c39b873114b1489e4fc872913f948961ac835d0c1e0ff2910cf4b1ece083479c4c4f86ba0d6c627501583763b847df81a9202943fe1ac835b21fd487690e872d0e7248842ac522389e612341ad86c1023e1322910d21913f9487e24686bd06b613cc08d84c8a43b15644f8872f2437293c90cc701242f0d742468512a42b1cd439989f0a42727941b089eca423288c5078361147d0f6605f83d9084120be26685248a13118441744a18c2a168433d432189420de218fc3210a120c7a094c5c3025118fe050863ea41f11046bb520d994a32ac3948ca8a417369c3118d908fab05743ea520982ce080c2a7802697571cac5d541c589b607120f0c57703c200dc8ab47f38fe620ca3bdc7510ef5481e1f48c50a40b16640cd419980aa0662901c40521f9480601a8090a3ff013c0ce51fd819e010c034469d8ada1a1434e51f3808a47ca8fdc599033947e6024823d23e547de0278026a3eb10ac0df51f38b1a06428f8c5b5096320043c342b189e61bda157c2b109620aba790c4ef09e6024a3edc03106ce1f6c05646f980563c822b1c5f10df10fb62c3856307da47be0178f20a3db188c38d51eb86fe10c420451e98c3a10dc20551e78d621c9c38b4dcb898e1c8c392859905a206826dacdb51b5e10c46e54da9888636a28f2c42d086636b26d4c437089236a26dac42b087a36d28f1c04d0266424a8f0c4e50d4e14ca8e8c62f0716107a1dac3b50aea00e41bc43cb899e0f2a8d8c5710af21bba80ec4d508621492626c6fd18993b0621b86191d561c5c25484ad0a4a09b42034eab90e621d44118531080e129c29248538c3220f435b8852873f1ac48d841c5887a0e7a0ddcec1037606bc0e28eaa9d8340740e081ab1d8140768e88eae9ddb3bb40e081ab1d853bb680e81a91dd9477e52585a9140d47768ee91df1416110c50051df889210f450e51dd948e281c2198a28a3b7247448f82811245448e60f828118791aae35591230a6547660b181671f65475e0f98248a3ab3f1479682191ff9081e10386e2a3a7322c0f98cda8bef17dc10051d1836a3e42124c2491f41473e0ec913ca39b34246b582811a6542ee85d91cd0422083c7ad51cd9f9e084c78d50bba09a3e8c10d8f36a16342c485990c30dae42f2858d0b121761b5485650b18db61b4c85851cba3963c6c1048f48a397083c1058fb4a3933cdc81982151f45471e2be82268c0b166430251c58c161aac3884b1d8d622c728e1c5170a49470628b84430a4946fe06480c7004d46f634084170cf546ee2719152a373141420351b7900a1eca8dac873104620f28d9c47b0ba60f0a8d8c6df177e)))) (q (q (q (ReplayFast.packedGroup 6 0x12e4364868715261e7456485df03e62c24140873720a54d265db8866a68f2b541e88b03154a2c2c30e83d507a6080c5858ae3154a0964549827b03e640fa9a2c57103091b9e19c86e6a66b0f841cc8366a66737d46c987371bdd205640a9333266a1ccc3938da0a687343c67687371a15027e339809ea41f483c5724bef9aee10d46c64bed802a00340484be9802a0034046477b805a1dec0364be589e214d4013807b0779244e4898b2717ca2a040a88bde97cb4d0c5f9852b26862fcc75c8be51bd22fb49a28be908520f241bf84bb09c205245f780b122fe4a742045345a686468c5f9534392262c9c0aa8bde92272f045f9934312262f7a9a1ca8117be055c5e08bf2a403012c9004915807a0dd2489c9151226055414a8b26a6831fd499fc5bb22fd178608e85e0a4bf10b492f533d8e024914391533b85720a3299ccb5914be055c5a75155800605440aa8a94890f4554243519795ae465c55e5337802e00740654815902a4cdc39787391c054cde6ff87311c094cd69998da50e523672999c72b0e6a1cdc7004815902a367a3bdc77b0065081e26b8206979b2f34128825d18154cc626884d719fd4cbe920899ea65b3344645932b83122f420e2c0a903894ca634485dea64f07fc762833d09824462992c5610faa0d9c3ec8780a6470034065532182821304289531f85be06241409018a63b0a4473d531b9e0e0c548b453198312091298bc6311d954aae18a8f070c464aac38b526f89e61bca603cc07052600749375315831a020a134c26904ba29ea989d2c516cd4ba635b8731037d495e380871085970b2c5cc5099866642628b4c40d081612b48664c098e3a21142074c07801e0034101854d05253016014855d07d2300e1cd83668a5303349748d77089a3672068c4df180a1ed4541852b10aa1384601917b181211041b08063180e1464114927106fe0f243f18f0701a105ce606916918221c9c3588c051d72300c0b98b292626301c233852924ae3022989c43f0e4e49645ff41739d72300c39384ed02e614bc2338c06a2d330346028bc10a561c045d98eb9171612e42968c0918061c8c21384670b520d8430a8c071d460dfc8b453118d7a24aa987d145051d4c3608f930b8d820c2c91e530987ce4b52983c46d0b9e183c33c5097899a425a943c4d7250d45fe267917e9787485c5e1439189ba0e420b9c42d02e505fe21d817e87d710cc1f5476b88521daa092c121024946462689190845310a41144ec18e5a3b02982c3d30bf94c0e353859aa6032ba439c8b16a5ff4bfc398873916314bfe575872d15cd4bf61da803906f215fc37a52fb8ae2163c2ac52f98922043a97bc6bf0ded4bd60128013021d4b862bb90ec8523124424782909b4f1af489586ef0ba20c3a40acda70e5a368a175c2eb1029185e97086171af14b8622492e0a4f3135c93c52ab88564aaa954d2a9169e0b8c5b052f385ea0c045a952f185ea0c045af45c9a50a2b822dfc5c90b7d46ce1be91b28b7f16fc2ac52ef887235ca974d2e915ba113c6bc52ed8b2e18ea975cfb31ffa084c79652e9889611245734ea98c1e3aa21fbc60f08da0fda2c2c4f70b0a2d3a973c6990b0949e628a927888b70f4422d83fa84d3098c134828e8777174c1dd5103a206175a972c81b23854b8e78391eaa05707cc12146178892185a77fceff1fd206a481552dfa5be21ba970c4371ae54a661c584c8a50b145c94251c58e0247148c690d788d60d2a373c6fd08291a8e25c86e688471c04211436b88de02242cd836b0d460efc2e290d7188d495e94c9256a5bf1ef419252dda46a27d230bc4311b1d0e0e30b8382a5b715ec1bd52a5a54a2c8c17c8b4ea54b0bec1818bcea1f7088c95290fb0e214b66174830116c54b2e34c826525a10c8601e8320a4e749cc5a3824b16792c7e23a80fc8f8f1f1c3c344158d62105241fc37f08664b2a22ec45d107d0bfe17a82ff06022c7a96bcbbf00e519ae34c86b10cd6372a07cc27501f14b563808bc6a4e30dfc21483a09abf1874965486189be0bbc3598860909f11744274d4d9a9a11242188d5e9a9b353421b8d5081fb021407e4a7f8bfe4884109821920691b3636683f8901f11cc294426b901e49c41358a7e892b0d8424a8ea388523a8a969cbc106254b463a486dca59f1fdc20652cd84b2095c55f52cb8cc2214420652c988f61a02963c7fb0fa14b1617482f506022d2a24ad29d09294b0e55982e3158d4abe1e492aea58320243cc449589a2146424a52bf8d96457a95ec2810bbe42ca95dc57b06e54ae63328710a56f19a438852b59b964ace0fd925494eb29d412152b184ca49a22fdc5fb07b94abe217840896fb2ecc5be4edf8b523b7a956c53b0c754aae25688648a6b0d6c29a52a985f60bbc6665119a23207fa953c6b305d21b7a952c5710bad4a8e3ea8045036d4a86950825904ca302a950ccc1049631da5e6cbcd04960a3a94fc5a9087e198294ec823100d4a6e2a085490bad3e662a4835b0a9e0d747cc514389a2450a94cc12f04714a5e1b0929583e6419a949c57103e14a460808292a343150c2a8861287e314fc8d043ef87de13e41f8528f897212ec16a528d977e1eca436c0a307b90eb61d6886ca517104c28943898076043a03ec38900fa0f02944c04b01190b2e5d2836117210b2616582c909914a1e26884db1b6d) (ReplayFast.packedGroup 6 0x71467092d50c1e1a4c190849907fa200c1e392e29cd748644bf8295156632148c19131071e45845e0811b029213cc35e8ecb1daa08ac67484850992096c13d8e6a9a1f1af47634707903620743c885bb048a425c30a86930e0d323e64786231a1d1c1e2798706a6b7055c55f47078d7a1c1c3774985930a260c21c829515694d4639484d708624d448f58f071046206c439852509f620829abc2ab047d4d4626b86b10a0a13e40df534b8c460dfc1e48c08a633055c67152ed82ae2a72966c2511915267e4cf899d04e54b0e398872b1a1149060ab8ab4a3df092c81551a582ae2b0a8bcc4f105b60b940a0808b1209458608d8149018a45845e083af132622340ab897ea2c32f044cb889102ae260287ac15715810ebe08d83af029143360ab8cec9cd3052400d80210195399e7348e67054e391269bd01d0c46206c7838315219a492269ac48b0d4e47843888d31807a20c41bb4d1f8a3620a48d287609a27200c7838ea299a71bbc3798129061d325e21a8848959b16442ed49bd8e620ccc94249bb992e26ec4de8295159a34c48b08d1e999f046c0a4878f04e6028c28987010681325e56691791a612d968f0803d0d4e139424586f30dde0c3c2ba85c321ea45ac6674acd9a3e334c5e08b65192e34dc3f091a31599325e68983b11a6a347c3958bc116ca0bcc1968dcb10ee1f4c1a88c2d0496325a566c151159945e65b281551a3d17d62fa83dca2c3055c566515389de45e28a1c51708564d8a88fd16102814456351926ea1b70ce431186fd0e3d1d2e1b0843d22fe201c40591130e9644541d04c0389de0f0a2d9c561180505ae0b58f97036a3bfa0b5c16b03823bfa258c191096216ca787cf0f21ce0e6c86d50b78e561ac438e4ef987363f8a1c9c3330c461cac35883929abf0bd4358872b0d32450a605c08b22112c3e129931884ab095430e8244961b49044fe4b0b823a447a584c69905f6450a581c019003e032a57cc0b31abd09ae559825b190909869668c8c84bf09ac001825f17ba099c53c425f84be09845734aef85ea0b7456747598146032a2b4c21b0eb215a2571c39b0fb52b5608e882a95934b0c5744abb84263e82552c4c90be64bb2549c6b100e529ee30d862318d105ce60580d197822ca406891a31525034653d817317820344594417397822ca41d88c0f02e62a4e5418151000529ee1d88c0e94d7046c0a080e9029104de0ed9134824718ac091407580ea021c09b8082916713cc1868c428ad315a410d91ee9163188c05990b70e2d1c16783831510ca12b438b44ed8e0a19a443341fb95c613b4584815514d61e3c1938abb11622c3439b82f503f62c3c8c18ad5154a2b2414088b306a21f243dd831f03e62a4a459d35b15491b9e437887110ee1ef43bb87d3063e4d4415741fb89da2c240aa8a6b157622c458682f509ae1cdc3c7832703f62be49ae86b115aa2a9437e8dcb0dce4a140df88770b422c0c221843d0fa62c2c577835109e2454c045825114f522c62768b0902aa29ac3c7832703f62be408d814926ba22cc4589357161e1cc49a585ab15aa2a94084810500961bf401380c716063be49b1c62307923aac8f6535d89da2c2428b935ca6c312b4207535f8ba21bba9aec1fb15f14d4610e835089db0ee457781fb07622c349ae8ac909da2c2c39a82e90d661ecc42b831526a22c3c3f0c52b096a12e425d933d029114061bf83c90fc113b61d88b0d10aa2bbc26d935d15921acc0fd852b22f62be425a84b9097613b4581842902960524535851d06fe0f2419380b1267a044c2048b0f0fee208c395876110e614029aec3b1161a049c0a59183154a0c9c5878ad51b961cac43b87d3178229ac180835126b7092c549535984b21b8202dc05b03391c1e110870704fd4d5e5e08b0909e622cc45886bd023605248c18ad515922aec14081fb267a4c7414887391daa2c2a9aac30d0d1d4d4e98d881aa6972c249a5934d8e26196a3cec127029507ee3ce8b0f269a2c343588a9303f62c2c57182650e5e4d4c535878f064e2aec17a83510f920c5484c8aa4a6a71e74587934d161a1ac40fd8b0b15c61cbc18081551612071c57787b310ae0c549a8cdcb15a94d36571934d14d605549a8534d8f3a2c3c0fd8b0b15c61cbc54988b311620ec456a8abb065a4acc564811f0d824d3492a82f114f60c2c97ec14909e60504045807904e64bf406384851c254d3639787c9062a313455252b3865a1cbc16e92b322cd01ee08e807b221109a653a871e83f707ec3ce8b0f15aa2b8c1968abb152622cc458917316124d343988b0d26a629ac1c08a7b04d24994178816d06a23f843e4830b062a459c564535382aa2b8a0fdcae322e62c249a5870b0f3a2c3c5498ad515762b8c8b9934d161a22c438188b30f1a061416d8b090e620cb41c0876704d22b241a881fb22cd4d365848731065a0bd46e588770fa60d441258aa48f3b22cc458934d161a4c245498aa515aa07cc3ce85f715c6092c9a68b0d161609ec821873926a30ec4584534da69a460c564534f90c6032a9a6c79d269e17dc9a6534f95262b8c55d8aa5065e4b543498ad503e60a0418f87bf0f46204a9a6ca9315c62a941258b0b04f61cd482181f315a94d2e0aa8a6a8f3b1e749a3c70110ce12fc289479d954a1c041e983d515c64d1c96a827f15aa080c4338abb161a)) (q (ReplayFast.packedGroup 6 0x2f044cb8993052a2af408d81491916095c8b08cfd01621e3c19382ab081a1ff43cd824303322f041c6d1d318350aae5e0819902360524058916119fa322c311861d1a16341c8c19131038a4b1c11f42618c461972129cbc122c2066467e899713260a5455e843506fe046c0a48c8b01621e3c1938cdb038a208c43982531a16188c37e871a84a706645e0810b19fe046c0a480b122c233f44cb899306fe0a5455e8435038a1fd42dd917f19f21ff43cd87d31916095c3c78327230644c4668823f1a0e187457c8b0f0b522f4468486bd061a4bf211fcbc10332460c668899713260a5455e8c8b04ae1e3c19385931a120ba41a841c59916103420486150c460f1c9a38d0a83330714129819919be260c14a92408333094c0cc8c8512a60a54976419984a60e348c1879304c2146c085811b029202c43c78327033225fc4c6897b12f212242669179123a092c0f983510f921f343e887910f7614c411f8243063e20bc201826b855a0aac3b04253a4320e320ccc10b17820a540cc86e519c9066614a838d23061e4c130878f064e133428a825312aa2abc0cc8427086e10ac55f8ab713120d7c24b880b0fa61c1c1358a768e0f0e348c184f10216022c2e983c310321e520ccc38d23060a541298aaf12aa1e4c3c78327105e20742dd90970d26066435e870726aa29da383c8270fa609ae12882e506a1066626685150f2620bc40e85bb092e0d7c1c69183052a094c55789550236052456086b305d2081c2d0825514ee0c440cc818900f6391c667425589e2022c43642538a2a133414a838d0f26098421c882f103a16ec24b835f02ae0954129826b179e33a40459311111909561c6918302361e3c193814901621e4c1308439105e055c66684cd0a2a20742dd849706be0a548988255111a04e4025808b199e066413b8e6684ab20742dd90970d261af412a9355179d095640d8791031209543838ce8911b046c88482db071a460c66684f10f2633ac18886b3040e1684436c07d07821e5625e8cce871b22441c647939122071408587931a0a33c44c7898d19ca460c27887390e6e44c46808ed51a051e4e44881c502361e3c26685150f261e548c1913112aa1ce439b886d265e1854390888d02364cbc8c1814901621e3c1938343067a0a544cf898312a626644bc931122e22414349825103121264960824492ab25fc4aa486d91221e548c19131038a046c39c8737265e21b4446cab5111a2afc56084f11da921b608d8343067a3b2c4cf47959346268414a8ac28f27055c3c98615112209840e2810b22c2046c0a48ced19be321430e8ce90f2a3b2c380934710ce143405186c324b61ab41b68ea88f2b458408d8149268e1e2496a886c8f271e4c0ab8c848f27055c13084390a2a133444881c502360524058878f064e33b466f918319ae33343ca8ceb0e6633a4001824d03e6090c3c987990b761fec24b840b234e0d7c1e383f719c11e5627884390d7a22cc5e78189161e1e4c3cc87950b761fec3bb9097081a1a4c25784ad0de60b6c15a489184c20714085811b029202c43c787131122261421c8ce519be321431189870e521cb46758ce90b9e1d9c1a04987a6a620ba4c2c89112fe22444aacab313020a52448c261038a1cc44aa8427086e10ac21c898517ca133428a8987153a48ac44849878e26458408d854b02ca058c2a8888d130e26641678087163e0b6c4a98641120a188c75e85a10b9e0e4c4ce4a9d97ca046c0a480b10f1e0c9c14a8a9d156e188c4c4835f092e200c78383150e361c74641c50526c12556398826102360524058815717ca20bc40d931b0c462a744a9895505292f96085898f131a2ae614a81fa84c345841304989820a04247098be4860b0c340a041c5a2c20714130c98b13120a5498c8ab8838b09840e28731190a09840e28731060a1bf466b41c5838a0e364d189a1052a43345614305860a0984218837f02360524058878f064e1cc49a88623081a1fd441185bb10e6425c38f86930d5e1adc675926f06163332182c261038a042c682873119c909860e284310216046c0a480b10f1e0c9c130901d105e13ec27c8d0523d6208c644887323d909860e2811b029202c43c7832710363c1c18a91eb0a0a098418291ed1346268414a91a4860b1e3c08d81490216071413080b110363c1c8f5850506fe10c4206881d0b760c54193895312aa32446449351060a492c84b8c8f1906323434984f30616463a130c0b110363c1c8f58505062a0c9c64291ed19d90716218837f0216046c0a480b1038a09846728c85105e39c440d881d19c23c1c2dd840d212e187434992d519d109860e29219230610c4085811b029202c43c7832704c20a544a9897912f6263448e882f049607cc40d88270f221eec3e9823f063e0a9c1a84261838a460c89892190f1e10c41c7810b22c22f0408d814901620c9c1c6864304c2055c3728a9d155e2a1441782e9049645bc413438d88620dfc9ad81570dca2a74417861d22010716218838f038a1ce439b9183226248648b08bc1023605240ad826106860cf414a899f0a9605944a9897912f6266448e84f30d7a4c441c681f3120a13240c48e4284c3056c581826121ea164e2798ed484c31214130859304f640e20e2d219086213541c7810b02360524058897f19ca0a5428a8ab31cd633ac3998ce90006) (ReplayFast.packedGroup 6 0x190c39c8c2b18f6044c76586150c66319c0fc86930d4e31046378c390502204c3cf87a5178a1eec783880921ee0abc18f8499095a08c427c840e83f3190c001863318ce3b2c30a86bd0e0230ac1938c3903f21fdc38885eb0c76163c37784b509de144c62a83c70866491a0fcc281022624fc4a187a30ed21ddc40990f7053e12a435a86b90ada04c437c87730e2214e42ff86ff079e07e418f87c30bd118ce7658635128a2504319821f0d7a1c048aa80c50e22052425d84c123621f7430948198006206444880031d9618c44464819800620640aa8c66903322cc7658615103122ce001889182aa31ea40cc003103222360aa8c769033000c44692d5103122360aa886d928a3bba40cc6bd0006369c8b888188eff21b4218877e90db31542158c50903320640aa8c54903313940aa8c5d055631ba40bc00307621f460aa8c1a8f271e4c001830d0f291db659d84dd188231548f086a706de1e2459d8941128a132c26e8c4118aa1a9c3b647cf82aa2d023cac17302aa2ca23c9c173181e1cdc00147078e0e320439b8c7a8e0f1cac3988c788dcb054454c465f82a22a6a32ec2310092449405a875f0f0917362f586690c2517166538cc10e6e1cc46638ecb1991139e27385328b5b06d42c4839b005a159c99287d50c0247c22c9c0450b1206d40c940078ce6001a258c589096114d60f18139063112be01c8376890b157c36985b08907075c0c243c5944628841e282951731100e042823e878b0f141fb83b11bc10fde2018b9907ee100c5cc83011966120c6ed8de91d721ed46e68db11bbe1cd421985a90f9e356a241c40302aa2e62201ca2314422f046ed8157052a2c021fbc15116010f160aa8dda860b042c1ba42e589de1b041848c4284fb339c13e8d0719b6460c6858127065a0b94439890119160964182438d86fe0982182cd0b1a0e322c30d814901620e3412142e584fa341c8c18d0b0e5e336c6268c8a84fb336c8c18d0b024e1e741938ce7191609f419e805316b20d0c0a480c519fa0c141728d092586372c18088770fa60d441258c1a87270f1c3e243058c46264c4cb847b08ea33cc67c9025055633fa172d18304fa049c673814906860cf44c9899705ca173c277830501f60204044802717a2124496692bf033a2f4460d815b227a474c81d900303563e82182c4ef0b9e342c64580c519fa188c074827507860efc5e884bd070e06040ce8ebd0be61902172d1831a161e74645827d024e014c5ac8149018a33f431180b106860cf41938993132e33cc1bf82e5048e03a413a8c1b02b62f4481291d300ce33fc1218ed905561e643348cf90ff60fec1e3840e85cb09f407d827d024e014c0a480c506860cf48c19093061233f467986c11a16322c3118993132e424c01a90250ba2009c67f810105aa065c1558cf90d9a0f4c320867e8557344c8bf427d99ce2af40a8805316b109ae42d84c884a708142fb9346847f13cc1824053978206640298ce684570dfc21a840c838b1af4204840b06fa1854264850f04fd014e5e0819904a6460c6689131047e265c4c98295157a046c0a48c8b04ae042c67f91610556341c39a8d0909e61af47658605038a22cc13e932d1c8a014c66741c599fa2af4683843b091214740588cf3090a08ac1bf84cf099207147248e7504d61fda155cbc10332094c8c18cd12262336c4cb8993052a2af408d81491916095c0858cff0912458467e851d01621e3c1938593183634248e993310d660aac679837f086a07143fa87f70ffa1ef43b0879b26ae0c7a155cbc10332265c08d81491326094c60d91d3052a056c8c191310b261c0455e810b22c213c41558015009601ec02b83110ba60f0c2368cf924b602a470f42ab978206644cb811b0292264c1298c1b23a60a540ad9183157a45840658ccf1d6e387c0548cf884a708fc5e08199132e264c14a811b029204243c78d0b25861cbc6838381068216ac18586c100960c6c048423f83322f044cb8993052a2af408d8149020a0424085916119fa094c67982ab084e10ec2178d0719f208fc6858eb709e2322c67e8993019614d4025807b07860b6c2d085cf1a124cc41c9423f978206644cb899304a633cc1558427052a2af48b08cfd085e33e44c4835f0876341c0858cff047e1f2c2dd92d526121a4c6849331093508fe5e08199230644c48b08cfd132e264c14a8abd055610ec11f8d06855706645e0825319e6265c4c98295157a046c0a48c8b04ae042c67f916119fa1e3c19382ab095e129c25683f71a16460c66d8cd105ca100c1e284fd09f613e440b80b1178a1eec78382b5081608cc192440382362f040cc825319e605243c7832722c2042c67f899713260a5455e8c8b04ae0aac25384ad07ee342c8c18cd105ca45bc40543c582362f040cc825319e605243c7832722c2042c67f899713260a5455e8c8b04ae13c4155837d094e12b41fb8d0b230633441729131095e125c24c835f0d2611ac2018bc5056a4cb4045825522120ef42e285cd0ba6311c2ea81e509060f4c73783c48807046c5e0819904a633cc0a4878f064e45840858cff132e264c14a8abd1916095c15584a7095a0fdc685918319a20b9440b43f7991633f4058862326361c74401884b10e6208c8d3840b19f213e41e3849706be0fdc68385ad0cbd0b9616d82e52212022c5e842ab8332))) (q (q (ReplayFast.packedGroup 6 0x10361bf801d0a5612ec1d78521029202c4204840d079216cc0b98603880229ec30e8c7e8b670ebc00e852122e6318c311817288fb091436783af003a11f439583cf0f6a2a6a281c245075e140a122c01d1782091400e83af167e000c23e8c7d0f6a1b9211ac5eb255a08d21d7c01d075e10768d187e0875f00745e087010a561f8425a84bb09c2144c0a487dd07aa4d3a122c3b10039061e8a79314805724b47b9401d830e00ac00e824500061cc44a8894f05290cee1e987c4848b00ac00e80030e62055c54d402b803a061c32d8187023e007463d802b00061c1c39784f30d821d9c9378c77048a17442d591ff22820b52150c60f08b5047608e8140848b1afc2de86f6830f0cec001801d18f61cbc63b82a118de2cec4a289410e0e00ac60d82f3030e06143c685cf0e0631543888bc7069e4aec3398c5d06c2422a0c3c01d00060cec63d8c1b0d2630e41229141030d0916088812718561adc87b88130f421eaa0c3c02b00060cec00e8c7b0e5e31dc3838b3b22aa0d3c1a4814b029202c40628c6706821e5436082d50c460c6c0c3824518aa1e643fd839286972f1487b433b8006007439887ce85430074383802b23c20d6415087310e72253c0198c7e8543007438391e106b200ac4a08c7b00661cbc63b407b86760cdc5ff403389ca1a9c8c7401d800601ec01587370e7200743d28c7d0d7a149c765833f006649bc0fcc155167900ce39c8c3b185a252439b8c7d00564ca460e828105ba39cc2f9821f02aa163c1588b3c803b01ec39b81f9006600743b9403383f21c0401580330e2219940c2403380f607e490c802b07ce05a41a6918323b60a8200ec70102f617dc39b894d129618b439c80330696123c39b8c2f0c621c040158c1f22460b741508689051a00745e142a18a460d3c855866f210100ce6178c0f0e0200ac29f855b0c161c441a18c1f0bbe448c2bf858103420b74857904520323f1c85486030312210401941f980f63b2c0fc8737129a09564a58155052a2cfa0fcc07b0e6e3b2c3b9407b80f631e4765870102f630ac0018c39128a25040158c1b05ba0a040fc8e730be6095443687eb0e1e31dc2c790af0c9e42b212acecb0e020614388846b25f507e6015870102f6000c615807b18f2306c16e86bd02e63b2c29387130bbe4ca429f854724de06148958711167613bc33281f90bb501ee001802b0e0205ec61582e905422cec4a0873518ee25140858c6f18360d3c08d8c3905020ebc0a48c6704aa02c49948e730a26028c14a8a95019601ec35a8c5485431c040bd8c2b0d66000c60d8c39022643dc3d587a105021cd463b82e9128a25040159155069e108c12a869305410956380878925aa1c448cf84ed051a4202114c02d0b6505d61b082288057095432b86bd00560a3c7658793061613cc00181751782481413c868b10121ce4615841d02e52026001868b181a30b420ec1891c8a046c0a484c90be6165c20e863a8fd71a9434f821f243a25223d2c9470e7225020bac5271d961af43d2862d0c5221a4279830b0e020a3c93287eb0dde1a940ba80030e02046c90b814907ce246448f91db160609440c4900f1f2603a477647eb8dd24ae23d2c2c124091e4e01586570e0205ec187477f8022008c087473d806a043a32bc6570762095232bc25500061cf43bf87310cae2d023bfc73d04aa195c59d476d827207341e0473d805604ac32f8c7b061e000c3978c77005625144a0812b04aa1b0437c8c6f22aa049c0a581490f2a0b040628c670c461cf48b88c55055631745e385110f891cf60628c67128a250414786e90dd61e0c39e8c5505563174307847506420ffa39ec47b0e7a03a438786808e7b3af41e184bd070e17cc10f46f989ca47843538bbd0dde15d48b8810d2315183630687108cbf0554001425584aa00ac1884633827a04d4264419b8336481436388668a07318c3938c5e84ab00ac18c8255000512561e383c90f8a31721c9c37f1d46103c1c98c5c84ab2f048c18706844b0894098402b84aa1e7424a8bc10055125618983b1005511f639a872f19010f3e63e872b18fd00ae01582550e021c9436485270f1e0c4a015c00305b61c1c184830d0c66055400187070c66068c4a1893f18f630ac60d851f0e5e1adc198811318ee1db461c90f705021bf43d587b117f61e84055850302860514409829f22721d0c2b6802b0e7a1be212ac255079e4b4c12a8003079e1e4c18382b9058a1dfc39a872b08fa2cac46788d1167a2d0442a886910ce2ccc59b8615238a2ce434c849522e62cd223ec0030a5a0cfc63f847d0cbd1dfe0018bb318e60cfc640872f18fa215462c852d0e5e31f4232847118d6318431182aa84ab000c1e787070e0205ec1e780030626095439b894b129a0a543b9c157153109561e7831300061c1c63c873518ee30e40858c6f18f2306c34c84d10626046c6158941128a000c0a483af04aa315414a8c6701621ad454a42558ba60954409835f0f4a202424d46b58d321c041bf84350d6a219c30a840d0fea1da63d088128d6b12fc28983c7102610243fd87a4879f0c3418483cf076218ce46888cf00062cec39c8731167a2d0498487011d961af41f38b350c2a18c46d391710a2e2cdc2728b330efe2ce41bf83610fd617fc38843cf861244bc16d879306120c341d881f9902e000c19381a31032) (ReplayFast.packedGroup 6 0x24d411c42b7926e24e414a8b3682b3145c140916710ea14c4439882310e21ddc19b86b708560f249418eab0956129c87b82b3056e10240ac82df23f21cfc3b8419983322caa24ac01d22ce21d429888710eee0cdc35b84d9068a30649418c1680f701c461c8c3f186a30dc03d86b7003a4a145ff427d810249fc062814d064e12cc13e89251246125461d44b3a4fe03144a7895118fe125623480f3006a049213ed27f023601c400e86b722ce21c43bb827d05d72cec1a28c1a84fb00748b388710eee1adc93f811b0222000c87b815516550206038827d1856248448f8c31184e308414a8b2d09b2020440d82eb185203141c9c34102990bae37e801d25562ff213ec34300e20074093833d0292052c93f800301620c9c13e82eb18ee317461c817318f2319c37e86230d8212548f6887310460e4c8d3840f18aa109c1be84ef0b9e0b9426483c3179a03a473742eb800612cc499893505d5197e0aa8b348967049c0a58327029202c493f833d0686007423e8c6b186e24dc49c8c690d82409437e8c65099a020440d881d062a16ec38d8615096645fc62944b388f6173c8b8870f0cf111f600e842b08fa3c1c411881b10e6470c25492850e321bf45ff447d879210ac28b801d234e102431184a7095a46bc5ff427d80e2007463d8c81129e254463f8c6318da1b04812842b079231d4417881b1e0e490c2048c5b06fa13bc23d8e8f0991034603880d104fa0d1a1ecc155052a2d0213ec0710d6209f461c8c21186a049c5ff927f000626f461b427d84fa0c9c19c814b024e2ff213ec6fd0d6201c400e882110e221cc43b880510461f4c1d78c7718ba30ac093827d02e6052493f800305ea02c46338351152612543b58623179a31bc2078c550112138c8d943af803a1bf441088750a62135c0408933126a000c175c15504730a5459a4081803a470c213842b087a020449b8939052a000c07cc155166d02061a1927f018a1314093812107b2248448f8c25004e020407940d18d6601c400e83af047203e4068835d128a485c4928931126a458c26b86fb066e145c8fa893881f31acc00e8941128e24bc491893309ae459c37e83370a2e21c40df8777085624dc93f80c50222046c07c8919119e0bac14740d1875e007414a80d1165e2cac8b3833705c60a0400186e716510ebe038834798f6253c4a882950cbe2d0211cc4db0d6601c41d78239052a01c435984db003a034459d8b2f068e2cd211cc01d128a485c49289350df608e21d7c01d1282248c49983478dfa08e619b851724f50346038800301a2055461c40d1822600748b287d080e3007403883470f6a0ec420e80d118fa31fc4a38949052a2cf460e811322ca30ea068d1a3083a0ec411c8de90f6a14ac29684bb08fa0ebc068447da31212ca1d7c4270006007423e83f7075e31b22d9c87310463a8a259c01d190231f4635885318c10e362d48414868f0e34038800317820ec400e834714b62a6429581130d66137c11c8bb30a5a12ec0fd8149091202c42598a970b5216cc22c8a910a3a0dfc43045b38a5612ec0a587e1068112ce5d981fb091214b4213823922f645cc5488a8f0a3a0dfc1e484b2868f2f041d8852102e60cbc0a88b3f068e45cc5e085b30fc22d021a3c52102e6095c11c801d04f6054459e868b0dca2d02038c38d000601c4543815117822cb2038c3b1185e08e400e87b51bd230b46148bc1165a01c420e8c3080e30c0421985a909b6186403883470a05180e38090fa871b0e348c186028dcb1c04367838f0b5243ec84f460380061b942908173024e0524058860317822a6c0a88b408c0708e400e87b51bd231fc63682590b52180c41f46e5a3060ec464046b586fe10cc30c91b923cd0e361c686b517820ec459f46b580061a2e290817317821a2c3da82390a5a2cf4213847c8d172f04290817306661c4c00e8a5b04ae16cc59e827b0c36429431e8657220a2cca32bc44d08f916ce5e086b1003a2154599917b22e62cdc59a80b326950e361c6800288c71b042e883090ded0e36290817306660e3411c83b102a2118c3da917b22e62a645448a91151e1ac437e876a88c70ec411c8333003a30ec63e8a970dfa372c35883011bd221c46348c1d100a1dac5498c5f101e31c21c6c1270292118c1c645038d620c0494690b6871b02c429081730762000c11c801d02a20ccc23e8c3d15321bf46f4838d18d511f61999358863b0c741a2c11305020d12206c6990d660b8c8c843ad807a0eb21e7c69907210ebe1bf842904b2187494f885110c90e86045823e84732f041dc823918ae2ccc00181510f6a2a3211cc3b91666000c1d783b9074208e21d7c15115190e861dc83b118b20f7c290801d0fc2316c3588b3300060c040b9824584b20ccc8b690988473468c628401d848a195c00e8239075e0ee462d4239803a2ecc1d08245075e2f0429683cf081a31d4636846708b2119454d850318fe018c11c440d8cae09121e7c245075e00745a08b370e4e119459e43a1848a0ebc00e8bc1079e0e8432b8b40879f118c00e43a1874211f400143a180c60dfc12284db0d9e0ebc20687f710461f9c43983a307421b442d485b3079e000a2d9c01d176609141d785b306c231d432bc72b000516ce00e91730a5612ec0a58327029212d45d98401048a1b3c1d785b318c61c7c37d911724b5)) (q (ReplayFast.packedGroup 6 0x18ec3e847eba4321c123e8c61d0c86147494d89e320e240b4748837f086608c43b092ce8f9f0224321825d0102153c01085490f9e0e3c94d895f040618ec30e907103e6000a3e7c25d13f2137c37388a313c6460c382c08104ba190c23c89f1086e153c4fc92150a9227f431b86fd0c32479c870887508de14c48e189e48113190c37388a304ba27e4040835906b616842d489e308f202244f89215078210dc27189ed220e2602373c6e724321c123d2c15313e11c1604089f5087609744fc89fd0dfa1c9c30c91e710ea14c438289f1105e1f3a382c9f5010209744fc89fd0e4e186437e91e710e21f9c4398823109a05fc4f181c70e0a27920bfc43b09b616a41bf817e8e0b1c9c21d92590772278a373c25d010248643d283bb0006278c06683590026006c2958705178213844f288e3011e484c05486e68f4b27e44fe86b113e2489c3d247cf93da042c3b947a593fa1e9487887728f4b10e437e89e30f2a13e4458895e8f2b34dc4af43bb86b20d6c274847707751e4e06687898042006c29584bb0cbd053e19f8127029d1dce0a988e284bb09741ac8013004a4784087467d86b20d747f9440388063ee47d3820b1e3d097612e833b8042006c33e425d8762097419d808089673f1c840820920890cee1ac854f0aa6155c2a4854113e247844f68489099a145425989e32456021c91d81bb084e48dc4f289f50baa0f2490e890d1d8220bc58689fd1036207c088811f0a4e1c045e28f071a3e26ac1938981095a0cea259c9f106b247844f6854f0aa6155c2a485410966487496e89e50ee6200c8bf47739e0e490c3b8c0b1034912ce1ac91e113da08e473889e484bb12cc12e871b076223c238dd223243e196a345c32d0d1512ce90c84b28e0f055c0fd44b38e0e0974040835923c212cc47e88ed0dfa0cb438d882f10360c548f688d48e37020421b922f11e91c1e90c873104ba23f4259d2230cb509760aa83b10966154c2ab854104ba153c2a48081076248745239219149e1c1c5038151117648d450c82ab0c46129a38cc1271cd11c1e87f847b0dcb054445d425d8dca0cb437e80810762097443b91ed094f05544b5425d86b2478404083b1247e1b94196851d0fa61e6c0a88155117612cc244894504ba281c1bf87071372049c0a4896b0162188c8f7425d86b213bc25389b905ce0d4492a825d148e466c488470782262a2c8b346e5a4320ec40aa8a4e8d171bf430c871a89670d648f08a3489370cfc29340818dca1c1c25988eb13d2272c196849b135e02044c5449b8ee2126c42b8707096623ac4f48359024e1a2c51783010d62137c36f86931f3a2894549898a8d171b04345449b8ee21c1c4f4831513961bf41968dcb22ce1c6451789af0d5e13ac24d4771896623ac3b889e88e0f12cc47589e90e0e1dc60aa8a288e0f27a490c8a310e560ec4517470588e24432373c0631d4112ce2598bc1145112ce25986e5a43228c2259c4b3145e1ac4372810b144a27a43c79217064e1bec4c5871905ea4b5a259c10b144a145426689e909664864518878f242e488c19386fb25d226ba372c9e90e621cdc518921f145d1a2e275926c8cfb046c32fc0cb029112ce9178a2b088611242278a11140648ec45744a78d82126e093926c892b109c915922c88fb143c264440388060854107903688073d341048f3a87b33c7479c82111ecd0ece662832b1ad90ebe6c9861d19550d7e7b486db1eed0d1e0ee915686770a0416f82b282ff05fc8a54225899e08948bf4321a2ae1bba18ec00b26450bae7a58f1d04123ce215bc11b24fd09560b68fc683f30b8466a41eb83d643cc0f840f98236100a03dc071068e000c03d832d06662ffa03dc07b03f203e412a427d8c321c1207cc27d05d600741a0814d0162031415b80f9182e2cd40408c2685d7049c0a4927f0162197c07cc47d01f10ade61a847d186d09f608d81490f1e49fc0588341054a0adc13e83af0d6230d461b89bd17fd0ade08d930b24460a5213ecc6108fa31aa12ac0711282251461c8c1b04aa0a5459d42558c86007412a41f98c8601c400e823903f2250461c8c1b052a2cec12ac2f302e64a848b68c4c8473485c386923883f305540cc8071003a07e459788cf0dfa08e419e83950222131c0938b2d22ca2d9459f423983f2233c1a1902518822ce428a8239024e216c596803d25d2160c21b8b36847300740a4927f0162056459b41f9803a046c14a8149021649fc058893b126e056621b8619130d01ee038807b0006056463b894712920a540fc415980060d0c038801d0c1e11d491a87c507fe14441ea83d106be05644a08c7b1872319c14a90250dfa0cb46378c4102e647b443785bb09361a4c3884159a46a000c0ac894f07b1056623a860f07fe00f43e283d5246a000c00e8159024e046c42d8923123e233c48e832d010105663e283d107aa144428684750c1e0ffc19d92350006052c1a0815904aa2f1c190930709de4afc320415982960c9c1a1801d09ae1ac40ac887110ee20143e9823906020bd40cc4239807a1b8c1a885a1048e19f407d86410a76152c3658597204a13241d9837882b31ac400e8dcb0e3a30dc3118bfe81a30cdc040c6b7063a459a03dc071068e0344040827d00f601c400e86b7066e459c438877702b225044a2829505d5056600e80cd092a066415b81591266) (ReplayFast.packedGroup 6 0x21920d0c085139105fe27783c0812f024c04b808511360cec0a988de812f021404b88df02aa271204bc085010227142a985570a8214842a78549246a276490e923b138e10c408589cf105e206c18a8f0706fe488c4d38097243e278204bc3312495024e04289dc811b1bf404b408983e6188c83e4085810a024c04480cd02a2023419d88f0811b0ee4046408984ba0214046817f0112024c04083b9035e1cd445d81bb085a48645278dcb0c3221cc42692b1034106ee45d867d143106be45f8479148d068623c894481270214049833b033f05540d04093812605fc26b80850e6e022404680810cfa021c11e819f250610dc50e419f89ae1cdc8e1815511cd021e33e84d70e6e042c0438495246e168402982f5033e207c40286dd0dc61a6435989b2833f470c4178a14812705fc0428737011a097404081550e32080c31b86fd065a08e446a914311cd02260bf808d010a02040cf808901261c620d0c1571101024e0dd84d70e6e05540d092832306206c93088fc8113067c0bf808d010a0d641e2808911e20c040d7919b1222024c09391830296129c527832704a2081e8b68dca835f02141e2808d01121b94478419f82fe0234042819f077602244dc88f125b20ca40a888bb08f6024c26f835906b6486490b8a4f0ca61bec20a84bb22ed022675c8088833f05fc046808504ba02041e2819f02aa236a0cfc32905d21acc26b873706b2152400d815502ae22048cd847b0342067c18b88cd0a2e10ac94182072046209c0d7916e878b02341ddc1bb067502261ac801306b6006c27483bb08ee0222101c4f124ba17620bfc25d010a05fc5258081011a14041018a3b14960f1452981bb02ae23121e2ca4b0a9e154c2ab85490a82487421b83c482ff0974046817f11f23ae419d45038e5e1a2a0bfc08504ba05fc04642038cc6292c08588f902ff215423c8202811b021412e817f0a060234525866382161402046c503021602322eec76910b1023612e8085011a05fc94d85dd010209742d784d7047a4a0c0aa823911cd08f640d83151b9608f231bd21911f916be2a785530aae15242a0921d0c6e294a281c17f011a021428185af0e6a18de39b8a468b5f05fc04685af010a140c31b8a0b148e28e450e8811133518de0bf808d0b5e48648ee847f01020d642a785490c6e438486a8619242116be042808d02fe140c12e929b0102153c2a985570a9215043318a05147248742d492190c6e16bc51f4663810a02340bf85030102198c5038a0b086e1cdc417881b062a372c90c8a0e8cc705fc042808d0a064a1c04086830e6e1454218852510360c546e5866324322952331c7370b5248e42ff866304b2099448d468382fe0974046929b0bbb3b2490c85530aae15042a78549148e48740408a4f0c6e16be30c90e68a0709740408a5314961ce421b8a3b078b20bc40d83150d16486452c417f811a021490c85af02fe09740408a0d14b21cbc3458873104620f411c8a1e82ff16bc12e929b01021cd41e2833b0bba0cb46e5861910e221cc3f38823109a140c440817f11c9140e30c87350a06054445345dd9196054447e43c58e6a153c2a082390c2601c42ee83c5141e18042d490e48bbb099439a8dcb0c3221cc42685dd140210b493445dd88661a0a2d7d2170df609740408a0b14a6295419686b1047228743b5896e89ab3ff47bf820f20f510262d48f0a811b02343da87888407054446241a1a46a239a046c08504ba020404681a1141a281c26b9219141e372c43a85312506280491a8157114d06860d082030102023426a928310363c1c92180b1010a097420481a50a03055447c440989aa4a0c40d83151b963c1c92180b1034a08f690c815511f9080e04081a1011a021412e8203244a055c4554203886248d450f8203103620bc0aa8a150216239a101c3151b9648641fb41a1811a068450c9235040508b61959276840702041bf8085117610d41018771045a1f243dd8f070812141c282896b065649dc4a2422d917609745258021003625ac065832b045a0ba44dc811f029108b692789448407054447841a184ba020404681a1010906fe2148500834310a41e48a4b06fe06840a480b10812208c4398dcb243506865258111024e26e490c899722ca293a046c08504ba023439b80938e56486a046c2031495022604683bc810b02244f8808511461dcc042833a811302143c988a2810b021412e808913e224344fc8359002615242a0801b17823ae48d18bb311c6278c2ee8093242616bc0338efc811309740409219037e068404441bf886e10ac3e741a18a2e08e44f2408993f227f435886fd244e135c0df833912bd021612e89f901021b9c451808911c62f044f880850342080e90c922683430d648cd89e3086208b440d81a1062a27f4101895e845b20bc08589ec83430d648cd89e3230609d42a4801b10363c1c4af81a106fe48d44f28829248608f41169016810b4864040825d0dce228c04488e31782153c4fc89f5242a27c426b808506b215244fe86370e0a186494d8f0f13c5022637388a304ba020404489f50f2a1ed44f847cfa5ba27923cac9f525ba279428b83592336278c4fc921913fa489c358879484071bf435886230e2d02262a7802104061b9c451825d13f2137c04487cf13561fac089895f13f226ac35986430102153c2a4801b0342))))) (q (q (q (ReplayFast.packedGroup 6 0xe41de83f9030201bc7128e071c52388c1f0828e80df11f4264803901d203b41de81810a1a0fe413a852f06e600741e08523032632bc6d6806f1d060e6470b406f803a1434109821b00de18fc20f87231b92376c31192651c790f060768e89043605f471c43738a5e0334035428f873207066b88dad13fe055414a8b8680d7064c7428e191d1e3a54018856707321f7c6b88dad0eb61d4c0aa806b000a02b20c0c0ed04ea190c29780e90cd2158c339802f238e14341fc81811c4a381c7118e1d1c56389c1cc852303822f8a0c0c181003a083c7048e391c6e0e641f185231b5906067428e411c323a3c74b8e93041e0e640e083ec8073132407680e90a1a122c936847d00720fec339857b0786312a01cc275030203b414783730072056c017876904260dee1078e3a86e71434247848b0cda19cc2ba815b06e60dec2fe80110b7d0a3e13a818101da03a400e828f0d3a0f0c1d283c08ed338a470e8211003a38aa38ec69f0c991c6601492a28e2b1c546528cc10e6a330a38bc4e50991176e2bb81db0bb51c5638a8ca70e6e331a38ac7330e7232a2382d0691ede083c7f546f5a61a26d22f0c11b0bc223fa354c2811a3915ce27285730d521bba36ec4fd17f5176625d85d9179115ce2ba85730a65024600780908bb315cc37b40c18afa03022cec31f0b031eec3e441938326176474443c19c9639040d48e188073122c25e84b525b64aec01c83c283270f8c2ce402f805e38bc0c981e10326140436e802f1c5e064c2c08e631cba394c36b806f1c9a12d425f86f51c3e0f0472c850d0afa397c1fe821907d2318236ec02f1c5e064c01b91368b03123c24584bf096a16041a386f70d590f06017803f1c5d064e0178e2f0326394c1e081df83be44d21e0ce5d005e38bc70584bd096a00fc72c83c10736456c72c8e1f00de39342868e5f07fa08649034193805e38bc16d81928307077c0c141938916124426084b500760504087406f805e38bc41286dd005e38bc25f84b51cc61c140d181c903ae076c7218e531cba1bd42af86d7007e39742c48e0b008a12f425a8e59078200b41cd85b7106620e48998751032601bc1708cf48e0b00bc0be8e2e8dbb00bc8e78e2e8d3b122c48a456d8b1e1c12280c48b0922121609c873c805f00bc38c8e650dba1a4c38b869d1ca6143c286848f091612f425f84b50e2215b43218669178e19d43398e611cb6107c72e86ef0b0e1b4c38e87151cae133c7278501225a20dc242838f072e4aec72c471da66637842158e028adb00bc38c8e650dba1a4c38b869d1ca612fc25a88150dde05e60f28278805f399436e856d0d261c5c34e8e530a1e123c25f87230e4a133c727829b0e2200bc3348279034607940bc8e5d0ef21b4c89685008e3312d429546dd8dba1c3c73146dd9cbe1b7410d8e1e8e2f393436e82151c3d1c16247848d0ae23112373c6690dcb17ac31d469d8d3a1b9473182db097e12d473286f3069a1b54675419982aa0662372ce1f0e1e397c10d86dd803a399234ec48f052e4a44727468b891e124414943758a1a122c3668374805f00bc70f4451896a144a1b3c3670ffe1142341c755015919f653f92210416416a331ca7f212118de31b82150432082c7d646378bf63c9c1048f408bf7083410b8f1688cf119c6c445d987d239fa17ec2fd17a516761f28e8289e3112c2278dae893b122c289408b89e2022c1384447893a111c2218af0893b2bb42278dac883312f420c851288cf0fdc6f041fd8bce08cc8f9878b03f908e60e8823885d70bac2338fb704163e92233c215041e40d222fcc231d95023e040808f08be119c4b584690bb1119e22f896b12be119c0ab888a88cf02041ae835b0b39117e040917b011f02042fd808f12c6102622c852c811f10242fd896f01020d64009801b076214ac5e08973220a1384301852d11aa25844b384670b520d84445808f00c63bf2204c5fb076202042fd835b06ba153c2a48639083e117c4b0849d111618dc46a80630036004c047897712de15044b985d70e4e102231bcbc10bf725ac2fd895f0102055415b88d48bf725ac2ecc88b02ae257a1b4c39b06d10eee1bf83ba8b4300a48fe409381ca024a046c7270119161691293088acf159c99a450185361a7219dc4910675133e15c85de82470f5c09144a79f32020224ecf09010112562868f00868f00dc1a340a5814a17ea23ccc4f010111de914808087d7095c1268002878b4a9c2c243bb899e0faa19dc4c118250c5e28c909a85ff134497342b185fe4a92136c71704bb2114115423d8d7e16541584239809e47ea101c101093a00f408741bb9fc23f643698fde8343144c260814a8127038c06d8f4e810b12e44334081a42e1c04042808113aa024c25d852a8127021404089d50126068446f89c50602278439592170df6052c193882110e220141ac84df0d621b7c3498f9d139e2a4c4be41a1810202145e089d4810f1fdc43886b4810302144e281a1010a2714049808102361e3c0a483270162021c4e3935124322782043c0930d9e0cec1018086835f188c199871c812f1864397871c8127024c04b808513a9024e1d88092812f024c04b808513c2271490f81a182aa237a04bc081012e0684042823d037608e40d789bd12b508f604289c484731cc44e241bb8c46256a0d7c42b0a2e12a4256852504da) (q (ReplayFast.packedGroup 6 0x22ca38ec6bb0e39176626385d882471184091462d9d9618a431693170102087a426c2dd25791db609e876c8e9713343a543b3909a0eca32ec09d0cb922ce11b920282d701740b548b189861b1486348af86520cbc55048ab937634a46968d271a72226c68a48a796361cbc58b489ba36a140a059c623016521b6365929889db0f24436447989da19d423c442586b60d74212489183e631e2446cbb303f51836353860d23c1222e1798cd090db10a442446318c6209fa2d9c6230b6647b2210c421010121966b68cc503e631ea430c331065a345242cc505181116e6199832d193508ae08d822b0291023e4ba808f004d095e2dc825704c630422dcca9b04962ab2000c5b923520002429c70302921e34428c4bb1de5213e1848c32909b0ccc1968c98835f0ccc31181af190647b2422c0570991016e02d82d49083216c0a4436d87fe0fec1b690ea80b713240c6805a90770dfc2148f07107512a65e287bb09510c8e2828322891f09941378a9884430dfc2148e1a8233046412b8263181d0466555824b1531020e185808109e61af42e786e90442343c247828d002e0464041483f96b20b745b1479f91760554440454d8a8e1532255cac506562a7a254c2af043a0c7a1a5c281102640443cf84ab09520d2a41ed32b19a115d68989088874f15d41d38acc906f35346b48d4d1a9e35342198d5c886310c45c6483389de1bba2a6c54d0c7520a6062884e8bfb1874924422b982a032401340b3816608aa1ebc3d70bf90e1e1c38640903f20a440f8de50c3632d2414ccbf1bf5207e311861919791dae19c876a84bb436c31180b304b909b630c826c90333b1413f481783e60a04829474786161b0493742d38e8e0b4c3948d98884b109404047ff9e0e47a23d9c78d03091d1e39882d39b361cdc6fe42d19b020b446e78a1514260b4c5c9815715710b4e1688dcf02aa3602168c2d117822e4c3a382d31ba21ed43d981fa8e8f2f045c982fb19ed0b4e3f08dd50e4e1ac43a382d303f51d1e3f08dd50e4e1ac45e08b930e8e0ee46d547b382a236023a3c5a9089a018c3a387b285a737a475c8dc71b5646dc04342d18762374a0c3c2d105a6061a27fd12109fe44a23f5cbcb063d1066398873714ad015e02b84bd0a2610643ac47cf8ffe0bf2211c4230fd51e5648987950f9d20469a192c319ce1ca4675480f84263bd2404c80905e60b74590480997aa0b8459147ff85620bcc1788b2687b30f6439b873119950f66662872b19850946128905b07b2083c7ed47eb818a49fc1c9c12707251f460aa88fa85fb0ac45ae82fd19d51f3e5ef8bdb0e522f823cac7370e562fd23c9cd491a861ca46a3413fa1ae4d2203ac13f00e90a3e14790b31fa60a74861478b9e363ed410c8fce851f0a3c7f0829b21a51e268e591c88ef30bac3bc819286ef182c30791e10eea00f48b883768ef30a5c14c856c8ee701142c491aa8c9b0d74326441f86b60d7420f80808c9b0d6c32680808ee314448e8916a8ad31c3c38685688c9b11a421045698c9a39b21fcc56907f11da634c8b6e87f30fe47db43758c6e0dd23adc15b02911a7637e81f306724b7c809463f807e18fa344c21920651a0e14c867da0823d1410c90788cc7030c32ac67d0cc518fe4128532842b082410a8f468bb73f14821820f1ea90dd61ba857b8af6086c55d457b9e32084479a4569a46615a22b6cf2b04163ec22b4cfa5041a3f6a2b3c2991c65158e7968fc504163eca297c205040212748d6447d806e44f21fcd23120690fb61e48316842f091c8ea8217042a3dfa042c0850a550f9e062814c87c3043403f439f89f60e7a0bcc3e702f10f0619892e886eb18dc7e0903d041e3d421b9cf5f1fa6083c829428f852e0a64800425187b2084c10d8fa483fb18441fe4193832607f484382971f8507f614e82991f6907067a482991ea5064e84a8fb7053642020bcc4ef0d7a45320a0c2f104a20d42037c689099d00e625f85f30ee900c626480390062050401e806e828303a40768141007a0dd40bc83c283031a0c3a7406f89164be2035c1b504661c62018c0e901da13240378e111cfe49b401c828f0a1a0fe41de852f030207041cd8e870062361450d8dd702aa0a545ca403181d203b470883a51c9239fc018850d07f20ef429780cd03263a2c0fe8e890c8a01aa0fec3a51c92158c01781fd1c72176c2a2800683fb026c0d4820f03f9064e066858f0bb638e40d485691d1215c42e6418181d203b4264806f1c2239fc9368039051e14341fc83bd0a5e122c0c9818106e60f041f080c504690f86286841f1d1636cc30e8cac8783158c017848b07360d847438a33074a15b47248e8b046632ea1b9c563005e03b41b9915b0006083c71c43738e723a3a0c0c18106e60d845048d7902aa0a545c643739b2e28dc0aa8295174106066dd83611bed01be2648039051e03b428683f901d20ef4297818106e638341ce8e8100de064c21e8429087e37ac521856d083d01be0748e0d073a3a04076850d07f201bc22491e5142e372420f856d1d061954742437381da03a428683f907c60e641cb8e1506e601be0378dd686e703b428683f901d211248f28a171b92107c2b68e170caa3862147c0ed0a1a0fe407483bd0a5e38947038e23073206060378dbb23ca03146d9406f818a36d201cc4c901da14bc074850d24da) (ReplayFast.packedGroup 6 0x1c9c0e38b770a5a14ac22c84bb02962dec0a4832706fe186406a80b110b109be15a80df22e62e0206fc3b101be0dbc15a858f06de09bc321894904f613aa2c7c7350e5e2ec2275cee701b63d521b7c3b106de037e2968949230611c4989831301bd0dbe15a836f076213ac8b98bae89d71cac8b98bac879f2e443958b8e86df0ad403883b10a5a14ac23884e1175e0dbc5d6439f8fc61f9478385bb11d50bbe6be87271af50ad60a883cf0c8614b42958949096a12e425d84eb02920e7c1778063129e000c0ad827b04ce3b3c77182110c9e19147578ee11dca15dc2c782b4873f25240a883cf05de018c321800304f6099c77342ef8a5612ec0a484eb09c214b422c894902a20f3c32181c71af635cc6ba839f1afa460c68b8d3b266e0bbc66f8313051a09ec1408860873f0e7c66f48eb929a101a1e7c1c70a5a14ac238845909c213ac4aa91831376044c0a88da31af2363c6cb88eb19d21acc28e83ce92ab14ac275852d08b211c40e381511b4636946bc8d8f1a8a0974653494f87e61dba1cfc2fb0c321c9c1cf425d8d6209724a6c4f9093125260e388ca824304840a443c5a47a47dc45840d3822604ac26f813101a60f12247c48f04c62c5a4a3ce21041e38c239ec3510f921f3418a88051b962a4c66c412182421cf2331c66305d5232e465801b228d232e8a388cb001600640258840873f137c3588b090d320e7a4a1c035230924fe67082fb1b0d23b64768a6492732e1467682e11a4524de56d8acf01a22b021d7c3af1b4924d69548b6691db2acc17d8ae891d7368c17d8ce88b671bf42d948ab91d623b21d7c657075d038e5758ad115662ba40fd8b1d177e2a4a06fc27b1156037c0718e9e92672ba40fd8699156522ae76e80db1e95218684080e31dd116e60a88b5a8b4f049c1a045038c462e6a239cde91d7211cc04b87c90b720d4204bcf07062a025c09381490162140a04bc8ab10c21adc8b380971ac111ce6f48eb908e6169c2dc80b106a21f2478383150a0724cc6268503197124ce6b08d530c3210cc8b443b789be0eda366c2650d9e119c48e8d4b0d9a35523b4c769169924c65af8699174924be1618312925b0c04358892d1b9621dc3e98351049632348c08cbc925b35946a882a919b924861808ddf1ab20cb46e588770fa60d441258cb0923b0cb495a491b8fa64952486d2f1175e2e945ba8b5f1722099434c85a925a20c9c194879d16d117ee0fd85fb065a372c4388877100a1f4c5499255157d17ee3588ad9048a2a821b7c1c704c60dbc1968dcb10ee1f4c1a882f524ea17ec5ad436f96de2d345b88b6b05ea1a642d486cd25a22db41938459121909b61b7826c82eb14640ba4919a53a13b2488d33f10dd203e74f880f1da12436928814a920b2ba46bd84411b0d23fe74d8ea504223a7247ed20b195123ae4758211041e3dea476d0771e86086c7d748eb9ff2084c79445cd8ae217342c791030dcd15e62bc87750635239e6be87291af50da60168368898712dc26191b091cb10bc2228d8c91b736d46dd8dd7085237aa419c8db10661ccc980483395ca1cd4589443f8d7a20ca081c103051910866d4843e86b70d6c1ae842091bf237c97f8ae50e5e2c52466c8cd08ce1cac3988dd89197005486f45af919616bc3958737162916be58d873116250c8601b83208b3f48742d789f4816f02dc2cf48dfa5fe2c4246dcae7162e1cdc58848cf87b2233c23c45798af24d12467c96912ba1cdc4b845c58b8a1c5476588cf0e721cbc662444d889a236c39a873917e5236e5f8873717ed0e1e1c388db0e721cbc5fa48db97e21cc45fc48d586723682190cf21064123463919305176d0136026882a80db011403648cf99561cb465248cd9b12360c3948d8691972ba4575872915c911365ee8bdb0e662f7a1c3cbdd17b61cb45f0427189de300c1388386888f113422348c5801614ec0ce48b385621f3c17b8b82911713cc187471789161c5a350c099019e222a0bbc6a102ed0f661ec920c9163036416a48afa44e293c4f8872b149520fe360830e8a1f12fc287872281af218c790406d805201b205bc4b70ddd010e02180d7016d07560ea819c8fb704e48494443888613c622284f081bb03741f187da888720fc2218af291230e5c1f185610fb5222e2ae83e915c520fe57e844915d91fce93a911c8efb11a43be42e7907e0b9c44545b18fe616c221fd1e51b6610fc6e4484b887e2bea3f4c70125151f1e3f4861b0f8d1fa66f7861d198901965328b7700ca2c8a354c6a91a851f9e6b58891198519367e28f550c9a176a3e3c619196d1dae670836119bd0fb630083ec8dc735146bc8d851b1e329c37e876a80c3018453c806715b90186031806117b1195e32b861b0c32328232bcd8f0c46329a27fc43309ba1adc27f45b3867216ca27fc61906fe13fa136c46111620e1206ac5a909b61134358826d010e0dfc32b87e701aa0e8a326c7e90c4b086c85142e98d660ba437144a78102031432684a68b1b092c1328aa8895722bc25541918bce01142c6823303221f1c312466186520cbc64c45d7992a07cc68844a9801a19821d5c4a910ad04560c58114856b0eac2eb4115822a0ad2366c4330caf16a432b46b585d21d24953466187aa1b3232bc6190cc2212c78383150d6917ee32b8b428af715ec10c85fa86d315841b446498c92))) (q (q (ReplayFast.packedGroup 6 0x13c41e78dbb0882375a0ded0291d9a06f47cf411d8b864bda03cc079023911262778448834f069c75f446589a61262048c017012109c62f98270810713cc31686bd262e44ac04186ee84430aac250822088c30c2c89d44598872363a224c6bf22bd111e23083be8863111c21b8430888f2e6c2248b88885b173c9644421905212f43ee440997061ca45c243fd9ed61b5c7c1427d885a09f21ccc72712390d6e0d188b281bb0e6406e42458e5e0912092c35b02490566396815887ef4b1495443efa62624d21f6c42111b50f3e066844682ef1aec0bb43cb8e061c72041c5bd01050db691c836c87773b1429743b9854a21321dbc1b50ee50ebe0da871886f321ac2b6400d840a063c00642ad855a0902100c70f0c16181c09f400d840207fc1fe853d001a12741bc43a3887a2b721cfc1f30656092c30d8c4d10e624046008242872707cc12582ee872308540c7836f842e47543128f54842b176c10a856286073d1c10d8fb285df188c53a91ec8597313430d81f3049e0ce4439890104860ad605882a987260522137c303177508b627e84fb0459098e2fb881884bb139437742578fba1d5a112d27f098a20a20e3d155167506fe6cf8153170505d669082811a8d04b60ff8ec52235038e189893504a10216189931304a1018e03180850fc1037e0f186f681ab199c2fb837480c70ec4031409782da3f12031c08501aa025c0318eb90f6a37a45d980e308ce37f406f8dc481c7038c6cc872f1bf1038e0718eb9025a1cbc17783bb1b2104b675c8df11b820aac3118cc681c7361c3978ddc80c7021403180d5012e2bfc57488a710aa2bd444688a722fe14b4295880308ca12ec78381bf1609037e70283bb1be9025e04280d51782037c75c87b51bd22ecc296842700e2025c2338dfd1bea37141f68e04812f3ae409680971b3236e46fc8de71136359a04bceb9025a05d430080e322fe0c5c40183c9012e3642071ceb91af61fcc07141759be237046b785b3198d04b65cb8d8719f6377417980e384ca11ca06fc08500c603545e08aff163629c456d893700e214ac09384e109d22454555875b03f64a5c57a40d597820214296852b084e12ec27084e90296052419380b101aa1ed46f4833d01da4c9c03880df08ce04b4071873505de366c1dd8d9281c737ec0718bae825b18f409683af0c7a04b440f8bc1121a038c132825b22b61932071cd0d1be6370c48c83b681bf1ac406f872b0e4e1b8a06fc63d025a195c40f80df0a32357c071412da14a3e04105907c81c71ac4071925f04ca33bc3708c8681c724b45ad40dfa5e604b4366892124e5035629584bb029202c40a5832709d2021427084cb0a5a2f0403181fb01aa119c5398aeb15862bdc97883b71006202c78387d309da095c583835122f61cd406f40d583f6035439587271566299456f8add15ce0edc232880310762b8206ac0d511da038a06ac6b103f605d40e38a5f01aa299a0e3c1fb0a321ac45848ab1156a24446e54175956e2b4c979866a80c72f045d981c7044a2e0c1dc8d7b00c6033404289051b0e36642698361000602a48bf8175100e36443f883ef0c0245ec6d14225838e08941dc8b7716fa02145bc844109a20d845a780030d3202a459883cb16f618048bd8b80844b2ecc26f81c7010a09746c48d9b19da0bec1db880722260ee46be806308820d8484e822484bb071c13180850e4e09bc1dc82a9056a35046cb917b1b16097465142b5810a071c131872704de0ee4154844100c6000c05486b10a3e137c1b08175056a0bec1db8699100e0e44889909c856b338c8bd8ce885531ac466f8d751a7635e41db8803062a45ec6b990db193909be69e8d8510aa35c42968c9f08ca09746bf4263838e02141378bb30552366c29584e904c635f2154c003019a1ac41dc852b119612ec0a4815b055235046ba80631db607cc65142a9a302337c131c0030152098a137c08508ce34f4358852b097613840a582d1064e2c74438880519c224fc039426380c60d8475387091ed9071e04281c702a22cfc5cb8b730a5a14ac25d84e109d224540a48ba3171e02c40ad836104c6163c5d68465173a0dfc9a092ae84c7419c0f98b48838f02140a88071038e1cd43958baf07ee215405483cf09b611045d9917b12622e941658b31173d071e0e383f7015214b42958427099613842748931174a24341658b3108ca2e7a0e3c2630a5612ec5d983b91716052c0a48915064e056c09681c705ea1fcc5a68b5706c24a545a141c78d620d443e487cd062a20146e587690dbd04b6979873d05a1035617a82a8810b2f0404240878d82047c18582d4810b468c1d880d504de29940e38add09ba2ba420488ed15c214741bf8087176607ec499917315ce10cc2d480850c2a0e7c1d1812d07221acc8c18ac6810f071c56e8aeb0d6245cc57380870e4e46da137c3b101aa09bc538807114be0bd40e38a670a5a14ac23884bb09c2052c53781fb064e1cd42d492ca84df09bc296852b230611c425a84bb0292253c03893130626056c13d865484df0354296852b08e212d425d814901be253c0ad827b00e2099412d8735114d096e82190a304263d5206fc52b09c22c6458b872b060217ec54b40d5876203540e382b501be2ddc5c1826f0b52190c8c18b4504b6180c49a831304f6423a06ac26f01be0ad45c18b850d62) (ReplayFast.packedGroup 6 0xc5409841418dfa2742098c9b51042292437a88ef02a222dc093814912d249fc05881af144d020616e80811369034e19689d080f7018c526807b02ce058c06980e386ea000a069c9ef1326059c0b1801102d22744386870f065a000c10a84030f121cac39782811492290c4da86f5058a1dfc8b8860c80f7018c03d899313de26d404081670022198c001408185ea0bcc524930d11dd01ee03d806313de0b74031816702c605a400189d1050212ca03dc0631325016e1028ec524d607fa013c01b00c6341a012c025157e006c6838ce9178216e2012c01b083a341a010c70109161a9c92b8d350bda128a00dcce900a605545ad401380360084009810b004e020490c89c511c626044fe80d11356049c93f807a8037008400d89f080430094010801b13a90086010805b0602137c012802701020d740a89219242e1bec00d88bb149e458c211832d140e0e34523405b804a004c0858bb311e10096009810b033e486425340218026016c0108bb314950086009805b021623e40aa89f880372ecc009c01b004a008400992090006485c013835d0aa612342a0876f0e1643b414992f500a642ec975829b0885009e013808122f6486402d88ae804f153c2a985570a92150401380632439009e0138a47010237a45e088bf11ea05444fa402780b61484013405b80b6034c2a78549243218e202dc0e300b6107c076842481c7016c1ac80d30026153c01280210a82006c0018613226e48241ba40d380b611dc253407b82a6228a02dc71b00b6238c44083b102ae23c202dc3b10e36016c3cf88a280b705443d240278a9e154c2ab85490a82167a00ec109034a056c00190bb101a1c42007c11b0f1e0c2c986810502124a44115805b05a9000e00e800f004e04c403d800301a6055c3c781a502362a6c19f8a89150e0a040718a9909e61af411740e3801e000c0ab807b004e2a6c069878f15060cfc5438a89064e04c400e84d7030e02ce16e82810d320bfc1d586b480f702cc098800f003a01ec8c1800302aa2cb416e80e3062644c473b8b2e81c701ec380813123060074059800f000605545968b2f05024c7428983c71d9617dc1a180af16520cbc16e913120a642cc810830f046208747c6857506a2031413a87c9166e1ffc59e40b38262003c00e800301660414084810b01c614540d2807b230617840628701123e152c2a8892305ba10341a5894b0d2613cc35e8ecb0e221bbc332863a8263000c0cc800e8167009c90c8950804f009c001407189ae477a013c00f02aa055c38980b3030e1c4c0388027026201ec54c41318006055c0074027804e000c00784cd0e2600746e5815710e2201402e807b1509034e001800f02aa055c52d40278006003c0138157151101c6001800f02aa055c038892512462cbc14a8a8880e3000c007815702aa1c4c03880b380f6296a038c7130f1e01c4152834080e3000c0078157034a02c4001832d0dfa124c389800f003a01ec4428883150e16ac5418109020a012c1158273152205643119143152e261c5478461084e12a202ec6b11c1d009e389807a801f01c40598a95001e460c03d400f81662a5403d80d301662a54013800f02822cec60d8c2b05c20d0c02e8941128a00740b98ecb263a02bc146803b006a00f42f99021079642cc7e98ef1216a06240c5830f0ef604a41cd90bc81a730ac60d82811871009e0598a9500f625040598a9506862514069833d004e12440a4817324fe319c058807f064e050459d8c1b18560b8402e801d0d7a000c61c81c702621f241a88247179a1744846933c82630a041708bc50f763c1c1a282af063e12b41198130838f306c140817302822cec170801d18ee4a8430e83510f922f143dd8f07068a12b4098c40f0a0e0c8a069c94501662a544a0807f064e050459d8c1b18560b8400e814701a631dc0b98c390206000c12c828106a21f245e287bb068a0abc18f86b9031219747c640d3928212ec02e814101a618b46d340d3816601ec54a405d98f2050459d80b3152a25044a2801d06860fac02e8c1b05f604c419e902500f6038c8c1869901a630aa098c1411676306c17d894501662a544a083eb006a01fc193805d09be044409381311856071c3b243eb81662a541a18141167625044a2801d18360fac19e902500f6038c8c18699000630ac61c85dd09ed0fae0938c2b02822cec60d801d07d6038c17f8857178a30e40018661230d0fae0938c2b128225140598a9502822cec17d8343003a0434812807f017a0c9c078824700060d443e481c7978a461c61c414181662a544a08945052902ce60d80b3019a05048aa8b3b02e60fac08d81a5230630ac0018c39003a0b7414083510f9a20140e38c790d7a13cc00e822fa63a1c0442241c7803a0bfc0c3c10b01c505060018c39065230ac8c180b3816603348aa865b167502ce63d80031872061c60d810502120cb437e8941128a0074115817318ce47b4439887710461f4c0598141261e31520c3c0cd038d038e071807118dd038e00180e302aa2ce2071c0030e0e24f449d8294810b0214071405b80b645140c3416b82d63bfc11780f48997151443683dc832f065c947400d9d8a0032250c0a108e708142fc851288874004874821b1f050d661ac858301010f3e1e7844315e2212c58844718a062d1a233c515161109be26f826e879f)) (q (ReplayFast.packedGroup 6 0x25fc00c88e1003a270c367816302d2054c44f8003003e0c4c147401f802225fc2a8816702c6152c0b48131024e007c4fd927f12ba279c32081f30c46413c14d8fae803b00444e18693003a007e008897f0032238417d807b09ae04c44fd86b11892215c18a901312b90076008897f0032238417d86cf02d2007c4d44019802225fc03d8019021627ac3c78327138600744fd8023963a071c437401d821627ac8c1840d13510066008807b0d9e25fc2aa81670a8605a439489fb2306270c08589a912ba000c4f586ad050207cc34c9050802300440aa807a8023017c008819f003a00648c180230006059c0b4807302da01d498888d3102e236203ac16702d2240c40b890680e7058c0b48fd323b20a040f9807480471c4c0b18165031623744ac9311000624240c4816d1f3d0066008801901a6237200cc01100f6000c069816b11f6017c00e855102ce152c21188e911a619040444011833e007400889db11ee02cc00c8a5700061bf40d280b100be007403d81571182108c516839312e100664ed816702d2460c0018971102e26fa008c19f003a01ec26b80110e26000c00c88dd03161e3c0858959064e273412586990d690066008819f05ea00740b491830032236400fc3131ced0066008805f2306000c0cf801d00f615540b381630a8605a408586ad051e0c440ab801905020dca00cc0751362224c125869904ea429a008c19f00f6007410e82f500be15540b381630046004400f81650a860064059807311f6042c3568a3d0d32055c463808f0006092c0f992d1201641047d882750356245a039c0b3033e0bd400e86b102e6372c438880500e6000c1258198843b0bd446e89df0216273434c9194840f049c93f419991a6042c4b240b3864e0ca4195832d00ea1e3c47d40758262255a02fc0b300be01ec03a81550cb6237203ac0b300be25ec00e807b0aaa150c0aa88dd02164c3403a40b380f60664059805f003a01ec103821d02aa23cc00192b311b2049c1cf88d2843b081c10e80d314a1087608d865b261a000c1cf8970840f295c0aa88fb01a74c3432d40b380be01ec05987d105ea05544798399000502ce02f86cf003a15542a1810b00eb1ab40b18169051e000c32d830704f20e4202fc07b033202cc03a805f01a505ae0ab887c81a704c4069810b043a01ea069c01d0aaa042c18983b8816701d403d81550216237203ac0d300ea1c4c00e807b12f62734206818a80eb01ec06984d7003a01d40138a37026226ec19480b312d901d603d819905ea0074098822b040e26c4140816b12ca000c03a835084570ca41958956840f0bd403d801d02d60d443e581c78b7649e20b5c2650005034e02f801d133a29444ed8131137e0b74194828112e2000c92a807583e6167202fc07b0aa2152c765863b00be055c0aa8897056e237202fc075003a0084765854b0aa218ec0b381630022000c12581f3208609ec13c805f08ba4684181907a80eb3b2c2a585510c7601ec0ab8155110e0adc469401d869e01ec39b87310e72058c0b2854b02d200744ba897112a625b435e8ecb262e2564001813112ae0b74140815511a606949888b03120605b47e38e3300ea3ed200ec07b0e6e1cc439c80d3003a25ec4eb818b13b60b7435e8ecb262e000c0e3897b00f6058c0b2854b034a24ac5818909031205b47ca8f911c5a01d603a866d0cde148c0b5401d80f606640698131003a01ec39b873902ce007c14089bf13761af498b8701000607cc0178bc3040e4c4410ec15511b1081e0b3802f0006058c0b2854b120e0bc40b68fa51f423e3c18786e904ee01d47d58187836a3ab2069c01d00f61cc420c89a113be0a044e0930d0fa1007603d873102ce058c0b28169003a10644d089df0656000c0f990471f460d040b681270d82034c48b401d830e01ec39887370e7200744eb818b13b606244849311038f055446e401d80f6067c39b873902ce05a400181f320660074528827b04f203e40aa88f2803b01ec001816702c605a47d1816d206604c439b801d137e241c765931704ea19bc4d688930872412200ec16702d240cc03d870102620b748228523209219bc33a8ecb003a0c4a0cfc07b0333014c0aa88d68317277c09889a4830f05a40b28167200a01ec39c808113ae01ec0b3816902ca40140b18f93201e148c80d8675203e0844001408183e6000a03dc06300f602044da81318d9205940b4833f024e0b62040c00300c6264c4e88281054a04c40c3808102c605a40cc818b121e0c4412a419980c6264c4e8828102d2059c0b187888317091c4e8832905022924040816702d225a40f99045063e07943df87bd20961e8c3e583510da6204a098c06313a2264c0c3808102ce05a40c588ef0dea0a040018199121e0c3409890448333059c0b1816902da04c47d1418b80f6061c031899302562744040816702d2000c24d8969136a092c0f98281208a40cc1878151116e09d4010877e830f018c4f7407b80c601ea0b9c72b05ea081a069c30905a901ee4f78a4d01a6264c03d82a5149a000c4e881730cb623ba0b9c2810d6e0d143d587bd063e04c60f9896880f7264c4f7807b048e29342a8816702c605942a58169136a04c4395872f1492290c00189d10d82049c4b482d503e60c24487827702da108c51386410283188c7d74131828202041a887c91e0e) (ReplayFast.packedGroup 6 0x15fc77d8089010a0c6435685470d0e1a441d0411180c60b9c67340e78006009603180e7175e0ccc5c08b71168e49cc0f9832b0222460c99389bb004a00bc16e8281063e1efc3e087bd0eee24043e582af06a2062439b8b25175a3b2c35e86150be6090c05881490976040c1e59033208a007c0eb870f217504465c08a6f02ae0cca073cb7100ef105c38980e71376049c0a480b1168e2e04398832d0dfa044493f8b9b00ee47b44398003120249cc81540e797021cc438982a50d6e459c438877701ce009a088c15714dd039e87b81110ca5006e20f8d4517820ccc20f801b01ce2b9c20f89f30529039e5e0823d0666107c6d280cd0f1e042c0ea83271b2e368c1e684cd0a2a1a6435891af04f610e40738d8f214e39bc1e882d6883f2f040ea8333083e1094528815708a5109617a8026883f2f0411e833303aa000c008810b083e1e3c193801b002210940ab844308a70a5458b44439526215c18a8f03052a2b62212cdf91aca05cc1258cbc879b36141e68da2883f055c14a8b18883b44c48a08746847b20540eac65b002b1b043b3830b023e1d1c2d58109020a45041d782d5002a08f40ea441780c60cce001800f804e36746608d6906564a8400783331bfe460c0b98e008667003c6ff8d9d254233044dd86b3065e35a40f98281063e1efc3bb87b7068a04445d3875b021610346fb827b0d3240cc9949040801f33046ce841d1c020ccc0078416883b149c24d8327082f36749508cc11376105c5d3878f034a02c46b48341003a07cc140831f0f822404121861510cd105e6ce812b0226105c6fb8d9d198235a40f98281063e1efc3bb90f70d6e0084700400f9b3a35a4093849b1c02330495081f30eb600bc0078ba705e60544588927f1bd618f4311905d207e10661848278801f1b0427987470d3e003a20bcba7082e33041978ba705e629045228d6905024c9c00192a103e600bc18f87bf0f7a1f0c3d187770f96204c8c3834506a21a4c34d86970d5e1adc35c873b1c02219c38088790c2a1c44289882d0bfe0f1c37f85e8882f0544588440d80220a52201cbe907310fae0c78ec50e210b5e3858512833306647d18fb105323e9206cc20f0351004e36080d905ad003e009800e87c3004c1f043c5802617821dcc013237d08060098200875f004c1e2426d802609b21d5c0130af10ea600988d08743004c458426b802609aa1ccc01310810e4e00988528723004c3b8413f802604fa1c6c0130ad10dde00983768703004c3ba4179802605e201cc01300710de6009845e86eb004c7364033802600ca1b5c0130df10d8e009911e817f004c05f435d8026216a1acc0131a1d0d2e00985be867f004c1b543238026409206cc01301b104a6009812880ff004c03f429580260a52181c01307010bfe0098c2285bf004c78242d98026463a15bc01322d50ace009918c8563004c76a429380261e32139c01304e5087e009821e84b3004c5db4255802643e2123c0130ab1049626a92eb04220c0a03bc471175d0166009810301fe1c3426384bb0de6018c123881500b21c9443384c10022000c88c8513016609ec13c81470b9a07bc077803500ee04941ea8234848f44c4147422f85be0be4690422b90120b7c17882f716c1087630b8d771b1a10cc6ce418d831a0b520e3c2b10f9e2f7a0dec1b91c6a39f414d8e72837306e42b38e3e83730a5c14e8e7883630a7486e8f831e22438c83f856f013603720d5c5df016506a60d48f6905363d5a0d4c297053a3d720d3d001041e3e0a0cfcf791fee083c83a41998332417c14b905083330a7414d904480d716643734043819a09d40018f1d03323e9412886730cd219d47ec8fdd1fae010c7c380e91d660e740358f950d22004c2a38fe10a460044031870f0f6606ec3f341999c6a02761028eea8087000c7d28043046e02747ee404383323f7420280428333000c04ec66904a1010e7f085231f4a027406686431fba06643398fd921fa211c3af87f90086114c22a8eb307be0e3c1cb84af1fa906661288002831706f40c581b1034d062e77b81a91fc105ae32a8169041a084c0e041698d123cda0b3c39b075d059632a8165053242847be820b20f105968428f5b041641320b1c3a90e2d05067d881319ff6084c79540f99c72144a069cfcb1fda0a647eb40b38ef21e22047c70f030902260098449043d01ee83090d104263daa03ac379233a3f0a039c03d07fd017e1078fe0803f004c0088cd2803b1af436083408033004c8ae4011802200644fb897f00f6148400e89a91386007c3c78341034a02c43c78327023613cc140855102c605942a581691d96257430a805f12164c44186823f01f20e844f9863b06c6227c294841703ce420a02fc28105be4c7c0c481391f260abc76181b90f2e1eba00fc77f002201ec4e1801d135225fc08588e100be007c4fd405f802200644fb84e502161a9c00e8da70041007e08982e10502059c0b181690d6e0cdc06882b30e5a1eac4f987a10f7a000c85d829f063e1e2410785230cea3d6200ec0111386004400c89f7261a2384360897f00f605940b48131024e0b54184890b003a054c44f401d92ba27ec2a8816702c6152c93f800313ce19040f9816d02810066008807b003a1ca44fd86cf12fe006447082fb02ce05a409889c313520c4c4ae82810102411200ec01100f6)))) (q (q (q (ReplayFast.packedGroup 6 0x131c09382a91916336c081808d004e1cd4684800310ce1c0401083cb0242144c30a85f319fe0e5407983c708220f7400f84d3084e11bc67e869319e60dfc20387f50f7a16ec1168498811b00640318ce70552322c0a4812700720d34029808d000609d412991d303360c3c41e9006811b0294029833c8073000c0468149029a018c00c8053024e044425d80390022474c0818341264e0ac408a408d800600640318ce70072108c67e80a519fe022467c805316b202c40408c8b19e6092c0468cd102220cbc1a887c91e0e0c540d78d0b19b600440f9815b02f204561899060811b00640318ce71916092c0588039084633f48c18cdb23a60ecc68586fd05dd0206269851906c213b494e84968073000c013801900c6336c64580390596342a01cc01900c6339c66d8c8b06564c9c8e9826500a6460c668811124aa1f243e687d30f222f143dd8805063e0a2c01c861504860904058883d029212ec263904320c2075c0f28313024a019e38786ee807300640318b5919a2044c0888ce719b60cac4ca89911d96342418984df05d23b7c3598e511caa41742d285a30ec6045430e838280330064122806319ae33ac26b8053169e0ad401c8ced1022019c01384230112338c670827d08564b92033c6b100a62d3c26b8011040e33841128ce3011a10dc30c887110e621d440288230a6209bc4178525179e339427c833f2492337a01cc24500a6006466b800319d6460c1fb8313190a094c0f98039004e1ccc8304039848a014c5a782b5014a02248308ce50a46415c23d876b122a415200cc00305ce0c04122801100a62d3c26c8039004e006466f806719c2081c67687011d96094c0108325190a1a9434f81f305fe00bc28983950be9019e122801919be13bc01c802700a6000c173830100224c0c112846f01020e543968ced0d7a3b2c12983250a9a3214387836d03e601cc2cb802f04d5006601c8027048a014c5a784d900060b9c180851b00ce33841128ce306fe006467687010a4e3b2c24d825300420c9c30a8c85199a33940f98113091200bc28983c724921fd43fb87fd0f7a1d843cd82d7055a0c7a00cc245044a338c0298b4f00221bf4396808109fe00640938ccc80cf009c0298b4f09b2019c67180c524fe130426281272216107c67682078e5a081a033c517004e0f247608ced1d96008430a82ab19c900e61228053169e136400182e706020294211808919ca338c670842b0072337c3b5933f0fca49c40338bcf04ea088201cc42319c600440bc85cf08f633b401c8c85264e0aa40f98623005e41ac0748270807311ec2e78011085a19fc387860b007245c2110c3c9062e17fc11042e7848a0b9a180ccd7048b004419482450646020439c802706021c04765862d262e161438886290402467c1464301a3060ca2122c053048a0c0419480110d7a0dac010832980a60ca439883a0867b0484078432980a60914008806302aa2d74040933907c2169c00c432380a60914180c15516b909160ab824506021cdc3678053064605545a68b5f23060c4c5a18003264e1bc2191c053073109160aa80530d620c0452f871305522d0c062824516aa009c4de808916a50c0639b86cf00220c0402983ef024e055c52f83432306052c0a4927f067a2d345af832701620edc1918b5685cf014c5a782b582aa0b9a153c4c7003a052a040c053054e02045a741c589821d5a040c329054e014c1e68ce519ae0204044842319c2338c941842b0792206c783827d19da460c15a8149016213b40e284ef19bd0ad600884bb02060ac213ec6fd25563212040ccd7004e0204676820719c2089467182b502b1081e37e91c110360c5413e916719c6081c6664081804e335c642808119be0c9434983b519c2000c993870f03e6180483d43b5a12e16ec40e882f086e338c3808420864b460c0298325061e175421f432589de44aa040d183199a321419a85150f52206c3dd8f07076a338c2fe85070a0a020419243b5a4fe13144148e7119c10ca615382e782a62aca153c15505ce014c1e68b5707a614540298b4d16960a9c5af82a90dfa03141e08b55085610dc1da42a780a62d0c1a18b4d16960ca41ea802700064c9c76581f3005e02bc2f9900d083e2d542a684370bbe20bc8298827054e246a20fcecb0d7a004493f86350976040c10f83ff8796007a1eac0530112108c5a98b55250620742dd801102f245fc5a843d380c64ce2173c05300c60b9c0aa9338879b133426c8b5685cf014c173815516990b9e02982e7024e0524058814b064e49fc8c1805307420ede02986fd02aa2d0c5aa914302b20ed65a98089004d0e860aa8b5e8733055452f42e782aa2d5a16bc24f04ca3212159c55d0b1206d42da42af82aa039a09fc67d2142084c7a940a78ac20e6c1db40a580220f84085810d01120d0c2118019064612ec0938147027e029c28880a5000611ec31f860d07de0c4c04286750cc504fe00883e10032051c1a18323021603dc07982752126029c1ed801107c200640939131028e131c1548bb9027e0acc43340a7893a3b14053408986860044044832307aa1f12044c475011203ec30783ff076a1a0211ecfa91e46082c7de40898c1e02220c4d0671eda083c7f34089800609d40088295072a11d421183ff0f724564039850d07a608141cc835d230a05f41ca80111786) (ReplayFast.packedGroup 6 0x122c2488388814f036c0b3824f014d06ee0dd81c720021b6c7fa41c78dae1b547fb417b8a462b5c6ab84411a9d053e0a7827b038e410a0a7c27b038e2b94291903911be1c0401782e715a205ec0a78ac70fd24cdc0ec414f95a249340a78ac703b30a341409032838f092c1278ae6838709cc2798078837f032c0a641bd837a3ddc7b286d51ef106f61fe86d306bd06e6317862b043d048e091848b09c60e1443686c504da0d2c28440b78d7e02da038c72900e10176395805c8353143426540a7805a029a0b9c32d02e504c6303813083270afc8be40838e022ed431683590d7a1bbc89582b901060ad20c6c72f073d035633780d482631a9c1bb40e58c5e0392032c5d303b200fc1df406180c2019204cc09905f903961c585c1221d03662c8824681a726ec17080e6819f1f641b440599e8e08347bf405185a63652012c1dd08f9004e09384a10291000602d80010532036416d8011033202cc012813100a2004c1ba838d0d8a0fba027c4110be9009616d8199009e04c2009c19901663d8c0984001804a000401a801301d20164067924d021e029401082a8819f0b6c067405985b6000400980590132033e09d8a6a81330d6c0e3405985b60364000801301de034c02c80031fa209d40f3804f1f9a3f3c85d86d70ca20f9410283fb1bb9004e06c8fd100c602640728013019e06fc47640fd82a6367a072c2db0002004407288cb09de0b6413d40e5802209ec16f8276819f018c17980a102ae2ea2009c0d91fa2000404c80630266004c06781570fce1d6c7d140cf80060b6c0dc81a5094232a40cc80ad83e6351a04cc6d51fa5004e0098ae905f21b5c53c81e71f99004e1a68fd28003036416d800101a6004c04c40a191da0bd453840999d623f4403182db051e039409786d50a4629b488a8b1280270094000800301b20b6c079815b2176004c027402585b6000c0dc809d0165000606c8eb100060b6c0dc80a11f0a016406780010f1603c44a7818c800306e400180a101b23ac40008675013a42ea000c2db025e3e1402c80cf013200a47e8804f1f9e064c2d0874f0eaa02b41ef80fd0c020fa47e680251f921b5c0848305071e00020c9c1a304f106360c68eb105b6064c3c581c30be206a4309929304bd06a633881f1030a42c454040a18006063405081b908e506360c682db217619d4027418d85b602ca07ec3df07d20f947e483ad01a503660018297053a06e416d805901b2086c82890bf0e1a4462028c04f1ec6018c14780110402183c46686750cd219cc3868003037a014402c80a90b5e03f488c88cf0f2a06640f982f105f2351a02cc1a9056101461ad83ef0f2a065c365910f098a0632027c28f0e1a018c0de8011009e15c4028881508d6088c2f6824680a315c400883cb0bda0e0409482470de649bc2ca928f0455013e0c2828f00c6016440a40138ce60a3c858834d00c63d8c33a8d9f0a46034a005c6c109e6047c008800b009e014400983af06760b2216bc85d09cd0b460c2888b0ddd0b2e1688de3085236da15ac30f0ba20c4a158cf1b05323caa157c13d06310ab62008ff70c863afc014839d055a3f9c93e91bb10b90ab61f18366852307ec56e836115bd0a2e84991e3105509f678c8fa101363eec7df8f1901c22242138cad115d60ce4551405580aa1fba135c00f04d64c72137c00f0d1609ba033c4b500cd09be73d826b9c820a6c74c40bf88fe02fc07842458d1606f2121c155086109061398ad506c508b63469290844b1ce415742219ee60a6c7ac40f98a2603e473a829b1d19081e9078445074506be0d5845915cd06ae0d58d8d08762b920d5c44f086e2b820cdc1151f56086c79f41158422084c7924111a0b2432c1098f64811b1c040bd805926521c3c349800307760234189878f081a0c9c001827b0222045439b84d702ae163482186b5158a07cc54f411580c60ccc950873504b5044613d8063091e04440ab91cd0fce40ca088c27b15b620cc9408aaa818f0444567408d8776003c031808d081a09ec06382dd05ea2bbc088c1571a65031e41283f8811b0eec412808480b3460c04687010e22000c008878f023610340d2875b04f6015c08a872100b2181418880c70446044409e84c8822314048ad81ec818f17ac0d2863b018e044208ac701034a004428788670a2617b436186c7014609541ee8111961609ca046d1830e021c44001800f00220c4c1f580590a1e219c28985ed0972131c36186c704b20954355857d072a05240d583dd018a09ea02cc0590522177c2a3808c80b3456c235800f037a016428981490356181420d827b04f21b9c074822303dd040e829829b20fd023612b83f081030c1c13b4053904a049201cd0311f3e0a6c810401997d62f9c1558be2801f018c00c8ce700a62d6400781511579009e2098678801f018c00c8ce700720d3c1a4808d016203146458cfd004e342c39786230006003c66d91d30112090c67c879912020f243fd8873081e12b486d40278032018c04680c519fa02f40588ce700720d241a7805316b2009c04480a519f233fc0408cf300c60064008800304a61c040bc91d3005e496a013c01900c633f464580b119ce009c39a861d1a12000c1298701176a3b2c8e98147005e090c28987570f320f1c22487fb19e610cc205408d8072018c00c8ce700a62d640a484bb0982)) (q (ReplayFast.packedGroup 6 0x11041038dbd0e5636fa06fc5870872112c2d8862681a3034417882f505ba2f5a068c22f17be0b8c5ea40cb801a018c6cf860f1b0e02a42228f2281933eac08a8ff081573fdc7cf81b51d7d0286272810b0dde20fc0c2409d97de112c977400d801a2baa048c01107020c2c16840878122021c0cd8213030e3e3a04bcfff20fa083c7c040919f363fc40da8eba810f3c9478a81b511fd01de7d482131e4501c612881110caa01c48e7880e80e301c4048865504a201dc0438213200e0724113853b0d221a847c540879e5e072411388c5227901de0388091005a0d4c2ae825102ba162402285ad010e164c15280971e7217940fa800f224e01dc7ab409780e202440da839b00ba0acc327807a812309440488213007e4152048c251007e3d82043c78710021e043ec839b0452180415940718caa094482d8f67239e203c0388825219d01de14182850e8101c601f90c50ac205f41cd800f06a6057c0d181c9204e162402e85b70d321a541b487d7226614e40fb87d480bb0e6c41a88390fb21d4411480a900d9011e0f380de804707841a386f6802b299400a8a7100c629b439b800d14e6000c52e8a5f0142298c8c181f30626094c8304015802a297c43e800d0006298c5328a730936094c38086bd14c244c452e8281049607cc819802f04f621a43168bc2802b21f4006839514e6004e272808300410036009800d004600545308155158d008e011800f05020cdc005916710de1ef418f800303e60344009934d14b9008e0118a63002b4d34009c00d00262b4400a815514c5005600a801315a20034007800b15b6135c17a8003008e298c085878f03f60c9c550805d04961d22023c013004700340aa8ad08027002c0118047002607ec0068155002a000c09386c102921d6c431839514ba032c0f9818d005e01dc8a98a671ce20a84534401380161b04272848b0022000c1b5863f002609ec10a404780461b0437e801100c6002c093804706d61c5c086810702962b9c1be814907720c9c0d58aa3016209845704047801a002c0fd804703f6049c00186c100c6218c1ca8149019607fc55181f3029e00bc8a98add1ce20a8456f404780061bf40068011001616ac3c781a503e20c9c058815b00962a8c570827303e6450c3118987014600bc56f842708ad008e02381fb001a003c005807115d21ac42338a650f1e0c9c0114071801a011c0fd84cd001e01c4931805c80e300340aa832d0dfa00440058a710006047c0d280b1155604640f982ef160a30540648272808f0034085804715d205545384047808e23b400186b1001a135c093848b0dfa0044031800b02960524193809d154602c458e841503e61a744388873029e13f42838805104601c46248693010e166c09185c915bd021e213848b15ba232c10391eb073a0e5c56f8ae11da60dc41c887dc808f0034007815502e6000c1258a5c801b018c007800315ca2b5c0238b13001a105c9598acb024e0634553404780c62b9456b8003001e05cc1258aa6801b018c001800d15ca2b5c196800b0e262a9c1f5824b03e6418c8218341109e09da006c06300162b5c57280030022003c55381f3001a0c0c53682f301a22b2c09383090eb64182006c06315ca2a9c125800f14fa1e0c13b809680171c4c0ac80630b5e237c0058731116a22dc0068acb0662003c001919705ba2b5c03081fb008e196c53640478dfa1adc26981130dba011a006c71300c616bc005873111be003c001800d14da0bcc043884f0612118c387812d104a0942043c00f14fa05b453e812715ae2a9c3ad827702fa475a006c6c11256093c0d2400b8e26018c46f85af001a13cc05587470ece0c2c23084630b5616f48a08bed0122021c005819c81571c4c32d800d80c6227c38988df0b5e0034030c1310d4e13943888bbd056e0a9c2b9400d94ca2acc44f871300c6237c2d781fb00c20034619818514f2171c2de82f7056e071c388400d80c2299455981fb00c62b9428a84d90e26237c2d786930e16119440187bb1e0e000c56886fd0a4607e456386c106362b4455181f3024e1d6c53288cb001a0a444949055025e3b4a006cadd15a2049c0a48aa304e20034058927703e600bc28387dd10922b82030ca65156607ec0318ae50a2a136438985af00c21a4c232880b0f4e0b6c001901105462b44140816d158e0c2453c406180c61c4c2d788df03f6299455982db038e2b9428a84d9113a227c0ac871100062b4437d8047158e1b04184917100c22b743a58adf072a218c1c9845b0195011e244851f0d6e0cdc140811319aa0d145fd869b0d2e1eac3d88777028605143d087bd01561d0c438829f063e44e438f816f0bce011c2c58740838f2994572889f0bfe182c30786070e1a2b7c1c0917115ba081c18b874b078e0184228935e82b322840ec88ad038e21ec0ac82050e721cdc45e88c30d7a3b2c2c2817906d6185445488a5055607ea102c1591142460c001800f112a2224255889905020b740f9824b063e16041a841599142071c10288c91142071c08581fb111e14540ac8d5f118505660e381a5016223240ec88ad021607ec0ac88bd0f1e0c9c450873110f60d541ab8303049e225435b8c090c462222127c5ab08c248020ecc8a110f6093c43f811b03b1093e0aa81c6840b055443f41f1824e07665858c1504e5071e03188b882cf) (ReplayFast.packedGroup 6 0x854099870f0207016c7d9800f020641fc080829d20c2121429a819304b904ce02d811520f600dc0018215023319cc0f38278822b00dc02d85ff01b304940014037a39e00dc00180c38186016206bc0d701b2016602d805904b5036606b805b22b6085206bc0630b5e035c06c80fd82a2055c5d58ba881b3018c06b85af001e057406c80f585f603f206cc06301ae05742d780fd00c6035c001879302ba16bc0a98da10d621bf407a867b0c2a0364093814907b2050c058824d03e609a207ac0630f261c3c1ec805b049a07cc8cc40d980b60c4c32a40d781b2035c3c78341060e05f206cc1a50006016c00880e3023a183c3b781050212028c1dc87ec81af035c412803f0236018c0d2817d22b6302c3408711237a0c74288848103fa44da06bc05b034a038c307870f0e1a0564289924501461fb4209867e81a30a046a240cfa4a64cec39240bb821e121401e817e8123024404186e9024e1b04387870b0f061d6c071827701120aa401880ed097a491433c40b98106000c387878306de049499382768123020c09387830e1e09e405d408381221b0437781270022006c0a581df072a0ae400181ff07960a4c13c80e3023a020a048c6c1024e00441b5809080d703446668bcf05da33aa033c1db0905007613c800307d60074050800f00c6033405c821d00ce3ea4836829d01ad019e00183eb00c6087403b800f00d634ec6a1801b00c6003c00183eb00ee01ac05f870d0e5a352413f82350dce153409085c3252203a403380d910623fa477c80f480d707cc2e2806b0dce15342e1929102c6036464982811f9502fe6a281f3194d02e600d834d017e08941f580d700ee1c3400e81a3001e018c199872f10ca09fc30a806b046a1b9c2a680b90b86133c0f18067106203647f480f51e463fb47cb8fe30abe033a06cc20f0441035e00790571f5241b4184829b2262412205fc34d07d6006c0078063106e090c19986590c961cbc05c830903ca44c405f81f31f56412c14d9072817f32dc2198cac8173018c0c282510b861c34372827f10ca4172050c01b04f2000c0088063003a0fac05c818501421bcc34785c30b96076c0f3868b056e1c44101929107e21f7412b827f012e02fc06b82430c2d035e0078fef0362432205fc7c7066502e613c800307d6007400d800f00c60c240eb81e303ca0d0413586ef0e0209fc21f84bb01e6144c388927f033e125489883f521720dcc0c4821d106e0e5c12182811a490286007818503b60a3a048c48b09ca02841d39014810717b4011404789ca035a011c01123620364377401b8036011c011878280f33cb406d8ebe808f006c3878023081a09dc071811b0eb5006e01180b90046020c13c800300361c443808078803710741e58109020a011c09c81350216020c2798011001e018c0c7811d0f1201d414d80910bda095412392db236215c426186bd02fe006c05f8115090e0f3c7de4091808e008c279853b0a8a164404840b9821244f2041c01109e6020c03cc7470cb5011e27987472256196a011c30d008e008c2d5823f1792209403c4023808e0c34279813301721bcc011870f01771d6c07140b98d7a0752023c011061a070c08c84f30176079c02381850d4a02e205dc011061a070c08c84f3047e17645e482b7043e0f6c99040b9897e00441c082b703a501e618684f300f207aa002c0b9000a02ea05fc01100c602fc07d416386124522026c04d12861f6c0b1853282df3b5c7a0906f20ca402402ec56100b905ae017837b1c51021e0b6808682d3218c1ca865e8243008409080f282cb003c03186a882b706bc0d58332827f04fc0b241438766329446a8d42827f05ac03881430532086409f405b82b6069402d40cf873601740368699019e1d3a016c02d0736057e02281b70b2502561d58094827700444a1813b048105762048b7e829f460c18941418282053c107821b20f1015e02b814882b309140074069805201a2053c03b03060974377813d021d016610b80a700b205642fb8f80814f00ec10c803f21b22094874800f041641ec89b913d0a7e15dc60390e521820a64868802503963c34053902e82b3085c02c8f7f0c8e178c0078825007e3e0c7b6856506a605f40d1803b226e14fc2bb8c071ef23d7c2c3816105321a147b587ad0a72077434c87d706d23a9a0a1c65502ca0704106868302d101de3828143043601da02ec39b0b1201742db414f9e8a08447be414581c6003c793817102da018c0f181cf03ca23fc7998f75008a0514066814f04f6190c3378125096222ac36781910e260f620a2c0e303c623fc0e78f33008a07947ba8589001e3c9c0b7816d00c60514006814f0faa1e143a8806902aa2a9a0a7c23304f619bc7bd400d801e00348c18012828b03b432e8f1282873c8c7b782111e7904b60aa81530025048e0d68386823b00bc4a3820904163872021c27702da010a08cc4f3061a047208ac26704ca0032089c1a720fd004e0098ae9158e018c0898ae509ae2b2408581fb12662b4428a8cd4822700540018ad105022a8c19a81f30fd6461a009c89f001a004c0fd8115001a0ec40018ad11546098c0894115801a3b2c30a889f0b0a4c5c0bc8adf15c20aac56e411383e6053a088c2a722a502ae0b680aa821b233408685ae8017002c575410d885e11144728ded0e5637ba083c5af088a))) (q (q (ReplayFast.packedGroup 6 0x3e6a000c00300b60004071870f00b6000408e82eb0af6038c002800f00c602cc03a86d5053a1c342899291045a0f1c1a680070016003440a8d9f0c1e148c6c3823d08f635ec18b80a500a1003629f85130bde006c0bb8185072a04ec07d86711086184a005c05b0002003c05991832261001e02d8001001e02cc898918300b60004071800f01664a441758075053a04743868513000a0d3400683f10bde1b5400580150ce208f404980cb01c23a6c6198006802b061406b400d80b6038c386811d00c6183c3ee83f302b608f2000c01500b600b400682510022003c0008033010a08ac2e8862d06820a9c0a584bb0ded00ce00a805b04a20034000870b005a049c8c1803304ee02641a182a90d82450407682d5074a47ec33c4033802a016c1288005069a00ca01bcbb10e622ea2019c005005a09d48c1800b002a1c4402d800d04a2003c0319141006603d40ae40338e22049c02d80110066118c0b4819703720f5c10f402d80b600541288279005a460c093800500b6018c40a82e504f60aa493f80ed069a087403b402d802a003402d8251001e034c0168037226242ea01bc005069a24e43968164805b005402d800d010a094413c800500221c04765827b0e220d0c8a0869f0d4a02bc85d82ff069a0594291807701de03b40f781490b860712006c00d0057103413d400d8236006c02d801504a200140088063034a0d340848105052a00341dc82771816027403b80d50cee22ac015870110ce143c351804b0a2500ae002805b00c61e4c1ec88fd0db607cc00bc19b20dd0006007871100021c0c94840158022005c23c860f0e1e3d8c33a8673002a001403182750b5e2334054800f037a00ac0868445020e022c002806301fa367a00bc00500c6005c40a80150e1e06142ea8bc9003b09ec0a5814924fe03b400e40178e1a1c3c00b818504f644ac7658223096e17ac28588290c75005e046870d0e1e016c008802d0c22182412c8723005200bc00b851307a21532016c08d0e1e00b2014c063000a00a438a402d87e2018c0028715002e00a60f980bf1a8e1ccc6a1401780b6003c9488198802b09e400884790cea19cc13b800f002a010c0b682f105f20bdc00b8029011e0262014c00500c6006c035811f0e1e182c30782cf119a0b5c47384a51b3210f41b08fe2802f018c6cf801b16fd00560028063011e1e52003c01100360252002c05b000a001c00a8f8300a6000a00ac05b000e03640038015002e000a00ac003002a001c02c803702f90056003800521d22094003805b01b1001e002800322b61c3c04b400580060054349800500b6003c02f829d053200e41378125051e013475f8f2d00f21c349489131025e151c152800704ee00a4079869103163e7c02280690e9a44cc2c98049033d00a633a884307e1001e00a8003005a003c02f829d053200e4796809b000a3afc349812f051e44c4137805b024a17b403c804d000e0b1c166814a800f068c75f80291f3e07bc022800700d20f7c0c04039800a00ec8ad817d22a2030c77890c1006e3d7a016c05b001e418414e82991f6645448294015802a456c0368002802b00b434980150142050c01c805b00061a4c13781250ede085400a80cd005a006c0028011001e0dcc14d8f2d0172182c098860f0ce619d41ca87ed033e42e42af82ac8173016c001821504f20286001805b042a079413a88510296052407680a0802b00b405c83090006006c002805b001e018c8988373053601e400a812d232d02e613b804c805b00b400140ab823624ba04fc14b0f1e049c189402d80b6085404f831903ca067c0e781a306260a94092870d005a00e608082bd2676052a016c05b024a1a4c1378005001e0dcc01c829b1e5a3afc03c8029005a057c7f3838f1a61027e02d81250e1a0854349826f000a00440078063021602e40828109027a17b405381890ad6027c1b9829b1e5a3ecc75f809b01ba3fbc33a8843000e0f14243409f80b608540928005001e44c494882bb060e151c04f80ab122502e602d800f020a042405c829b06e644c415c878e8173003c34c810b000a004403c83c503f5029e41892da806f036c01b407b90a2052a036d13f00b1017e02d807b1ed641848ad805e806f00fc02d80030426419c09b9075180a1f7c3a9839b03460724036900c802f001402d8edb04263c32002c037000a005c7b5800f1e5a0a7414b8f8322823d7a026c05b01d1005e09c801702060c6200bc005017204e40078103061e1b0402692671e5a07841908017014d013636081390a0200d415e918509ca0132081c05b03c6077407440b980b60d1c05c81e301d3085400140b98dd604e405c830e81bf015c26440b580224a24201404b80961d62002c0050005025e02d8112800b00dc02d81250e1e00dc02d8215000a09dc0e881e3024a03a433480970cea190c05a819f00c63d8c081820f034e179c7cf81bb1fde157c1198aab01be330a074c03700b60854002827a816b001401b805b000608540f38276800b000c002803700b6085408c8124809319cc13c4005822a026c066803700b6000c10a820f033e03a40778f891fde00140748f89019a08e47cf85890462012409981a303663f8405a875d0e7e06541528143861e006c18841338b12033432e4005812e08dc3248405108e1d7c0024115822a00dc02d907b0006) (ReplayFast.packedGroup 6 0x209402d800f25c2454409f4007801a001c0008137000a018c0088009238e1c3c13a81851029004689f8000801300040068007026e001403180090e16061440a827502f900260048000801b000438080090017456c0004007802209ec00384790002001c3808009904a1c42003c001000609dc0e4827b000e19a433a806500121c3c0334009800a016c03185af07b2183c46680a9020e3cc47b882331e79001e003800104ee075c0e491cf22a2217c32d40078002000c09b800704ee075c002806300ce16bc01f87112222233405481bd00b601c48e78009002605740978e9c80130014007806305e600da003c8250003002c003834100120004005870f001a005c003800500c60c24360812705720b040418149096a1bb400c827902450066386870f0022183c1c69245016d0036000800b0012000c00b8007000a016c008800f00c62054055870f0e1a181c307814907b20d0416282b9071a0034289849d08a212f4017811d24fa00c40f98675077a05ec07c400d81460f740d480e5055d002e004814b098217b426384bb22ea1e3c3ce8001013e0a3438783fe8013001c000805b0022038c004878f052a02041a040098002016c07180070022002c0048019083200341a082a900fe03b4039401980b6002400580e308b60004003808904ee0c24008834100c20072004c0030016000402d80e3000e004403180090832050c0f2800d06820f9c154865307c245d407684c501760fb403b400d80b609ec071400980b6002c00080e3000e0034004801903ca0c241a0870b00f5006602d80e3084609da004c05b01c6002c0008017000a003c031801b028609dc00484bb0dda13942778149029603b416080770cf2021c29182cb0c2a006200dc05b01c6002c006870b000200440f2827510a201840b4400d80b6038c0058001000e1c44006801b04ea0c243538341003b0e5443181be8037002c00080070dd200341848011068206e40d080270299002e000805b01c6005c003800500c6205418c83130006079413a83d90b5e1e7409380fd058a0ae40ae879302a607cc6cf802f0016050438580df093e13d40b4844708b6073200bc00100b6006c29a80e30002006c29a8007000a018c40a801702720c640f4908d0c0e1c343be80a5233e121200dc0010a02001c00e801b0e1e17b400f81e900430c244288652803f140409c8143003e1b048d886ef0516173c309401f806a011a00dc035000204e402d80e30036078c023401d806a000409c805b003a218c00f80e30036078c790401f800204e400e89430796121407f8863000e140401a80110c121c3c308838100463c841848652803b000428084e523c2006c38688308037000402d80e303c6002200bc05b000204e401a80b503c6018c07188cb03d21404003800500221dbc00b804b0146104c20d835d0cfe044440a4017829a05241618340801b000437580098002050c04880078006001c00080110e02003409a810b0212041409c813d019e00243878201011a005c0158001060e001402d800f00c604743c480750bda029c0b2829b0a4608f442186130ae20304243805501e1005e003800500b6003c031844d02da1c5413c80290491002600080092306050a004c00d00021c0400d8105019e016c85d80e3000e003c1838275001205d403191cd001e031c0ab9192802702b46544009801a042c08487010e22000400d805b01c60794183813504ea015c00e8efb020a00440d283b90162033c85d800500c6005c00485230e6e01dc009853709010026000800d0e021c4400d805b01c60794183813504ea015c00e8109020a00440d283b9019e42ec085800f00c6465c2eb8283050a0a044e98d5d1ac632646a781f503ee002200ec13d02720f0c236876c8013016c00087010e2200340848105002206941dc80e3003609d406790bb02c204e40858063071e10d477d807701aa120445583a9124e18842ad82730e8a010400483651d69005e02d80010e021c4400683070212041400881a5077202c4003809f064e04d4071813d003609d402b81e5021646b406790bb02c218dc0958005001e018c01780170a2618cc36c86d1078e028c390825904e622ac33c855b0afe010403e8587084e004c39b9197003a34bc64a8d11136e34ac6928489050e0a2428e8c970c3e0dfc3fb8745022e1d8200ec00f00c60a046a78d5d1ac632641bf88490a3a12243fb87fd0ec21e6c9ab4013801e0594009801d0502350469d8d3f24f24a748f5401d9a32346c68b8c97253a49e200dc05b0056038a006c007029e0002005c00500b6003c3698fab0536412a003c00300b6001c0008005023a1c0413f800d0bd61af400d8011001e018c387800b004201d44319183015e050c898846b0f12007c094829b097613bc0f68149006a232c06280eb014e08f4291827d2542087200ac513248a013c07b400d800e016c071400b8e1e09fc2f58527002218c45e38201233e4cea003c007002218b40038701256e09fa003c00104f207940038851087e0072003c001000609e40f281e304f608ec00080050a4e1c3c03783090036016c00780632176001c0cd864f01ce0ccc4dd815501a1001e00d8021072a0044293800100de0f2c35283790dd61c3c0d1870104fe1af4367805b02d62a940a3835d024200f40b78145041e3f940648ebb00ba)) (q (ReplayFast.packedGroup 2 0x4400780010012077c0038013029e035a009c0070002209400481df001e00ec008803f10a240540a4810f237a4cda008c00f000e000400481df0cf61a04012846908ea03c405e8007000243b487781670a7600543808640801f001c000800903be19ec41281a5237a43b4877853b24ae1902004c0070002) (ReplayFast.packedGroup 0 0x300c600140068001104a2054970817d00420612001c00b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29105 : (runProg 6 (evenMask 217) (s29105,get4 s29105 0) p29105).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6409 := (m.poolC false [20, 27] [40] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 27] [40] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h70 h78 h79 h87 h90 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u77 := (R u109 (R u79 (R u78 Z648 78) 79) 109)
  have u74 := (R (R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80) u110 110)
  have u94 := (R (R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80) u110 110)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u126 (R u94 (R u78 Z1555 78) 94) 126)
  have u96 := (R u126 (R u94 (R u78 Z1561 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1565 78) 94) 126)
  have u10 := (R u74 Z459 74)
  have good : Claims4 f s29105 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3694,(R Z7488 u128 128),(R u1 Z3 1)⟩,⟨(R (R (R Z1090 u86 86) u87 87) u93 93),Z4592,(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨Z1996,(R (R (R Z5421 u86 86) u87 87) u96 96),Z1996,Z1996⟩,⟨Z2750,Z5865,Z2750,Z2750⟩⟩,⟨⟨Z180,Z3976,Z7633,Z180⟩,⟨Z1255,Z4796,Z1255,Z1255⟩,⟨Z2097,(R Z5507 u86 86),Z2097,Z2097⟩,⟨(R Z2892 u128 128),Z6634,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R Z4256 u86 86),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1432,Z4882,Z1432,Z1432⟩,⟨(R u45 Z2307 45),(R Z5639 u90 90),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z6870,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R Z932 u86 86),(R (R Z4432 u90 90) u96 96),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u43 Z1792 43),(R Z5017 u96 96),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2557 113),(R Z5762 u96 96),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3500,(R (R Z7035 u70 70) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3761,(R Z7521 u128 128),(R u65 Z30 65)⟩,⟨Z1151,Z4646,Z1151,Z1151⟩,⟨(R Z2044 u111 111),(R (R Z5443 u86 86) u93 93),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2806,(R Z6054 u70 70),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z232 65),(R Z4011 u96 96),Z7683,(R u65 Z232 65)⟩,⟨(R (R Z1330 u10 10) u30 30),(R (R Z4815 u87 87) u93 93),(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨(R u74 Z2201 74),(R (R Z5544 u87 87) u96 96),(R u74 Z2201 74),(R u74 Z2201 74)⟩,⟨Z2975,(R Z6724 u70 70),Z2975,Z2975⟩⟩,⟨⟨(R u107 (R u79 Z551 79) 107),(R Z4324 u86 86),(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨(R Z1488 u30 30),Z4940,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨Z2435,(R Z5669 u96 96),Z2435,Z2435⟩,⟨Z3255,(R Z6939 u70 70),Z3255,Z3255⟩⟩,⟨⟨(R Z988 u87 87),(R Z4466 u90 90),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1859,Z5043,Z1859,Z1859⟩,⟨Z2628,(R Z5782 u96 96),Z2628,Z2628⟩,⟨Z3564,Z7411,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z88,Z3813,Z7576,Z88⟩,⟨Z1170,Z4693,Z1170,Z1170⟩,⟨Z2062,(R (R Z5464 u86 86) u96 96),Z2062,Z2062⟩,⟨(R Z2839 u87 87),(R Z6346 u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u79 Z331 79),Z4038,(R Z7729 u128 128),(R u79 Z331 79)⟩,⟨Z1391,(R Z4835 u90 90),Z1391,Z1391⟩,⟨(R u107 Z2234 107),(R Z5577 u87 87),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3035 107),Z6794,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4350 u86 86),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),(R Z4965 u86 86),(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,⟨(R u113 Z2509 113),(R (R Z5711 u93 93) u96 96),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3325,(R Z6967 u70 70),Z3325,Z3325⟩⟩,⟨⟨Z1005,Z4510,Z1005,Z1005⟩,⟨Z1887,(R Z5320 u86 86),Z1887,Z1887⟩,⟨Z2661,Z5811,Z2661,Z2661⟩,⟨Z3594,Z7430,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z158,Z3863,(R Z7596 u128 128),Z158⟩,⟨Z1214,Z4739,Z1214,Z1214⟩,⟨Z2081,(R Z5485 u86 86),Z2081,Z2081⟩,⟨Z2865,Z6438,Z2865,Z2865⟩⟩,⟨⟨(R u16 Z368 16),(R Z4082 u96 96),(R Z7841 u128 128),(R u16 Z368 16)⟩,⟨Z1416,(R Z4861 u96 96),Z1416,Z1416⟩,⟨(R u107 Z2269 107),(R (R Z5609 u90 90) u96 96),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3076,Z6824,Z3076,Z3076⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4388 u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1742,(R Z4992 u96 96),Z1742,Z1742⟩,⟨(R u49 Z2525 49),(R Z5735 u93 93),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3401,(R Z6994 u70 70),Z3401,Z3401⟩⟩,⟨⟨Z1031,(R Z4552 u93 93),Z1031,Z1031⟩,⟨Z1955,(R Z5381 u96 96),Z1955,Z1955⟩,⟨Z2680,Z5836,Z2680,Z2680⟩,⟨Z3649,(R Z7452 u128 128),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,Z7497,(R u1 Z18 1)⟩,⟨Z1096,Z4606,Z1096,Z1096⟩,⟨Z2018,(R (R Z5425 u86 86) u87 87),Z2018,Z2018⟩,⟨(R u126 Z2768 126),Z5970,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z186,(R Z3995 u87 87),(R Z7642 u128 128),Z186⟩,⟨Z1261,(R (R Z4802 u86 86) u93 93),Z1261,Z1261⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5515 u87 87) u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2928 113),Z6658,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 (R u74 Z496 74) 78),(R Z4270 u93 93),(R u78 (R u74 Z496 74) 78),(R u78 (R u74 Z496 74) 78)⟩,⟨Z1448,Z4889,Z1448,Z1448⟩,⟨(R u45 Z2311 45),(R Z5644 u90 90),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3145 109),Z6875,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z941,(R Z4442 u90 90),Z941,Z941⟩,⟨(R u107 Z1819 107),Z5022,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2579 49),(R Z5767 u96 96),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3517,(R Z7081 u128 128),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,(R Z7530 u128 128),(R u1 Z36 1)⟩,⟨Z1156,Z4656,Z1156,Z1156⟩,⟨Z2050,(R Z5447 u86 86),Z2050,Z2050⟩,⟨Z2815,(R Z6086 u70 70),Z2815,Z2815⟩⟩,⟨⟨Z263,Z4019,Z7690,Z263⟩,⟨Z1365,(R Z4822 u87 87),Z1365,Z1365⟩,⟨(R u43 Z2213 43),(R (R Z5548 u87 87) u96 96),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2986,Z6742,Z2986,Z2986⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4330 u86 86) u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1573,(R (R Z4952 u86 86) u87 87),Z1573,Z1573⟩,⟨(R (R (R Z2483 u80 80) u110 110) u111 111),Z5684,(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R (R Z2483 u80 80) u110 110) u111 111)⟩,⟨Z3270,(R Z6943 u70 70),Z3270,Z3270⟩⟩,⟨⟨Z992,(R Z4474 u96 96),Z992,Z992⟩,⟨Z1867,Z5048,Z1867,Z1867⟩,⟨Z2645,Z5789,Z2645,Z2645⟩,⟨Z3572,Z7417,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3825,Z7582,(R u1 Z100 1)⟩,⟨Z1202,Z4698,Z1202,Z1202⟩,⟨Z2066,(R (R Z5468 u86 86) u96 96),Z2066,Z2066⟩,⟨Z2846,Z6378,Z2846,Z2846⟩⟩,⟨⟨(R u79 Z344 79),Z4047,(R Z7758 u128 128),(R u79 Z344 79)⟩,⟨Z1398,Z4843,Z1398,Z1398⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z5583 u87 87),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u107 Z3044 107),Z6801,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R Z4356 u86 86),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u16 Z1635 16),(R Z4976 u87 87),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u113 Z2513 113),(R (R Z5716 u93 93) u96 96),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3337,(R Z6971 u70 70),Z3337,Z3337⟩⟩,⟨⟨Z1016,(R Z4524 u93 93),Z1016,Z1016⟩,⟨(R u45 Z1892 45),(R Z5326 u86 86),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2666,Z5818,Z2666,Z2666⟩,⟨Z3614,Z7437,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z162,Z3875,Z7619,Z162⟩,⟨Z1218,Z4743,Z1218,Z1218⟩,⟨Z2085,(R Z5490 u86 86),Z2085,Z2085⟩,⟨Z2870,Z6454,Z2870,Z2870⟩⟩,⟨⟨Z385,Z4094,(R Z7851 u128 128),Z385⟩,⟨Z1420,(R Z4865 u96 96),Z1420,Z1420⟩,⟨(R u107 Z2273 107),(R (R Z5613 u90 90) u96 96),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3093,Z6829,Z3093,Z3093⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4402 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1755,Z5001,Z1755,Z1755⟩,⟨(R u49 Z2529 49),(R Z5743 u93 93),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3434,(R Z6999 u70 70),Z3434,Z3434⟩⟩,⟨⟨Z1035,(R Z4564 u96 96),Z1035,Z1035⟩,⟨Z1962,Z5394,Z1962,Z1962⟩,⟨Z2705,Z5842,Z2705,Z2705⟩,⟨Z3656,Z7474,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3721,Z7502,(R u65 Z22 65)⟩,⟨Z1102,Z4624,Z1102,Z1102⟩,⟨Z2025,(R (R Z5430 u86 86) u87 87),Z2025,Z2025⟩,⟨(R u126 Z2777 126),Z6006,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z190,(R Z4000 u90 90),Z7648,Z190⟩,⟨(R Z1304 u90 90),(R Z4806 u86 86),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5520 u87 87) u90 90),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2942,Z6677,Z2942,Z2942⟩⟩,⟨⟨Z512,Z4296,Z512,Z512⟩,⟨(R (R Z1461 u90 90) u96 96),Z4894,(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨(R u109 Z2325 109),(R Z5658 u93 93),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u126 (R Z3205 u110 110) 126) u128 128),(R Z6883 u128 128),(R (R u126 (R Z3205 u110 110) 126) u128 128),(R (R u126 (R Z3205 u110 110) 126) u128 128)⟩⟩,⟨⟨Z959,(R Z4449 u90 90),Z959,Z959⟩,⟨Z1840,Z5028,Z1840,Z1840⟩,⟨(R u113 Z2603 113),(R Z5771 u96 96),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3536,Z7399,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3774,(R Z7566 u128 128),(R u1 Z42 1)⟩,⟨Z1160,Z4672,Z1160,Z1160⟩,⟨Z2054,(R Z5453 u86 86),Z2054,Z2054⟩,⟨Z2821,Z6302,Z2821,Z2821⟩⟩,⟨⟨Z300,Z4026,Z7695,Z300⟩,⟨Z1382,(R (R Z4827 u90 90) u93 93),Z1382,Z1382⟩,⟨(R u43 Z2224 43),(R Z5562 u87 87),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3005 43),Z6782,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z589 u10 10),(R Z4336 u86 86),(R Z589 u10 10),(R Z589 u10 10)⟩,⟨Z1579,(R (R Z4956 u86 86) u96 96),Z1579,Z1579⟩,⟨(R u49 Z2490 49),Z5698,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3274,(R Z6953 u70 70),Z3274,Z3274⟩⟩,⟨⟨Z997,Z4490,Z997,Z997⟩,⟨Z1877,Z5055,Z1877,Z1877⟩,⟨Z2649,Z5795,Z2649,Z2649⟩,⟨Z3578,Z7421,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3831,Z7586,(R u65 Z118 65)⟩,⟨Z1206,Z4710,Z1206,Z1206⟩,⟨Z2072,(R Z5473 u86 86),Z2072,Z2072⟩,⟨Z2852,Z6409,Z2852,Z2852⟩⟩,⟨⟨(R u16 Z355 16),(R Z4064 u86 86),(R Z7765 u128 128),(R u16 Z355 16)⟩,⟨Z1403,(R (R Z4849 u93 93) u96 96),Z1403,Z1403⟩,⟨(R u43 Z2245 43),(R Z5593 u90 90),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3057,Z6808,Z3057,Z3057⟩⟩,⟨⟨(R u16 Z794 16),(R Z4368 u86 86),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R Z1647 u30 30),(R Z4982 u90 90),(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨(R u113 Z2517 113),(R Z5721 u93 93),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3357,(R Z6978 u70 70),Z3357,Z3357⟩⟩,⟨⟨Z1021,(R Z4534 u93 93),Z1021,Z1021⟩,⟨(R u109 Z1918 109),(R Z5347 u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2672,Z5824,Z2672,Z2672⟩,⟨Z3618,Z7442,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z166,Z3883,Z7624,Z166⟩,⟨Z1222,Z4748,Z1222,Z1222⟩,⟨Z2089,(R Z5495 u86 86),Z2089,Z2089⟩,⟨Z2878,Z6493,Z2878,Z2878⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z4104,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1424,Z4871,Z1424,Z1424⟩,⟨(R u107 Z2277 107),(R Z5619 u90 90),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3100 u128 128),(R Z6838 u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z901,(R Z4410 u87 87),Z901,Z901⟩,⟨Z1774,(R Z5008 u93 93),Z1774,Z1774⟩,⟨(R u113 Z2549 113),(R Z5753 u96 96),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3471,(R Z7024 u70 70),Z3471,Z3471⟩⟩,⟨⟨Z1041,(R Z4572 u96 96),Z1041,Z1041⟩,⟨Z1969,Z5408,Z1969,Z1969⟩,⟨(R u113 Z2714 113),Z5847,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3675,Z7479,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,Z7512,(R u65 Z26 65)⟩,⟨Z1111,Z4632,Z1111,Z1111⟩,⟨Z2035,(R (R Z5436 u86 86) u90 90),Z2035,Z2035⟩,⟨Z2795,(R Z6026 u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u1 Z195 1),(R Z4007 u93 93),Z7673,(R u1 Z195 1)⟩,⟨Z1311,(R Z4810 u86 86),Z1311,Z1311⟩,⟨(R Z2178 u10 10),(R (R Z5537 u87 87) u93 93),(R Z2178 u10 10),(R Z2178 u10 10)⟩,⟨Z2962,(R Z6710 u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4314 u86 86) u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1465 u90 90) u96 96),Z4900,(R (R Z1465 u90 90) u96 96),(R (R Z1465 u90 90) u96 96)⟩,⟨(R u45 Z2334 45),(R Z5665 u96 96),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3234,(R Z6934 u70 70),Z3234,Z3234⟩⟩,⟨⟨(R Z983 u87 87),(R Z4454 u90 90),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1850,Z5035,Z1850,Z1850⟩,⟨(R u113 Z2614 113),(R Z5776 u96 96),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3542,Z7406,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,Z7572,(R u65 Z65 65)⟩,⟨Z1165,Z4680,Z1165,Z1165⟩,⟨Z2058,(R (R Z5459 u86 86) u93 93),Z2058,Z2058⟩,⟨(R Z2835 u87 87),Z6326,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z324 u15 15),Z4031,(R Z7722 u128 128),(R Z324 u15 15)⟩,⟨Z1387,(R Z4831 u90 90),Z1387,Z1387⟩,⟨(R u107 Z2229 107),(R Z5569 u87 87),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3019 43),Z6788,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u74 Z605 74),(R Z4344 u86 86),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1587,(R Z4960 u86 86),Z1587,Z1587⟩,⟨(R u49 Z2505 49),Z5706,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3284,(R Z6961 u70 70),Z3284,Z3284⟩⟩,⟨⟨Z1001,Z4496,Z1001,Z1001⟩,⟨Z1882,(R (R Z5316 u86 86) u93 93),Z1882,Z1882⟩,⟨Z2653,Z5804,Z2653,Z2653⟩,⟨Z3585,Z7426,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3859,Z7592,(R u65 Z128 65)⟩,⟨Z1210,Z4728,Z1210,Z1210⟩,⟨Z2077,(R Z5478 u86 86),Z2077,Z2077⟩,⟨Z2857,Z6422,Z2857,Z2857⟩⟩,⟨⟨(R u16 Z361 16),Z4074,(R Z7829 u128 128),(R u16 Z361 16)⟩,⟨Z1412,(R Z4855 u93 93),Z1412,Z1412⟩,⟨(R u43 Z2249 43),(R (R Z5600 u90 90) u93 93),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3069,Z6815,Z3069,Z3069⟩⟩,⟨⟨(R u16 (R (R Z798 u14 14) u15 15) 16),(R (R Z4378 u87 87) u93 93),(R u16 (R (R Z798 u14 14) u15 15) 16),(R u16 (R (R Z798 u14 14) u15 15) 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z4986 u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2521 113),(R Z5728 u93 93),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3378,(R Z6986 u70 70),Z3378,Z3378⟩⟩,⟨⟨Z1027,(R Z4540 u93 93),Z1027,Z1027⟩,⟨(R u109 Z1931 109),(R Z5373 u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2676,Z5829,Z2676,Z2676⟩,⟨Z3633,Z7448,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z175,Z3889,Z7628,Z175⟩,⟨(R (R (R Z1249 u86 86) u87 87) u96 96),(R Z4789 u96 96),(R (R (R Z1249 u86 86) u87 87) u96 96),(R (R (R Z1249 u86 86) u87 87) u96 96)⟩,⟨Z2093,(R Z5500 u86 86),Z2093,Z2093⟩,⟨(R Z2887 u128 128),Z6526,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z404 u80 80),Z4112,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1428,Z4877,Z1428,Z1428⟩,⟨(R u45 Z2299 45),(R Z5627 u90 90),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3104 u128 128),Z6857,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z907,(R Z4422 u90 90),Z907,Z907⟩,⟨Z1781,(R Z5013 u96 96),Z1781,Z1781⟩,⟨(R u113 Z2553 113),(R Z5757 u96 96),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3493,(R (R Z7030 u70 70) u128 128),Z3493,Z3493⟩⟩,⟨⟨Z1057,(R Z4580 u96 96),Z1057,Z1057⟩,⟨(R (R Z1991 u70 70) u110 110),Z5414,(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨(R u113 Z2725 113),Z5857,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3684,Z7483,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3707,Z7489,(R u1 Z4 1)⟩,⟨(R (R Z1091 u86 86) u87 87),Z4596,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2002,(R (R Z5422 u86 86) u87 87),Z2002,Z2002⟩,⟨(R Z2756 u62 62),Z5867,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z182,(R Z3990 u86 86),Z7637,Z182⟩,⟨Z1257,(R (R Z4799 u86 86) u87 87),Z1257,Z1257⟩,⟨Z2099,(R (R Z5509 u87 87) u90 90),Z2099,Z2099⟩,⟨Z2893,Z6638,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z446 65),(R Z4258 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1433,Z4883,Z1433,Z1433⟩,⟨(R u45 Z2308 45),(R Z5640 u90 90),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z6871,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R Z933 u90 90),(R Z4434 u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1807,(R Z5018 u96 96),Z1807,Z1807⟩,⟨(R u113 Z2558 113),(R Z5763 u96 96),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3501,(R (R Z7036 u70 70) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,Z7525,(R u65 Z31 65)⟩,⟨Z1152,Z4648,Z1152,Z1152⟩,⟨(R Z2047 u111 111),(R (R Z5444 u86 86) u96 96),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2807,(R Z6074 u70 70),Z2807,Z2807⟩⟩,⟨⟨(R u65 Z233 65),(R Z4012 u96 96),(R Z7684 u128 128),(R u65 Z233 65)⟩,⟨(R (R Z1333 u10 10) u30 30),(R (R Z4816 u87 87) u96 96),(R (R Z1333 u10 10) u30 30),(R (R Z1333 u10 10) u30 30)⟩,⟨(R Z2202 u110 110),(R (R Z5545 u87 87) u96 96),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u126 Z2978 126),(R Z6725 u70 70),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4326 u86 86) u93 93),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1489 u30 30),(R Z4942 u96 96),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u16 Z2455 16),(R Z5671 u96 96),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R (R Z3258 u111 111) u128 128),(R Z6940 u70 70),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z989,(R Z4468 u90 90),Z989,Z989⟩,⟨Z1862,Z5044,Z1862,Z1862⟩,⟨Z2633,(R Z5783 u96 96),Z2633,Z2633⟩,⟨Z3566,Z7412,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3818,(R Z7577 u128 128),(R u1 Z89 1)⟩,⟨Z1172,Z4694,Z1172,Z1172⟩,⟨Z2063,(R (R Z5465 u86 86) u96 96),Z2063,Z2063⟩,⟨Z2840,Z6350,Z2840,Z2840⟩⟩,⟨⟨Z333,Z4039,(R Z7732 u128 128),Z333⟩,⟨Z1392,(R Z4837 u90 90),Z1392,Z1392⟩,⟨(R u107 Z2238 107),(R Z5578 u87 87),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3037 107),Z6795,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u45 Z637 45),(R Z4351 u86 86),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1630,(R (R Z4966 u87 87) u90 90),Z1630,Z1630⟩,⟨(R u113 Z2510 113),(R (R Z5712 u93 93) u96 96),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3327,(R Z6968 u70 70),Z3327,Z3327⟩⟩,⟨⟨Z1006,(R (R Z4514 u93 93) u96 96),Z1006,Z1006⟩,⟨Z1888,(R Z5322 u86 86),Z1888,Z1888⟩,⟨Z2663,Z5813,Z2663,Z2663⟩,⟨Z3596,Z7432,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z159,Z3864,(R Z7611 u128 128),Z159⟩,⟨Z1215,(R Z4740 u93 93),Z1215,Z1215⟩,⟨Z2082,(R Z5487 u86 86),Z2082,Z2082⟩,⟨Z2866,Z6442,Z2866,Z2866⟩⟩,⟨⟨(R u16 Z370 16),(R Z4084 u96 96),(R Z7842 u128 128),(R u16 Z370 16)⟩,⟨Z1417,(R Z4862 u96 96),Z1417,Z1417⟩,⟨(R u107 Z2270 107),(R (R Z5610 u90 90) u96 96),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3077,Z6825,Z3077,Z3077⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4392 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1745,Z4997,Z1745,Z1745⟩,⟨(R u49 Z2526 49),(R Z5738 u93 93),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3430,(R Z6995 u70 70),Z3430,Z3430⟩⟩,⟨⟨Z1032,(R Z4556 u96 96),Z1032,Z1032⟩,⟨Z1956,Z5385,Z1956,Z1956⟩,⟨(R u49 Z2682 49),Z5838,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3652,Z7468,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,Z7499,(R u65 Z19 65)⟩,⟨Z1098,Z4608,Z1098,Z1098⟩,⟨Z2020,(R (R Z5426 u86 86) u87 87),Z2020,Z2020⟩,⟨(R u126 Z2771 126),Z5978,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z187,(R Z3996 u87 87),Z7645,Z187⟩,⟨Z1267,(R (R Z4803 u86 86) u96 96),Z1267,Z1267⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5516 u87 87) u90 90),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2930 113),Z6662,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u78 (R u74 Z498 74) 78),(R Z4274 u96 96),(R u78 (R u74 Z498 74) 78),(R u78 (R u74 Z498 74) 78)⟩,⟨Z1449,Z4890,Z1449,Z1449⟩,⟨(R u45 Z2312 45),(R Z5646 u90 90),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u126 (R u94 Z3191 94) 126),(R Z6877 u128 128),(R u126 (R u94 Z3191 94) 126),(R u126 (R u94 Z3191 94) 126)⟩⟩,⟨⟨Z953,(R Z4444 u90 90),Z953,Z953⟩,⟨(R u107 Z1827 107),Z5023,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2587 49),(R Z5768 u96 96),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3519,Z7097,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3767,Z7552,(R u1 Z38 1)⟩,⟨Z1157,Z4660,Z1157,Z1157⟩,⟨Z2051,(R Z5449 u86 86),Z2051,Z2051⟩,⟨Z2816,(R (R Z6098 u70 70) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R Z268 u14 14),Z4020,Z7691,(R Z268 u14 14)⟩,⟨Z1374,(R Z4823 u87 87),Z1374,Z1374⟩,⟨(R u43 Z2214 43),(R (R Z5550 u87 87) u96 96),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 Z2989 126),Z6779,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z565,(R (R Z4331 u86 86) u96 96),Z565,Z565⟩,⟨Z1574,(R (R Z4953 u86 86) u90 90),Z1574,Z1574⟩,⟨(R (R (R (R Z2484 u80 80) u110 110) u111 111) u128 128),Z5688,(R (R (R (R Z2484 u80 80) u110 110) u111 111) u128 128),(R (R (R (R Z2484 u80 80) u110 110) u111 111) u128 128)⟩,⟨Z3271,(R Z6944 u70 70),Z3271,Z3271⟩⟩,⟨⟨Z993,(R Z4476 u96 96),Z993,Z993⟩,⟨Z1869,Z5050,Z1869,Z1869⟩,⟨Z2646,Z5790,Z2646,Z2646⟩,⟨Z3574,Z7418,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3826,Z7583,(R u65 Z115 65)⟩,⟨Z1203,Z4700,Z1203,Z1203⟩,⟨Z2067,(R (R Z5469 u86 86) u96 96),Z2067,Z2067⟩,⟨Z2848,(R Z6398 u128 128),Z2848,Z2848⟩⟩,⟨⟨(R Z349 u87 87),Z4048,Z7759,(R Z349 u87 87)⟩,⟨Z1399,Z4844,Z1399,Z1399⟩,⟨Z2242,(R Z5585 u87 87),Z2242,Z2242⟩,⟨(R u107 Z3045 107),Z6803,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R Z4358 u86 86),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨Z1643,(R Z4979 u90 90),Z1643,Z1643⟩,⟨(R u113 Z2514 113),(R Z5717 u93 93),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3339,(R Z6972 u70 70),Z3339,Z3339⟩⟩,⟨⟨Z1017,(R Z4528 u93 93),Z1017,Z1017⟩,⟨(R u45 Z1898 45),(R (R Z5327 u87 87) u90 90),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2669,Z5819,Z2669,Z2669⟩,⟨Z3615,Z7438,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z163,Z3880,Z7620,Z163⟩,⟨Z1219,Z4745,Z1219,Z1219⟩,⟨Z2086,(R Z5491 u86 86),Z2086,Z2086⟩,⟨Z2872,Z6470,Z2872,Z2872⟩⟩,⟨⟨Z386,Z4096,Z386,Z386⟩,⟨Z1421,(R Z4867 u96 96),Z1421,Z1421⟩,⟨(R u107 Z2274 107),(R (R Z5614 u90 90) u96 96),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3094,Z6833,Z3094,Z3094⟩⟩,⟨⟨Z883,(R Z4404 u87 87),Z883,Z883⟩,⟨Z1768,(R Z5003 u93 93),Z1768,Z1768⟩,⟨(R u49 Z2530 49),(R Z5744 u93 93),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3436,(R (R Z7000 u70 70) u128 128),Z3436,Z3436⟩⟩,⟨⟨Z1036,(R Z4566 u96 96),Z1036,Z1036⟩,⟨Z1964,Z5398,Z1964,Z1964⟩,⟨(R u113 Z2708 113),Z5843,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3671,Z7475,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,Z7506,(R u65 Z23 65)⟩,⟨Z1105,Z4626,Z1105,Z1105⟩,⟨Z2026,(R (R (R Z5432 u86 86) u90 90) u93 93),Z2026,Z2026⟩,⟨(R Z2783 u86 86),Z6007,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z191,Z4002,Z7649,Z191⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z4807 u86 86),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2155,(R (R Z5522 u87 87) u96 96),Z2155,Z2155⟩,⟨Z2946,(R Z6686 u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u43 Z522 43),Z4302,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1462 u90 90) u96 96),Z4895,(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),(R Z5659 u93 93),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111)⟩,⟨Z3211,(R Z6897 u70 70),Z3211,Z3211⟩⟩,⟨⟨Z960,(R Z4450 u90 90),Z960,Z960⟩,⟨Z1841,Z5030,Z1841,Z1841⟩,⟨(R u113 Z2604 113),(R Z5773 u96 96),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3538,Z7400,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,Z7567,(R u1 Z45 1)⟩,⟨Z1161,Z4674,Z1161,Z1161⟩,⟨Z2055,(R (R (R Z5454 u86 86) u93 93) u96 96),Z2055,Z2055⟩,⟨Z2827,Z6306,Z2827,Z2827⟩⟩,⟨⟨Z310,Z4028,(R Z7696 u128 128),Z310⟩,⟨Z1383,(R (R Z4828 u90 90) u96 96),Z1383,Z1383⟩,⟨(R u43 Z2225 43),(R Z5565 u87 87),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3009 43),Z6783,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4338 u86 86),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1581,(R Z4957 u86 86),Z1581,Z1581⟩,⟨(R u49 Z2491 49),Z5699,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3281,(R Z6955 u70 70),Z3281,Z3281⟩⟩,⟨⟨Z998,Z4492,Z998,Z998⟩,⟨Z1878,(R (R Z5313 u86 86) u87 87),Z1878,Z1878⟩,⟨Z2650,Z5797,Z2650,Z2650⟩,⟨Z3579,(R Z7422 u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3847,(R Z7587 u128 128),(R u65 Z125 65)⟩,⟨Z1207,Z4712,Z1207,Z1207⟩,⟨Z2073,(R Z5474 u86 86),Z2073,Z2073⟩,⟨Z2853,Z6410,Z2853,Z2853⟩⟩,⟨⟨Z356,(R Z4066 u87 87),(R Z7768 u128 128),Z356⟩,⟨Z1404,(R Z4851 u93 93),Z1404,Z1404⟩,⟨(R u43 Z2246 43),(R Z5594 u90 90),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3063,Z6811,Z3063,Z3063⟩⟩,⟨⟨(R u16 Z795 16),(R (R Z4370 u87 87) u90 90),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z4983 u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2518 113),(R Z5722 u93 93),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3359,(R Z6980 u70 70),Z3359,Z3359⟩⟩,⟨⟨Z1022,(R Z4535 u93 93),Z1022,Z1022⟩,⟨(R u109 Z1924 109),(R Z5349 u90 90),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2673,Z5825,Z2673,Z2673⟩,⟨Z3619,(R Z7443 u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z167,Z3884,Z7625,Z167⟩,⟨Z1223,Z4750,Z1223,Z1223⟩,⟨Z2090,(R Z5496 u86 86),Z2090,Z2090⟩,⟨Z2879,Z6494,Z2879,Z2879⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4106,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1425,Z4872,Z1425,Z1425⟩,⟨(R u107 Z2278 107),(R Z5620 u90 90),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3101 u128 128),Z6842,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z904,(R Z4412 u87 87),Z904,Z904⟩,⟨Z1778,(R Z5009 u93 93),Z1778,Z1778⟩,⟨(R u113 Z2550 113),(R Z5754 u96 96),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3488,(R Z7025 u70 70),Z3488,Z3488⟩⟩,⟨⟨Z1044,(R Z4574 u96 96),Z1044,Z1044⟩,⟨Z1972,Z5409,Z1972,Z1972⟩,⟨(R u113 Z2718 113),Z5849,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3680,Z7480,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,Z7516,(R u65 Z27 65)⟩,⟨Z1114,Z4634,Z1114,Z1114⟩,⟨Z2038,(R (R Z5438 u86 86) u90 90),Z2038,Z2038⟩,⟨Z2796,(R Z6027 u128 128),Z2796,Z2796⟩⟩,⟨⟨(R u1 Z200 1),(R Z4008 u93 93),Z7676,(R u1 Z200 1)⟩,⟨Z1316,(R Z4812 u86 86),Z1316,Z1316⟩,⟨(R Z2179 u10 10),(R (R Z5539 u87 87) u93 93),(R Z2179 u10 10),(R Z2179 u10 10)⟩,⟨Z2966,(R Z6716 u70 70),Z2966,Z2966⟩⟩,⟨⟨(R u107 (R u79 Z545 79) 107),(R (R Z4316 u86 86) u87 87),(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,⟨Z1480,Z4902,Z1480,Z1480⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5666 u96 96),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3235,(R Z6935 u70 70),Z3235,Z3235⟩⟩,⟨⟨(R Z984 u87 87),(R Z4456 u90 90),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1853,Z5038,Z1853,Z1853⟩,⟨(R u113 Z2616 113),(R Z5778 u96 96),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3543,Z7407,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3800,Z7573,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1166,Z4684,Z1166,Z1166⟩,⟨Z2059,(R (R Z5460 u86 86) u93 93),Z2059,Z2059⟩,⟨(R Z2836 u87 87),Z6334,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z325 u15 15),Z4032,Z7725,(R Z325 u15 15)⟩,⟨Z1388,(R Z4832 u90 90),Z1388,Z1388⟩,⟨(R u107 Z2230 107),(R Z5572 u87 87),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3028 107),Z6789,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u74 Z606 74),(R Z4346 u86 86),(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1590,(R Z4961 u86 86),Z1590,Z1590⟩,⟨(R u113 Z2506 113),(R (R Z5708 u93 93) u96 96),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3285 u62 62),(R Z6963 u70 70),(R Z3285 u62 62),(R Z3285 u62 62)⟩⟩,⟨⟨Z1002,Z4498,Z1002,Z1002⟩,⟨Z1884,(R (R Z5317 u86 86) u96 96),Z1884,Z1884⟩,⟨Z2654,Z5807,Z2654,Z2654⟩,⟨Z3589,Z7427,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,Z7593,(R u65 Z130 65)⟩,⟨Z1211,(R Z4736 u86 86),Z1211,Z1211⟩,⟨Z2078,(R Z5480 u86 86),Z2078,Z2078⟩,⟨Z2858,Z6426,Z2858,Z2858⟩⟩,⟨⟨(R u16 Z364 16),Z4076,(R Z7831 u128 128),(R u16 Z364 16)⟩,⟨Z1413,(R Z4856 u93 93),Z1413,Z1413⟩,⟨(R u43 Z2250 43),(R (R Z5603 u90 90) u93 93),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3070,(R Z6817 u128 128),Z3070,Z3070⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4380 u87 87) u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z4987 u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2522,(R Z5731 u93 93),Z2522,Z2522⟩,⟨Z3380,(R Z6988 u70 70),Z3380,Z3380⟩⟩,⟨⟨Z1028,(R Z4542 u93 93),Z1028,Z1028⟩,⟨(R u109 Z1936 109),(R Z5377 u96 96),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2677,Z5831,Z2677,Z2677⟩,⟨Z3635,Z7449,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z176,Z3895,(R Z7629 u128 128),Z176⟩,⟨(R (R (R Z1251 u86 86) u87 87) u96 96),Z4793,(R (R (R Z1251 u86 86) u87 87) u96 96),(R (R (R Z1251 u86 86) u87 87) u96 96)⟩,⟨Z2094,(R Z5502 u86 86),Z2094,Z2094⟩,⟨(R Z2888 u128 128),(R Z6530 u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z4118,(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1429,Z4878,Z1429,Z1429⟩,⟨(R u45 Z2300 45),(R Z5629 u90 90),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3105,Z6863,Z3105,Z3105⟩⟩,⟨⟨Z908,(R (R Z4426 u90 90) u93 93),Z908,Z908⟩,⟨Z1782,(R Z5014 u96 96),Z1782,Z1782⟩,⟨(R u113 Z2554 113),(R Z5758 u96 96),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3495,(R Z7031 u70 70),Z3495,Z3495⟩⟩,⟨⟨Z1064,(R Z4586 u96 96),Z1064,Z1064⟩,⟨(R (R Z1993 u70 70) u110 110),(R (R (R Z5418 u86 86) u87 87) u90 90),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨(R u113 Z2726 113),Z5859,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3686,Z7484,Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3708,Z7490,(R u1 Z8 1)⟩,⟨(R (R Z1093 u86 86) u93 93),Z4600,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2006,(R (R Z5423 u86 86) u87 87),Z2006,Z2006⟩,⟨(R Z2759 u62 62),Z5870,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z184,(R Z3992 u86 86),Z7639,Z184⟩,⟨Z1258,(R (R Z4800 u86 86) u90 90),Z1258,Z1258⟩,⟨Z2100,(R (R (R Z5511 u87 87) u90 90) u96 96),Z2100,Z2100⟩,⟨(R u49 Z2902 49),(R Z6650 u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u78 (R u74 Z486 74) 78),(R Z4262 u90 90),(R u78 (R u74 Z486 74) 78),(R u78 (R u74 Z486 74) 78)⟩,⟨Z1435,Z4886,Z1435,Z1435⟩,⟨(R u45 Z2309 45),(R Z5642 u90 90),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z6872,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R Z4436 u90 90),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨(R u107 Z1815 107),(R Z5020 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2574,(R Z5764 u96 96),Z2574,Z2574⟩,⟨Z3505,Z7071,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,Z7526,(R u65 Z32 65)⟩,⟨Z1154,Z4652,Z1154,Z1154⟩,⟨(R Z2048 u111 111),(R Z5445 u86 86),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2809,(R Z6078 u70 70),Z2809,Z2809⟩⟩,⟨⟨(R u65 Z239 65),Z4015,(R Z7686 u128 128),(R u65 Z239 65)⟩,⟨Z1360,(R Z4820 u87 87),Z1360,Z1360⟩,⟨(R u43 Z2211 43),(R (R Z5546 u87 87) u96 96),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u126 Z2983 126),(R Z6727 u70 70),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u107 (R u79 Z556 79) 107),(R (R Z4328 u86 86) u93 93),(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨(R Z1490 u30 30),Z4948,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨Z2456,Z5675,Z2456,Z2456⟩,⟨(R (R Z3260 u111 111) u128 128),(R Z6941 u70 70),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨Z990,(R Z4470 u93 93),Z990,Z990⟩,⟨Z1863,Z5046,Z1863,Z1863⟩,⟨Z2639,(R Z5785 u96 96),Z2639,Z2639⟩,⟨Z3569,Z7413,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,Z7578,(R u1 Z91 1)⟩,⟨Z1173,Z4695,Z1173,Z1173⟩,⟨Z2064,(R (R Z5466 u86 86) u96 96),Z2064,Z2064⟩,⟨Z2842,Z6354,Z2842,Z2842⟩⟩,⟨⟨(R u79 Z335 79),Z4040,Z7750,(R u79 Z335 79)⟩,⟨Z1393,(R Z4838 u93 93),Z1393,Z1393⟩,⟨(R u107 Z2239 107),(R Z5580 u87 87),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3041 107),Z6796,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u45 Z638 45),(R Z4352 u86 86),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1632,(R (R Z4969 u87 87) u96 96),Z1632,Z1632⟩,⟨(R u113 Z2511 113),(R (R Z5713 u93 93) u96 96),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3328,(R Z6969 u70 70),Z3328,Z3328⟩⟩,⟨⟨Z1008,(R (R Z4516 u93 93) u96 96),Z1008,Z1008⟩,⟨Z1889,(R Z5323 u86 86),Z1889,Z1889⟩,⟨Z2664,Z5815,Z2664,Z2664⟩,⟨Z3606,(R Z7433 u128 128),Z3606,Z3606⟩⟩⟩,⟨⟨⟨Z160,Z3866,Z7614,Z160⟩,⟨Z1216,(R Z4741 u96 96),Z1216,Z1216⟩,⟨Z2083,(R Z5488 u86 86),Z2083,Z2083⟩,⟨Z2867,(R Z6446 u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u16 Z371 16),Z4088,(R Z7845 u128 128),(R u16 Z371 16)⟩,⟨Z1418,(R Z4863 u96 96),Z1418,Z1418⟩,⟨(R u107 Z2271 107),(R (R Z5611 u90 90) u96 96),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3078,Z6826,Z3078,Z3078⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4398 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1746,Z4998,Z1746,Z1746⟩,⟨(R u49 Z2527 49),(R Z5739 u93 93),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3432,(R Z6996 u70 70),Z3432,Z3432⟩⟩,⟨⟨Z1033,(R Z4560 u96 96),Z1033,Z1033⟩,⟨Z1959,Z5387,Z1959,Z1959⟩,⟨(R u49 Z2688 49),Z5839,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3653,Z7470,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R Z7500 u128 128),(R u65 Z20 65)⟩,⟨Z1099,Z4612,Z1099,Z1099⟩,⟨Z2021,(R (R Z5427 u86 86) u87 87),Z2021,Z2021⟩,⟨Z2772,Z6002,Z2772,Z2772⟩⟩,⟨⟨Z188,(R Z3998 u90 90),Z7646,Z188⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z4804 u86 86),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5517 u87 87) u90 90),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2934 113),Z6666,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 (R u74 Z503 74) 78),(R Z4276 u96 96),(R u78 (R u74 Z503 74) 78),(R u78 (R u74 Z503 74) 78)⟩,⟨Z1459,Z4891,Z1459,Z1459⟩,⟨(R u109 Z2322 109),(R Z5649 u90 90),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u126 (R u94 Z3193 94) 126),(R Z6880 u128 128),(R u126 (R u94 Z3193 94) 126),(R u126 (R u94 Z3193 94) 126)⟩⟩,⟨⟨Z957,(R Z4446 u90 90),Z957,Z957⟩,⟨Z1833,Z5025,Z1833,Z1833⟩,⟨(R u49 Z2588 49),(R Z5769 u96 96),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3521,(R Z7127 u128 128),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3769,Z7558,(R u1 Z39 1)⟩,⟨Z1158,Z4662,Z1158,Z1158⟩,⟨Z2052,(R Z5450 u86 86),Z2052,Z2052⟩,⟨Z2818,Z6294,Z2818,Z2818⟩⟩,⟨⟨(R Z269 u14 14),Z4023,Z7692,(R Z269 u14 14)⟩,⟨Z1375,(R Z4825 u87 87),Z1375,Z1375⟩,⟨(R u43 Z2222 43),(R Z5554 u87 87),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2996 u90 90),Z6780,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4332 u86 86) u96 96),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1576,(R Z4954 u86 86),Z1576,Z1576⟩,⟨(R (R (R (R Z2485 u80 80) u110 110) u111 111) u128 128),Z5690,(R (R (R (R Z2485 u80 80) u110 110) u111 111) u128 128),(R (R (R (R Z2485 u80 80) u110 110) u111 111) u128 128)⟩,⟨Z3272,(R (R Z6945 u70 70) u128 128),Z3272,Z3272⟩⟩,⟨⟨Z995,Z4486,Z995,Z995⟩,⟨Z1875,Z5051,Z1875,Z1875⟩,⟨Z2647,Z5791,Z2647,Z2647⟩,⟨Z3575,Z7419,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3829,Z7584,(R u65 Z116 65)⟩,⟨Z1204,Z4706,Z1204,Z1204⟩,⟨Z2068,(R (R Z5470 u86 86) u96 96),Z2068,Z2068⟩,⟨Z2849,Z6402,Z2849,Z2849⟩⟩,⟨⟨Z353,Z4060,(R Z7762 u128 128),Z353⟩,⟨Z1400,Z4845,Z1400,Z1400⟩,⟨(R u43 Z2243 43),(R (R Z5588 u90 90) u96 96),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3047,(R Z6805 u128 128),Z3047,Z3047⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R Z4360 u86 86),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u16 Z1644 16),(R (R Z4980 u90 90) u93 93),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2515 113),(R Z5718 u93 93),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3351,(R Z6974 u70 70),Z3351,Z3351⟩⟩,⟨⟨Z1019,(R Z4530 u93 93),Z1019,Z1019⟩,⟨(R u45 Z1899 45),(R Z5335 u87 87),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2670,Z5822,Z2670,Z2670⟩,⟨Z3616,Z7439,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z164,Z3881,Z7621,Z164⟩,⟨Z1220,Z4746,Z1220,Z1220⟩,⟨Z2087,(R Z5493 u86 86),Z2087,Z2087⟩,⟨Z2873,Z6474,Z2873,Z2873⟩⟩,⟨⟨Z389,Z4100,Z389,Z389⟩,⟨Z1422,Z4868,Z1422,Z1422⟩,⟨(R u107 Z2275 107),(R (R Z5616 u90 90) u96 96),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3098,Z6834,Z3098,Z3098⟩⟩,⟨⟨Z894,(R Z4406 u87 87),Z894,Z894⟩,⟨Z1769,(R Z5005 u93 93),Z1769,Z1769⟩,⟨(R u49 Z2531 49),(R Z5746 u93 93),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3437,(R (R Z7021 u70 70) u128 128),Z3437,Z3437⟩⟩,⟨⟨Z1038,(R Z4568 u96 96),Z1038,Z1038⟩,⟨Z1965,Z5400,Z1965,Z1965⟩,⟨(R u113 Z2712 113),Z5844,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3672,Z7477,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3724,Z7507,(R u65 Z24 65)⟩,⟨Z1107,Z4628,Z1107,Z1107⟩,⟨Z2028,(R (R (R Z5433 u86 86) u90 90) u96 96),Z2028,Z2028⟩,⟨Z2787,Z6010,Z2787,Z2787⟩⟩,⟨⟨Z192,Z4003,Z7650,Z192⟩,⟨(R Z1306 u93 93),(R Z4808 u86 86),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2176,(R Z5527 u87 87),Z2176,Z2176⟩,⟨Z2950,(R Z6698 u128 128),Z2950,Z2950⟩⟩,⟨⟨(R u43 Z532 43),Z4304,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R Z1463 u90 90),Z4897,(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u45 Z2330 45),(R Z5660 u93 93),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3220,(R Z6932 u70 70),Z3220,Z3220⟩⟩,⟨⟨Z962,(R Z4451 u90 90),Z962,Z962⟩,⟨Z1847,Z5032,Z1847,Z1847⟩,⟨(R u113 Z2605 113),(R Z5774 u96 96),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3539,Z7401,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3794,Z7568,(R u74 (R u65 Z63 65) 74)⟩,⟨Z1162,Z4676,Z1162,Z1162⟩,⟨Z2056,(R (R Z5456 u86 86) u93 93),Z2056,Z2056⟩,⟨Z2830,Z6310,Z2830,Z2830⟩⟩,⟨⟨(R Z321 u15 15),Z4029,(R Z7717 u128 128),(R Z321 u15 15)⟩,⟨Z1385,(R Z4829 u90 90),Z1385,Z1385⟩,⟨(R u107 Z2226 107),(R Z5566 u87 87),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3015 43),Z6786,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u74 Z594 74),(R Z4340 u86 86),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1583,(R Z4958 u86 86),Z1583,Z1583⟩,⟨(R u49 Z2495 49),Z5702,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3282,(R Z6959 u70 70),Z3282,Z3282⟩⟩,⟨⟨Z999,Z4494,Z999,Z999⟩,⟨Z1879,(R (R Z5314 u86 86) u90 90),Z1879,Z1879⟩,⟨Z2651,Z5798,Z2651,Z2651⟩,⟨Z3581,Z7423,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,Z7590,(R u65 Z126 65)⟩,⟨Z1208,Z4720,Z1208,Z1208⟩,⟨Z2074,(R Z5476 u86 86),Z2074,Z2074⟩,⟨Z2854,Z6411,Z2854,Z2854⟩⟩,⟨⟨Z359,(R Z4068 u87 87),(R Z7822 u128 128),Z359⟩,⟨Z1410,(R Z4853 u93 93),Z1410,Z1410⟩,⟨(R u43 Z2247 43),(R Z5595 u90 90),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3065,Z6812,Z3065,Z3065⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4372 u87 87) u90 90),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z4984 u90 90),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2519 113),(R Z5725 u93 93),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3373,(R (R Z6981 u70 70) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z1025,(R Z4536 u93 93),Z1025,Z1025⟩,⟨(R u109 Z1925 109),(R Z5353 u96 96),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2674,Z5827,Z2674,Z2674⟩,⟨Z3620,Z7446,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z172,Z3885,(R Z7626 u128 128),Z172⟩,⟨Z1246,(R Z4784 u86 86),Z1246,Z1246⟩,⟨Z2091,(R Z5498 u86 86),Z2091,Z2091⟩,⟨Z2882,Z6510,Z2882,Z2882⟩⟩,⟨⟨(R Z402 u70 70),Z4108,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1426,Z4873,Z1426,Z1426⟩,⟨Z2294,(R Z5622 u90 90),Z2294,Z2294⟩,⟨Z3102,Z6844,Z3102,Z3102⟩⟩,⟨⟨Z905,(R Z4418 u87 87),Z905,Z905⟩,⟨Z1779,(R Z5011 u93 93),Z1779,Z1779⟩,⟨(R u113 Z2551 113),(R Z5755 u96 96),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3489,(R Z7027 u70 70),Z3489,Z3489⟩⟩,⟨⟨Z1045,(R Z4576 u96 96),Z1045,Z1045⟩,⟨Z1975,Z5411,Z1975,Z1975⟩,⟨(R u113 Z2719 113),Z5851,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3682,Z7481,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3759,Z7517,(R u65 Z28 65)⟩,⟨Z1149,Z4636,Z1149,Z1149⟩,⟨Z2041,(R (R Z5439 u86 86) u90 90),Z2041,Z2041⟩,⟨Z2797,(R Z6042 u70 70),Z2797,Z2797⟩⟩,⟨⟨(R u1 Z206 1),(R Z4009 u96 96),(R Z7677 u128 128),(R u1 Z206 1)⟩,⟨Z1322,(R (R Z4813 u87 87) u90 90),Z1322,Z1322⟩,⟨(R u74 Z2196 74),(R (R Z5542 u87 87) u96 96),(R u74 Z2196 74),(R u74 Z2196 74)⟩,⟨(R Z2968 u62 62),(R Z6718 u70 70),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4318 u86 86) u90 90),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1481,(R Z4937 u86 86),Z1481,Z1481⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5667 u96 96),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3236,(R Z6936 u70 70),Z3236,Z3236⟩⟩,⟨⟨(R Z985 u87 87),(R Z4458 u90 90),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1856,Z5039,Z1856,Z1856⟩,⟨(R u113 Z2617 113),(R Z5779 u96 96),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3546,Z7408,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3809,Z7574,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1167,Z4690,Z1167,Z1167⟩,⟨Z2060,(R (R Z5461 u86 86) u93 93),Z2060,Z2060⟩,⟨(R Z2837 u87 87),Z6338,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u79 Z328 79),Z4035,(R Z7726 u128 128),(R u79 Z328 79)⟩,⟨Z1389,(R Z4833 u90 90),Z1389,Z1389⟩,⟨(R u107 Z2232 107),(R Z5573 u87 87),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3031 107),Z6790,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u74 Z607 74),(R Z4348 u86 86),(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R Z1597 u15 15),(R Z4962 u86 86),(R Z1597 u15 15),(R Z1597 u15 15)⟩,⟨(R u113 Z2507 113),(R (R Z5709 u93 93) u96 96),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3317,(R Z6965 u70 70),Z3317,Z3317⟩⟩,⟨⟨Z1003,Z4500,Z1003,Z1003⟩,⟨Z1885,(R Z5318 u86 86),Z1885,Z1885⟩,⟨Z2659,Z5808,Z2659,Z2659⟩,⟨Z3591,Z7428,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,Z3861,Z7594,Z141⟩,⟨Z1212,(R Z4737 u87 87),Z1212,Z1212⟩,⟨Z2079,(R Z5483 u86 86),Z2079,Z2079⟩,⟨Z2861,Z6430,Z2861,Z2861⟩⟩,⟨⟨Z366,(R Z4078 u93 93),(R Z7832 u128 128),Z366⟩,⟨Z1414,(R Z4859 u96 96),Z1414,Z1414⟩,⟨(R u43 Z2251 43),(R (R Z5604 u90 90) u93 93),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3074,Z6819,Z3074,Z3074⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4382 u87 87) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z4988 u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2523 49),(R Z5733 u93 93),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3385,(R Z6990 u70 70),Z3385,Z3385⟩⟩,⟨⟨Z1029,(R Z4544 u93 93),Z1029,Z1029⟩,⟨Z1939,(R Z5378 u96 96),Z1939,Z1939⟩,⟨Z2678,Z5832,Z2678,Z2678⟩,⟨Z3639,Z7450,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z177,Z3974,(R Z7631 u128 128),Z177⟩,⟨(R (R Z1252 u87 87) u96 96),Z4794,(R (R Z1252 u87 87) u96 96),(R (R Z1252 u87 87) u96 96)⟩,⟨Z2095,(R Z5503 u86 86),Z2095,Z2095⟩,⟨Z2889,Z6562,Z2889,Z2889⟩⟩,⟨⟨(R Z429 u10 10),Z4120,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1430,Z4879,Z1430,Z1430⟩,⟨(R u45 Z2301 45),(R Z5633 u90 90),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 Z3121 45),Z6864,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R (R Z4428 u90 90) u93 93),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1784,(R Z5015 u96 96),Z1784,Z1784⟩,⟨(R u113 Z2555 113),(R Z5760 u96 96),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3496,(R Z7032 u70 70),Z3496,Z3496⟩⟩,⟨⟨Z1065,(R Z4588 u96 96),Z1065,Z1065⟩,⟨(R (R Z1994 u70 70) u110 110),(R (R Z5419 u86 86) u87 87),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨Z2731,Z5861,Z2731,Z2731⟩,⟨Z3688,(R Z7485 u128 128),Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3712,Z7491,(R u1 Z14 1)⟩,⟨(R (R Z1094 u87 87) u93 93),Z4604,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2017,(R (R Z5424 u86 86) u87 87),Z2017,Z2017⟩,⟨(R u126 Z2762 126),(R Z5954 u70 70),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z185,(R Z3994 u87 87),Z7641,Z185⟩,⟨Z1260,(R Z4801 u86 86),Z1260,Z1260⟩,⟨Z2101,(R (R Z5514 u87 87) u90 90),Z2101,Z2101⟩,⟨(R u113 Z2921 113),Z6654,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 (R u74 Z492 74) 78),Z4266,(R u78 (R u74 Z492 74) 78),(R u78 (R u74 Z492 74) 78)⟩,⟨Z1447,Z4888,Z1447,Z1447⟩,⟨(R u45 Z2310 45),(R Z5643 u90 90),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3143 109),(R Z6873 u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z936,(R Z4438 u90 90),Z936,Z936⟩,⟨(R u107 Z1818 107),Z5021,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2576 49),(R Z5765 u96 96),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3506,Z7072,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,Z7527,(R u65 Z34 65)⟩,⟨Z1155,Z4654,Z1155,Z1155⟩,⟨Z2049,(R Z5446 u86 86),Z2049,Z2049⟩,⟨Z2810,(R Z6082 u70 70),Z2810,Z2810⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),Z4016,(R Z7687 u128 128),(R (R Z244 u70 70) u77 77)⟩,⟨Z1362,(R Z4821 u87 87),Z1362,Z1362⟩,⟨(R u43 Z2212 43),(R (R Z5547 u87 87) u96 96),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 Z2984 126),(R (R Z6730 u70 70) u128 128),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u107 (R u79 Z557 79) 107),(R (R Z4329 u86 86) u96 96),(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨Z1572,Z4949,Z1572,Z1572⟩,⟨(R (R (R Z2482 u110 110) u111 111) u128 128),Z5677,(R (R (R Z2482 u110 110) u111 111) u128 128),(R (R (R Z2482 u110 110) u111 111) u128 128)⟩,⟨Z3269,(R Z6942 u70 70),Z3269,Z3269⟩⟩,⟨⟨Z991,(R Z4472 u93 93),Z991,Z991⟩,⟨Z1866,Z5047,Z1866,Z1866⟩,⟨Z2640,(R Z5787 u96 96),Z2640,Z2640⟩,⟨Z3570,Z7415,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3824,Z7580,(R u1 Z92 1)⟩,⟨Z1201,Z4696,Z1201,Z1201⟩,⟨Z2065,(R (R Z5467 u86 86) u96 96),Z2065,Z2065⟩,⟨Z2844,Z6362,Z2844,Z2844⟩⟩,⟨⟨(R u79 Z341 79),Z4046,Z7754,(R u79 Z341 79)⟩,⟨Z1397,(R Z4839 u96 96),Z1397,Z1397⟩,⟨(R u107 Z2240 107),(R Z5581 u87 87),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3042 107),Z6800,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u79 Z767 79),(R Z4354 u86 86),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u16 Z1633 16),(R Z4975 u87 87),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2512 113),(R (R Z5714 u93 93) u96 96),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3335,(R (R Z6970 u70 70) u128 128),Z3335,Z3335⟩⟩,⟨⟨Z1009,(R Z4520 u93 93),Z1009,Z1009⟩,⟨Z1890,(R Z5324 u86 86),Z1890,Z1890⟩,⟨Z2665,Z5817,Z2665,Z2665⟩,⟨Z3613,Z7434,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z161,Z3868,(R Z7617 u128 128),Z161⟩,⟨Z1217,Z4742,Z1217,Z1217⟩,⟨Z2084,(R Z5489 u86 86),Z2084,Z2084⟩,⟨Z2869,Z6450,Z2869,Z2869⟩⟩,⟨⟨(R u16 Z373 16),Z4092,(R Z7847 u128 128),(R u16 Z373 16)⟩,⟨Z1419,(R Z4864 u96 96),Z1419,Z1419⟩,⟨(R u107 Z2272 107),(R (R Z5612 u90 90) u96 96),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3087,(R Z6828 u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4400 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1754,Z4999,Z1754,Z1754⟩,⟨(R u49 Z2528 49),(R Z5740 u93 93),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3433,(R Z6997 u70 70),Z3433,Z3433⟩⟩,⟨⟨Z1034,(R Z4562 u96 96),Z1034,Z1034⟩,⟨Z1960,Z5392,Z1960,Z1960⟩,⟨(R u49 Z2694 49),Z5840,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3654,(R Z7473 u128 128),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,Z7501,(R u65 Z21 65)⟩,⟨Z1101,Z4620,Z1101,Z1101⟩,⟨Z2022,(R (R Z5428 u86 86) u87 87),Z2022,Z2022⟩,⟨(R u126 Z2774 126),Z6005,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z189,(R Z3999 u90 90),Z7647,Z189⟩,⟨(R (R Z1302 u90 90) u93 93),(R Z4805 u86 86),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5518 u87 87) u90 90),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2937 113),(R Z6670 u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R u74 Z509 74) u90 90),Z4294,(R (R u74 Z509 74) u90 90),(R (R u74 Z509 74) u90 90)⟩,⟨(R (R Z1460 u90 90) u96 96),Z4893,(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨(R u109 Z2323 109),(R Z5651 u90 90),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u126 (R u94 Z3202 94) 126),(R Z6882 u128 128),(R u126 (R u94 Z3202 94) 126),(R u126 (R u94 Z3202 94) 126)⟩⟩,⟨⟨Z958,(R Z4448 u90 90),Z958,Z958⟩,⟨Z1837,Z5026,Z1837,Z1837⟩,⟨(R u113 Z2602 113),(R Z5770 u96 96),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3525,Z7398,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3773,(R Z7563 u128 128),(R u1 Z41 1)⟩,⟨Z1159,Z4664,Z1159,Z1159⟩,⟨Z2053,(R Z5451 u86 86),Z2053,Z2053⟩,⟨Z2819,Z6298,Z2819,Z2819⟩⟩,⟨⟨(R Z273 u14 14),Z4024,Z7693,(R Z273 u14 14)⟩,⟨Z1381,(R Z4826 u90 90),Z1381,Z1381⟩,⟨(R u43 Z2223 43),(R Z5561 u87 87),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2999,Z6781,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z582 16),(R Z4334 u86 86),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1577,(R (R Z4955 u86 86) u93 93),Z1577,Z1577⟩,⟨(R (R (R Z2486 u80 80) u111 111) u128 128),Z5693,(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R (R Z2486 u80 80) u111 111) u128 128)⟩,⟨Z3273,(R Z6949 u70 70),Z3273,Z3273⟩⟩,⟨⟨Z996,Z4488,Z996,Z996⟩,⟨Z1876,Z5053,Z1876,Z1876⟩,⟨Z2648,Z5792,Z2648,Z2648⟩,⟨Z3577,Z7420,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,Z7585,(R u65 Z117 65)⟩,⟨Z1205,Z4708,Z1205,Z1205⟩,⟨Z2069,(R (R Z5472 u86 86) u96 96),Z2069,Z2069⟩,⟨Z2851,Z6406,Z2851,Z2851⟩⟩,⟨⟨Z354,(R Z4062 u86 86),Z7764,Z354⟩,⟨Z1401,Z4846,Z1401,Z1401⟩,⟨(R u43 Z2244 43),(R Z5590 u90 90),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3052,Z6806,Z3052,Z3052⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R Z4366 u86 86),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u16 Z1645 16),(R (R Z4981 u90 90) u96 96),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2516 113),(R Z5720 u93 93),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3352,(R Z6976 u70 70),Z3352,Z3352⟩⟩,⟨⟨Z1020,(R Z4532 u93 93),Z1020,Z1020⟩,⟨(R u45 Z1904 45),(R (R Z5342 u90 90) u96 96),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2671,Z5823,Z2671,Z2671⟩,⟨Z3617,Z7440,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z165,Z3882,Z7623,Z165⟩,⟨Z1221,Z4747,Z1221,Z1221⟩,⟨Z2088,(R Z5494 u86 86),Z2088,Z2088⟩,⟨Z2876,(R Z6490 u128 128),Z2876,Z2876⟩⟩,⟨⟨Z398,Z4102,Z398,Z398⟩,⟨Z1423,Z4870,Z1423,Z1423⟩,⟨(R u107 Z2276 107),(R Z5618 u90 90),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3099 u128 128),Z6837,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z900,(R Z4408 u87 87),Z900,Z900⟩,⟨Z1771,(R Z5006 u93 93),Z1771,Z1771⟩,⟨(R u49 Z2532 49),(R Z5747 u93 93),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3439,(R Z7023 u70 70),Z3439,Z3439⟩⟩,⟨⟨Z1039,(R Z4570 u96 96),Z1039,Z1039⟩,⟨Z1966,Z5405,Z1966,Z1966⟩,⟨(R u113 Z2713 113),Z5846,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3674,(R Z7478 u128 128),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R Z7511 u128 128),(R u65 Z25 65)⟩,⟨Z1108,Z4630,Z1108,Z1108⟩,⟨Z2032,(R (R Z5435 u86 86) u90 90),Z2032,Z2032⟩,⟨Z2791,Z6014,Z2791,Z2791⟩⟩,⟨⟨Z193,(R Z4006 u93 93),(R Z7651 u128 128),Z193⟩,⟨Z1309,(R Z4809 u86 86),Z1309,Z1309⟩,⟨(R Z2177 u10 10),(R Z5528 u87 87),(R Z2177 u10 10),(R Z2177 u10 10)⟩,⟨Z2956,(R Z6706 u128 128),Z2956,Z2956⟩⟩,⟨⟨(R Z533 u15 15),Z4310,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R Z1464 u96 96),Z4898,(R Z1464 u96 96),(R Z1464 u96 96)⟩,⟨(R u45 Z2331 45),(R Z5663 u96 96),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3232,(R Z6933 u70 70),Z3232,Z3232⟩⟩,⟨⟨Z971,(R Z4452 u90 90),Z971,Z971⟩,⟨Z1849,Z5033,Z1849,Z1849⟩,⟨(R u113 Z2613 113),(R Z5775 u96 96),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3540,Z7405,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3797,Z7570,(R u65 Z64 65)⟩,⟨Z1164,Z4678,Z1164,Z1164⟩,⟨Z2057,(R (R Z5457 u86 86) u93 93),Z2057,Z2057⟩,⟨Z2834,Z6322,Z2834,Z2834⟩⟩,⟨⟨Z323,Z4030,Z7718,Z323⟩,⟨Z1386,(R Z4830 u90 90),Z1386,Z1386⟩,⟨(R u107 Z2228 107),(R Z5567 u87 87),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3018 43),Z6787,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z599,(R Z4342 u86 86),Z599,Z599⟩,⟨Z1585,(R Z4959 u86 86),Z1585,Z1585⟩,⟨(R u49 Z2499 49),Z5704,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3283,(R Z6960 u70 70),Z3283,Z3283⟩⟩,⟨⟨Z1000,Z4495,Z1000,Z1000⟩,⟨Z1880,(R Z5315 u86 86),Z1880,Z1880⟩,⟨Z2652,Z5802,Z2652,Z2652⟩,⟨Z3582,Z7424,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,Z7591,(R u65 Z127 65)⟩,⟨Z1209,Z4726,Z1209,Z1209⟩,⟨Z2076,(R Z5477 u86 86),Z2076,Z2076⟩,⟨Z2855,Z6418,Z2855,Z2855⟩⟩,⟨⟨Z360,(R Z4070 u90 90),(R Z7826 u128 128),Z360⟩,⟨Z1411,(R Z4854 u93 93),Z1411,Z1411⟩,⟨(R u43 Z2248 43),(R (R (R Z5598 u90 90) u93 93) u96 96),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3067,Z6814,Z3067,Z3067⟩⟩,⟨⟨(R u16 Z797 16),(R Z4374 u87 87),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z4985 u90 90),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2520 113),(R Z5727 u93 93),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3375,(R Z6982 u70 70),Z3375,Z3375⟩⟩,⟨⟨Z1026,(R Z4538 u93 93),Z1026,Z1026⟩,⟨(R u109 Z1930 109),Z5360,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2675,Z5828,Z2675,Z2675⟩,⟨Z3632,Z7447,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z173,Z3886,Z7627,Z173⟩,⟨(R (R (R Z1248 u86 86) u87 87) u96 96),(R Z4786 u90 90),(R (R (R Z1248 u86 86) u87 87) u96 96),(R (R (R Z1248 u86 86) u87 87) u96 96)⟩,⟨Z2092,(R Z5499 u86 86),Z2092,Z2092⟩,⟨Z2885,Z6514,Z2885,Z2885⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z4110,(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1427,Z4875,Z1427,Z1427⟩,⟨(R u45 Z2297 45),(R Z5626 u90 90),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3103 u128 128),(R Z6847 u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z906,(R Z4420 u87 87),Z906,Z906⟩,⟨Z1780,(R Z5012 u96 96),Z1780,Z1780⟩,⟨(R u113 Z2552 113),(R Z5756 u96 96),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3491,(R Z7029 u70 70),Z3491,Z3491⟩⟩,⟨⟨Z1046,(R Z4578 u96 96),Z1046,Z1046⟩,⟨(R Z1990 u110 110),Z5412,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u113 Z2720 113),Z5853,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3683,(R Z7482 u128 128),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3760,Z7518,(R u65 Z29 65)⟩,⟨Z1150,Z4640,Z1150,Z1150⟩,⟨(R Z2043 u111 111),(R (R Z5440 u86 86) u90 90),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2803,(R Z6050 u70 70),Z2803,Z2803⟩⟩,⟨⟨(R u1 Z213 1),(R Z4010 u96 96),(R Z7681 u128 128),(R u1 Z213 1)⟩,⟨(R (R Z1328 u10 10) u30 30),(R Z4814 u87 87),(R (R Z1328 u10 10) u30 30),(R (R Z1328 u10 10) u30 30)⟩,⟨(R u74 Z2197 74),(R (R Z5543 u87 87) u96 96),(R u74 Z2197 74),(R u74 Z2197 74)⟩,⟨(R u126 Z2973 126),(R Z6721 u70 70),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4322 u86 86),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1487 u30 30),(R Z4939 u90 90),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5668 u96 96),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3237,(R Z6938 u70 70),Z3237,Z3237⟩⟩,⟨⟨Z986,(R Z4460 u90 90),Z986,Z986⟩,⟨Z1858,Z5041,Z1858,Z1858⟩,⟨Z2626,(R Z5780 u96 96),Z2626,Z2626⟩,⟨Z3563,(R Z7410 u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3810,Z7575,(R u65 Z71 65)⟩,⟨Z1169,Z4692,Z1169,Z1169⟩,⟨Z2061,(R (R Z5463 u86 86) u93 93),Z2061,Z2061⟩,⟨(R Z2838 u87 87),Z6342,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z330,Z4036,Z7728,Z330⟩,⟨Z1390,(R Z4834 u90 90),Z1390,Z1390⟩,⟨(R u107 Z2233 107),(R Z5576 u87 87),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3033 107),(R Z6792 u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z611,(R Z4349 u86 86),Z611,Z611⟩,⟨(R u79 Z1617 79),(R Z4963 u86 86),(R u79 Z1617 79),(R u79 Z1617 79)⟩,⟨(R u113 Z2508 113),(R (R Z5710 u93 93) u96 96),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3322,(R Z6966 u70 70),Z3322,Z3322⟩⟩,⟨⟨Z1004,Z4502,Z1004,Z1004⟩,⟨Z1886,(R Z5319 u86 86),Z1886,Z1886⟩,⟨Z2660,Z5810,Z2660,Z2660⟩,⟨Z3593,Z7429,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z156,Z3862,Z7595,Z156⟩,⟨Z1213,(R Z4738 u90 90),Z1213,Z1213⟩,⟨Z2080,(R Z5484 u86 86),Z2080,Z2080⟩,⟨Z2864,Z6434,Z2864,Z2864⟩⟩,⟨⟨(R u16 Z367 16),(R Z4080 u93 93),Z7835,(R u16 Z367 16)⟩,⟨Z1415,(R Z4860 u96 96),Z1415,Z1415⟩,⟨(R u43 Z2252 43),(R (R Z5608 u90 90) u96 96),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3075,Z6823,Z3075,Z3075⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4384 u87 87) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1731,(R Z4990 u90 90),Z1731,Z1731⟩,⟨(R u49 Z2524 49),(R Z5734 u93 93),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3388,(R (R Z6991 u70 70) u128 128),Z3388,Z3388⟩⟩,⟨⟨Z1030,(R Z4550 u93 93),Z1030,Z1030⟩,⟨Z1943,(R Z5379 u96 96),Z1943,Z1943⟩,⟨Z2679,Z5834,Z2679,Z2679⟩,⟨Z3641,Z7451,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z179,Z3975,(R Z7632 u128 128),Z179⟩,⟨(R (R Z1253 u86 86) u96 96),Z4795,(R (R Z1253 u86 86) u96 96),(R (R Z1253 u86 86) u96 96)⟩,⟨Z2096,(R Z5505 u86 86),Z2096,Z2096⟩,⟨(R Z2891 u128 128),Z6630,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4254 u86 86),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1431,Z4880,Z1431,Z1431⟩,⟨(R u45 Z2306 45),(R Z5638 u90 90),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 Z3125 45),Z6869,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R (R Z4430 u90 90) u96 96),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨(R u43 Z1789 43),(R Z5016 u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2556 113),(R Z5761 u96 96),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3498,(R (R Z7033 u70 70) u128 128),Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z1089 u86 86) u87 87) u93 93),Z4590,(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨(R (R Z1995 u70 70) u110 110),(R (R (R Z5420 u86 86) u87 87) u93 93),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨Z2734,Z5863,Z2734,Z2734⟩,⟨Z3690,(R Z7487 u128 128),Z3690,Z3690⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29105 ok29105)
