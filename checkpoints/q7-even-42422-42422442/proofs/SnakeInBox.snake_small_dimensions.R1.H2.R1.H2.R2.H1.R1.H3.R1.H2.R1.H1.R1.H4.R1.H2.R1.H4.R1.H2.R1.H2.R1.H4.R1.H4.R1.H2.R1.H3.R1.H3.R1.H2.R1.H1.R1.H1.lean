import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s41722 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1925227) (lf 9002857859474782650376) (lf 57349)) (node (lf 2080563215) (lf 3162411) (lf 8707908134668730171440) (lf 2080563215)) (node (lf 64325524299827) (lf 139648580960286) (lf 64325524299827) (lf 64325524299827)) (node (lf 114912455614601) (lf 9298077849736501100602) (lf 114912455614601) (lf 114912455614601))) (node (node (lf 84122371432583) (lf 112434676557187077582389300) (lf 7010609501709550452748) (lf 84122371432583)) (node (lf 31339370061861) (lf 3359055) (lf 31339370061861) (lf 31339370061861)) (node (lf 35737953542169) (lf 116561118134336) (lf 35737953542169) (lf 35737953542169)) (node (lf 1071971074416656582) (lf 1044951121422778380) (lf 1071971074416656582) (lf 1071971074416656582))) (node (node (lf 96216999387275) (lf 17114833147) (lf 6936777493816350752788) (lf 96216999387275)) (node (lf 59927477723173) (lf 3383707) (lf 59927477723173) (lf 59927477723173)) (node (lf 139100906021037) (lf 139648580960286) (lf 139100906021037) (lf 139100906021037)) (node (lf 5973385241) (lf 950362886877184042) (lf 5973385241) (lf 5973385241))) (node (node (lf 46730922074117) (lf 17249067261) (lf 792724797640802342) (lf 46730922074117)) (node (lf 131403384938639) (lf 136349643374616) (lf 131403384938639) (lf 131403384938639)) (node (lf 35738222010417) (lf 9371864818334892130348) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925349) (lf 1071984268823871592) (lf 1925349) (lf 1925349)))) (node (node (node (lf 1409359877) (lf 1941613) (lf 6936615359831718608908) (lf 1409359877)) (node (lf 29140078370853) (lf 3195187) (lf 936852081955274808) (lf 29140078370853)) (node (lf 103915996995749) (lf 109962706092076) (lf 103915996995749) (lf 103915996995749)) (node (lf 15772262603) (lf 139650862661696) (lf 15772262603) (lf 15772262603))) (node (node (lf 7379454313395251101828) (lf 9298276040563618513108) (lf 6567779558648170446862) (lf 7379454313395251101828)) (node (lf 97318121808009) (lf 3359067) (lf 97318121808009) (lf 97318121808009)) (node (lf 34638710399027) (lf 139651667968076) (lf 34638710399027) (lf 34638710399027)) (node (lf 114912724066449) (lf 1071972719321268238) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 7600842263877932630150) (lf 68727329235005) (lf 9445480653445977653284) (lf 7600842263877932630150)) (node (lf 103915728511117) (lf 100065222246416) (lf 103915728511117) (lf 103915728511117)) (node (lf 35738356211743) (lf 7822239234749645635624) (lf 35738356211743) (lf 35738356211743)) (node (lf 761931) (lf 1062965522348212272) (lf 761931) (lf 761931))) (node (node (lf 954862087250813074) (lf 3285391) (lf 8707908129171172032550) (lf 954862087250813074)) (node (lf 91880723694654925561987088) (lf 7527046284777389129752) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 140750441922748) (lf 9150512897748741242926) (lf 140750441922748) (lf 140750441922748)) (node (lf 6778560549) (lf 7010393326728413020168) (lf 6778560549) (lf 6778560549)))) (node (node (node (lf 11074183301) (lf 1135037413930401964) (lf 8560027917512914272268) (lf 11074183301)) (node (lf 1026915284316102788) (lf 3277113) (lf 1099008059235991608) (lf 1026915284316102788)) (node (lf 1499191) (lf 139649654702126) (lf 1499191) (lf 1499191)) (node (lf 100344827939109294114947084) (lf 139654889193596) (lf 100344827939109294114947084) (lf 100344827939109294114947084))) (node (node (lf 11476885643) (lf 17114783987) (lf 6936741461720796839950) (lf 11476885643)) (node (lf 10994736881380184383498) (lf 3309929) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 138001394393259) (lf 7379454321087469649950) (lf 138001394393259) (lf 138001394393259)) (node (lf 102762974726248130400632852) (lf 1071972719723921428) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 3288473613) (lf 9445872513900345131228) (lf 6936777502612443775012) (lf 3288473613)) (node (lf 26941189349391) (lf 7084306408210998558736) (lf 26941189349391) (lf 26941189349391)) (node (lf 106115691405487) (lf 7527172394363048755240) (lf 106115691405487) (lf 106115691405487)) (node (lf 2056395) (lf 116011630624824) (lf 2056395) (lf 2056395))) (node (node (lf 12282159239) (lf 3326221) (lf 1098971775351849002) (lf 12282159239)) (node (lf 7084346957107568115856) (lf 7527091320773662916632) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 117111747289221) (lf 9150539922645040398388) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 738665109437841416) (lf 7449927719) (lf 7449927719)))) (node (node (node (lf 11208417415) (lf 1144045712428351662) (lf 792710503989641228) (lf 11208417415)) (node (lf 819750800968704134) (lf 3547567) (lf 8707908142365311565886) (lf 819750800968704134)) (node (lf 855784546461073558) (lf 116560447045686) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8707854109071898132620) (lf 950367282642059272) (lf 8707854109071898132620) (lf 8707854109071898132620))) (node (node (lf 774698310208405636) (lf 113643749955258445950812216) (lf 8707908115977032499214) (lf 774698310208405636)) (node (lf 33538393350187) (lf 3375481) (lf 33538393350187) (lf 33538393350187)) (node (lf 33539064504365) (lf 7084369466302363254814) (lf 33539064504365) (lf 33539064504365)) (node (lf 974871) (lf 950352991003951142) (lf 974871) (lf 974871))) (node (node (lf 114910844559497) (lf 141304358953151) (lf 9002857874867945439268) (lf 114910844559497)) (node (lf 97318524510351) (lf 109960827043856) (lf 97318524510351) (lf 97318524510351)) (node (lf 140200551833775) (lf 6715398563727063498796) (lf 140200551833775) (lf 140200551833775)) (node (lf 778271) (lf 950373883335802942) (lf 778271) (lf 778271))) (node (node (lf 972861642219094152) (lf 3440927) (lf 855780690384846896) (lf 972861642219094152)) (node (lf 100617462112403) (lf 9150539907251877609496) (lf 100617462112403) (lf 100617462112403)) (node (lf 15503777927) (lf 7527172402059630149686) (lf 15503777927) (lf 15503777927)) (node (lf 13282128667113555558440) (lf 792708304966385672) (lf 13282128667113555558440) (lf 13282128667113555558440))))) (node (node (node (node (lf 155655) (lf 8255266859) (lf 8707908112678497615880) (lf 155655)) (node (lf 105014031999119) (lf 3309867) (lf 9445795912016963928112) (lf 105014031999119)) (node (lf 33538930286629) (lf 102265856147496) (lf 33538930286629) (lf 33538930286629)) (node (lf 128106595131529) (lf 109964048269376) (lf 128106595131529) (lf 128106595131529))) (node (node (lf 110511187370119) (lf 136905641320661) (lf 9002857861673805905932) (lf 110511187370119)) (node (lf 57728185999397) (lf 3211601) (lf 57728185999397) (lf 57728185999397)) (node (lf 66524279119897) (lf 139650862661696) (lf 66524279119897) (lf 66524279119897)) (node (lf 1071970524325265550) (lf 950340894765252622) (lf 1071970524325265550) (lf 1071970524325265550))) (node (node (lf 96217938927759) (lf 17114816755) (lf 1153002877057695764) (lf 96217938927759)) (node (lf 97318390292645) (lf 3506559) (lf 97318390292645) (lf 97318390292645)) (node (lf 139100905971885) (lf 6862972514117985091624) (lf 139100905971885) (lf 139100905971885)) (node (lf 1777877) (lf 1044951123436044330) (lf 1777877) (lf 1777877))) (node (node (lf 83418980840614172431630340) (lf 17249067201) (lf 9445525690541763067942) (lf 83418980840614172431630340)) (node (lf 8781442908838841073806) (lf 7084261376612771282968) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 70922862567473) (lf 136350985551916) (lf 70922862567473) (lf 70922862567473)) (node (lf 1990891) (lf 1099008065611399276) (lf 1990891) (lf 1990891)))) (node (node (node (lf 2483134469) (lf 13429788191944845590572) (lf 9445372553860781031436) (lf 2483134469)) (node (lf 10773348927599102173188) (lf 3326259) (lf 1098981670956531768) (lf 10773348927599102173188)) (node (lf 134702322573477) (lf 136350985551916) (lf 134702322573477) (lf 134702322573477)) (node (lf 1053955576194228362) (lf 113263120072776) (lf 1053955576194228362) (lf 1053955576194228362))) (node (node (lf 1138699) (lf 9298262528114529304756) (lf 8560027918612425900046) (lf 1138699)) (node (lf 792726454291169416) (lf 3318163) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 34638576115755) (lf 138552693194836) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728595) (lf 950350790772703252) (lf 1728595) (lf 1728595))) (node (node (lf 1187857) (lf 114852565098911132447113276) (lf 6936741473815424745508) (lf 1187857)) (node (lf 130304812884133) (lf 113259361976336) (lf 130304812884133) (lf 130304812884133)) (node (lf 69823350956063) (lf 7084387486198430908456) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007699) (lf 950362887414054962) (lf 1007699) (lf 1007699))) (node (node (lf 1237015) (lf 3547567) (lf 6936768498711723900970) (lf 1237015)) (node (lf 11215908654132681310224) (lf 95667712540696) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1613893) (lf 9150404814656219037748) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 6493893499862860808200) (lf 15638241445) (lf 15638241445)))) (node (node (node (lf 1105927) (lf 69826438324303) (lf 747674507715854348) (lf 1105927)) (node (lf 30239724216359) (lf 3440955) (lf 8707718990081450033212) (lf 30239724216359)) (node (lf 34638441930791) (lf 109963242962996) (lf 34638441930791) (lf 34638441930791)) (node (lf 130305886871749) (lf 130856044576863) (lf 130305886871749) (lf 130305886871749))) (node (node (lf 42334217707533) (lf 16577781943) (lf 8707655914397899292686) (lf 42334217707533)) (node (lf 129204361732267) (lf 3244397) (lf 129204361732267) (lf 129204361732267)) (node (lf 138001528610987) (lf 6715389548831227346974) (lf 138001528610987) (lf 138001528610987)) (node (lf 9003002018649834406084) (lf 950352990869733412) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 5435957257) (lf 9335178535360133824700) (lf 846766893926121508) (lf 5435957257)) (node (lf 61026184060967) (lf 6715398548333900709904) (lf 61026184060967) (lf 61026184060967)) (node (lf 106115691372703) (lf 112161460944936) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810525) (lf 130849266360376) (lf 1810525) (lf 1810525))) (node (node (lf 3825410071) (lf 3178773) (lf 8707709972986590625834) (lf 3825410071)) (node (lf 864788446912512144) (lf 7379535382582227583000) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1026937276696404100) (lf 138550545711156) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16577798375) (lf 8707601867903835865096) (lf 16577798375) (lf 16577798375)))) (node (node (node (lf 22541666164743) (lf 16443662515) (lf 8560081960708442816524) (lf 22541666164743)) (node (lf 1035927981531652230) (lf 3260741) (lf 9445795923012080205892) (lf 1035927981531652230)) (node (lf 1107989974220062870) (lf 139650191573046) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 100949364644900102929465414) (lf 1071972718918615048) (lf 100949364644900102929465414) (lf 100949364644900102929465414))) (node (node (lf 918828891447050372) (lf 136905775554793) (lf 6936714443421567451156) (lf 918828891447050372)) (node (lf 24741897609229) (lf 3473785) (lf 24741897609229) (lf 24741897609229)) (node (lf 68723839311925) (lf 102265185058846) (lf 68723839311925) (lf 68723839311925)) (node (lf 2023641) (lf 950362886608748582) (lf 2023641) (lf 2023641))) (node (node (lf 936845489248256136) (lf 140204310388927) (lf 9002866882067200196644) (lf 936845489248256136)) (node (lf 131403519221927) (lf 116557896908816) (lf 131403519221927) (lf 131403519221927)) (node (lf 9371810785588751548590) (lf 98967589650476) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 14765719760) (lf 1098994320306765886) (lf 14765719760) (lf 14765719760))) (node (node (lf 2080595987) (lf 3178789) (lf 1153018270220484656) (lf 2080595987)) (node (lf 837769598330101906) (lf 92369580261406) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 40136939708425) (lf 9372062982216054931510) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835915977) (lf 8707655911099364409352) (lf 136904835915977) (lf 136904835915977))))) (node (node (node (node (lf 1138821) (lf 15906726091) (lf 9445795890026731372552) (lf 1138821)) (node (lf 104464276177038) (lf 3457327) (lf 882803388063350834) (lf 104464276177038)) (node (lf 64325255864357) (lf 116559507521576) (lf 64325255864357) (lf 64325255864357)) (node (lf 7969930299079227113608) (lf 9298077853035035983936) (lf 7969930299079227113608) (lf 7969930299079227113608))) (node (node (lf 92919001325701) (lf 134706483601589) (lf 8707908114877520871436) (lf 92919001325701)) (node (lf 57727649128457) (lf 3473749) (lf 57727649128457) (lf 57727649128457)) (node (lf 66524279021593) (lf 136352864600136) (lf 66524279021593) (lf 66524279021593)) (node (lf 44535523123217) (lf 950356287928270862) (lf 44535523123217) (lf 44535523123217))) (node (node (lf 113810124955787) (lf 16846250171) (lf 9002947938064399990804) (lf 113810124955787)) (node (lf 95119232770189) (lf 6198790635077291409424) (lf 95119232770189) (lf 95119232770189)) (node (lf 1135011022429913260) (lf 9371729708147047514152) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1777865) (lf 1153037514493132842) (lf 1777865) (lf 1777865))) (node (node (lf 117108257235091) (lf 17249018049) (lf 1062940778772758566) (lf 117108257235091)) (node (lf 35737416622125) (lf 6862945483724127797272) (lf 35737416622125) (lf 35737416622125)) (node (lf 8657575993) (lf 6863008546213539004462) (lf 8657575993) (lf 8657575993)) (node (lf 7852597349) (lf 5239505895649074839560) (lf 7852597349) (lf 7852597349)))) (node (node (node (lf 4630814725) (lf 130307900154029) (lf 7231790286609372577804) (lf 4630814725)) (node (lf 125905692598437) (lf 3359031) (lf 1098982770468175928) (lf 125905692598437)) (node (lf 134702859460757) (lf 105564793733166) (lf 134702859460757) (lf 134702859460757)) (node (lf 59928820162629) (lf 9298113888429124780108) (lf 59928820162629) (lf 59928820162629))) (node (node (lf 5033517067) (lf 8121147447) (lf 747675607227482126) (lf 5033517067)) (node (lf 1044931881915957384) (lf 3228003) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 94905178124558541550665754) (lf 2080894) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990867) (lf 116008409301012) (lf 1990867) (lf 1990867))) (node (node (lf 44531361898509) (lf 141304224768189) (lf 9445498667844487168036) (lf 44531361898509)) (node (lf 8707709976289488486564) (lf 138548129792016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 34638576082975) (lf 9297996775047603634216) (lf 34638576082975) (lf 34638576082975)) (node (lf 104576584825608356753915930) (lf 1044951123972915250) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 10268893331) (lf 3227913) (lf 9002803834970951778346) (lf 10268893331)) (node (lf 97318524526737) (lf 7084360455804573614104) (lf 97318524526737) (lf 97318524526737)) (node (lf 55531042086981) (lf 9298023803242437673012) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547845) (lf 666607515399782408) (lf 16443547845) (lf 16443547845)))) (node (node (node (lf 79187223900077411688054791) (lf 140203773485231) (lf 765688906225369100) (lf 79187223900077411688054791)) (node (lf 10847144912192706764806) (lf 3277117) (lf 9002947960054632546364) (lf 10847144912192706764806)) (node (lf 93696104730989123407855638) (lf 136351522422836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912724033677) (lf 950349690455752712) (lf 114912724033677) (lf 114912724033677))) (node (node (lf 9887797121270329483268) (lf 66528440393785) (lf 7231925395697705566222) (lf 9887797121270329483268)) (node (lf 129205167022219) (lf 3482023) (lf 129205167022219) (lf 129205167022219)) (node (lf 9224227824150620029082) (lf 9371720695450234617886) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9003002017000365523092) (lf 950363985986175012) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 97316511015053) (lf 70927023726655) (lf 1044925280483213348) (lf 97316511015053)) (node (lf 25841409253391) (lf 9150395787665754980368) (lf 25841409253391) (lf 25841409253391)) (node (lf 140200686117023) (lf 9371873823335123632168) (lf 140200686117023) (lf 140200686117023)) (node (lf 1810645) (lf 950367286131720252) (lf 1810645) (lf 1810645))) (node (node (lf 3825410057) (lf 3326229) (lf 9003056036550084984874) (lf 3825410057)) (node (lf 30240126951443) (lf 105563317338136) (lf 30240126951443) (lf 30240126951443)) (node (lf 6912811079) (lf 7527109351664846848054) (lf 6912811079) (lf 6912811079)) (node (lf 16040911047) (lf 747672308692598792) (lf 16040911047) (lf 16040911047)))) (node (node (node (lf 40134926016521) (lf 9224480056519836713138) (lf 801717703244398604) (lf 40134926016521)) (node (lf 22542605918217) (lf 3408201) (lf 9445831973799331790956) (lf 22542605918217)) (node (lf 66524279136309) (lf 116560715481146) (lf 66524279136309) (lf 66524279136309)) (node (lf 100949364644899552838074382) (lf 950350790235832332) (lf 100949364644899552838074382) (lf 100949364644899552838074382))) (node (node (lf 43432789811215) (lf 1153058410315284696) (lf 6567806583544469602324) (lf 43432789811215)) (node (lf 59926403964941) (lf 3219847) (lf 59926403964941) (lf 59926403964941)) (node (lf 95509714830349899919687724) (lf 109961766567966) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1728663) (lf 1044951123167608870) (lf 1728663) (lf 1728663))) (node (node (lf 3422773267) (lf 1153061708850118846) (lf 9003056033251550101540) (lf 3422773267)) (node (lf 105015105904807) (lf 94568200896536) (lf 105015105904807) (lf 105015105904807)) (node (lf 9371806279240076607646) (lf 9371765739143089799212) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 843877) (lf 1071972722945146948) (lf 843877) (lf 843877))) (node (node (lf 3959644171) (lf 3309861) (lf 8707709976285125509168) (lf 3959644171)) (node (lf 1089973376620322962) (lf 102265185058846) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 57729259970569) (lf 7822284280641524072506) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108474212521) (lf 855758700152291336) (lf 128108474212521) (lf 128108474212521))))) (node (node (node (node (lf 1204363) (lf 16040943787) (lf 6272532573176966791180) (lf 1204363)) (node (lf 4362330129) (lf 3260721) (lf 9002857882564526833714) (lf 4362330129)) (node (lf 64325524299797) (lf 139649252048936) (lf 64325524299797) (lf 64325524299797)) (node (lf 8560262142083443753096) (lf 9150539929242110165056) (lf 8560262142083443753096) (lf 8560262142083443753096))) (node (node (lf 110512261177481) (lf 139104664461525) (lf 9003074034455920082956) (lf 110512261177481)) (node (lf 128104447402149) (lf 3408215) (lf 128104447402149) (lf 128104447402149)) (node (lf 94300641405253634983526424) (lf 116561923440716) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14027448521) (lf 950363984509779982) (lf 14027448521) (lf 14027448521))) (node (node (lf 113811198697607) (lf 70926889558125) (lf 747687701855387684) (lf 113811198697607)) (node (lf 130303739125901) (lf 92368640737296) (lf 130303739125901) (lf 130303739125901)) (node (lf 35738356244527) (lf 6863008542915004121128) (lf 35738356244527) (lf 35738356244527)) (node (lf 14564270233) (lf 950362887279837232) (lf 14564270233) (lf 14564270233))) (node (node (lf 117110136316053) (lf 3195139) (lf 7231970444888118886438) (lf 117110136316053)) (node (lf 35737416622097) (lf 7822176175558769311768) (lf 35737416622097) (lf 35737416622097)) (node (lf 141300197744817) (lf 102266258800686) (lf 141300197744817) (lf 141300197744817)) (node (lf 7315693637) (lf 6272523563778688778248) (lf 7315693637) (lf 7315693637)))) (node (node (node (lf 13221568645) (lf 139104127393965) (lf 6493992581253686394892) (lf 13221568645)) (node (lf 99517413499013) (lf 3522871) (lf 1062977062656868408) (lf 99517413499013)) (node (lf 1098981675319574676) (lf 116559910174766) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 59928551661581) (lf 136353669906516) (lf 59928551661581) (lf 59928551661581))) (node (node (lf 13624254603) (lf 16712130803) (lf 8707610878401625505806) (lf 13624254603)) (node (lf 58827831894059) (lf 3178857) (lf 58827831894059) (lf 58827831894059)) (node (lf 105016045559963) (lf 6420223629252828135454) (lf 105016045559963) (lf 105016045559963)) (node (lf 64327672045637) (lf 950367283447365652) (lf 64327672045637) (lf 64327672045637))) (node (node (lf 44533509398543) (lf 141304224653533) (lf 8560081973902582349860) (lf 44533509398543)) (node (lf 8707709976289488437388) (lf 86871082516496) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 69823216672815) (lf 105564391079976) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810587) (lf 1153037515030003762) (lf 1810587) (lf 1810587))) (node (node (lf 10671546515) (lf 3195149) (lf 9002812842170206535722) (lf 10671546515)) (node (lf 106114751766697) (lf 9297969744653746339864) (lf 106114751766697) (lf 106114751766697)) (node (lf 11953940565911115702276) (lf 9150503893848021368884) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7449944167) (lf 6125057697579801018376) (lf 7449944167) (lf 7449944167)))) (node (node (node (lf 13355786375) (lf 1144045712696983758) (lf 8560054939110678544396) (lf 13355786375)) (node (lf 100616656707719) (lf 3375425) (lf 9003074060844199149628) (lf 100616656707719)) (node (lf 135802505322675) (lf 105565330604086) (lf 135802505322675) (lf 135802505322675)) (node (lf 130306960629901) (lf 950357387037261832) (lf 130306960629901) (lf 130306960629901))) (node (node (lf 95117487743109) (lf 66528305946681) (lf 1152999578522812430) (lf 95117487743109)) (node (lf 1053944578930204810) (lf 3277173) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1548349) (lf 6715425577628246376478) (lf 1548349) (lf 1548349)) (node (lf 729111) (lf 1062965521542905892) (lf 729111) (lf 729111))) (node (node (lf 114910844559503) (lf 115457138711701987074490430) (lf 1153011673150717988) (lf 114910844559503)) (node (lf 61026049777679) (lf 7379562399781945344016) (lf 61026049777679) (lf 61026049777679)) (node (lf 105015911243935) (lf 138549740404776) (lf 105015911243935) (lf 105015911243935)) (node (lf 16980353237) (lf 1071972722408276028) (lf 16980353237) (lf 16980353237))) (node (node (lf 119307280490633) (lf 3473689) (lf 801737494453698608) (lf 119307280490633)) (node (lf 11289920815357227335731) (lf 109961363914776) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 15503794375) (lf 9371783759039157452854) (lf 15503794375) (lf 15503794375)) (node (lf 9076870068535266164902) (lf 8781397851398063046664) (lf 9076870068535266164902) (lf 9076870068535266164902)))) (node (node (node (lf 79791760605864921497911300) (lf 68727597867061) (lf 1044912086343680012) (lf 79791760605864921497911300)) (node (lf 57727649128487) (lf 3391821) (lf 57727649128487) (lf 57727649128487)) (node (lf 31339772715033) (lf 139650460008506) (lf 31339772715033) (lf 31339772715033)) (node (lf 114912858267791) (lf 116007872430092) (lf 114912858267791) (lf 114912858267791))) (node (node (lf 43433863667727) (lf 2056315) (lf 792714902036152340) (lf 43433863667727)) (node (lf 33538393350157) (lf 3441021) (lf 33538393350157) (lf 33538393350157)) (node (lf 106115557187757) (lf 9298086841542593069086) (lf 106115557187757) (lf 106115557187757)) (node (lf 1108004269683425430) (lf 1153037514224697382) (lf 1108004269683425430) (lf 1108004269683425430))) (node (node (lf 12013723795) (lf 70927023841345) (lf 9445831934216913190948) (lf 12013723795)) (node (lf 131404458746027) (lf 105563317338136) (lf 131404458746027) (lf 131404458746027)) (node (lf 4362592317) (lf 109962706092076) (lf 4362592317) (lf 4362592317)) (node (lf 942183) (lf 1062965524495695952) (lf 942183) (lf 942183))) (node (node (lf 12550627475) (lf 3227943) (lf 9445588746434104508464) (lf 12550627475)) (node (lf 31339638579221) (lf 116558836432926) (lf 31339638579221) (lf 31339638579221)) (node (lf 99135754527527676485877768) (lf 9150485882748046737466) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1049465172316979368) (lf 1098953083654176776) (lf 1049465172316979368) (lf 1049465172316979368)))))) (node (node (node (node (node (lf 90117) (lf 7449976939) (lf 9445579717244617195528) (lf 90117)) (node (lf 4228112399) (lf 3195179) (lf 9003056039848619868208) (lf 4228112399)) (node (lf 29140480991253) (lf 95668786282536) (lf 29140480991253) (lf 29140480991253)) (node (lf 128106595147913) (lf 9298113878533520130106) (lf 128106595147913) (lf 128106595147913))) (node (node (lf 92918464454791) (lf 112434528969722038816768052) (lf 7231970430594467725324) (lf 92918464454791)) (node (lf 26940786647049) (lf 3408207) (lf 26940786647049) (lf 26940786647049)) (node (lf 66524816023605) (lf 1572928) (lf 66524816023605) (lf 66524816023605)) (node (lf 936862535504150670) (lf 1062965519932293132) (lf 936862535504150670) (lf 936862535504150670))) (node (node (lf 113809185431691) (lf 16980599027) (lf 846758097833099284) (lf 113809185431691)) (node (lf 59926403915789) (lf 3408255) (lf 59926403915789) (lf 59926403915789)) (node (lf 106115557138605) (lf 94569274638376) (lf 106115557138605) (lf 106115557138605)) (node (lf 8120901705) (lf 950363986388828202) (lf 8120901705) (lf 8120901705))) (node (node (lf 46732801155093) (lf 141304359002305) (lf 6936768496512700645414) (lf 46732801155093)) (node (lf 131404458745999) (lf 138548666662936) (lf 131404458745999) (lf 131404458745999)) (node (lf 4362575929) (lf 113261241024556) (lf 4362575929) (lf 4362575929)) (node (lf 1990885) (lf 1099005866588143720) (lf 1990885) (lf 1990885)))) (node (node (node (lf 2483101701) (lf 68726792478797) (lf 7231763265011608305676) (lf 2483101701)) (node (lf 10773132750418941878276) (lf 3227955) (lf 1044938474622779448) (lf 10773132750418941878276)) (node (lf 103915996995733) (lf 112161729380396) (lf 103915996995733) (lf 103915996995733)) (node (lf 13758980235) (lf 9298276011418640646208) (lf 13758980235) (lf 13758980235))) (node (node (lf 7379454317793297612932) (lf 9298276040563618513076) (lf 738668407972724750) (lf 7379454317793297612932)) (node (lf 128104984289445) (lf 3391835) (lf 128104984289445) (lf 128104984289445)) (node (lf 34638710399019) (lf 1687630) (lf 34638710399019) (lf 34638710399019)) (node (lf 14027432081) (lf 1098994317085540366) (lf 14027432081) (lf 14027432081))) (node (node (lf 7600842271574581174410) (lf 114852675792889672658419804) (lf 6494019616045590200356) (lf 7600842271574581174410)) (node (lf 130304812916909) (lf 102264245534736) (lf 130304812916909) (lf 130304812916909)) (node (lf 69823350956087) (lf 9150404808059149271080) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007709) (lf 1071972721602969648) (lf 1007709) (lf 1007709))) (node (node (lf 7822230218758660702340) (lf 3293443) (lf 8781695105466144456742) (lf 7822230218758660702340)) (node (lf 11215908654132681343016) (lf 7822194189957278826520) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1153027620231151792) (lf 6863008549512073887796) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15906709733) (lf 8559919828922833928200) (lf 15906709733) (lf 15906709733)))) (node (node (node (lf 13221666949) (lf 9298226494919463764140) (lf 8707601870102859120652) (lf 13221666949)) (node (lf 1026919682362613892) (lf 3326265) (lf 1153051255569743928) (lf 1026919682362613892)) (node (lf 34638441930803) (lf 100067638165556) (lf 34638441930803) (lf 34638441930803)) (node (lf 100344827939109294114897932) (lf 116009886015530) (lf 100344827939109294114897932) (lf 100344827939109294114897932))) (node (node (lf 13624500363) (lf 16577880247) (lf 8707628892800135020558) (lf 13624500363)) (node (lf 10994736881380318601226) (lf 3342697) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 105015911276715) (lf 7600815249972386922526) (lf 105015911276715) (lf 105015911276715)) (node (lf 102762974708232082422267924) (lf 1098994317488193556) (lf 102762974708232082422267924) (lf 102762974708232082422267924))) (node (node (lf 5435957261) (lf 9445872513900345131196) (lf 7231925407792333471780) (lf 5435957261)) (node (lf 61026184060971) (lf 7379454313390888255504) (lf 61026184060971) (lf 61026184060971)) (node (lf 106115691405471) (lf 109962437656616) (lf 106115691405471) (lf 106115691405471)) (node (lf 1663131) (lf 116012436029496) (lf 1663131) (lf 1663131))) (node (node (lf 6715326495144419672198) (lf 3211535) (lf 1153014971685601322) (lf 6715326495144419672198)) (node (lf 864788446912544936) (lf 7822239225953552613400) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1026937276964864197) (lf 9298113875234985246772) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7986798631) (lf 6936714436824497684488) (lf 7986798631) (lf 7986798631)))) (node (node (node (lf 13356032135) (lf 7852679219) (lf 6936768482219049484300) (lf 13356032135)) (node (lf 1035927981531660455) (lf 3178821) (lf 9445669822222513602628) (lf 1035927981531660455)) (node (lf 1107989974220161190) (lf 1490998) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8707854107422429315212) (lf 950373879711924232) (lf 8707854107422429315212) (lf 8707854107422429315212))) (node (node (lf 918813498284261508) (lf 113643491687329514818043960) (lf 9445831922122285285390) (lf 918813498284261508)) (node (lf 26941055131661) (lf 3408249) (lf 26941055131661) (lf 26941055131661)) (node (lf 68723570860085) (lf 9150404802561591132190) (lf 68723570860085) (lf 68723570860085)) (node (lf 103367511432038938879508502) (lf 950356289538883622) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 792713258540826760) (lf 141304358887615) (lf 9445579732637779984420) (lf 792713258540826760)) (node (lf 131403519221931) (lf 112159850332176) (lf 131403519221931) (lf 131403519221931)) (node (lf 140200551833759) (lf 95669054717996) (lf 140200551833759) (lf 140200551833759)) (node (lf 17248788689) (lf 1044951124778221630) (lf 17248788689) (lf 17248788689))) (node (node (lf 118757524684936) (lf 3473695) (lf 1044931877552980016) (lf 118757524684936)) (node (lf 102816485367955) (lf 136349643374616) (lf 102816485367955) (lf 102816485367955)) (node (lf 1035941177416278150) (lf 9298059833138968330294) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 108807751456828358694338600) (lf 6936768480020026228744) (lf 108807751456828358694338600) (lf 108807751456828358694338600))))) (node (node (node (node (lf 155659) (lf 7181262891) (lf 8781695088973470040072) (lf 155659)) (node (lf 87421510402190) (lf 3326251) (lf 9445804919216218685488) (lf 87421510402190)) (node (lf 33538930286613) (lf 105564391079976) (lf 33538930286613) (lf 33538930286613)) (node (lf 128107668971721) (lf 9150485886046581620800) (lf 128107668971721) (lf 128107668971721))) (node (node (lf 110512261111943) (lf 136905641320629) (lf 9445579719443640451084) (lf 110512261111943)) (node (lf 57727112224777) (lf 3375445) (lf 57727112224777) (lf 57727112224777)) (node (lf 35737953443865) (lf 112163608428616) (lf 35737953443865) (lf 35737953443865)) (node (lf 1712209) (lf 950349690858405902) (lf 1712209) (lf 1712209))) (node (node (lf 113810124972175) (lf 17114816747) (lf 8707709960891962720276) (lf 113810124972175)) (node (lf 97318390292621) (lf 3539327) (lf 97318390292621) (lf 97318390292621)) (node (lf 864795044787683500) (lf 7084333443002902364200) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 14564368585) (lf 1062965521945559082) (lf 14564368585) (lf 14564368585))) (node (node (lf 10182981059645083369476) (lf 17249050873) (lf 846767993437749286) (lf 10182981059645083369476)) (node (lf 8781505959783715651726) (lf 7379409281792660979736) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8657575997) (lf 138550008840236) (lf 8657575997) (lf 8657575997)) (node (lf 133056612319460) (lf 1153051261139943532) (lf 133056612319460) (lf 133056612319460)))) (node (node (node (lf 4630618117) (lf 13429720636300764741676) (lf 6493920523659648335884) (lf 4630618117)) (node (lf 10773348927599370608644) (lf 3424565) (lf 1153024867290284088) (lf 10773348927599370608644)) (node (lf 134702322573461) (lf 139649520484396) (lf 134702322573461) (lf 134702322573461)) (node (lf 1679437) (lf 138551887888456) (lf 1679437) (lf 1679437))) (node (node (lf 1006739467) (lf 9298276040562678857908) (lf 8707601871202370748430) (lf 1006739467)) (node (lf 1044931881915957412) (lf 3514795) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 32439015923739) (lf 139652204838996) (lf 32439015923739) (lf 32439015923739)) (node (lf 696403) (lf 950352989795991572) (lf 696403) (lf 696403))) (node (node (lf 9346855575561) (lf 114852675792886373586534460) (lf 7010528450110397169700) (lf 9346855575561)) (node (lf 130303739076749) (lf 116557896908816) (lf 130303739076749) (lf 130303739076749)) (node (lf 34638576148527) (lf 7822257249148155150376) (lf 34638576148527) (lf 34638576148527)) (node (lf 1007691) (lf 950363986925699122) (lf 1007691) (lf 1007691))) (node (node (lf 2080579607) (lf 3358983) (lf 7010555475006696325162) (lf 2080579607)) (node (lf 11215908654132547092496) (lf 9150368770466037219352) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 46734412161093) (lf 7527136372163099492404) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 639585917635510280) (lf 16443613413) (lf 16443613413)))) (node (node (node (lf 1006706695) (lf 69826438291535) (lf 8560036924712169029644) (lf 1006706695)) (node (lf 10846928735012546469894) (lf 3506491) (lf 9002866895261339729980) (lf 10846928735012546469894)) (node (lf 34638307680295) (lf 112162266251316) (lf 34638307680295) (lf 34638307680295)) (node (lf 112713566560397) (lf 950336496316022792) (lf 112713566560397) (lf 112713566560397))) (node (node (lf 9887652990688889487364) (lf 9372063017957968363702) (lf 8781442890692871716878) (lf 9887652990688889487364)) (node (lf 102815948431499) (lf 3309933) (lf 102815948431499) (lf 102815948431499)) (node (lf 102816351084699) (lf 7527046288075924013086) (lf 102816351084699) (lf 102816351084699)) (node (lf 8117540287063797563540) (lf 950357388916310052) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 44533509398537) (lf 9445872510601273245884) (lf 855774093315080228) (lf 44533509398537)) (node (lf 34637904994319) (lf 9150368766067990708240) (lf 34637904994319) (lf 34637904994319)) (node (lf 140200686117047) (lf 9150503887250951602216) (lf 140200686117047) (lf 140200686117047)) (node (lf 6241820749) (lf 130856044576824) (lf 6241820749) (lf 6241820749))) (node (node (lf 1677893641) (lf 3227925) (lf 9445579735936314867754) (lf 1677893641)) (node (lf 864788446778294416) (lf 7527109335172172431384) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1026937276964839556) (lf 139650057355316) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15638257863) (lf 8781388844198808289288) (lf 15638257863) (lf 15638257863)))) (node (node (node (lf 40133852209159) (lf 16846348531) (lf 8707655913298387664908) (lf 40133852209159)) (node (lf 1384489) (lf 3293509) (lf 8707908152260916215888) (lf 1384489)) (node (lf 35737953558581) (lf 105565599039546) (lf 35737953558581) (lf 35737953558581)) (node (lf 100948774286038799349235726) (lf 1098994316682887176) (lf 100948774286038799349235726) (lf 100948774286038799349235726))) (node (node (lf 918828891648401540) (lf 141303956283625) (lf 9002749779680795328532) (lf 918828891648401540)) (node (lf 59926403964965) (lf 3506553) (lf 59926403964965) (lf 59926403964965)) (node (lf 68723839311917) (lf 9150422816960100646942) (lf 68723839311917) (lf 68723839311917)) (node (lf 1777815) (lf 950363986120392742) (lf 1777815) (lf 1777815))) (node (node (lf 936845489248239752) (lf 1153061709118619886) (lf 9002947946860493013028) (lf 936845489248239752)) (node (lf 105015240155279) (lf 138548129792016) (lf 105015240155279) (lf 105015240155279)) (node (lf 9371810785588751548574) (lf 6863008545114027376684) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 17181671640) (lf 950373883738456132) (lf 17181671640) (lf 17181671640))) (node (node (lf 2080595979) (lf 3195173) (lf 7010609521500759752752) (lf 2080595979)) (node (lf 1089973376620331187) (lf 94568603549726) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 57729259986953) (lf 9372080996614564446262) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915945) (lf 9445525674049088651272) (lf 136904835915945) (lf 136904835915945))))) (node (node (node (node (lf 1204357) (lf 15906726059) (lf 9445831918823750402056) (lf 1204357)) (node (lf 855771350710796430) (lf 3178801) (lf 1098976173398360114) (lf 855771350710796430)) (node (lf 64325255864341) (lf 1376296) (lf 64325255864341) (lf 64325255864341)) (node (lf 8560226109437932765320) (lf 113262583201856) (lf 8560226109437932765320) (lf 8560226109437932765320))) (node (node (lf 110512261111941) (lf 139104933028021) (lf 9003056020057410568204) (lf 110512261111941)) (node (lf 57728185999369) (lf 3490133) (lf 57728185999369) (lf 57728185999369)) (node (lf 94298575369917379513745432) (lf 138551887888456) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 44535388905489) (lf 950357387439915022) (lf 44535388905489) (lf 44535388905489))) (node (node (lf 113811198697611) (lf 9372081034555501134010) (lf 9445831925420820168724) (lf 113811198697611)) (node (lf 130303739125925) (lf 83572547584016) (lf 130303739125925) (lf 130303739125925)) (node (lf 1135012671898681516) (lf 7379508369780556333096) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 2040025) (lf 950357389721616432) (lf 2040025) (lf 2040025))) (node (node (lf 117110136283283) (lf 1157564759124410560) (lf 1071947978161717286) (lf 117110136283283)) (node (lf 26941189365777) (lf 7084306412609045069848) (lf 26941189365777) (lf 26941189365777)) (node (lf 96718788228421268288241712) (lf 7084369475098456277038) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7047258181) (lf 5460866824533992112136) (lf 7047258181) (lf 7047258181)))) (node (node (node (lf 9463472261) (lf 139104127590605) (lf 8707529812508821061644) (lf 9463472261)) (node (lf 99517145063557) (lf 3408183) (lf 1153025966801928248) (lf 99517145063557)) (node (lf 134702322458773) (lf 109962840309806) (lf 134702322458773) (lf 134702322458773)) (node (lf 44535388872717) (lf 9371900864724097204300) (lf 44535388872717) (lf 44535388872717))) (node (node (lf 9597722763) (lf 8523800691) (lf 6936723447322287325198) (lf 9597722763)) (node (lf 1044931881915941000) (lf 3260771) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 94905178124558541550600218) (lf 138555109113976) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1728659) (lf 81370236256276) (lf 1728659) (lf 1728659))) (node (node (lf 1140973577) (lf 139105067245805) (lf 792723698129174564) (lf 1140973577)) (node (lf 8707655931444491223180) (lf 139647641436176) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 69823216705583) (lf 9371783751342576058408) (lf 69823216705583) (lf 69823216705583)) (node (lf 1810643) (lf 1062965522482430002) (lf 1810643) (lf 1810643))) (node (node (lf 10671562903) (lf 3293449) (lf 9445525692740786323498) (lf 10671562903)) (node (lf 106114751783081) (lf 7379508360984463310872) (lf 106114751783081) (lf 106114751783081)) (node (lf 46734412128261) (lf 109963242962996) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443547813) (lf 6936642379230459625480) (lf 16443547813) (lf 16443547813)))) (node (node (node (lf 9597689991) (lf 140203773452495) (lf 6936741460621285212172) (lf 9597689991)) (node (lf 100617059377319) (lf 3309885) (lf 8707908141265799938108) (lf 100617059377319)) (node (lf 93696104730989123407757334) (lf 138550545711156) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 130306155323533) (lf 950350789967396872) (lf 130306155323533) (lf 130306155323533))) (node (node (lf 95117487743115) (lf 70926621122665) (lf 9002812826777043746830) (lf 95117487743115)) (node (lf 837765199746654346) (lf 3178869) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 9224227824150619963546) (lf 95668115193886) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 729171) (lf 950367284521107492) (lf 729171) (lf 729171))) (node (node (lf 114908697059469) (lf 115457138711704186634747998) (lf 1062939679261130788) (lf 114908697059469)) (node (lf 61026049810471) (lf 9150404794865009737744) (lf 61026049810471) (lf 61026049810471)) (node (lf 105015911309487) (lf 116559507521576) (lf 105015911309487) (lf 105015911309487)) (node (lf 1810637) (lf 950373883201585212) (lf 1810637) (lf 1810637))) (node (node (lf 5972893705) (lf 3375385) (lf 9445777894319919530026) (lf 5972893705)) (node (lf 32439284424723) (lf 9150449835259330035736) (lf 32439284424723) (lf 32439284424723)) (node (lf 6912860231) (lf 7822257256844736544822) (lf 6912860231) (lf 6912860231)) (node (lf 16040911015) (lf 6936723444023752441864) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 40134926082057) (lf 2007157) (lf 6936777489418304241676) (lf 40134926082057)) (node (lf 57727112241189) (lf 3424585) (lf 57727112241189) (lf 57727112241189)) (node (lf 35737953558569) (lf 1523770) (lf 35737953558569) (lf 35737953558569)) (node (lf 131405666967755) (lf 950352989259120652) (lf 131405666967755) (lf 131405666967755))) (node (node (lf 43433863553039) (lf 1121531563521933528) (lf 765693304271880212) (lf 43433863553039)) (node (lf 33538393350181) (lf 3375485) (lf 33538393350181) (lf 33538393350181)) (node (lf 11658900734477227950124) (lf 7822338308443889827870) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 2023623) (lf 1062965521677123622) (lf 2023623) (lf 2023623))) (node (node (lf 10134659219) (lf 1148555360443678910) (lf 9445777891021384646692) (lf 10134659219)) (node (lf 96218744414351) (lf 98966247473176) (lf 96218744414351) (lf 96218744414351)) (node (lf 1581121) (lf 7527109346167288709164) (lf 1581121) (lf 1581121)) (node (lf 876645) (lf 1098994320709419076) (lf 876645) (lf 876645))) (node (node (lf 10671579283) (lf 3326245) (lf 9002857881465015205936) (lf 10671579283)) (node (lf 1482805) (lf 105563719991326) (lf 1482805) (lf 1482805)) (node (lf 57729796874249) (lf 105565599039546) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835670185) (lf 1044909887320424456) (lf 136904835670185) (lf 136904835670185))))) (node (node (node (node (lf 80273610948740) (lf 16846250155) (lf 6493893502061884063756) (lf 80273610948740)) (node (lf 4362280977) (lf 3309873) (lf 9445579740334361378866) (lf 4362280977)) (node (lf 64324987297813) (lf 95669054717996) (lf 64324987297813) (lf 64324987297813)) (node (lf 1663051) (lf 9298113881832055013440) (lf 1663051) (lf 1663051))) (node (node (lf 110512261243017) (lf 139104664461493) (lf 9445795892225754628108) (lf 110512261243017)) (node (lf 97318121824393) (lf 3424599) (lf 97318121824393) (lf 97318121824393)) (node (lf 94300641436780481776779288) (lf 1671244) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 114912858284177) (lf 950367283044712462) (lf 114912858284177) (lf 114912858284177))) (node (node (lf 113811198828687) (lf 70926889558077) (lf 6936723459416915230756) (lf 113811198828687)) (node (lf 103915728511141) (lf 94567664025616) (lf 103915728511141) (lf 103915728511141)) (node (lf 35738356244511) (lf 7084369471799921393704) (lf 35738356244511) (lf 35738356244511)) (node (lf 16711884953) (lf 950363986791481392) (lf 16711884953) (lf 16711884953))) (node (node (lf 117110136283269) (lf 3227907) (lf 8560136018197622521894) (lf 117110136283269)) (node (lf 26941055115281) (lf 9150341748868272947224) (lf 26941055115281) (lf 26941055115281)) (node (lf 141300197728433) (lf 9150422825756193669166) (lf 141300197728433) (lf 141300197728433)) (node (lf 7315693605) (lf 6493884492663606050824) (lf 7315693605) (lf 7315693605)))) (node (node (node (lf 10000375941) (lf 1135037413930598604) (lf 6567779557548658819084) (lf 10000375941)) (node (lf 125906229502117) (lf 3178809) (lf 1071984262045827128) (lf 125906229502117)) (node (lf 1098977826827436180) (lf 1425454) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 100344827939109294114947140) (lf 138552693194836) (lf 100344827939109294114947140) (lf 100344827939109294114947140))) (node (node (lf 10403045515) (lf 17114800375) (lf 9002758783581515202574) (lf 10403045515)) (node (lf 10994520702001000833034) (lf 3211625) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 103916399648939) (lf 6715371534432717832222) (lf 103916399648939) (lf 103916399648939)) (node (lf 64327135043605) (lf 950373880517230612) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 1140957193) (lf 141304224653501) (lf 8707655926492527198244) (lf 1140957193)) (node (lf 1433647) (lf 9150296708473952649232) (lf 1433647) (lf 1433647)) (node (lf 69823216672799) (lf 9150449844055423057960) (lf 69823216672799) (lf 69823216672799)) (node (lf 1728715) (lf 103359663538232) (lf 1728715) (lf 1728715))) (node (node (lf 12282159251) (lf 3244301) (lf 846770192461004842) (lf 12282159251)) (node (lf 97318390276241) (lf 6863008534118911098904) (lf 97318390276241) (lf 97318390276241)) (node (lf 117111747322053) (lf 9298077846437966217268) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274535) (lf 6272631650169745866760) (lf 7047274535) (lf 7047274535)))) (node (node (node (lf 10134610055) (lf 1144045712696983726) (lf 8707628891700623392780) (lf 10134610055)) (node (lf 127005875314855) (lf 3408193) (lf 9445795918614033694780) (lf 127005875314855)) (node (lf 100617327796375) (lf 109963377180726) (lf 100617327796375) (lf 100617327796375)) (node (lf 8707854109071898132676) (lf 116007603994632) (lf 8707854109071898132676) (lf 8707854109071898132676))) (node (node (lf 112709673787525) (lf 70926621024313) (lf 8707709957593427836942) (lf 112709673787525)) (node (lf 1053944579064422538) (lf 3309941) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 35738222026805) (lf 98966650126366) (lf 35738222026805) (lf 35738222026805)) (node (lf 974931) (lf 1071972720797663268) (lf 974931) (lf 974931))) (node (node (lf 97316510998665) (lf 115457101795695841518534718) (lf 7674692301558441803812) (lf 97316510998665)) (node (lf 91277957943850287122137102) (lf 7527136352371890192400) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 140200551866543) (lf 139649252048936) (lf 140200551866543) (lf 140200551866543)) (node (lf 16980353229) (lf 1098994320172548156) (lf 16980353229) (lf 16980353229))) (node (node (lf 84122707067016) (lf 3522841) (lf 6936777509209513541680) (lf 84122707067016)) (node (lf 11289920813158069854226) (lf 7822338305145354944536) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 13490512007) (lf 7527136373262611120182) (lf 13490512007) (lf 13490512007)) (node (lf 1908841) (lf 9445480638052814864392) (lf 1908841) (lf 1908841)))) (node (node (node (lf 79791760605869319544422404) (lf 66528305913909) (lf 1062926485121597452) (lf 79791760605869319544422404)) (node (lf 31338833174537) (lf 3440973) (lf 31338833174537) (lf 31338833174537)) (node (lf 66524279136297) (lf 109964048269376) (lf 66524279136297) (lf 66524279136297)) (node (lf 131405666967695) (lf 950362884863918092) (lf 131405666967695) (lf 131405666967695))) (node (node (lf 81604190059559036492267526) (lf 8523849851) (lf 6936768486617095995412) (lf 81604190059559036492267526)) (node (lf 59927477755949) (lf 3506557) (lf 59927477755949) (lf 59927477755949)) (node (lf 139101174472891) (lf 9371873817837565493278) (lf 139101174472891) (lf 139101174472891)) (node (lf 1777753) (lf 950356289807319082) (lf 1777753) (lf 1777753))) (node (node (lf 12013756563) (lf 70927023808577) (lf 6494019617145101828134) (lf 12013756563)) (node (lf 131403384971407) (lf 112160387203096) (lf 131403384971407) (lf 131403384971407)) (node (lf 35738356228145) (lf 7822338316140471222316) (lf 35738356228145) (lf 35738356228145)) (node (lf 942187) (lf 1071972723750453328) (lf 942187) (lf 942187))) (node (node (lf 12550627467) (lf 3260711) (lf 8707746005082144538672) (lf 12550627467)) (node (lf 64325255864371) (lf 1294366) (lf 64325255864371) (lf 64325255864371)) (node (lf 99135754527527676485861384) (lf 9298059835337991585850) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9150634525732254580904) (lf 1152996279987929096) (lf 9150634525732254580904) (lf 9150634525732254580904)))))) (node (node (node (node (node (lf 155653) (lf 7315742763) (lf 8560145008904202862600) (lf 155653)) (node (lf 86441664369572064459407374) (lf 3244331) (lf 9445777897618454413360) (lf 86441664369572064459407374)) (node (lf 64324987412517) (lf 98967321215016) (lf 64324987412517) (lf 64324987412517)) (node (lf 128107132035269) (lf 139650460008506) (lf 128107132035269) (lf 128107132035269))) (node (node (lf 110510650499207) (lf 112434676543674628493180980) (lf 8560136003903971360780) (lf 110510650499207)) (node (lf 57727649128485) (lf 3440975) (lf 57727649128485) (lf 57727649128485)) (node (lf 31339638497305) (lf 136352327729216) (lf 31339638497305) (lf 31339638497305)) (node (lf 1071971074416656526) (lf 1071972719187050508) (lf 1071971074416656526) (lf 1071971074416656526))) (node (node (lf 87420906365063) (lf 16980599019) (lf 1062930883168108564) (lf 87420906365063)) (node (lf 59927477723149) (lf 3441023) (lf 59927477723149) (lf 59927477723149)) (node (lf 139101174472885) (lf 6641611585233067819048) (lf 139101174472885) (lf 139101174472885)) (node (lf 5973286937) (lf 950367284923760682) (lf 5973286937) (lf 5973286937))) (node (node (lf 46732801122309) (lf 17249067257) (lf 8560081975002093977638) (lf 46732801122309)) (node (lf 7010555477762724118670) (lf 139648178307096) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 70922862567481) (lf 9150539918246993887276) (lf 70922862567481) (lf 70922862567481)) (node (lf 1925351) (lf 1153049062116687976) (lf 1925351) (lf 1925351)))) (node (node (node (lf 4630585349) (lf 68726792429645) (lf 8559928838321111941132) (lf 4630585349)) (node (lf 10773348927599370633253) (lf 3277107) (lf 1062952873400696888) (lf 10773348927599370633253)) (node (lf 134702859460787) (lf 116559775957036) (lf 134702859460787) (lf 134702859460787)) (node (lf 15772278987) (lf 112163608428616) (lf 15772278987) (lf 15772278987))) (node (node (lf 7379454317793767399558) (lf 9298276040563618382004) (lf 6936714440123032567822) (lf 7379454317793767399558)) (node (lf 128104447385737) (lf 3440987) (lf 128104447385737) (lf 128104447385737)) (node (lf 33539064487979) (lf 138552290541646) (lf 33539064487979) (lf 33539064487979)) (node (lf 14027399313) (lf 1153037512614084622) (lf 14027399313) (lf 14027399313))) (node (node (lf 7600842271574581174406) (lf 114852675792889672658288700) (lf 6567806592340562624548) (lf 7600842271574581174406)) (node (lf 130304007577741) (lf 105562780467216) (lf 130304007577741) (lf 130304007577741)) (node (lf 35738356146207) (lf 9297978760649094119464) (lf 35738356146207) (lf 35738356146207)) (node (lf 761883) (lf 1098994319367241776) (lf 761883) (lf 761883))) (node (node (lf 954862087049461892) (lf 3318163) (lf 9445777892120896274470) (lf 954862087049461892)) (node (lf 11215841098488869093392) (lf 94568200896536) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 140750441922736) (lf 7084369478396991160372) (lf 140750441922736) (lf 140750441922736)) (node (lf 16443580645) (lf 8707493781512778776584) (lf 16443580645) (lf 16443580645)))) (node (node (node (lf 13221798021) (lf 1135037413527748780) (lf 9445471633052583362572) (lf 13221798021)) (node (lf 1026919682631049348) (lf 3359035) (lf 1099009158747635768) (lf 1026919682631049348)) (node (lf 31339772796967) (lf 102266661453876) (lf 31339772796967) (lf 31339772796967)) (node (lf 114912724082885) (lf 116010288668720) (lf 114912724082885) (lf 114912724082885))) (node (node (lf 7453250302387237781643) (lf 17114783975) (lf 792711603501269006) (lf 7453250302387237781643)) (node (lf 102816082665643) (lf 3178861) (lf 102816082665643) (lf 102816082665643)) (node (lf 105015911276699) (lf 92369580261406) (lf 105015911276699) (lf 105015911276699)) (node (lf 121510330671253) (lf 1153037513016737812) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 44533509398541) (lf 9445872513900345000124) (lf 9002812838871671652388) (lf 44533509398541)) (node (lf 34637904994343) (lf 9297915697060171284496) (lf 34637904994343) (lf 34637904994343)) (node (lf 140200686117051) (lf 9150485872852442087464) (lf 140200686117051) (lf 140200686117051)) (node (lf 2056347) (lf 127557509644344) (lf 2056347) (lf 2056347))) (node (node (lf 1253401) (lf 3260687) (lf 7010609518202224869418) (lf 1253401)) (node (lf 797232803100295312) (lf 9150404799263056248856) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 954875284611965060) (lf 9371900851529957670964) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 6912794663) (lf 7010501413119470108680) (lf 6912794663) (lf 6912794663)))) (node (node (node (lf 7305658333200028598407) (lf 16577896691) (lf 7010555458514021908492) (lf 7305658333200028598407)) (node (lf 1035923583082487942) (lf 3195205) (lf 8707908145663846449220) (lf 1035923583082487942)) (node (lf 1107989974220161174) (lf 136351656640566) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8707854109071898083468) (lf 1044951121154342920) (lf 8707854109071898083468) (lf 8707854109071898083468))) (node (node (lf 7527046280383705464964) (lf 113643749955258445145505848) (lf 6567779561946705330196) (lf 7527046280383705464964)) (node (lf 59926672416811) (lf 3424633) (lf 59926672416811) (lf 59926672416811)) (node (lf 68723570860077) (lf 9371765731446508404766) (lf 68723570860077) (lf 68723570860077)) (node (lf 1777875) (lf 950357389050527782) (lf 1777875) (lf 1777875))) (node (node (lf 936828446616682632) (lf 140204578889919) (lf 8560145024297365651492) (lf 936828446616682632)) (node (lf 105015240155303) (lf 113259361976336) (lf 105015240155303) (lf 105015240155303)) (node (lf 140200551768223) (lf 9150368781461153497132) (lf 140200551768223) (lf 140200551768223)) (node (lf 17248755921) (lf 1062965523287736382) (lf 17248755921) (lf 17248755921))) (node (node (lf 118757524668552) (lf 3490079) (lf 1062946276330897456) (lf 118757524668552)) (node (lf 133603213615283) (lf 138548666662936) (lf 133603213615283) (lf 133603213615283)) (node (lf 1646665) (lf 9298077847537477845046) (lf 1646665) (lf 1646665)) (node (lf 13282196222757367775272) (lf 7010555456314998652936) (lf 13282196222757367775272) (lf 13282196222757367775272))))) (node (node (node (node (lf 1161938600137375748) (lf 16040960235) (lf 9445777875628221857800) (lf 1161938600137375748)) (node (lf 104464276209814) (lf 3375405) (lf 9445831940813982957616) (lf 104464276209814)) (node (lf 64325524332597) (lf 109962437656616) (lf 64325524332597) (lf 64325524332597)) (node (lf 128107132035209) (lf 7822338327135587500096) (lf 128107132035209) (lf 128107132035209))) (node (node (lf 84122371432581) (lf 139104664576213) (lf 8707718963693170966540) (lf 84122371432581)) (node (lf 31339370061833) (lf 3391829) (lf 31339370061833) (lf 31339370061833)) (node (lf 66524816023593) (lf 116561655005256) (lf 66524816023593) (lf 66524816023593)) (node (lf 44535523156041) (lf 950350790370050062) (lf 44535523156041) (lf 44535523156041))) (node (node (lf 113811198713999) (lf 17114816699) (lf 9002857866071852417044) (lf 113811198713999)) (node (lf 130304007577771) (lf 83572547584016) (lf 130304007577771) (lf 130304007577771)) (node (lf 1135012671898730676) (lf 7600842277067709333544) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 16711885013) (lf 1071972721200316458) (lf 16711885013) (lf 16711885013))) (node (node (lf 10182981059645284720644) (lf 141304224751809) (lf 855775192826708006) (lf 10182981059645284720644)) (node (lf 8781505959783715618958) (lf 6420223625954293252120) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 4362543153) (lf 139649520484396) (lf 4362543153) (lf 4362543153)) (node (lf 1876069) (lf 1099009165123027054) (lf 1876069) (lf 1876069)))) (node (node (node (lf 2483200005) (lf 110016824868412175078228012) (lf 666609714423037964) (lf 2483200005)) (node (lf 99517413531813) (lf 3506485) (lf 882809985133166648) (lf 99517413531813)) (node (lf 103915996881045) (lf 100067235512366) (lf 103915996881045) (lf 103915996881045)) (node (lf 44535388921869) (lf 113263388508236) (lf 44535388921869) (lf 44535388921869))) (node (node (lf 2885787659) (lf 2023543) (lf 9445471634152094990350) (lf 2885787659)) (node (lf 8560081976655523119240) (lf 3162467) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 94902964506261946789871642) (lf 2031736) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 942163) (lf 950356288330924052) (lf 942163) (lf 942163))) (node (node (lf 1140973581) (lf 141304224768245) (lf 8560054952304818077732) (lf 1140973581)) (node (lf 130304812884109) (lf 1179664) (lf 130304812884109) (lf 130304812884109)) (node (lf 34638576148511) (lf 102265856147496) (lf 34638576148511) (lf 34638576148511)) (node (lf 614427) (lf 950367285460631602) (lf 614427) (lf 614427))) (node (node (lf 3691192343) (lf 3178761) (lf 8560081977201117233194) (lf 3691192343)) (node (lf 97318524526761) (lf 6715425574329711493144) (lf 97318524526761) (lf 97318524526761)) (node (lf 55531042054213) (lf 7822284277342989189172) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906676933) (lf 6936615357632695353352) (lf 15906676933) (lf 15906676933)))) (node (node (node (lf 2617319431) (lf 69826438094895) (lf 6494019602851450667020) (lf 2617319431)) (node (lf 10847144912193109426215) (lf 3178813) (lf 9445588753031174275132) (lf 10847144912193109426215)) (node (lf 93694038668630720082395158) (lf 116560312827956) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 130305886871693) (lf 950337595827666952) (lf 130305886871693) (lf 130305886871693))) (node (node (lf 81000834017446539126980612) (lf 2039929) (lf 9445525677347623534606) (lf 81000834017446539126980612)) (node (lf 129205167038635) (lf 3342701) (lf 129205167038635) (lf 129205167038635)) (node (lf 7010609527555859234970) (lf 7600833264370896437278) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9003002018649834406036) (lf 116009483042852) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 5436219409) (lf 2089087) (lf 882795691481956388) (lf 5436219409)) (node (lf 61027123601455) (lf 9371729694952907980816) (lf 61027123601455) (lf 61027123601455)) (node (lf 106115691307167) (lf 9298077839840896450600) (lf 106115691307167) (lf 106115691307167)) (node (lf 8389369941) (lf 134154579509304) (lf 8389369941) (lf 8389369941))) (node (node (lf 3825410069) (lf 3277077) (lf 8707718980185845383210) (lf 3825410069)) (node (lf 1466419) (lf 7822257240352062128152) (lf 1466419) (lf 1466419)) (node (lf 1630279) (lf 7084387493895012302902) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 9445471630853560107016) (lf 15638257831) (lf 15638257831)))) (node (node (node (lf 22541666230281) (lf 16577880243) (lf 9002803818478277361676) (lf 22541666230281)) (node (lf 26940786663461) (lf 3342661) (lf 9003074085033454960744) (lf 26940786663461)) (node (lf 31339772813353) (lf 109963645616186) (lf 31339772813353) (lf 31339772813353)) (node (lf 100949364644900102929465358) (lf 950337596096102412) (lf 100949364644900102929465358) (lf 100949364644900102929465358))) (node (node (lf 1171471) (lf 9445854497302812360920) (lf 9445471637450629873684) (lf 1171471)) (node (lf 33538124898317) (lf 3539321) (lf 33538124898317) (lf 33538124898317)) (node (lf 68723570810925) (lf 9371783745845017919518) (lf 68723570810925) (lf 68723570810925)) (node (lf 1728711) (lf 950367284655325222) (lf 1728711) (lf 1728711))) (node (node (lf 3422724115) (lf 1153061709118619838) (lf 8707908128071660404772) (lf 3422724115)) (node (lf 131404458762415) (lf 86871619387416) (lf 131404458762415) (lf 131404458762415)) (node (lf 9371810785588751483038) (lf 7822239236948668891180) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 17181671632) (lf 1044951125180874820) (lf 17181671632) (lf 17181671632))) (node (node (lf 3959676955) (lf 3227941) (lf 7231970450385677025328) (lf 3959676955)) (node (lf 1089971177462849682) (lf 98966650126366) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 57729796874309) (lf 7379562422871689527354) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608430249) (lf 801715504221143048) (lf 128108608430249) (lf 128108608430249))))) (node (node (node (node (lf 1138823) (lf 16846282987) (lf 6051171644292049518604) (lf 1138823)) (node (lf 2080579601) (lf 3211569) (lf 1153019369732112434) (lf 2080579601)) (node (lf 33538661720085) (lf 136350717116456) (lf 33538661720085) (lf 33538661720085)) (node (lf 8560262138234951729288) (lf 9298086860234290741312) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 92919001391241) (lf 136905641205941) (lf 9445777877827245113356) (lf 92919001391241)) (node (lf 97318121824421) (lf 3539285) (lf 97318121824421) (lf 97318121824421)) (node (lf 94300641436780481776877608) (lf 139651399532616) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1513254010118275088) (lf 116008006647822) (lf 1513254010118275088) (lf 1513254010118275088))) (node (node (lf 96217938911367) (lf 2072701) (lf 6272640672762163413028) (lf 96217938911367)) (node (lf 103915460059277) (lf 9150269686876188377104) (lf 103915460059277) (lf 103915460059277)) (node (lf 1564735) (lf 98967321215016) (lf 1564735) (lf 1564735)) (node (lf 1777817) (lf 116010288349232) (lf 1777817) (lf 1777817))) (node (node (lf 99516071190661) (lf 3162371) (lf 1098969576328593446) (lf 99516071190661)) (node (lf 35737416622121) (lf 7379454317788934766616) (lf 35737416622121) (lf 35737416622121)) (node (lf 106115691421873) (lf 7822239238048180518958) (lf 106115691421873) (lf 106115691421873)) (node (lf 7047258149) (lf 6051162634893771505672) (lf 7047258149) (lf 7047258149)))) (node (node (node (lf 10000343173) (lf 139104127590573) (lf 6125057699778824273932) (lf 10000343173)) (node (lf 125906229469349) (lf 3424567) (lf 1062957271447273528) (lf 125906229469349)) (node (lf 846776247694688404) (lf 112161863598126) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 59928820162573) (lf 136353133035596) (lf 59928820162573) (lf 59928820162573))) (node (node (lf 10403029131) (lf 8523800679) (lf 7010510423617259749390) (lf 10403029131)) (node (lf 1400875) (lf 3309923) (lf 1400875) (lf 1400875)) (node (lf 105016045559987) (lf 139654620758136) (lf 105016045559987) (lf 105016045559987)) (node (lf 1744981) (lf 950362885400789012) (lf 1744981) (lf 1744981))) (node (node (lf 26939175854089) (lf 141304224719085) (lf 6936768495413189017636) (lf 26939175854089)) (node (lf 8707709976289488486540) (lf 6420178585559972954128) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 69823216705567) (lf 7600923341861002149928) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810635) (lf 1071972721737187378) (lf 1810635) (lf 1810635))) (node (node (lf 10268893319) (lf 3326217) (lf 801734195918815274) (lf 10268893319)) (node (lf 97318524493969) (lf 98966247473176) (lf 97318524493969) (lf 97318524493969)) (node (lf 11953940561512800755716) (lf 9150485879449511854132) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15369543845) (lf 8707529810309797806088) (lf 15369543845) (lf 15369543845)))) (node (node (node (lf 10134560903) (lf 140203773452463) (lf 7010528436916257636364) (lf 10134560903)) (node (lf 96218610196615) (lf 3326269) (lf 9003056046445689634876) (lf 96218610196615)) (node (lf 105015642841255) (lf 139650057355316) (lf 105015642841255) (lf 105015642841255)) (node (lf 130306960629957) (lf 950352988990685192) (lf 130306960629957) (lf 130306960629957))) (node (node (lf 112709673787531) (lf 70926621122617) (lf 846754799298215950) (lf 112709673787531)) (node (lf 1053944579064430763) (lf 3195253) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 9224218816401005428890) (lf 9150368773764572102686) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 778329) (lf 950373881590972452) (lf 778329) (lf 778329))) (node (node (lf 97316511015049) (lf 115457138711704186634616894) (lf 1071946878650089508) (lf 97316511015049)) (node (lf 61026049810447) (lf 9371765723749927010320) (lf 61026049810447) (lf 61026049810447)) (node (lf 105015911309471) (lf 9150539916047970631720) (lf 105015911309471) (lf 105015911309471)) (node (lf 2072797) (lf 1044951124644003900) (lf 2072797) (lf 2072797))) (node (node (lf 84628054252196339615170568) (lf 3408153) (lf 9003074050948594499626) (lf 84628054252196339615170568)) (node (lf 63225878470707) (lf 7527172385566955733016) (lf 63225878470707) (lf 63225878470707)) (node (lf 5302181895) (lf 9150422830154240180278) (lf 5302181895) (lf 5302181895)) (node (lf 16577781927) (lf 8560036922513145774088) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 79790579942186610048679940) (lf 68727329415253) (lf 9002812825677532119052) (lf 79790579942186610048679940)) (node (lf 31339370061863) (lf 3457353) (lf 31339370061863) (lf 31339370061863)) (node (lf 35737953558553) (lf 136351925076026) (lf 35737953558553) (lf 35737953558553)) (node (lf 114912858300559) (lf 950356287794053132) (lf 114912858300559) (lf 114912858300559))) (node (node (lf 43432789794827) (lf 1153058410315186392) (lf 9002776801278559600660) (lf 43432789794827)) (node (lf 26941055082509) (lf 3391869) (lf 26941055082509) (lf 26941055082509)) (node (lf 11658900736126696718380) (lf 113260301500446) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1630359) (lf 1071972720931880998) (lf 1630359) (lf 1630359))) (node (node (lf 10403094675) (lf 2105473) (lf 9003074047650059616292) (lf 10403094675)) (node (lf 131403384971431) (lf 100065759117336) (lf 131403384971431) (lf 131403384971431)) (node (lf 35738356260921) (lf 7822257251347178405932) (lf 35738356260921) (lf 35738356260921)) (node (lf 942181) (lf 1153037516237963332) (lf 942181) (lf 942181))) (node (node (lf 10671579275) (lf 3162407) (lf 9445579739234849751088) (lf 10671579275)) (node (lf 33538930286643) (lf 109961766567966) (lf 33538930286643) (lf 33538930286643)) (node (lf 99135754527527676485877828) (lf 9150449853951027707962) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1117020816129425608) (lf 1062924286098341896) (lf 1117020816129425608) (lf 1117020816129425608))))) (node (node (node (node (lf 1089541) (lf 15772246187) (lf 6567680478356856487948) (lf 1089541)) (node (lf 1297071879068254224) (lf 3326257) (lf 9002947954557074407474) (lf 1297071879068254224)) (node (lf 93091568025198314593337364) (lf 100067101294636) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5302231115) (lf 136352327729216) (lf 5302231115) (lf 5302231115))) (node (node (lf 6198790635083801870468) (lf 139104664330421) (lf 9445831921022773657612) (lf 6198790635083801870468)) (node (lf 128104984289447) (lf 3473751) (lf 128104984289447) (lf 128104984289447)) (node (lf 94300641436780481642561560) (lf 136353133035596) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 14027448465) (lf 1044951121556996110) (lf 14027448465) (lf 14027448465))) (node (node (lf 6420178585566483398790) (lf 70926889492541) (lf 8560036937906308562980) (lf 6420178585566483398790)) (node (lf 97318390243469) (lf 95667175669776) (lf 97318390243469) (lf 97318390243469)) (node (lf 69823350956091) (lf 7527091329569755938856) (lf 69823350956091) (lf 69823350956091)) (node (lf 778333) (lf 950367285326413872) (lf 778333) (lf 778333))) (node (node (lf 810731505810817156) (lf 3252619) (lf 9002857875967457067046) (lf 810731505810817156)) (node (lf 35737416605713) (lf 6420241640352802766872) (lf 35737416605713) (lf 35737416605713)) (node (lf 106115624304816) (lf 105564793733166) (lf 106115624304816) (lf 106115624304816)) (node (lf 7852564549) (lf 630578718380752904) (lf 7852564549) (lf 7852564549)))) (node (node (node (lf 11074117765) (lf 1135037413930598572) (lf 738667308461096972) (lf 11074117765)) (node (lf 810742502202318980) (lf 3211577) (lf 1099005860212703288) (lf 810742502202318980)) (node (lf 9002857884217955877012) (lf 136351119769646) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 100344237589254090412032012) (lf 138555109113976) (lf 100344237589254090412032012) (lf 100344237589254090412032012))) (node (node (lf 11476787339) (lf 16712130791) (lf 9445480641351349747726) (lf 11476787339)) (node (lf 10994736881380318609451) (lf 3228009) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 103916399648923) (lf 6862945487022662680606) (lf 103916399648923) (lf 103916399648923)) (node (lf 102762974726248130400632900) (lf 1044951121959649300) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 26939175837705) (lf 141304224522429) (lf 9445525689442251440164) (lf 26939175837705)) (node (lf 26941189349415) (lf 9371657637358869921808) (lf 26941189349415) (lf 26941189349415)) (node (lf 69823216607263) (lf 9298023796645367906344) (lf 69823216607263) (lf 69823216607263)) (node (lf 2056403) (lf 116011093688376) (lf 2056403) (lf 2056403))) (node (node (lf 10671546503) (lf 3260685) (lf 1044928579018096682) (lf 10671546503)) (node (lf 106114751766673) (lf 7084369463003828371480) (lf 106114751766673) (lf 106114751766673)) (node (lf 117111478853765) (lf 113261777895476) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986864231) (lf 6493992579054663139336) (lf 7986864231) (lf 7986864231)))) (node (node (node (lf 11208351879) (lf 1076488969238724782) (lf 9002776796880513089548) (lf 11208351879)) (node (lf 127005875364007) (lf 3440961) (lf 9445831947411052724284) (lf 127005875364007)) (node (lf 105015642742935) (lf 112162400469046) (lf 105015642742935) (lf 105015642742935)) (node (lf 8117504253868195217548) (lf 950362884595482632) (lf 8117504253868195217548) (lf 8117504253868195217548))) (node (node (lf 112711552868493) (lf 113643749955258445950943320) (lf 9002857862773317533710) (lf 112711552868493)) (node (lf 1417261) (lf 3342709) (lf 1417261) (lf 1417261)) (node (lf 35738222026797) (lf 9150395795362336374814) (lf 35738222026797) (lf 35738222026797)) (node (lf 974919) (lf 1098994318561935396) (lf 974919) (lf 974919))) (node (node (lf 114908697043081) (lf 141304358985919) (lf 8560136017098110894116) (lf 114908697043081)) (node (lf 97318524510375) (lf 105562780467216) (lf 97318524510375) (lf 97318524510375)) (node (lf 140200551866527) (lf 9298275998224501112872) (lf 140200551866527) (lf 140200551866527)) (node (lf 778319) (lf 1153037515701092412) (lf 778319) (lf 778319))) (node (node (lf 972861642219094152) (lf 3359007) (lf 9445534703238575964208) (lf 972861642219094152)) (node (lf 11289920815357093109778) (lf 112160387203096) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 15503843527) (lf 9150449851752004452406) (lf 15503843527) (lf 15503843527)) (node (lf 66527500509225) (lf 765686707202113544) (lf 66527500509225) (lf 66527500509225)))) (node (node (node (lf 79791760605869320014209030) (lf 68727329300565) (lf 1098955282677432332) (lf 79791760605869320014209030)) (node (lf 57728185999399) (lf 3457357) (lf 57728185999399) (lf 57728185999399)) (node (lf 66524279136281) (lf 112163071557696) (lf 66524279136281) (lf 66524279136281)) (node (lf 131405532717199) (lf 950367282910494732) (lf 131405532717199) (lf 131405532717199))) (node (node (lf 81605370723237347941498886) (lf 8389615675) (lf 8707655917696434176020) (lf 81605370723237347941498886)) (node (lf 59926672416781) (lf 3539325) (lf 59926672416781) (lf 59926672416781)) (node (lf 103916399665325) (lf 136350046027806) (lf 103916399665325) (lf 103916399665325)) (node (lf 5973385289) (lf 950357389318963242) (lf 5973385289) (lf 5973385289))) (node (node (lf 7748434236364146507923) (lf 70926889590849) (lf 6936741474914936373286) (lf 7748434236364146507923)) (node (lf 105015105872015) (lf 116558433779736) (lf 105015105872015) (lf 105015105872015)) (node (lf 4362592313) (lf 112161729380396) (lf 4362592313) (lf 4362592313)) (node (lf 1594336947366314084) (lf 1098994321514725456) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 837756402512576650) (lf 3309863) (lf 9445615768031868780592) (lf 837756402512576650)) (node (lf 33538661834789) (lf 136350046027806) (lf 33538661834789) (lf 33538661834789)) (node (lf 110514274869385) (lf 7822338323837052616762) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117020816129196200) (lf 8560136001704948105224) (lf 1117020816129196200) (lf 1117020816129196200)))))) (node (node (node (node (node (lf 90119) (lf 7449960491) (lf 8560172030501967134728) (lf 90119)) (node (lf 105014032031887) (lf 3260715) (lf 9003074054247129382960) (lf 105014032031887)) (node (lf 64324987412501) (lf 100066832859176) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912455598217) (lf 9298276008120105762874) (lf 114912455598217) (lf 114912455598217))) (node (node (lf 92919001325703) (lf 139104933028083) (lf 8707709956493916209164) (lf 92919001325703)) (node (lf 31338833158153) (lf 3457359) (lf 31338833158153) (lf 31338833158153)) (node (lf 66524279119913) (lf 138551351017536) (lf 66524279119913) (lf 66524279119913)) (node (lf 1071971074416623758) (lf 1098994316951322636) (lf 1071971074416623758) (lf 1071971074416623758))) (node (node (lf 96216999387271) (lf 16980598971) (lf 1098959680723943444) (lf 96216999387271)) (node (lf 90673421238059478307651596) (lf 3473791) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 139101174472877) (lf 6715398561528040243240) (lf 139101174472877) (lf 139101174472877)) (node (lf 8120901657) (lf 950373881993625642) (lf 8120901657) (lf 8120901657))) (node (node (lf 10182836929063844724740) (lf 141304358969537) (lf 8707655927592038826022) (lf 10182836929063844724740)) (node (lf 8781505959783715651750) (lf 6198817661073102192664) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 4362575921) (lf 9371900847131911159852) (lf 4362575921) (lf 4362575921)) (node (lf 1990887) (lf 1071986467847127148) (lf 1990887) (lf 1990887)))) (node (node (node (lf 1409392645) (lf 68726792233005) (lf 8707502790911056789516) (lf 1409392645)) (node (lf 10773348923201055662084) (lf 3309875) (lf 1071960072789655608) (lf 10773348923201055662084)) (node (lf 99517816152213) (lf 1409068) (lf 99517816152213) (lf 99517816152213)) (node (lf 13893197963) (lf 9150503904843137646664) (lf 13893197963) (lf 13893197963))) (node (node (lf 7379454317793767399556) (lf 9150688575524852891828) (lf 7010501416418004992014) (lf 7379454317793767399556)) (node (lf 128104984289417) (lf 3490139) (lf 128104984289417) (lf 128104984289417)) (node (lf 33539064487963) (lf 1736788) (lf 33539064487963) (lf 33539064487963)) (node (lf 941365585509941392) (lf 950349691261059092) (lf 941365585509941392) (lf 941365585509941392))) (node (node (lf 7600842271574514024582) (lf 114852675792889672121417788) (lf 765702100364902436) (lf 7600842271574514024582)) (node (lf 103915460010125) (lf 112159850332176) (lf 103915460010125) (lf 103915460010125)) (node (lf 69823350956079) (lf 9371765736944066543656) (lf 69823350956079) (lf 69823350956079)) (node (lf 680011) (lf 116010422566962) (lf 680011) (lf 680011))) (node (node (lf 954862087250813060) (lf 3350935) (lf 792726996664057898) (lf 954862087250813060)) (node (lf 11215908654132681342992) (lf 9150359763266782461976) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 140750441906352) (lf 7527091336166825705524) (lf 140750441906352) (lf 140750441906352)) (node (lf 15638241477) (lf 6051171642093026263048) (lf 15638241477) (lf 15638241477)))) (node (node (node (lf 7231862348606289805445) (lf 1957999) (lf 6494001588452941152268) (lf 7231862348606289805445)) (node (lf 1368103) (lf 3391803) (lf 1153055653616320568) (lf 1368103)) (node (lf 31339772796951) (lf 105565196386356) (lf 31339772796951) (lf 31339772796951)) (node (lf 114912724082829) (lf 14160748600) (lf 114912724082829) (lf 114912724082829))) (node (node (lf 1155085) (lf 17114783927) (lf 6936768483318561112078) (lf 1155085)) (node (lf 96218878664843) (lf 3195245) (lf 96218878664843) (lf 96218878664843)) (node (lf 105015911211163) (lf 9371702681051725103134) (lf 105015911211163) (lf 105015911211163)) (node (lf 134704470204565) (lf 950350791846445092) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 3288473609) (lf 9445872513899808129212) (lf 9445534696641506197540) (lf 3288473609)) (node (lf 26941189316623) (lf 94567664025616) (lf 26941189316623) (lf 26941189316623)) (node (lf 106115691372719) (lf 7822338313941447966760) (lf 106115691372719) (lf 106115691372719)) (node (lf 1126020867216195738) (lf 129756532932664) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 31337759301653) (lf 3293455) (lf 8560136020396645777450) (lf 31337759301653)) (node (lf 864788446912544912) (lf 7084387477402337886232) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1026932878649892996) (lf 136351522422836) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16040927463) (lf 8560027915313891016712) (lf 16040927463) (lf 16040927463)))) (node (node (node (lf 1122313) (lf 16846332147) (lf 7231916387398939181068) (lf 1122313)) (node (lf 1035927981128999046) (lf 3227973) (lf 8781713136357328388164) (lf 1035927981128999046)) (node (lf 1107986125593821334) (lf 138550679928886) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 61028331806735) (lf 1062965519663857672) (lf 61028331806735) (lf 61028331806735))) (node (node (lf 918828891648401546) (lf 113643749955257345633878072) (lf 738671706507608084) (lf 918828891648401546)) (node (lf 33538124898341) (lf 3449251) (lf 33538124898341) (lf 33538124898341)) (node (lf 35738221977645) (lf 7600896314765679738910) (lf 35738221977645) (lf 35738221977645)) (node (lf 1777863) (lf 116009617260582) (lf 1777863) (lf 1777863))) (node (node (lf 936845489248256140) (lf 140204578824383) (lf 8707718976887310499876) (lf 936845489248256140)) (node (lf 97318524477583) (lf 9150512881256066826256) (lf 97318524477583) (lf 97318524477583)) (node (lf 7084410014100092207262) (lf 6715425585324827770924) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 140752254075088) (lf 1071972722542493758) (lf 140752254075088) (lf 140752254075088))) (node (node (lf 1269787) (lf 3277089) (lf 1098975073886732336) (lf 1269787)) (node (lf 102816619585683) (lf 9298275989428408090648) (lf 102816619585683) (lf 102816619585683)) (node (lf 57729259987013) (lf 9298276005921082507318) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196222757233557544) (lf 8560081958509419560968) (lf 13282196222757233557544) (lf 13282196222757233557544))))) (node (node (node (node (lf 1106053) (lf 16846266603) (lf 9003074032256896827400) (lf 1106053)) (node (lf 104464276209806) (lf 3506477) (lf 846774590507515954) (lf 104464276209806)) (node (lf 31339638464533) (lf 112161460944936) (lf 31339638464533) (lf 31339638464533)) (node (lf 8560262142083443769540) (lf 112163071557696) (lf 8560262142083443769540) (lf 8560262142083443769540))) (node (node (lf 92918464454789) (lf 139104664576181) (lf 8707745985290935238668) (lf 92918464454789)) (node (lf 57728186064937) (lf 3424597) (lf 57728186064937) (lf 57728186064937)) (node (lf 66524816023577) (lf 1638472) (lf 66524816023577) (lf 66524816023577)) (node (lf 44535523155985) (lf 950352989393338382) (lf 44535523155985) (lf 44535523155985))) (node (node (lf 96217938911371) (lf 16846315707) (lf 8707745989688981749780) (lf 96217938911371)) (node (lf 103915460059301) (lf 5829855753602429288464) (lf 103915460059301) (lf 103915460059301)) (node (lf 1135012671898730668) (lf 95668786282536) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 14564368537) (lf 1098994318964588586) (lf 14564368537) (lf 14564368537))) (node (node (lf 99516071190675) (lf 17249050817) (lf 1044926379994841126) (lf 99516071190675)) (node (lf 1450033) (lf 6715371531134182948888) (lf 1450033) (lf 1450033)) (node (lf 70922862534705) (lf 98967723868206) (lf 70922862534705) (lf 70922862534705)) (node (lf 7315726437) (lf 1153055659186454644) (lf 7315726437) (lf 7315726437)))) (node (node (node (lf 4630683653) (lf 139104127639725) (lf 6936642381429482881036) (lf 4630683653)) (node (lf 95119098552453) (lf 3522869) (lf 1071961172301299768) (lf 95119098552453)) (node (lf 134702859460773) (lf 102266258800686) (lf 134702859460773) (lf 134702859460773)) (node (lf 42336231399437) (lf 116561923440716) (lf 42336231399437) (lf 42336231399437))) (node (node (lf 2885804043) (lf 8523817079) (lf 6494001589552452780046) (lf 2885804043)) (node (lf 1044928033423917192) (lf 3195235) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 94905178124558541550665770) (lf 2064508) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1745107) (lf 950357387842568212) (lf 1745107) (lf 1745107))) (node (node (lf 26939175854093) (lf 141304224768237) (lf 8707628904894762926116) (lf 26939175854093)) (node (lf 6936768500368374268044) (lf 136349106503696) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 69823216705591) (lf 9150422822457658785832) (lf 69823216705591) (lf 69823216705591)) (node (lf 1007643) (lf 950373882530496562) (lf 1007643) (lf 1007643))) (node (node (lf 3691241495) (lf 3211529) (lf 8707655929791062081578) (lf 3691241495)) (node (lf 106114751783085) (lf 6862999526919656341528) (lf 106114751783085) (lf 106114751783085)) (node (lf 46734143692805) (lf 9150449850652492824628) (lf 46734143692805) (lf 46734143692805)) (node (lf 15906676901) (lf 6272559592575707807752) (lf 15906676901) (lf 15906676901)))) (node (node (node (lf 2617368583) (lf 140203773485263) (lf 6567806579146423091212) (lf 2617368583)) (node (lf 10847144907794660253702) (lf 3244349) (lf 8707746011679214305340) (lf 10847144907794660253702)) (node (lf 93696104730989123407855654) (lf 1474612) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 130306155323589) (lf 950340894362599432) (lf 130306155323589) (lf 130306155323589))) (node (node (lf 9887797121270128132100) (lf 70926621139061) (lf 801718802756026382) (lf 9887797121270128132100)) (node (lf 102816082649227) (lf 3285391) (lf 102816082649227) (lf 102816082649227)) (node (lf 9224227824150620029098) (lf 7822194193255813709854) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9002984002601856041108) (lf 950362886474530852) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 79724190736521) (lf 70927023792239) (lf 936838887815708708) (lf 79724190736521)) (node (lf 61026184060943) (lf 6715425569931664982032) (lf 61026184060943) (lf 61026184060943)) (node (lf 140200686117039) (lf 113260972589096) (lf 140200686117039) (lf 140200686117039)) (node (lf 8389369933) (lf 950363987596787772) (lf 8389369933) (lf 8389369933))) (node (node (lf 31337759285257) (lf 3293461) (lf 8707908131370195288106) (lf 31337759285257)) (node (lf 32439284441139) (lf 9150422813661565763608) (lf 32439284441139) (lf 32439284441139)) (node (lf 5302198343) (lf 7379535399074901999670) (lf 5302198343) (lf 5302198343)) (node (lf 16577847527) (lf 6494001586253917896712) (lf 16577847527) (lf 16577847527)))) (node (node (node (lf 40133852274697) (lf 16846315699) (lf 9445525676248111906828) (lf 40133852274697)) (node (lf 31338833174565) (lf 3375433) (lf 9445795942803289505896) (lf 31338833174565)) (node (lf 31339772813337) (lf 112162668904506) (lf 31339772813337) (lf 31339772813337)) (node (lf 100949364644900102929432590) (lf 950340894631034892) (lf 100949364644900102929432590) (lf 100949364644900102929432590))) (node (node (lf 25840603766799) (lf 1153058410315284712) (lf 6936723450620822208532) (lf 25840603766799)) (node (lf 59927477723179) (lf 3187075) (lf 59927477723179) (lf 59927477723179)) (node (lf 11658630518499585720364) (lf 105563719991326) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 2023635) (lf 950373881725190182) (lf 2023635) (lf 2023635))) (node (node (lf 3422740499) (lf 1153061709118554302) (lf 8781695104366632828964) (lf 3422740499)) (node (lf 131403519221903) (lf 92369177608216) (lf 131403519221903) (lf 131403519221903)) (node (lf 9371810785588483047582) (lf 9150404810258172526636) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17181638864) (lf 1062965523690389572) (lf 17181638864) (lf 17181638864))) (node (node (lf 3959644179) (lf 3260709) (lf 8560136023695180660784) (lf 3959644179)) (node (lf 1089973376486105234) (lf 100066161770526) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 44535120437257) (lf 7527136375461634375738) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835899561) (lf 846751500763332616) (lf 136904835899561) (lf 136904835899561))))) (node (node (node (node (lf 1204359) (lf 16040943819) (lf 6124958620587021942796) (lf 1204359)) (node (lf 4362330137) (lf 3244337) (lf 7010609522600271380530) (lf 4362330137)) (node (lf 64325524299813) (lf 138549740404776) (lf 64325524299813) (lf 64325524299813)) (node (lf 8560262142083443769480) (lf 116561118134336) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 110511187435657) (lf 136905641074869) (lf 8781713105571002810380) (lf 110511187435657)) (node (lf 92919941079177) (lf 3359063) (lf 92919941079177) (lf 92919941079177)) (node (lf 94300641436780481776877592) (lf 113263388508236) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 14027448525) (lf 950362884998135822) (lf 14027448525) (lf 14027448525))) (node (node (lf 113810124955783) (lf 68727732084797) (lf 6494001601647080685604) (lf 113810124955783)) (node (lf 130304812884139) (lf 86871082516496) (lf 130304812884139) (lf 130304812884139)) (node (lf 35738356244535) (lf 9150395800859894513704) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711885001) (lf 846773492539424816) (lf 16711885001) (lf 16711885001))) (node (node (lf 117108257235077) (lf 3187075) (lf 1153012772662345766) (lf 117108257235077)) (node (lf 26941189333009) (lf 7527028270378879615000) (lf 26941189333009) (lf 26941189333009)) (node (lf 141300197744829) (lf 9150404811357684154414) (lf 141300197744829) (lf 141300197744829)) (node (lf 7852630117) (lf 6124949611188743929864) (lf 7852630117) (lf 7852630117)))) (node (node (node (lf 11074084997) (lf 130307497500845) (lf 6272631652368769122316) (lf 11074084997)) (node (lf 125905424130181) (lf 3506487) (lf 1098992666072973368) (lf 125905424130181)) (node (lf 1098981675319574692) (lf 113261375242286) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 51132458639373) (lf 139651667968076) (lf 51132458639373) (lf 51132458639373))) (node (node (lf 11476770955) (lf 8523800631) (lf 8560036925811680657422) (lf 11476770955)) (node (lf 32438747504683) (lf 3342691) (lf 32438747504683) (lf 32438747504683)) (node (lf 105016045559979) (lf 139654889193596) (lf 105016045559979) (lf 105016045559979)) (node (lf 64327403610181) (lf 950363984912433172) (lf 64327403610181) (lf 64327403610181))) (node (node (lf 3288473615) (lf 141304224719037) (lf 7010555471708161441828) (lf 3288473615)) (node (lf 8707709974640019669132) (lf 6715326490739862650896) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 34638307647519) (lf 7822284270745919422504) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056413) (lf 1098994319501459506) (lf 2056413) (lf 2056413))) (node (node (lf 12282175639) (lf 3178765) (lf 6936777505910978658346) (lf 12282175639)) (node (lf 106114751783057) (lf 9150395792063801491480) (lf 106114751783057) (lf 106114751783057)) (node (lf 11953940565910847266820) (lf 112162266251316) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1892455) (lf 9002677715489687502856) (lf 1892455) (lf 1892455)))) (node (node (node (lf 11208302727) (lf 140203773255855) (lf 7231889365801174908940) (lf 11208302727)) (node (lf 127005338443943) (lf 3350935) (lf 9445777904215524180028) (lf 127005338443943)) (node (lf 105015642841239) (lf 102266795671606) (lf 105015642841239) (lf 105015642841239)) (node (lf 130305886822541) (lf 950356287525617672) (lf 130305886822541) (lf 130305886822541))) (node (node (lf 112711552835723) (lf 66528306077753) (lf 855761998687174670) (lf 112711552835723)) (node (lf 1053937981860438154) (lf 3228021) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 9224227823600260169882) (lf 9297942726354516951070) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 974937) (lf 1044951123033391140) (lf 974937) (lf 974937))) (node (node (lf 114908697059465) (lf 115457138711704186097745982) (lf 1098968476816965668) (lf 114908697059465)) (node (lf 34637770711055) (lf 7527109330774125920272) (lf 34637770711055) (lf 34637770711055)) (node (lf 140200551866551) (lf 136350717116456) (lf 140200551866551) (lf 140200551866551)) (node (lf 14832804045) (lf 1062965523153518652) (lf 14832804045) (lf 14832804045))) (node (node (lf 84122774184073) (lf 3424537) (lf 9445795908718429044778) (lf 84122774184073)) (node (lf 11289668611578937106450) (lf 7822320290746845429784) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 13893181639) (lf 9297996782744185028662) (lf 13893181639) (lf 13893181639)) (node (lf 15503777959) (lf 8707610875103090622472) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 79791760533807327459983364) (lf 68727597867093) (lf 846753699786588172) (lf 79791760533807327459983364)) (node (lf 26940786663433) (lf 3375437) (lf 26940786663433) (lf 26940786663433)) (node (lf 66524816023607) (lf 138550948364346) (lf 66524816023607) (lf 66524816023607)) (node (lf 131405666967751) (lf 950357387305697292) (lf 131405666967751) (lf 131405666967751))) (node (node (lf 43432789794823) (lf 1153058410180968664) (lf 6567833605142233874452) (lf 43432789794823)) (node (lf 59926672416805) (lf 3416479) (lf 59926672416805) (lf 59926672416805)) (node (lf 106115557187765) (lf 9150512888952648220702) (lf 106115557187765) (lf 106115557187765)) (node (lf 2023575) (lf 1098994318696153126) (lf 2023575) (lf 2023575))) (node (node (lf 12013707411) (lf 70927023841401) (lf 9445795905419894161444) (lf 12013707411)) (node (lf 105015105904783) (lf 102264782405656) (lf 105015105904783) (lf 105015105904783)) (node (lf 35738356260913) (lf 105564659515436) (lf 35738356260913) (lf 35738356260913)) (node (lf 876647) (lf 1044951125986181200) (lf 876647) (lf 876647))) (node (node (lf 12550660251) (lf 3211559) (lf 8707718983484380266544) (lf 12550660251)) (node (lf 31339638579237) (lf 112160789856286) (lf 31339638579237) (lf 31339638579237)) (node (lf 99135164195684672269221896) (lf 9298023806540972556346) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1117020816129425576) (lf 1071931485487300616) (lf 1117020816129425576) (lf 1117020816129425576))))) (node (node (node (node (lf 872488965) (lf 9224444023324234301610) (lf 639588116658765836) (lf 872488965)) (node (lf 1351717) (lf 3162419) (lf 855787287454646328) (lf 1351717)) (node (lf 93091568025198314593222676) (lf 102266124582956) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 13893214411) (lf 138551351017536) (lf 13893214411) (lf 13893214411))) (node (node (lf 7379382255801213173892) (lf 134705544077493) (lf 6272631653468280750094) (lf 7379382255801213173892)) (node (lf 128104447402121) (lf 3490135) (lf 128104447402121) (lf 128104447402121)) (node (lf 1531963) (lf 138552156323916) (lf 1531963) (lf 1531963)) (node (lf 14027432137) (lf 1062965520066510862) (lf 14027432137) (lf 14027432137))) (node (node (lf 7600770206283894702214) (lf 68727329366077) (lf 8707610890496253411364) (lf 7600770206283894702214)) (node (lf 130304007577765) (lf 98965710602256) (lf 130304007577765) (lf 130304007577765)) (node (lf 35738356211759) (lf 7600878305864728363048) (lf 35738356211759) (lf 35738356211759)) (node (lf 761939) (lf 950373882396278832) (lf 761939) (lf 761939))) (node (node (lf 954846693886673028) (lf 3260675) (lf 8560172046994641551398) (lf 954846693886673028)) (node (lf 35737416572945) (lf 6715389545532692463640) (lf 35737416572945) (lf 35737416572945)) (node (lf 1153027620231151792) (lf 9298023799943902789678) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7852564517) (lf 6936606350433440595976) (lf 7852564517) (lf 7852564517)))) (node (node (node (lf 13221601413) (lf 1067481769849749676) (lf 6936714439023520940044) (lf 13221601413)) (node (lf 1026919682631073957) (lf 3227961) (lf 1153049056546455608) (lf 1026919682631073957)) (node (lf 1098981675319459988) (lf 138550143057966) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 100344827885064449117683724) (lf 139654620758136) (lf 100344827885064449117683724) (lf 100344827885064449117683724))) (node (node (lf 13624270987) (lf 16712130743) (lf 6494019603950962294798) (lf 13624270987)) (node (lf 10994736874783114616842) (lf 3260777) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 103916399583387) (lf 7084306415907579953182) (lf 103916399583387) (lf 103916399583387)) (node (lf 102762089264516544363790356) (lf 1062965520469164052) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 44531361882121) (lf 139104664527037) (lf 801730897383931940) (lf 44531361882121)) (node (lf 34637904994347) (lf 6715371526736136437776) (lf 34637904994347) (lf 34637904994347)) (node (lf 106115691405495) (lf 9371810772940340330536) (lf 106115691405495) (lf 106115691405495)) (node (lf 1728667) (lf 116011227922488) (lf 1728667) (lf 1728667))) (node (node (lf 12282224791) (lf 3293453) (lf 1062942977796014122) (lf 12282224791)) (node (lf 106114751733905) (lf 7379517368183718068248) (lf 106114751733905) (lf 106114751733905)) (node (lf 125908377247941) (lf 116560312827956) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927751) (lf 6567779555349635563528) (lf 7449927751) (lf 7449927751)))) (node (node (node (lf 13355835527) (lf 1144045712696787118) (lf 9445498654650347634700) (lf 13355835527)) (node (lf 127005338427527) (lf 3522881) (lf 8707746012778725933118) (lf 127005338427527)) (node (lf 135802505322663) (lf 113261912113206) (lf 135802505322663) (lf 135802505322663)) (node (lf 8707800064226900869260) (lf 950363984107126792) (lf 8707800064226900869260) (lf 8707800064226900869260))) (node (node (lf 112711552835717) (lf 113643749955258445950943288) (lf 8781505941087655018510) (lf 112711552835717)) (node (lf 26941055131685) (lf 3252619) (lf 26941055131685) (lf 26941055131685)) (node (lf 68723839311931) (lf 6863008537417445982238) (lf 68723839311931) (lf 68723839311931)) (node (lf 581655) (lf 1153037514090479652) (lf 581655) (lf 581655))) (node (node (lf 114910844559501) (lf 141304358953199) (lf 8707709969688055742500) (lf 114910844559501)) (node (lf 105015240155307) (lf 9298023783451228373008) (lf 105015240155307) (lf 105015240155307)) (node (lf 105015642808479) (lf 9372062974519473537064) (lf 105015642808479) (lf 105015642808479)) (node (lf 1040479) (lf 950367286265937982) (lf 1040479) (lf 1040479))) (node (node (lf 118757524684948) (lf 3408159) (lf 846773490995888176) (lf 118757524684948)) (node (lf 102816619602099) (lf 116558433779736) (lf 102816619602099) (lf 102816619602099)) (node (lf 13893165191) (lf 9371810780636921724982) (lf 13893165191) (lf 13893165191)) (node (lf 13282196222757368004648) (lf 8560054936911655288840) (lf 13282196222757368004648) (lf 13282196222757368004648)))) (node (node (node (lf 79791760605869320014209028) (lf 68727329169461) (lf 1152998479011184652) (lf 79791760605869320014209028)) (node (lf 57727112241161) (lf 3490125) (lf 57727112241161) (lf 57727112241161)) (node (lf 35737953542185) (lf 113262583201856) (lf 35737953542185) (lf 35737953542185)) (node (lf 131405532684431) (lf 950373879980359692) (lf 131405532684431) (lf 131405532684431))) (node (node (lf 87420906365067) (lf 8523833403) (lf 801722101290909716) (lf 87420906365067)) (node (lf 33538124849165) (lf 3359103) (lf 33538124849165) (lf 33538124849165)) (node (lf 139100906021045) (lf 138549069316126) (lf 139100906021045) (lf 139100906021045)) (node (lf 8120901717) (lf 116009885696042) (lf 8120901717) (lf 8120901717))) (node (node (lf 1220629) (lf 141304359002361) (lf 8560054953404329705510) (lf 1220629)) (node (lf 131404458746023) (lf 1245208) (lf 131404458746023) (lf 131404458746023)) (node (lf 4362592305) (lf 9150503889449974857772) (lf 4362592305) (lf 4362592305)) (node (lf 1892581) (lf 1062977069569114216) (lf 1892581) (lf 1892581))) (node (node (lf 1302559) (lf 3326247) (lf 9002947953457562779696) (lf 1302559)) (node (lf 33538661834773) (lf 138549069316126) (lf 33538661834773) (lf 33538661834773)) (node (lf 128107132035271) (lf 112162668904506) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020815994978472) (lf 8707709954294892953608) (lf 1117020815994978472) (lf 1117020815994978472)))))))
set_option maxRecDepth 524288 in
private def p41722 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c0457f53cb87be11929e4c75f116e148c4aa53c783ee49ec26881b9037e0fb29e2c75f116e14ec4aa53bd8e1a1d449de53c3916e148c9d853c18bae185a9dfcaf715e92a3e547892515ce2be220ec3cf08394ef64c8876aa77717ec538ca8d15ee29c29dcc3cf09614ede38d93a6a76b2b9c54753b38aaa06fc93d53b18ebe23ec4bc939912aa4ebe57a93ad95ee2c0a4eaca8d15ee27529d5c90d1176261c2a2896ca73f1c4c9cf53a98e2625b439b876aa74f06cc0ef53a58f8e25aa9d1c1b703bd4e86397892493cb2aac4f2539f8eaa262c3b5539d960229629cdc1b7118e11929ccc979272f23ec4925395836649ea9c9c70d11e14e460fa820ca71f00c4113538d8eae16ec365538b8fae1f5437c53899032216a9c3c90d270b231c4b649a78fae269a9c1c03b01d14e063d187f6a6ff27ac5788a1507494df63d1883ea6f702dc18a82d8a6f3054407053778c5620aa9bad31313d54db63e6936ca6e724fc3d588428cb31964197532b91ae1f7a965c0c10e8d03ae05b92ca81cf039c00880ea93db13bc99589eca6e3067c0e2849ca6df1c5c37c46658fa620643328268a6db0174134536b8dee07829b4c7a30f9a0a743fb53678f62228a9b2c8d511014d8e1b387cd053a4c5a682cd071a0a0f7c6844a51959e29429b0c17708564b329afc59907914d5e05e9356a6bb18e42dc535b8e8e49dc32580e8a6b328044f44a6b955229aa9abc36105ad4d5698789e88cb3193432c8746a6a705dc01d819ca6a32014416534f86160b629a6c6bb0b6d4d2e36281a4a6931e143c48269002e0fc29a3c015003209a43c383f0a68b02ac09780caa6871e943fc4add80861b1c0d249a780c6099a40bc043102d23de4d38adc91df23bc37488f6957b2b7c55e5341901a20f299fc1fb03f2006a99ec4a30aee4ba299dc049003526e657889b8a6731d6c4a2533782820e8299ac78910b526564ca800ca6670dcc02e82d70f0a09a2998c12f07414c863e39320a65f11141ec49f593ea2bbc50983a093332664006532d8f5e20f2995cadf149d4ca6104811ca64f206c3a3531995be2b2256dc6570b95287e3ce86bb0b711956020842d0489192632a86490e8d062e0b6886305ba1e7435d89970b7218ac42189150315276e5778a1e935326a44ed49a592c615a20c5c8850316269456d494ba632287a4a1c9430e6e252a992c14101954c8e03186f8a643258c42d531f8f8e1fe298ec5b9110a4c6e5348ad9959e2b6298ccaef149926869898ac6932f05b44318a6314d2265c4d08a1f139a2b641ed888308fa062295dc805015a18e495d531780ba099298ac9b926272bc450a531184c2098c00a878505b54aee95d82be959b269c566530f95de27d2986c0450f6a090a4fcc141019926764ce89f8a617282c55bc77d134e2ada4f3cacf13cd4c2602f867f0fa2178a983c80505794c162c383a2a60720ec980c80f10221d1a97fc58107454bf64fa8aef14254bee3d98869048a004c1f652f98af60e8a97bc9f725eb2bc450152f3852a0d74978824125af1dfc3c092d6a5e3003c008826525df1e1416b52ed8f9a1fda975c16d07ad28964d08a24a5d302b417684ef05764b9e5008a4ca5cb28044db52e3808a1ed42e349cf808a1ed42e449a5934a273a500caef14014b86409883ea5bf27dc510caf114414b76004804907b6110413352d984fa111496c52db93ea265c55c87dea5b3186400483daa5af0994332c01505ad197e33287350cbd26fe55489bea5ab1d4436652d38b06321a968c9bb259f2b7c53352cd90d20fba965c35f05a54b2602287b504814b1e18e92c5807a0382961c6bb17454b0656492bf95be27b2016c79b005a08aa95ec81d01860b62558c99d15621df295dc82b14022bbc5624e2d87d20fac0098783048921163a887090ed10cb6196884190821e044224e29809e0d4412749dd960227725b2c7c70fe92d8e3d387f4824b1eb44a04123824600540924b6196c238b45b1868d16c92d865b08e250d1e38a295cc48d08ee123c5c752b788f612445de4e2d8d261a4471652b391a64aca95ac04d0f76093a959c9191c794ac615882a90f521fd2957c8690f4a2282956c0bd2557204c16d4cf195ca2b9c52e47ff8ffe33c2954cae914eb2b4453a52a78e221a943b447ff998a1f7467e47fd8ffe1dfc3fe52a58d5e1c2437c52a386ea4a8640c885ca53f130c1f8878905b54a7640d82d6a5371be43a3886b0f16242c465529989aa4a5e488890f0f154a560fa801a8c331eec12846138c321b9c30948178d8e1ec42e54815902e20543a352938e320782948c71903c51f9e57b8a8c8fcb1f9c3b887e4a51f187431e528d8df225943a346878e221a642eb928b0d0e185c31287c710b51a1e34c85d70d0d4a2e2eb86990d054a26486896ea50f1a7c942c7530ecd4a0e483894895133f3c7f0827d1fcd218640c82da90bf1e1c3c4886f10ba25ca34ac8610f0a217a0f2c71b03c5076e0f286eb03b512fe25f80c105b1133e2f785b50d2a29945788a88899b133c3a284cca5032014414527f84621fc4155527d870209a241ac7a50fe920be41788350f1549ee0fb820ca4f30f3c228471d8e0e11f447046d58d561b5438e86c09b5349e46d48ddd08de36ba93ccbd3178a11ac5db4da9890211d46d45277816a02e43a3527582ee0fb2939c03b01c5) (ReplayFast.packedGroup 6 0x171aa74d4490d7922ae30f8680914b22ac3c188a4a9cf089c9bad37507552a8e4d18aa2a9cb23fc4aa54e38f4e171aa70c2530719537e1298468a9bb02dc07454db90320b62a6cc0450f6a0912a59d2e3055952c6480896aa8db1874334540d884e0a64233538f87be11829afd3e727d6066c2e3535d8086171a99ec25308c14c764cd89baa57722fc47952b7806a00e436552b583822c0602c86f895ef1d443b341bb8376006a578c63b0cd22bbe5408a7683170fec0c54ae78e1e52c2572c1bf28192b7e3ce931c932f0fec4cb45fb8dfa17ea56ac8b728d92b4617892ba959f08545bc4ac7867e4cf2561c41929652ad63d0938e81d70c2c0754ab38f324d72557c36d26bd2aae24692b694c309fc95a46c38d561b0a335c75d0cd51b0635586c08d7b1aac35e49558ebe2552102c7610409255e3af895692a71d7c4a9495b8ebe256a338c75d0ce119be3ae866e8cd31d74334466d8eba19b2517ca61145d2a7e5558a9e93572aac4d5499b95be266a4e5cadf139526c656f89b0947f2b7c51f4aa195e22a824cccaf113312ab65788ad494cb2bc453249eb95e227aa554caf1158d29f65688a7c95332b9c54c4aa795ce2b92515cae714552a6e57b8a9a94f32bdc53c4a9d96022a72028cb0100a129165808a4494af295c5614a6d94ae29b24e3caa9138d26ce55489b294832b3c52049cd959e2732552caef1549265657789948efb2acc3be4aa5955a1df2551cab50ef92a86557877c8e632a943984a9f954e1cc254ecaa10e612a6e55187308dc72a743714a9995361b8a4d5ca9f0dc5267e54c86e280a326ac028400d933e00324cdc99b0019535e26182d50f120b4ca6ac01907dd1b2638587570d91534e0d9820c92b31d7c4ac471d91621c72a46c71b2919287e0178a1ea5f710a497d52a38fa64a8a438c6b110e105f6359817c8da31abc36846cb8d5e1b2a367c6af0d9d528e0db81e4a8b71c44a5145558aaa516a989c54b26254fc646093f0a5e70c2497952878e224a1aa68c1b103b917ee34985faa99f1c443b554cd8e261daa2ecc5d90df1532e2eb869b0c2d532630f8660a98f0424a62c1f70ab2083aa61d43511c15306019809ca97f158c9ea54bd8d421842a5dc7870fed52e60d68452a74b23149d254b792025212a5ac6f703bd52ce209841b229152c60ef81e30322511aa57c5a90c214c6635d8f2494cf4c6453354ad812e52ae0d99290a9532bec53fcaab14fd529e5498afaa94b1ea43fc40ff81fe041400d54a38ea61a7c3b454a18dea185aa4fc463124952764c9876aa9370f7c21a549995c62372a4bc19928a933c66788592a92b4e742c954938e061f744725491920a240c3c54a7395ce29ca57fc8e515c22c043af8aff12a9288e56f8a22a91f224c47853ad91fe1d7c29788b712a9291e9d68a46a91b22fc47a548b9302520aa44c47b290f22c447245fb8fba01c42d585faa8331c3ca0c54858ac64e1206dc0db00351afe35586bea9071d547ec4d798fba35e22fcc5cf0bf1520647a87cb0df151fe45d88f0a8fb10dca3a8438a8f728d422949a3801a2aa44d1539b8aae4e6aa0cc89d283151e63d1878a8d9b1abc3ac86cca8ef0a4c7e6547580820902a39c719012e05ac0b480b301d200fc01d861128e31bd40ee4a9395562a4a7ecc7150ed5017e02f81209f97402c7e582731fb12a065808a80a8df00cc070546d8a72518a364c6af0d914e36357938ca8d71f7438180710b9e1a442fc539b87be4e6aa34c8bb12d9519e2ae9394a8331abc3ac9418a8cb06cc10581e303be03fca324a89a30a0a4c5445465831e511aa31c24908a528465838ad114215186357941895eb2384231c46315e9517e9df8a5aa8bb5124470545b837e07dc10954598322006a231caf715c5118623086f708c5515e47e887909c62492989c8c728a1280e5019313074151560db94538e1e077aa28c9832855513e35588770d814e1e2ab9386a89b19ec09153d58e724f52a25c097252151263f38ae2a88f0234040801aa88b21ec4705443915e4ec2a20c1ed287f1144a1ec4b1146650ee57b8a46a8731aac2d586bca86f23ec9e24a31960228c2428c851286150d69e68ae0a867173c54bcb01152e1b8aa18c8c1118a1e2a366c70f0d9950be388876694bf298452f542d960e2a1e5688a86a85724044b65429913a1d644a2542790f2238293cc8b108e249e2a12c96d28471bdc1065421931e506aa0fc55d24f550764c0941b8eaa1daaa0cc1990d99505e1ef8438a82b1f343fc5413a4ee006aa08c8bf11e1503e3d4823ea81b1524a068053042150362a493d7272207cc00d540b8ea61daaa04c6f7280f150c93d52d58d5e4b52a02c01b03ea082aa01c7530d461da2a00c20b02ae078a9ffc74512894ff62288a3595ce28d24ebcae713ad4e769ce8afe95af2b7c56b53fb8aa24fe64b6874504194fde48589090f154fd601d819d27e7006407453f18d62242443853ef921a15744b953ed8d5e1d5c36653eb8d5e1b32364c5bb0d914fa63d1883ca7cf1abc36440a782ee0fa2052c0a5001e029a9f2c7c727c71e8c3fc53e190a221543c553df911622543c553dd91fa137c4925217879e485a9edc71b03bd4f662378450a7af15249eac1bf04194f4e38d93a2a7a307d407f820a9473298451c539989d24e62546d3ad15194f3e40982d6a79b)) (q (ReplayFast.packedGroup 6 0x14b45195451a8a21ba4a10566180320692b2fd3e7034959763d7823eacb700ec0d24a33946650ec256527d8fa649f2b2cc7510e121daab2bc7c911955956021801aa9cb22bca725653822e044400d56518166038ab27c0b701c5593602080450d95592e3e387f52c931e0442e49e384d223143e9897293c3278c54389e10ec203c42e78a990e4e19aab20c7090ea258fc43492752c81591e3d588a2ac8b1c243a8963da7ce58f49f55643905e251ab20c8a30f621b2ab1fd3eb27ce05dcb1ec043033958ee1628330ac7325dc47d943591c250d44a95637801e038ab1ad38b04d158ce3a18212a71b1c2c9c65631807600fc36554ff909a173c30e94ff12b503feb0e80feac5f2a1c37140ff81fe4a56b0e8211041e06f494a4107a86225c2080c101020e006ab16c08f0106006aaf6c03d2bd958ae47e8924ac5302cc090485192da21444b756278fc2589652b89f2ac4707dc10756218dd61bd430a512b85ee44aab0fc789114d57569d68a392ba958760f981b904195636ac685b4a87b07b427188fd2879586e29681af24f207b451b89e5040958662a1820eac2f06e4a03492b91c2118c495561593662b02b09c03301c519b630e866cac230b14266560f8bce1af2a79c1bd29e55836084820eac031d4cb00543d879e14b4a1e9278ac171a743b65433835e50ca5ebc6ff0e062f5a9fdc98927f5582645888af18d1508e2a6810904214feea11876b0dd21bac9fd56078e221a9430b54238e721cdc2a894230aa225b2b02c7110d4a1dbab01ca750dc55806351876ca4f306bc93c55ff8f1220faafec6290e8d53ee3a585ab29f549e62969278abf7049c34e811cabf34afc4dd4a2d904e249a20eca2d083937ae45888af1bd557de375876aab9f21e4ae74de99bd257e4afb91a905fe4132afcc2df05ea0bcc82955f785ce0ba48314de99bd244d481c82ed224537a66f4903705f244a2afac2df05ee0bcc8e455f385ce0bac8f84de985c60b8481f41c382e6070a6eac787114d366e0208d978f6609122f5c5eb1baa37a42998d968bd717ac6cd852d19a917ae29b852b0a7233b22f4c6ab0bd22a2c54a87e7152e26a457181d50bd6238aaf8c0430b9556de08681688dab2564a1a88e48bd31aac36a86c30bd207544e989a9152e2bb4adb45e98bd217c454b8ae111c5182e3a586c08bff182c2ff86f8abdf1f2c3e486f8aa2354440ea55ed8f5e0cac1224b51976e2d4466e50e3a41a04dc87155eb90f61d2ca9c55e98b561afaaf3d4a7272d579641385ab24bd578e43c95e191f6530c4aa4b51842a2d42aefd3b515f224a2aeec0af06820aeaaedc319279d57661dc8338947328e458555d78dfe21dc3a69538945b2a4c51655d58a5e49e220ec4e30839574e38e95d1a86a4eb2ae7caf528ad4ff645b93fd1609573697a8a14834f026c0db92908343069c00981a0ab9721dc47055c98f9a09a2ae3c713282153f637e94fcab330eccacc55c5817a006a999c0bd266515562a484f703ee15541ef8461099a13441b980bd25394cb6409932cab871cd43b355c191fe14cc4aa55bf954e1c72adec0b705ad56ee02b94c0aa7721e4a9d55b98f662282a8bc8fb10ee545aadbc5e711c556d645f898728fe152c47a896d12e22254ad9c7c727ed56c637b8212ab5f23d448589092b5b1f1c3d2878aab574fdc4b555a98dd61ba429f93caab4f00f412255a5915e2382ad1c3b32b43094c155559f8fda1fc43c5425584aa0aa2acec7ab2b3720343c5559984a60ac2a3fc98728fd565e1d9859eab2b2434268559387022172ac8c7f311e9563e96785b4ab1b29b44f9558b90a6213c3c555898f5a171aac3c01b2b0b07d4088820aab074adc0ed55818bc61be2abfc71503bd53ee35e94fb0c8555f63a5928f29f61af2abdc6bd28922372abcd3bf133d55de47e8a9caaeb22dc54c8b04aae71e9441a95718f0e228aab7c7b10b8555b64c2947eaad7219c4515569836a0282ab3c0b301c155964868972aac7175c3405561836e078aaafc087036a0772aaec37b25414dae374936aaab700fc2e255598f621722a36c5cf28d9555e2e487ad0cc1043e0878115003549f602e927ca9131f74a445555812a076aaa9c8bb12d5554604a81e2a8e31b9ca38554f916e53baaa6c7ef0f15552e3da85caa55f10d4957843eaa931bdc0f155478366078aaa2c2330035550e406883eaa83015c155553f8b5221cc9f354b7930252daa9ec563041954ee24488e0a77716ac3a593bb0d7d54e6a2e86c0aa6f00fc2e35535a94e248aa99c669285a254aa98d2b7056554be3a6818310fe1b02a96c7410cc554ae12d88c90fb154a6463856312e5549e2ae9520aa4b027ca91c01703395486486896caa3f2c140d68a98aa3b194c072551b8dc22382a8cc65b007e172257bc70915ed2aa6401878f0fc220ac5548abaaa2f4f14a1a871caa2b00d404f551380320672a88c9a91615543e3d288352a1b1e1c4504a7194e21af2a57d4af0d79542e01980e5102b005404f467d902a19f4314548788fa521aa84c5d70d05541e2e7866a95431f7c5508abaaa0b00e42e255038f5620f20e0c0b301d106ee0e081baaa0323ec49154ffa85a19a2a7ec5ab0d7e18eca7dca7d152153e60e58ff4a9ef28c493c54f58cde50b44ab54f38372006aa78c8af29df23ec4aa54ed841607dc2b454eb8f62) (q (ReplayFast.packedGroup 6 0x366abd4c8ff0a3a5e92a14c90709fe50a2bd3c1b72afd5e9645789548c4f0f7c11a82330c4d5e8e43b945da8ba1af233ec747017e19f257ac8af15ea4e5a2fec0590bfa178a578c61d15e15e8621f843510d22282471c8b108fa238abcfc1f704155e760d981e327a2511abcdc98f2cb15e664c68893128545d68ba9799081a105c8a95799a44a4964208915ea2eb49048ba840924b15e5e04a87f8951f21fc54786c0af2b2c0c9df8922af274efc9cb57918e121d449f3578f877a53ee28185a6a0170324a7d4fcb9f96402c149828b22a95e364c8871328155e2e45d898720095e264898746aa6b21dca9a57878e3651fabc2c1d70df15e0e16d832ea2df0a84120500ba016468c138916ead0b5a148a857818e321852bbfd62125215df628383bd0b4d5dee10f8a95060259f2bbcc4c70e8d1a4e34994faaeef5a5c198576f918e5dbabbad06120f60b948285773854651f2bb8c2a32e995dbe0db86f8aedb06fc234576b861a20fabb4c22d07720acabb3c7172b214d3e05b934e8c4f118412c825b267e4a5c26841038206189c341480fad4a20ec407896aaa6b1d34a9a86c09f7b3ef4b42976722a20a347e35767ad0a44e2bb2c7510d954f26129855308d11b1e36385c88e5f25e49e444af8ab65482256c4af0e5e12b2aa6c7eb2a9956be3898985117655b44b895af12d95afe05e88192d7d5d8e4ba85a6aba31c1cae89486aec335c466485351ad55d7e00a80e0aebb003c00a80e495b700fc3d68ada9a6f34ec69b88771a795d6e3e682950f5209040078264aeb30a8c120575185a60b540089750abb702dcaed5757903e1e2aaddc15b2b755d5602b809cac4b58943ef57538f520902b3ac03d2ce95d463c08240ae9f02dc169574d8f525d2e01e8240ae934d64b6657478f9a098aba2c86307b95d0e14282f51a055d064d88a04ae7f1ea4152973d806e0902b94c29f2e515ce6b9c89f0ae7718d46115739936601d2b9bc9b313e15cd63c2883ead830b8cb60425f85920b1c12f878aae671f349c05731804e4d12b97c60d01415cb62a3859cadf75bec115425f84be006ab95c7cd04cd377e02b8053071133866708ddf0a6a3732568c79915a15ca63e6972780ae099ab92c805057d5c8e21384d4ae431f4c131571f89ea032cb8ec9bf14a55c6e02e8260ae3321346515717900620aab8ac03501415c4e01396f8ae23015c132570f80ae0982b86c0572e171f341325709825e0eaab83cd0f109a353ab82c04b00f15c0e1dc859c9a4f04ac0258074997732ec66385371a4d32ee29e853919755c061de859cadff111460356e991d622829aad3552dd15bf63cf88631101337e29485230a3a337ab7dd5f901955be64df80caadef0134b6f56f580ae5bce3e98264ade312a422183d8addf112412656ed809a0942b75c807057d589e3ca87b92c4e0892b74c04f06b25b7ab73c05700355b961b78694adc7267412756e183a201d2b6fc7c1049d5b7640395ccadb702f44304d25888a3492b6cc7e12daf295c4ff56d5839a2dbab69c0af2da30d04ae6d5cd07415b3e3e99316ad9b00a411150058e3623d27e2c40b081e4582227c44f05120a1c802444fa2ca0a4c7e2444d889e1b8422656cb83ae070ab64c0bd06e60b5ab63c813061a4d5a960c79b2d8a4b0441556c1815a5b02ac9c80d0fa619ecac956c58052089ab61c60725c55b064038343074a5736ae682bead77013cb5d56bf86f60b5ab5ec3a5262a0332b5dc7bb068e0e9497e824ead731dc43bb882aad6f29b44da56b5815a0cf415f50ffad6a43fc20a913ead6b0ffc1fe90e6ac1b1534b06548f931a523ab59c9910ede05842d356b18e2a500ab57c84d12ad5ab61db859cad571bdc4b5896d0fa60dfc22e8268ad5321a41f656a78f0e222441a420984121692b28c033029e5942b52c80d1075449602a81d7224953c64bb94f08c1318243d380390b9153ee37e94faad471e8c3d588ecad4305d405d801aad3f01744f1569d837e1524108569b8e1e02340cb81dcad33418c89a830323e15a5e16a82db016e0ce23f7c7ef11e55a56431932ead2700e43d386090b8d5a4640987af062620fab47c311007a03a2b46c2490a724632a1ac8af28695a2e1b182d6ad130fc421e5687ad0a454488e827b1f8d5a16b42826f050e3f52b42cff304e2463ab31c5e50fe946de3d687b112853f3e31985ed1c493ef67de828504f20a447dc4fbd9f7a0a2c1398fce9f7b598c7de513da27a0bfc8374d899b12471c8ae82df23dd36266c482e105e644b26c4d13905ce46b26bccd031af23622892c035014541ce00c83eca09f449483991b705fe413a839c2e705d241ca892d12522820bb481d5683887e5a060bb83f0acff080c3ff4a95acfe2a5482982eb207d2a561788a94acff421c8af82e9239159f6b3e82ed05fe44bab3ed05b05ce410ab3dc15102be1a0a924c0110032067a8e2c00f002e067a840d1d305ce45ca82ad08120aa4734176908ca0ab0bbc1829054a10349248e282f1210159e60fe8746acef00dcb3ac7af048159ce83b88db211559c61ba8262acdf1a5c3b3566d8f6608fab35cb23019231ba54ac3032251226601e823c824b1d6444c812527cd28be54a8a2f083d59a61b19666897f4af440c84bf0e8d599e40c82d4accb0244043801aacc709fc88b5279854208f2519c1ed24f2) (ReplayFast.packedGroup 6 0x55ee37f957ab13f4b8cc4f85c6b14b207431458a38a5253c22faca730be9546e553951ab1431a3c33552d58efe217271dc70925a936fe71d8dbf1b91175e38885d70d321842c4fc7ad0661371643c8dc49b4b122423e8da4b13b1c24b18985eb137032484d589989760e1aa9fc7ad0f46183a473caa714e6239ca9f85f49c0716ac701589784a60aa2c04c3ad3011277e54d89deb12b1a74422589383062a3ac48c9932cb1623e458847711c162363d187f4b1171874af5580b8e9e602ac44c43f0f565e82c43c877124962164d189fcb1072a1c5485571807a608a87fc77f2ae11056914841522ad100e87f9149241e100c8814e3b9b7e21ec71d5881a2da48e413791a0b08b1dfcc22587f9ee618e47c4587dabde1fd26e2c8771b8954e637f9538b0f70a84c1a587986e20aaabc9cb0308165e4ac3bc46908c2230c1f7554b8c0e18141598045808a552a92fc53524bd61d62e285c325c600e43d382b2979b16ac5e6587395321cc28dbd1b70b8561c63c087850fed61be0208242b0db18343fe586b86ee4ab2b41d683086d61a63c087831225619e0bb83ee8117550404582b2b0cb4b8cbc8586390ca228c3bf88cab0c3098413180612715617e38492d529d65d92c2ec607256e171ac2dc0c305b557fe3c195fe8c87204c16c42558106095231fc63f0e42190aa7ccfb529f16166116832eb03f260cc0f51d9a3be0ffc8ec585785660aa43e6883497872f0c248847d1a41603e4c4980eb0ab130c1985853845a5762408c8110f5a1d1c488883aa9c71814a71585182ee1342c27c3b30b39513e37f944e8ceb19d43a348118f5a204441d584d8f5e090ac25c3b90b4d6126409883ab08f1e8c3fa98458f0a20eab96c3af2e5936364138d8c97872e6423d8bc2b0871ba43758464b083176c0458614b07f1a74314583d8f021e244515647b056591ac1dc86712261e04ab5583980a60272bcac8fb2f294e164c4854b270960de3c08789114160d63d9831d2e9560ce91c915305163fd27dac1cd03a23ed24a5c94b09dd60c622a83f0b05f1ec401f85cab04360acc104e0591fa23ec7025795af2a53c2c16c869300160ae3c18789107553e6a7c9104b05344240e58ffaaaef1d84abb582790260b52072c0b701c9609616584d2b0471ecc12155e3915e578aadfd5bf15f160863d588a0b03f24044a3581d8f722ac2086c10d0d095f1624497c4b0371f743a585ab29d1606612c801a8db71b6c4705817817a0e3208cc119003560562a29288aa8355041595813914a441ac05c8fd30156046bb4822d2a83550404f580f8a8a1682bf7d7ef239d603629a94e4b01713945165809845a5682a80c877104e5402c03c5452a41601641380c90c8157c63d695f0b007015c05058018f66228a6dfc87710f236fab0fc7812c3d5ffe2a79450affb024c11982a8aff70adc25956a982fe57a26ecd2752d521e0c3c4883f129133b695b81dc99cb148428d8dd899bf337c6728cecaff313a443c8924afef003c008811cafeb1c4434c93c0a8572604a1557f388c6248a70dc0b7003536c689d95f3235d36b66d8887910ee36b26d8cdb110f6386a861d0db21560b9c86157f1845a0aa2bf7d1bf11ae4752bf6c2d90f020912bf5cc8f0fba304abf4c0d301b2006aa68c70f03225342a74c6ff29d15f9e9c087a32e6941b61b4836512e50f8e1f1817c945f1b9437881dc8c1728bc305502ba0da1aec815417d836205f2bf2c6e50de2077aa5ac6e929695f8eb2e823f0f662502bf0c8af28b95f7e37786b107de119a8f6d1ed23e61aec87d51ebafbe160c2be858d23d55f7ebef91e10b0e487abefc57f0af2477a672c51b19c95f7630b86110f4e172aa22c6ff28895f6e74a86f8afb35ea447f84db079e5f5e581943b096157ae355874b153529c653885f4840322bc54082012f6d52be0cc95548efb28943be407f8dfe21ecaf588e102fe2b8c0ee87e70dea52ba03ec07d000201fa46fc8df0dae239abeac8af0e9e21e427493b0afa72564a16866ca9d353a4473557783da55dabe8c1b72aa154d637f9534a9bf158446381b729bd5f3e21f843510d20fc2be6c1b501120772a2ec7030e9616ac43d945caf97506c37497caabef083c10887392bed5f2e480856512d9542645785292761530e43b86ff115e14a4be594f10b06530a34dc69b2a110806100866aaf9722bc3a5887727615f2638886990ed15f1e3a785ab2f455f1638381832bd55f0e108820f0dd61ce43b457c18a3a145c63457bf837e157c10857bd8e9e21dc2d593dd294e1af2bddc6e70ed15ee61ce84dd0b255ede3af93cd152e5ed639497a4af671a743b486e70dd61a0c3a1820aabd31d2caf44ce58a2e14746725627850a589a960c30325815aee13c96baacd759ac60f5639915e58e2519c3cf14654eee37e93ba91c71c1c471576b90265daab5ac2e32d695ec61fd9694af5f06e41054fc588263f12af9c2df2be5521e3839486959f086456757a992f65ea2bccc5052f311b1e3d886c68e5f23ec39755bb853656eab65c7c7270159c63e99670acdf1d4cb3756ab80c25aaab47c0552d955a2e40c968aab8f02dcb475279806e49e25ebc70717ad55b64c895c6aa7b1c4cab6552f837e54f2559c7012a5d21b60158ab28ccb0dd4332485f90da217abd6c1b3280d5d963849764af571c54a104d9b8866)))) (q (q (ReplayFast.packedGroup 6 0x5074374942ab12709dcb7b589198aa060c65557cd8b9e1a342fb45f994ea17e2be3c5f914de2a049e6866b040653c2ac1c7510e120664ac1985eac0f06dca2555cb82fe076aab2c05d04cd518e0d7853728c5530e3d687ab27cd527601d819e82cb05946415493845a0eec19c53dd8f0a20f29d0cb05154e23729cdc48731792a36a788a8d317d4dae3a68a8e96572084bba82f105fa469a470c74d3125176e26c859c8ab7023c0b1416580fe32ba093c053003501fe10b82190ae62334093894d00fe2c3438a98bb164e530c5958751293901fe09398a3160a28d45538b03277e1f9c47d8529115e253410b807f0ae62334c4881650e2a62ec2ad817f032a063cc5f8c99145a30944708c6108ee06bc22982470bb6304404a822d07760aa22edcc61289e2b546468c390762176a470c1b72fa2512c60894931919156e38a98a3160a2a9c4579555274662d42ad88df8dfe572a2add8b50e2a628c5828a35154e2c0c9df88fb0a5222bc6308c99182206bc2288ad5145a513c1e68c39184a323495386a52f9a1ce40be98b282cb628c58193bf16fa1d3443b88e127ba2dda093c219165a47fc9cd807f024e05fc0cc97c708ee318a093c8df23fe5ac438a8573119a07fcaaa93a12c0a4a9c35280972f9a1cd43a8936b28e2581c30897dd0f4e004401f816513261fdc3e395632aca156c09353a1a73647fcaaa98b52d624e848ff96b130be5ef604681da91bf47fcb588715273601fc46f817f032a0664bde989d8d4a025cbee86f528955ef6be3847718c2315c62d8c5d0dfe5ef2be3cc63116251ceaeb8ca68bb75ac438a86a5012e5f740b594730bb6034c00d48dfa73647fcb58969b0e2a15cc46681ff2aaa237cbe3989d2c0a4a9c35280972f9a1cd439b936b28e2581c30897dd0f4e004401f816b02ca264c3fb87c72ac625cc1b58126b13b62d4bf5989d09be31cac5ac48d08ee301ac4ed8b5303721dc65357c7ad621c5442287512eca4fac3d8985d03b55a6e28d852118ad237eb588715071e16342bf858711be4e84352809728e605aca3880d92fb94e8663188b11936323c65389dd8e065f1a46fd6b10e2a21143a8976527d61a943d8887329d65facc4e985d2d36237c0b181a915c22b8c07689dd277e081439293a0a913118c9ee544f8e0652229cdc21900fe47fca4b8715274605fcc0d8b3316564e6c3a68877289e6344591581b8e2a55840db94972d62512c04a98cd1956328460c8877091a606ac66d4972736633465342c386aa0b0ac6ec0230451380e6548c930b56327a6fdcdfb1c0638021f1c1f907c5555eaab865cb1b702541dd81e305660aa40da95c8b1b30244c6bc19503b5556e328955ab1ab1a8c42258d390ee4f72c68d4a727b9633e3ca822ab19b21dc3a68715274605fca2793b515f24f746395493891a524aa4dc2cb09a92386c518b05154e2c0c3f388af0dfe1d3443b944f11c25424c47817f091a13642758b752936632e5b8822d16dd632631c8b7ab18f154cc6158c580ba0472c61c4fd2c2162a62d598a928d916f6b1880e2808f16f495b96312c9a011ac60c395182551b6346946cb1771d4cc5d58bf8e9a513ac5ec7dd11bd62ee4c98fd8b173085c5bd465f81ba197ac5bd659114a491ac5accf111bd62c63a693dc80ff01fc8ff983fad625eee10c8b2c9c4b38943ee8d4880ff01fc64d48ab8ea61a5cbdd88aaaa371a5c3b454e98d4a2112a2bc7150ed116fe2df9790a6cf02cc0b546d38d4660fa2abc6770df101fe6278219165a155c03f8845195e1a7424187610e9e21e4651861d18e607b4a2b88fd0da52bae365936727d5155e627807f0ae62334c488caf00fe086410b88450aae546c43c84830e9e1d846318b2d191e22c40d7869d0e0623846518ae315d6173c9df89ab0e525fe22abc8450aae231cab2884729d2546e3528b2ca9d3211434587510e12120c5968b7f191e1a74be8870319465fac30e85cf11ce2a143345245858a0cca626c6d92a35149698486f880ff53a4922807f119a22942b9850d189a120c43c8524a9d332a4922cc4f119a229403f8caf10ee15cc28684830a4b13a4914407f994e47fc03f88cd114a08649228c4f29860864241852518c622c4a2e8c8e8a4b1c5424188773036155ca7497eb29be5f449188525163953a624188770e9653a42d58c8eb0373254599981b2fa23062922cb311926314c241887b0e2a5174c0d88b1182e5f44633407f80fe47fe10b8b7e80ff329c46688a5195e313ca61821910ee1c648ff807f0136025c9228b3280ff120c3a58719165a318c352807ea48b120c92292310a42318a922c4831e9a491c27492290ab6258c25b9861248a47048ca8353187501fe458807ea3ff530c10c8573119a47fc4c99605166547fe10c84e910ee62c429282030afe30ec46385572aca15ccc5a91ff0a2562d68f9836f21b947fec5a8b2d0d4a0ec48ff58b5858a231c2ab890d0e3206dc34587690e661ce437c84d70bb60f9c59698b3812e0ec4bf4816ab163155c2418877246162be23b8483091e2eb2c56c51b0a42368ac54d883315162ae2d598a8b1431874c5058a98dfe1d2c35e58a79e863c5409c8e948bb323242ec40e586220392a2fc7ad0b8524aea2f85928db722c449546d395e62be454e8aa70da61b6a516c74f09d628b244dc74f27b9223e44d888f0f15) (q (ReplayFast.packedGroup 6 0x1132cdcc94511de23c43e49490b36f06d40449290b36b496c8b182eb239528ce2708a32b367241c2808946b363268c50459afa56e617acd6c89533571e8c47740df81ae037c00d58e58a666392cd4c2d70a820b62cd3c0570c1a1ff4052971527b606dcb9459a5917625c2cd1c3730f9a4c5ababc6b10e761cf4bab45c98f4e1722cd0c6310bde16d2ccfc6050b8566765009306b3371c543b7599985ba20fa98dc6bb269a4c6c44159978bfe1ff2ccac8050581664e47b8882b323269c13380610df1630e2a098c2a6ab4d5411454eda9da15bacc7c6890d4d663607080b50415662e10c8b31165e01fe4be807eb313005400880a0b30f0c4cb9f567d802a004404e4a95952a59f418282ef206d06260b68188b30b218c1ed5737804a5cdc03c5983802a004413282c7048166063ca8228b2bb1114cae597f84de08a2cbec9ff1416093c00382beb2f725e4493542f8d4a50ba338c671285a5abacbcc55128a15e760d981e32f3a65de0ab81f3041565d63c383eeaf671a74bd9556983be55a40ed597383b661744225971864e5d3256fc6bb10c62b7a0c3c16d030d65be21592748c4b1894344596d802e0064090596b870249f43e981230d2a2174a42878127ed05d60ba81fcb2d318e4960593d8a8264f2cb3c097077a659c352816ab2cf025c94881b503625fa2cb2c1ed11fa5bbc30e89deae6f5cdc55a5963a61a090c3d48614b2c302f416d595f85660aac02b8268b2bb4c3c4ed96ed0ef20f6ab5bc7930be201f4b5b85b4b09b613419a823cb2b708340f181df00a600d4b505959806e655e3d48242b2ab141c2d35953817a0b4ac37c6b30d5e06927c2cf851e8a23547c1586b9a2a1f746d94ced8e1e065c676581790d20faab77c1ed035e14b4102569f886661bab4cd699067261ac19756998082613412183350f0202f41bb82daab630044090503fad3240faa30c67d2b61486616a981705b1278e4f1969f037a084a385c70f28c1011e38580468c4f14fc313521384ea5bba8b0c81b05b145168b09145243210249095161b2a645841fb9228b2a70fd41fe9156b2a315242d0594f931259621adc24906b5177e34086850bbe0472c95c71b11e15fb6210830f097664ac1f780192fd9653601380cab2970a14b625949809e0d1c127594780ae0a5c0515133a266454413c9118ad33651cb4c82f305ea421ab4cd94720d60bfcb4c594786020c0c17b9062a07f651c81f9039060a5a6281fc2fb207d651e89d904305f2457aca2d38b2b01650e4808755130225126d4c573315e36a2ca0c8b708a564fe40d82d4b27b0ebc923c4f90b39444e8899247081e45e2c9dc175033964e635786b1115164de0d994ed325d5fd604d97f4b26b15cc4bd8164b26722c423d9462af67042cbd987350e721a0c37a820ab2632564a168670b25f06cc108592d921a25aac95c013002212ec18782d90f120fbac94c01f0f1e18e4c93c5f10b6964962618860b247115493e59218f0e09a2873d103220e105c8735465a8ca07ccbce591f8e2626143b5591d90fe2a3c36b93b0903b207416b591b88c2646623288c9323156e6adc8438b233078c2ce991780ae0a6c13258fb93121682be5c1991c7533964c097ca99bf339466f585b83f263eaaf4c6fd2bd15ebe0f997aea6932074c2d534788aa0dc4261934726920b6a2f4c7050bd1062e015818a93c31a444f054ff8d1a53fa267c025099d1886310881eb22b10a4c89c8691151368607880ef1b4164462e68670b21f0a741e4590d8f6622a281fc2fd207d642e3d4990980820912c83c7e911e9641625a84689223243c488954d252e22f4479492791f6249a9f6c6b30d620fb256ac47915a934d668580f91a6909561da82549b4b1c349f64bb19b4a2ec42388bbcb2071ebc116883e81eb03d44258aa2b2031f3c46540e5807a0392c7fc53d29e163f639f92b4ab7356e421a58fb87ce05f25ddc48f177563e635986b107e1509e24194268b83170436558f7a456490c17791c282334e349b086c88227044c08c4abb94ca2aeac7ac8c70a9625c2c79c3b50202058ac78c56120da11a2bdbd7b7160563be37881b5282563b61638334ac770ec4b1d58eb8bba1be2c74c1db03c61bd4bee98e780861842c72c8ff15fd638e5428a732f9919ae063866ab1c320e406e85092925631e93b80e88da34fac368870b25c55edea1d84b2af6b1eb42e5416582ca320aaafc70f2abe1b2c2e0801aad53008c3cd8228a96701040d24201a74a623441a894082cb0804c63816523fe522c04a87030bca1d8465887552d621c54457852919365f443b48c630d3a06bc23b8ca30b9e5edcbda8a5915c22a2c2298451311e239412388730fb65aa462794450802329c2c99791071e52cab54d4192aaa5aa465358df8e2a5f42363c0430d8d6346241848f16e537660bb8dd8b19b16ac62e57b5915e28dc51a89ab160a5ed2aa4c6e92a9153ae158940d05511cae36594eb27d5080660998cd318e47fc0b287550e2a1da4345869d091a1f743818cb1115e14a457f88e50e562b8465187030b9e080257fc8af15fd63368ff948b02c92f36020823c97972f345e558c782ca1d549538c8e87c7063c1f140bf817e058ac5ec4770906310ac5dc719032e011ac5ac3b102c519ae0b1816b01da1a2c3354ce58a523392c59c89d1c75628e1ef98c6a83b) (ReplayFast.packedGroup 6 0x3c44f05a55952e2a2cc555a53b48254140ed56ef88fa318a4efc1ed13be5bbad28c7531fb1651634e999aa5ab203496a95429b2f59346cb5787a6466512538c6fd0b561a342e78a70a753679cbc58fd90e6e554c9d4854f274a22ecbc396592f56581434e87f910ba0efcaaa87890b4e10c44545a4f86c2654ab86c29f2e1950fe0d7943eb4931d34d24596f90d265bad26c1b503c55dce2a39710aeb310bcb364ad5835a2b52b40d68107e210fc0099758acab5dcc21b533992064ce4aff5525806a5492542c097289666dc0ed81b12ca917d654288d30be9649e0129926883b21fc0c18ab308de10721aacff71fba0d547d55a4ba31e0a148c05a498dfa1b02cd2d9d91fa556ce45d99a52b6625b2d23c737323d69168c190c706a246a2d21c37f2e41690602185c4a87f0f3c0f684e3287d28de51b89e52ddd68fe1319721118a52c2803c5ab200d5976b2e966d128527564ea81d4a42f145c90b5441916e06bc29084db11fe0f3ca205a3d87f666122efc5df024568ee32894e2ade7057c32880e6a6b700fc9ad56d786d25bca714c7bb0fc25b5c7145a39838a01dad1bc49f07e15b6638793e694c309fc3dd85f10f325b64530534d805e4d32caec16d32b968d622083f0b4670a74a0a574582da5d129bcc0b326f121b635d802b132e21b28b7c03722dd68c601c9588b45f24ec42056158fc6585403d4bdb8c721aec5ed5a2d965e032464e5a2b957a2812d14c42f1b2d689e58680c916f5689604a81e4b44706ccc6c99e303c6077c35380872b0f063cac353c9836e4f22c62c3ad065d570e1b398c4aac71c4434c95c32ac568862e794f4b42f685caf45a1faa5e1d14a945a1d82125efa947c8c708d119ae2e7861d0cd64a3a31fc0c9104e18fa4f0c1af116e14ec4f0466f8b9e1a4433754f5909a53d2c02c61d3009578643b88af2bc1686e78a8f13088a3b8ad0ccf19123e3c92cd9c715274d15662ac939493871d6c41c99b2933326644e180fab42f2a2c540946cb42b042407f9631256e058a33ed41f0aba243437b867d041d684e2d485f6808f066c0234da5912e3692d08c01501c5331e3f98cc6b41f263c3b65a0d8e2626443b75a0b8d22541a4adc84d12b5682645d89852a4d681e4c894ccb40b1d643a35a038e365192802c1db296a183480259dd91de64ac3ed99dcb4030edc2d259ff81220782cbbc7a52bde1fe2c58c1b327a265dca234a9f91fa1aac43b8a9f15f662c2cfec85712dd2a3e3a686fd151d23b63d388ecb3f71dfc3e388a911d967e68d48599239534ce299884d11fe256a663c7170c2d32f633d86948a6332f42988533198d32f665e853d1a6567de6878d2d0a66356acadc1b332b55a7e3d9969eb3eb109c05359f38df2180c0f153a991764ea2c93c793324d67c60fb890d0aba134acf7c00b000e11141ed877904a1000e003800333db04ecb7059eb8276032a96dd2db049d1b56293884d12f622bc36a59e98f4620eacf3c7130edd67962b2811b12e61d043a286890dea084aa21c74d10ee510a03fc91500fd644e45f871b291a23c43d2991290df4fb493a886f0e8d678e04d929086b70e5c1ad59e18362063c9ed59df9bd20cbc6bb59dda96a55240bf80672775671643d84892a7113361ef853f271e671426659dba57a204c96582d8b1df141444e8759131e2bdcbc88943128a1eb43278905107d63764c785a0ab9f02d407154f7836e11a40f181df2553015cb8a4c4da55251aa524c1b3041527864f082048db323f443c84e909060f3c4588a490e4a5fe4ae78af30db253da524c8b1096250fc6268a48adf71d3cc024f9ba5a2033a71ac133025a3e6a580c1b5160138967128e34a7bb0c0c3cd96fa9c330bc48914daf8efe4f726d6cdad1c46386443f8daea037180402c85e29f531e7cc6e4e399f5204ec80d4dbf9b7e38f46e3887f1c710cb6329832cabe706c4c77536f915e51126c1c84d1b0519d61038674a2bf4e1cc9f966712d544d63fc87f7117e4dba894d1292bea57cc8d45129a26a457c1729128a957026ca55525d80260fc292ad25d11b6235492a525da4ba235c92b59d9850e09ec88d50e78ca6039a561c4c3304d10568738ac30829675e9148407220544fe20b913e880310048a259d5b3aa0fec2089140b3ab4524202920eb3a70a8ca0759d182ee49d429f83eeb39f1514a28582580364cfcc1259cd8a96231c37c873d12d95e1e80287a52f0d672e38d88bb036626147ec87330e6e1ce437c95532612082a55fca41157d2aee01087910be21aec2db8abb0fc55b163cd83032d895e7e0d9979eb39322fc23259c784423f1aacbc4f70a82565aa8dc7532a35671621b92f30b3966e627b853f07be13349c7835d0b3966b627b85a0af334f4ca5194a9806a0692494d4a91251224e38989910eaa1414bcc8893335a66e2523c5332ff6291cae0556d8a9a16724c3c71b036e22fcab689912f4e3f64ccd900529464d8439985ff0f4a57bc233829f0ff121564c3897128fe25b447a88550f4a4fdabebc3cf2fae4eb2bfdc8fd09ca5fea8f4d9c5338e16548f459c7a46667162cb859b23c1670ea4299c18e8a54bacdfc22d2a9a0aaa33ec67d12e566f619a842d0665656e38a995b325d017e38a81bf118e158ca9794bf325e4e4439f87690df219e402f53cb917e4f2acddc06304c911361248a591462))) (q (ReplayFast.packedGroup 6 0x6b8678486091e094fb61f983f727da3bf2093c0330d6602cc0935adf86020b9c7855add9d6e073c72f5adb9d6a073c72e5ad99ca6073c75457759d5a073c72b573984e2008c20781cf2e7265fa8f8d95d135946a61709086a0c747c48d4904d05de418a8d4c30505e246a28f8d06b235e0bb48f84b2b96565dd417191beb5af2cac8f25043a0860bd417e82e3225d410ed6a904305be416ad6ac2e505ee40dad69c2f505fa3b62d68c2dd1b3610c454a5acfa5c65a7c9f359d58c723daaa1cc7ab3271216e3bf878110b5451631a8f6ea0af0adc82b50eb8dfa50e271fce3f1f8b25e471e4415882a43ac7e290e908224432200c40133aa4512d66c1b708cd047600b8019023944fe37984668803100489f50eb882a3f14204840d21d56b2e566882cb57b0d4c15e4ab58c722ad2983c24b25ee4c1ad4ac7530eaa5a92b7bc80706a65bdc97b82beaef31324bbc5a37827e01e2b67c29b2d9d419e0bb819ea05740ac833559583ee5652476c5c32ade23b2d17c8773155668624a84f1088268da5a3c6a1168d652e05981530cf60174d4a53dd80524f7236cc97d0db15ade01296b695bf101c56f550192ee5402bd1c74d2f452ad60188ab49a4f007c693594785c26af2c02c74f300929c63a58a70a88311aca20528f836e4a3a8afc8c722bd5bf63cc99a0880b1014b7e592585ea652abefc6b32fbd57e617295f8a65b0c4c9965745880e5d12191c323345d4d363ce934cb1b700dcca358a586f26492bb8c31d2ee159d61959674ad93030cc52481d81862072aafc373262e1e14b6440f5909203d2473c70311cd1d5e3ab955eb0230ee4c085875afa2636aa80c74f2a01022e007808aaf471bfcbd1553b8e0e54eaa13c97d284d552eaa59874af2b25dcbca57df8de25f7abfcc97d2ff15ace38996b2a9fb1d2ca7e495392a650b6a16866ea64709a40309322aee71f3414f97732e51698e12e8468b49700ccab356d7839e01eaac6c0ad1f352ad63d0958d15695b3e02b96d6ad8b15a4af0857087030e04b674a03900e0d0c50182bcabf30d040579724826304c4afc96c4826300a431a81310199455e8ac915111a6455a91bc2211f8246168a8827f223117063ab85c0a267502c3534fd58212654a544d133230a2a24147828d1fa946168998fd123020a448c75133a266461413b82791fe546168998fe104fe478a899c27504fa09ec7f35117a22e48dc899827504fa44e288bd11734960a041449184a22f446488b828f223948de136827334c50456b0e923700360b4c08a9294b5931d1c378820ca46f004405e9294a43b487488883f9246d601634798048ee309b409b83a1142e4afc4ce82270ee26522b6dc37b2db56b1e0df9876b58b055c5985ac3839a124a97ec3a325fa0932d60c28f0fbd6afe46b8d56a9771e0ca5d5abd8686201c25282bcb3cb215ccf25abb8e36551ad5cc1a5003606d45735ab7845a4abad55daab1145695637f86ab0eba173cd2a5ab58dd252c2d59c8b1035a2a5ad58d3e708661b2ad56d03f1a052566426852712b14fbed5693eeb55f549cd56c6f7283d6aae27b859cb5231d342749a90b5531c4ca015aa78192409ad52c8bb095d58660fb9618a1bf213429c90deb54703246135a9fb53e634ad50c87729316a7e23188deb53b1474a214a4982122922d4dc8af29fd6a66bb28d9b2f21526649293bf29316a5e090820ab52b0e04090577b8a9e167a54ad77b15296a4e09e96c0a27f4514d49913f33a96a4e8a2840d33a96a4643f93c2b1c716ac3809a1728da072cc7157cd94ea5f32abac1ad2aea4eb2d47c8970d9d614e28198528d9f1c3c3675959854a6562d46c93510756a2e39e86f8b513204cb645a87a07a4144175907ab50b0c6cbac5a838eb24f9a901c4fb09f2210283ed07d11b6424a8f3d1e711a623548f1915105ea41e28f3d1e72406236c8ab82f520f9480e8b882f52125479e90188db23cd6a063d5878ab4ff0d9c98b5a7d8eaa1d9ad3dc041085a08f2d3cc1490be601f2d3bc863144a2b64ba28881093e245428754a1a5221c64a5059158f666452d3ac30922dd69ce40296b48c831d7430e8a9d0c8169c643999dc93ab1bf44ea95e8b4df3f8cb1bc1371f5958a605996372c5169b66198c350b5630e2ad8c1a5001e56c2d2cc0c91639580e2e796032f99578e2179822a8a725dcaf14a6f8332514a4cfc199276d1b8e3ae868d0b9e1aac3a585ab133e2a5c3718a7914de2a1cd2c55e18a9a30eaa6dc1cd1519508e4bb95e09f671f0455b438b8716440c0e88fb2871707340e58fee870b0424a63960d28460edc1c2873f03ea1bac37b99910f0a1f4c16c838a870b0424a63960d076e0e141c681f529b5572615495c9056569ae13492b0b4d306ccd1253d98a5e22dc9ec93acb4cf2c1c543946cb4cb50843759406a83b1574a0e4d7188ea11dc5d345218a4214a46b8420192020802d31c26f23c568862af995ab39303ccd1053d9947206b41e793d88d9f06643675917af320f9cce458f1918e63c4c8b5a6190f617a2d2fc565021264ba6d2c1991b496976ab785c30f4e23babecc5232fb129de04d81e48c8329dc3205a5b8c1a23bac74d4e928b61c54352809731d14ea64c88715275251faa62c11b29891b6e37f88770db54fce01d93f3033d133627b84ccb4b35f34033866ab4af22dc29c94fe93c3) (q (ReplayFast.packedGroup 6 0x3b841e0829b00ae1cfc39d86b30ff610c401a801b134a4d8c06249a59e1e1bbc3728f0911e66afa3fdceab0c6f5f94b6a42f782923bec140858d05ee39cc17a814126ea5b321d4cefb1ce60bd40a082810b1a0524b6689eb142a0e8419d89f1136626fc4f78a41005204fc7708e5503a218dc24980750f9a1104024826885ef3bec2c6828107821abc37686f10dca0ea472a81e303a2051c24c8b930a06340c17b8f0b15b61fec7828f090c2a17c45ca44999caa008c77d82810292087c15987fb1e165aa417b89f1093226cc02480748ff704fc77087cd004605243578adb0f463c143d0822913de27c452089b3093a01f4466966289330a0410f822313de27ac5208a1509260e84220833b2b910ea677d858d05020f040a4813f1dc2015c0938e8f026e0ea424c829f1e121e549ba822489331acc68185032fd22d021d4cefb027e3b840938e8f026e015c2c682810782052410f86af05ba0bdc7858adb1e0a00c43d0822913de27c44f58a4114d6285424c85b50c561fec3e6829f04ca0cec1d447fb9df6163478487fb134a0714bf2849d0862235c78749a580661bb437280a3013a057430747fb8ff6269404c80e6934b00cc39986e52a8205743b447fb812a039a24cc6af15b63c1401985e509323c242f68f0702ba439a24cc0570f9a0a7cb9487a301461fec220849891b317942f885f31e0a556c78347c580460524140822313e226cc09f8ee12c4e1dc478683811d1d1dc6025813500f118de7848efb1ce60bd4014821f0d5e3954159813d2e8601d403e8333000e17942f880cd1e0a18aca2f45c98be235121e0c3c11d5607341e097e50b9117be78486ef0dca3c3c47988d71a2d17260a48bb487831abc0d086f10dca1acc0d2803503c5052635883f30812103c20883f71e023aac7878efd30ce13c473981491e120a242788e730d62619c3598add0f8a3c141e08e5489e300ecc3743c182963c2c0a48f090be20c0c55a414b927e50e20a4c7a53272140449f8c2706063c2a09fc24735c604fc1f9840907ee4fb4bef8f01096a3bf209fc26f0d5e5bcc4f889b3027e1e843cd879f0f2a3c147858f0f1e122b6c3048e731caa00a4026813b00f201d42f281cf0d8e3aaa09fd6f313e226cc4f78a5114826b8c137821f0d621acc37886e5027e3c1401885c91ce6052c22084451dfa0fc41f6849f096a3c042f781271caa01341e08e430c6e0dac0f1858303a2052403d849d1e0e17c44668f0909e20b74d6f83c70ca621042cc941a89e31abc35984f1122a52749574637ade627c44d9813f1e0a00c42e48e730bde049c72a804d0782051c77d45ef84de5bcc09f8f0500623a3c9aa8f0d35c6052c2228efd0d62110435983f1096a3c042c185ef1df60bcc1a387708bdf1bc439986e50ed60db42cc896329d90f0613796e08297172473996f3027e3c1401889f1136627a49879ae304de091c10f86371e0226ac52583c11caa0134b76824b0f823c340a58e8f068e3bec2ca8321078e04a40af89a4829739547828e430296236477d414b9caa1cfc1c782a90296513433d86952a5e051c59f414b9caa3c1437686e51e0e18442f7814b1685390e0948153134b01e42f78f0687830f0477d8e430496013c4d24e43868e2692525c33b049a092c3e0804f1e1a0e0c74743c18b2a0c840ad82a707820cec1b6824d0f823c324d5cf090f761864b76804f1caa26960938e8e91b316543e1c321078d18de2e48e732de627bc520826f0d5e1acc2c188d109263aac0e2949c8b935bcc09f8f05006227c44df89ef15b229044e689e913b64c3cd71826f043e172431b82ff0f863bf446c84410d5e160c46884931d56071401a906691b3087c1379ae32de627a498789db13e226fc09f8f05006217244f789cd15b218dc17f87c31dfa294435886b307e2127c2c184ee91a3160cd6147c58d5e1acc01a842b03491f0e26c8445048e1bbc37883cd08ce1cf439f84d50f863aac01a99ef0d5e1acc0678c0718c2067c04d85ab18b51f0e26c86b302fe5f3c621463794d63c0431b8f0f2e723bf43e18eab039a061a3e1c035086261ba24cc1c5119a126231bcf010a2a091c72186a90dde1bc4cbf8eab33da119c77e8445347a218cbd8816f001205c424f825104961f043e2833b0b721f0c78686b71356292c25988fd26ca3c442cb89a48b7316e43178637110a220c47e88d111b261cacf6c6b10d6612d421183eeb2ff073435d818cae731ac435984b5084a0fba2e4d6f3027e3c1401889f1136609bc2e48e548b8b247c6c5413f93e226cccbf8e730b8a27cc52b826f0d5e04fcb9c8e550c12181c78495590f764cac7875739805209bc2e4c04d33d9171601c80431caa3aac026813b2e7104fecbf8e73005209bc78385c50072010c72a8eab009a04fcb9c45c59e0e39cc4f98a5713e226cc39d86af0e66172478487bb0fc21794aab85c48b931abc30485c91caa17940269a36b2ff27cc52b89f1136609bc357803f32fe3c2430485c91caa1794011804d03a201eacbfc6af007e1eec3f087df0bca235caac8f0eade709bc35787330dca6b9ccbf8225006200a416e8f051ce62b6c78582f71df65bcc3b45ae784de091c35786ef0de21e343d0879b0f3e3c147858f0f15b639ccb6682ff1e0224fcc9c842508ce3bf4d72c44518c56b8e12386ef0de211a4781844918c5) (ReplayFast.packedGroup 6 0x4fc77083c11e1a5b3c72a8023050e17ac7809adf0292088c4f889bf1366000c4f78ad914a22904785857306421ac43598f090d8e3c144d58f0f11ae247c20299a11df9000e739800333d526ae35786e5305e00fc32893c12ab11b1e09f8ee107823c34b678e550046052414382f71e026b7c11189f114d63c2c2f899292dfa39cc783994b1d1e012c09997368bd70bdc7808583027e3b841e08f0d2d9e39543e986b10dda1bbc37285eb101a1e2c3d187ab0f5a3c2478788f31e0a185446b85f11c1517ae190813f1dc20c8c17b8f01043e1cec3769adf1e1635dc19b967b321e3c242f5813f1dc20f0478696cf1caa008c0a48287044627cc566879b0d8e1ddc41445eb86461bb439d8321043e0bdc7809adf1aee0cdcb3d813f1dc20f0478696cf1caa0a1cc878f090046052411189f3159a3c2c35786e5123e3c3c36396b90c5660bc78286150be23822190c13f1dc20f0478696cf1caa0a1c3e9832305ee3c0439e873306423c442c289ab35be3c2c4a38c27123a292c69e83bb0bd5292e37686f10dca0ee4b9099cd0d2926ae406885c8bd73c44780873d0e663c2c4a3891d1b3e38545af80f332d63a3a190c13f1dc20f0478696cf1caa0a1c01187d306460bdc78081490e7e1cf435886b30d2a21744b1880d1e06134cd6f8575044627bc520898906420fc42bec4410bd514c646b8f0887830c8c09f8ee10e761bb442383c103fe14c44d5857d26c669fc78487b705121f0c340812302aa1b1a3e1c159079115f64d585310782211c19182f71e0204fc770873b0dda3a3c34487c31e121f34b888e55050e15f23e1c6ed0e76211c3448e8f135614c41e0832305ee3c04144857d8b0634d2298c57d078207fc423832305ee052409f8ee10e7e1cf437786f10dca1664781897309a6080c74793631e120a24298829b077e39540f195c303a202cc739813b161914c60ff86ef0de25c6c298844108ca344429a8d048afb15f478843c1878226ac5258e55050e356c5258e55050e26ac4238323027e3b8439e87c31e125d1ca948cc48f87292c72a82870f85292e1e089ab1496211c19182f71e0204fc770873d0dde5c44b8787cd1e120a246ad89732a5216642c18cbe9497211c191813f1dc21cf437786e51e2225ac52597110f9a3c2447a828911b6357a525c8470e7a1bbc4b58e55050e356a4d5c13f1dc20a74784826b05361f0e3dc86c782923954011998113e6295c3ca82f71e02087c35786f10dca1f7c3f088d70bca17cc2f88f0f1e0e3c14aac956f0d8e00fc3278eab03c26b7c19b81cf174917ae0e8849287830f04423832305ee3c0409f8ee10e761bb437886e50bd61a2434081590792160c14d8e5503c607445e845eb87820c8c17b8f01027e3b842f58f0905121ee43e189ab0536160c68549ab85121e5419182f71e02052410f86af0de21b9472a8023330227cc52b87df0fc2235c2f285f30be23c3c7838f052ab255bc36389ab1b391f0e2f58f090f720a243ca82f71e02052409f8ee1043e1abc37886e5109a1f0c14d8e55004666044f98a570fbe1f8446b85e50be617c47878f071e0a5564ab786c71c2626ae01f864f03c2123c19b9adf17491f0e1448d4e8bd70c8c09f8ee10f9a0a74b888e55050e5c1a2bec97509af1ccc372876a87830f0478186e50e6616643b543c186460bdc39f873d0de21454269820d19d214cc669432385ee04fc770873f0e7a1cec37686f106d20d9c1b286891d1e3c0c10984d30646080c1e08ce6864704fc770836506ce3c0c7478203027e3b84358873f05ee1cf41b284d30d663c0478184a11dfa0fc412e832307660ebc378836704261bb439d83690d123c34377906d0782330c6668cfb05126b7c27289511e124e0467c898d1e210f0609f8ee106d23c341b38e8f0cce3c1c19183b707661bc439f83650426331414482871e12669c72a432385ee3c0409f8ee106ca3c0c2ba873f0de20d9c1098e8f040633ba190cf030aea1bbc3788efd08ca12842218dcc85ef04fc770873f0e7a1abc35986ef0de20f0417b8323064215f4211803b1dfa4de40cf85eb20da0d94781846509ae084c2218cdf19c21ccc2cd8fd88bd715f435786b3064600ec0cf82f706424de41e084311e1e108c39f873d0dde1bc43e184f70b3616541058f1132563c0c4b6846511aa17aa3e1c3230afa00ec17b83210d5e1acc0cf83c70de21b940ad81e28afb0c8c17b87330dca15f40af87688afb04fc77082f706465f9475581cd2b7639542be87c30e661b942cd876a8afb1cfc378836706ca3a3c1058f03026615f41018b0f076e2e22191c2f70782052437886e51ce600a41918e55050e26ac784998113e226cc5258eab03c2073c7398d271d1e04ecd3c8ab51619292e7848e550dde1bc437284311e1e23cc46b8a4b1d1e078c09d81d134f22c5455ac1591e0d26ae1918e55050e39cc01482f70782052409f8ee126c63a3c02580ab1356292e0e88d26935f0d9423249ab935a26bc4f58fa91e1e265421284311dfa05b4755432385ee0f0409f8ee10e7e1cf439d86af0d661bbc37887330dca015c14d89ab05123c243e693630c125ca413280c51e0a63c41b2801b1e06084c2328035084a0f7c7558f0f0d76292c9b487a311e268cc191860d0cb9292e7828e730e761abc3998f0b0cc618e46fe8e330a6a33ca4d5c2f7027e))))) (q (q (q (ReplayFast.packedGroup 6 0x185c32880448afb008c77d8f0100063b24af68f0b05f600f4cac81271e123a3c0a18eff0b020a3c2be82971dc21eec1a3844525f915f60118efb1e120a3c0018ec9304617ba2bac6bb1b8514c635886b307de3bf4780802300063b2406385311caa00dcc2682971dc23bfc22283f5188514c635886b307de3bf4780814309eb019c0018ec90de21b9477f84f51d5607840e78b7289eb1abc35986f10dca127602081a383c6068a24ccf0900ce000c76486ed0dca4c3478286150be2344a0a1c3f51dfd00960018ec90d5e1acc37886e507ea359c5a7822f2aa2068c5d681cf1d55008e0018ec90d621acc0118e55004a0c7418d8e731e02050c14a83bb045a3b8477f849907de5f7c77e83f5088a04ec5a74499804639540018ec902860a54770804d05463c24012822d04d60c74739801f063e3c2c18d873f0e7a1ac435786b309aa04ec1f684410c3227dc4fe8a65136664a403c8f05064317944e7414380063b24012831f1e160c6c780831d1ce6008c72a873d0e663bfc0a18f0f1292247c190813b168a0ef42c18d3c8643000c764802506363c0418f8f0b02863c3c48f8eff081a008c72a831d1ce6007c16e873b0dde1b9413d82931dc23c249b187cd0f523a3cbab812b015668cc3fb836911e20c8478185752e3d0c8655789630d361a520a1ceff004639540018ec9004a0c74739801f06363c0416e86f10dca5a7c75581e10816073c5b998cb085209ec1498efd1dc23c240c39363139a3a3c4de812b064100960118e5500063b2439f873d0de21b940128d9b0f663aac0a182412eb259b40078f0108523bf426a8eff03c2073c5b88b6f16ee09ec14984dd09423b847848b791e065d6c2a3972a8287008c72a80031d9200946cd8eab004209ac14a82a31dc23bfc784804d0f76050c78285f12dae26b498782510882111497d8efc828701340018ec91b363aac01086af139e53642f283f308525b5c8f88efc804b008c0018ec90e7a1abc37686ef0e661b947878143078209ac14a82a31dc23bfc78488f30f22235c0128045139e1ed430b86550c9e19447808f0b129239cc18285c4804b3c243dd8e55009a000c76486ed0dca3c1430a80250be21f8c55c8ac1261e26cc128807b08de11146da8405884e3bf21e0c0031d9201047878e550dda1bbc37292c904823c1477f87a91e1223cc30a88d7052617220a1ceff00463954755802100063b2435786f10dca073c0f0814304d60a541518ee11e1201343dd879111ae2aec78289cf0bca58520a1c0231caa073c0018ec90d5e4b24782809d8d762f7a011c02300a6000c76480370542055404e97e500063b2401b802300a60a840aa80a1024e39cc77f873d0e665a7c78783c105ba0c6c18f8f0112923c2c206891f0b0661bc3cb84f51662109c52781431dfa2b5c78388630c1a14c444043c180063b2415080232d3e3c3c0938e731dfe1cec37787330dca45bcb9f92c90f5e3c244798f050cc63c2c46b86391939008e77f80031d920a8439f873d0dde1ccc37280232d3e3c3c1e0916f24f25cfcd3d877f0f5e109c78488f31e0225247858efd09aa235c48f8d5d1c0e362c13e84dd09423b847118f0300ae5c442a382668783000c76482a100465a7c7878eff006e1cfc39e873b0d5e1acc399831d06360c7c0628f0112923c2c00d840d123e015c1e08ee11e1639cc77f80031d921cec37786f10e663c1433186391b76109c2338efd088a3792011ce8f1dfe000c764803705421cfc39d86af0d661bbc3788eab00460b7418e831b063e39cc0628f0b0156009c00d804900ae3b8420298230852119c77e844502da301c4cd827d13763c2406786090c723c12202cf0b1e021cf435787331e1e252448f8c17195209f435d9ae080473aac77f80031d9200dc15086af0dde1b948b7973f25921ecc7848f051e1e23cc35d88d71aaa09f477097e500450f0602289cf0c0e19821d4c6af0d66067a191c7bb32910c86055994c85ef05840ae8332853b0d24c4941498f8e0c8a001c0031dfd04fe35788d880631aec31c8d7a80471acc02b801b0e7e1cecadd809d02aa0312001c21f027e3b840a482f71e02000c77d858105e60a0401187cd006227bc4f58a41142a0a741d0833b06423a3c1a7834b1e1a3c0c19183311aee340cbb98e550752074424c43238d621e8cacd43218f9a3c0477d858126da4c5c220829f0926074472a429d9df608947478147028239540938e72844b04a40978135027239cc72a8f070066015c14f972e8063000c77d828105ee3c04179814904460894018879b1e15008e0018efb05020bdc78082f30b02052410f8f090f2a08944f58a1500460cc468183ab056604dc74781271ce600a414e402380063bec140814905ee3c041798f090f2a08944f58a150b02008c72a8031053a049c747813707550a760018efb0502052417b8f0105e61e5411289f1137e087c3598e73065e0504ba18b1b019602a4b1640318d5e00c40148f0515b639ca011cf0900063bec14082f71e020bcc10f86af00ce0acc68187c5065e17c456d8f048007052409f8ee10d620f0478687d32d9e395401182870bd615cc001880d0f161e343d187ab04523c2478789ef11ae29040e8849c800717ac2b9813f1dc20f0478696cf1caa0a1c011832305ee3c040a49adf044627bc5208003053a15f4ba3400385ee) (q (ReplayFast.packedGroup 6 0x52c739803d064e172409f9a291766104c787414b844a39540018ec9004a0f0475581cf0dca1bc40f080231df61abc376813d029601144e786170d422c4a0a5c0231df6395409e839d044a3c240018ec9004a0f0475581cf0dca1bc40f0828d0dda3c1430a96b70be218e45d98f0b0826052c787439d844a3c2472a80031d9200941e08eab039e1b9437881e100463bec14686af0dda1bbc2178f0f11e6235c5f08b9b0d7608b47828ba7008a273c2e486171ce6193c17e8f0a844b39540018ec9004a0f0475581cf0dca1bc40f080231df60a3439d86b10d5e1ccc3d482251ce60e7414c87cd17321e2c24a842f1e1e1aec7828045139e4b2430288310cc11256739802500063b2439d8733281e4c341948f050cc63c2c31c8b9687831abc35986f10dca010421681a2873b3b84026801f00463bec09e828d004a073c03a89ad073a0ea477e83f932b90ea635886b30dde1bc41f7990507d90e760118efb051a00940018ec907e61084cae8efc844b000c76487a91caa008c77d828d004a1bbc37886e5007a0c9ccb882450caa0a641f984211d56078477084671dfa00840e7995d009a11144d68a3b173e01d41ce8492804b000c76486af0d661bc437283a9007a1b1c3fd83a90782000c76480250d8e3bfc1168f0100463bec2c087330e7a10cc19589491e1e3c2c48f8225084e17ac39f84d509325dcc784828f13490f060018ec9004a1b1c2198f0f084e3bf44318eff07520fcc78080231df61abc1e0826b0efa17bc56d8f050f3a125427288d9024e5cfc14b8e8f1e123b8419188d713ee2ab444048d991b2000c76480250d8e3bfc2198f0f0752395447b8f090b92235c09f8c9091ef000c76480250d8e0f042138efd1dfe1bbc3788299281a6b9477048d99e020f043be849509ca000c76480250d8e10cc78783a90d5e17bc56d8f050f3a109c77e886307e61ac437786e5119a23ccaa68881053205244008ad31dc23c343e08aa4892b000c76486c7075200f435786b30de21b9424a87fb83c6067a24ac3c100063b2401286c72e7e0a5c24a45ef80063b2401286c708663c3c78080231df61cf43998f0b12920bec2e243c180063b2401286c71dfe10cc1d48f0100463becb3a83c11e160bec2f7477d8efa000c76480250d8e10cc78784271dfa218c77f873d0e7e13541f980231df61bbc37887330ff65cfc14c940d1caa3b84222932f1bae28944a489fb02920a7478647fb84d63c040118efb00063b2401286c71dfe16042198f0f084e3bf443183a9007a0fcc35786b31e121e4446b888111ee290c9b8477d80063b2401286c71dfe10cc78786ef0dca1df478488f311ae000c76480250d8e1cf439f842709aa31d23bec0031d92009436384331e1e0ea43578f01123e3c2c56d8f050f3a1ebcb3a8915084e3bf44318eff07e60a640a48ee11e1a20f499787c110021df23f1c4451ad508960118efb0d6634f41478275051a3c247708e5500ae049cbf48e8f044a2d7a3e2c62b00891b1e7558eff2fca1a6e0e68b7e8c33110c250894b25d517ae77e8eff00463bec37786f11dc2119c13a8d2489333bf477f86ef0de23c0c23284430942375a1d4c3a90932008c77d8eff0c3217ac13a8ee12ee616722f5c3a90d5e18643048f051dfe17ac24c80251e02000c764873f0e7a1bbc37886c71d56304435d8f0f08523bf426a8c0909421a6c78146c780063b2401183a90bd63bfc30c8499004a1bbc37884271dfa167434dd7731dc2119cb7f46199dfe17ac0018ec9004a008c77d8f09051e186421989a48c33008c77d8eff1e120a3c2f587fa8bdf008c77d80031d925cfc681828f1e1117ae1d480231df63c0473982f9004a000c76486ef0dca08b414b82a51dfe3c242f584291e1e23cc46b8c288bd73b8477f86ef0de23bf423384f5888a307224acf091dc23bfc0018ec90dde1bc43728433084e3c3c4798efd08ce101646b84451add0ea601280031d921bc43728405046617bc0f183a8880b39cc72a801f00463bec09e84990ae63c0417c802500063b2427a83351dfe0a342f78433084e3c3c77e89a500463bec14680031d9208ec1f985eb119a052478684051dc21f340118efb051a17ac46688630ff2179430c89ad147601e424a804908825caa30cc9db25ba01e44d98a1b075517be72a80231df63bfc1468f011ce60be401280031d921bc43728eab03c2073cc65440580463bec202930f0539101602680231df60a341f980031d9226b451d8075092a073c22284051d5517ae0118efb2d964bb47868ee1053a0d244fa457d853a0d2413b89f48a63072cc6544f580463bec681828d1dfd127613a84451a35126678080231df63bfc2c08c82804b000c76486af0d661bc43728025093a1abc35980370349009678086b30d621cf439f802509aa0fb4269853f00463bec77f85811d56102c62341438de21b940f140258d621acc1f7802502863bfc77e8f010046000c76486ef0de20fd423384f51caa00dc14b984c82873bf478080031d921bbc378803d0afa3bfc23383f50bd60a64cab40258d621acc1f78efd1e02050c35886b307de3bf42988e731dfe15f472a80031d9200f40118efb051a0094cab8498804b3c040118efb0afa39540018ec92bda3c2c17d85eb05323b842228147004917ae72a80031d923c2409f8db30b931abc37686e50c2a) (ReplayFast.packedGroup 6 0x1794d1c819e873b009400182e3029201a409f80ad073a125409e85c9084e3ad47608581093117260128149000601a4171813f073a125409e879d005602b41f9873f0e7a13542e485811eb23ca41e096f710c628147748a2313621f3496e93e30bca01e22e4c7a90d621bbc37884991eb23cd425288630b9220043c587cd08ce3bd42228d188b93126416095cd2da2281419d833d1d422ac477a87b7262d12661a196dc892b000c17180ad07e61cfc39e8e691c9e39741a188070782109c2c095cd140a135472c812f144612944318e4d2de24cbc6848e5f06fa394a1cec14905c602b41f9828d1cd2393c72e83c1084e16045038e5914a2129427742258c5e61ca09fc42d06523ac4727828d1a0501a61718873005602b435786f10dca05fc35d81e1027e10841948ba31a06073472d8f271e9601a40b699b1078104fe37286f102fe078417180ad07e61abc21c813f158e30445be82251cb63d2c09e83c125ca6532112c6af051a6b7413a84791ca61154630413f8dca1bc40f086af1e7a3974d6d828d1731009600180ad07e600dcb9f82a505ba04fc18f8149004a0894122c6bb0056000c05686af048a29b49a685e5073a65344dd89b7139628041e0997f1e950e766088129072e02846ef8c38848b02b44e09324844b21cc01582251f36287a112c6ef0dca18ac3198f1f0c1a61b49f188f113166112012c13f02925cfc18f802505ba0a943ce8003015a08943158633048a3c8c78c8ead1e3e201c213860d1e264f8c25288630f6e4c2c1604245ae7e0b741528873000602b41228807078228141ce8eb51ea6109c3068f2927c6218c3db8ab0873b000c056973f05ba0f045038a51140a28fc152803707e61ac4359839d084e3ac475d85810c1a61b49f188cd0f9a6114754891504ea66821cec003015a031c39f873b0d661bbc378839d0f9a015cb889729003611941d4c37d01890e761e08a05133a282c4038343073a1de44318f271dca3cbc2c082750c1a57341278129009202821cecab11f661edc777860d27c509160a482a500061cfc39e86ef0de21b947608f4b1ef63d6421385810c1a4f8cc3684d51e6a1f34c2288f1094a119c77a898d088a3732112c13f02925cfc18f802505ba0a9401b879d005616a400180ad018e0fcc39d8733044a0e7421382450cba18349f187cd019e26ec4db8a2314020ea41e08f4b1e6a3bd4252969487830d0cb7543a99e463c4c7718807094a6af21cec02b015a3b047568343100e0afc5028a09259e26fc2da80cd0bca04a409780a100a63a22122c13f02925cfc18f802505ba00ac00180ad0e7e1cf421384d51bfe12947898f350686201c15f8a09137e27e2112c149063e0b743ce87a91d6a3c647ac84270686201c79482bf10c628140a5d2cf156216d43db85e50ff104fe012973f054a00dc2d480c700061cec37786f10e660cd4331814b044a18e41218f3d1d6a109c794813f08ce3ba42228c5c8487201431c82dd0f3a00ac056891f105a2b2c4df80ce844b031c39985a90e76198c001873f0e7a1abc37786f11eae3afc7a3842709aa04fc79984671de612942228dd31ba216ac3198dcf0c1a3de20a5c733018e16a439d86630d5e1b940bf86bb029632643198f7902c21834ab480a482971aec357863919310096152973f0b52031c39d86af0e660c6c21684210652140c331813f004a3c9c7998eaf1dca3c4c31c86bb04ea351a012c6ef0de204fc23380c70e6616a439d8663054a009435d8eb11d5a3afc31c8ea904ea111468e413f854a1ea437786f10f9a5c44b94975706fe1192012c0c70e6616a439d86632e7e0b74152802b000602b435780251a8e38340118ead1d7e0e545684025854a1abc37786f10c6618e47908f791e8e183401284671de609d42228d20804b0a943d4941480471e743578d47143e3834531899714023c547a383952e49000e35780031d92009409f80232e7e65643048327065210bc21684211e0a39cc7858f0f1dfe3aac77e879d10d9008e0018ec9004a04fc1ce8f0f0782052c7828f0900463bec35786ef0dca3bfc479828f11ae0894121842d1d561aec5b48d55012a07345f0422580063b24012839d1e1e3c2477f88d700463bec14786e50dde23cc1128e7302963c1439d87330f5e3c2c33182fd0c72352c1188d7e8487000c7648025027e0e747878f091dfe235c37286ef11e60894739814b1e0a00dc39d8733048a090c19482971e16198c1d486391dfa0fec6dc439d8d621abc37786e50f6610bc1ce43c1844a39cc01181411df50e7645488a7126e23d2112c13f00463bec0938e8f073a04dc112439d80063b2409f8037004a0c9cd148f0f02963c1478486af0dde1b942788eab1dfe23cc35d841311ae3702112c0031d9204fc01b8025064e68a47878f0902963c143c986af07e610b42108eff1d563bf446b86bb005e218c5b4931b02ba17b4783414b9e12000c764813f006e00940118efb0d5e1bbc37886e5139e1ed43038f07044a0c9c09395a7048268a47478421052e026478788f30272052a112c6af00063b244e7813f0c0e3c1c3da80451e1200dc01280231df61cec37786f10e661b947398661028a0ca4a6c82413452108414b80991e1e23cc0a5ceff1dfa119c77088d7088a2d4a09fceff1caa00940018ec90de21b941e08eab03c2073c1128f09073a))) (q (ReplayFast.packedGroup 6 0x1417180ad07e63b047ac816d044e3b6c2f589e91402276c160877b07b9089e01382e3015a10bc7c69745044b289c09fc9bf2649001617180ad056a031c1f9873b0d5e1ccc1a183c1140a280495f8a231426001411382251d6a17ac753842f1d86008cbd88eb91d5201144e786090c0a0a6409f86608bd700a41408222844b288c95f82e3015a0fcc013816d2e8a4bac1ee8441088a110c3ba822b13360124112826b2e5608a67748ef7085e3b1a112d331044a3a2c7638ed106fa4db2113c2e3068602b41e08a01142600142e48a0514464afc40383f304523af47aa8f83004e05b421783dd1dae1dd414082268b930a3c1d1422990c65d1475e828f0f721e4403dc8d71541001605682e30782281495f8a0b100e0ad41f982291d6a001475e828f0f725b34753842f1d861e444318ab6800b163c76289b114460f341f986af04863b0c21d802310c63ae41ec83dd139e18242398475000a00242f2807b1c9d090e35886af0b9108a62c780ad05c60f045028abd14464afc1e683f30d621abc013816d2e8a4bac1ee8441088a11cc23b87750ef208a44cd80490fbe090c76b8ecf08763b7c2e4c7a5126e5ba2121c2251eaa10bc7c14225844a0a6411682331dd268a477b42259a065cac11c8ee92bc63bda0a5c5810de21b940f0814b1cd20d0c974414b85c604f41468b911406073c760409d8f52000c39f873d0dde1bc4012802302960a8c14c822d013a1954a0684271e3213547899a1b05da12946b5414b804600943ce887300060fcc3d486ef0dca052c16e82f105da0904020809d044a1f1c0a487f70ff23d5c75f88cd11e21794210859b269a3cccd3b8a68844b1b9437887a905ba090402081e105da1e7401580ad07e61abc12186bb044a108424ccf3d35b62df2112c6e50de21ea4120804103c21abc377822508ce12647739ad91dca2f0c0c488633326274224cc4991cb63d2c793804d100e1f04431816d1545126624c827b1cd2396440387c110c605b42228ab7145268f224cc6af173234840e784451cb1090e3d482410082393c7588ec11d6a201c2108eaf10c60894754804d088a09ec7d9835313fe092a112c7a90482003c37786f12eb626bcb95414b80460094439802b000602b43d4814b029208941208d030082090c24c86bb1c9e3ac4760827b100e3aa4bad833b057e28244df99ea89331b9437881e10d5e2e8c24c8e5b03963ac224cc6e50de207843578ba30e7e1bbc23c8491091635b46c28d772b6a13349eb88f10b32361c6ba8ccf0a6a6b72121c6e50de207843578f151d5a5dd4961422582921e7401580ad07e61ea43548329063e3c647228f23100e02742138f13094a218c1608a0514464b3c56b8ab107ba1edc3df87bd02de05c43fb87f9119a179444088830b6a248448b86b70449027678a86af0de21b940f08ead2eea02720a5c023004a000c24c814b1cae399c18d82431cb9052e01280230932031c39985a90e76198c00186af0de21b940a581e10b9217ac78a8f212eea2f6a2f5c6bb018e1ccc2d4873b0cc61abc18d85eb17b6090c0e78f3c8bd71abc7a381cf16f9052e01280230932000c05683f30f5210b4213814b1eae3d1c79984a50bd61f343e38ef31f0e17be13d96f68bd7218c00186b10f165d5c40082c1140a288cb7883d92f623d942209a431de5052e3ce802b000602b431c880504863ca4431814b137604ec066414b8f52052a2e4cebf1d5a0c6c1218eb489331ea437886e50482340c02081e100d212547588ead04f63aa4bad87cd06d25d5a24ac0c70e6616a439d86630d5e1aec5d18d7b039e18e47a34069818e1ccc2d4873b0cc61abc73380311c9d008e01285a9018e1ea4001873b0d5e1ccc1c782e300d2198c24a84991cce18e401182411af6010435d8e4e8047399c31c80c70e6616a439d86630056000c0568335337a10842818e4f0046396224cc0c700060b8c1c7879d0d5e1bc4372813d09320cd4cde84210a0607842e4828d0bd63afc35d81cf173117ae171802b015a18e440280cd13822b3441545c9818e1ccc2d4873b0cc600ac0568f471d623c9c31c80238d76008a24cc0c70e6616a439d86630d5e09046818041051a3ac40188f46892b01a400182e3004a00ac05687a9053208b424c813d092a3d1c773863934e64b94066449580061ea40128069053208b424c82e30d5e1bc4372849502fe1aec0e781e11745125600187a9053208b424c826b05c61e74439802b0e7a1ac439984950f8e1e2c40085c91de63aa432a89490b8a3ba22e4c13d05c602b4026833d2d6a5734502899d1362092c23a80748933031c39985a90e76198c171879d0d5e399c7298639100a69cc6bd8a0b0d762b34727882d0caa0e7648f8e5c80d3000c17180250f3a02b435786f10dca0524034826b053208b41ce849502fe1aec0f081cd1745125614c826b00060b8c0568495085a3b0472796f71d51125614c826b00060b8c0568499100e0f0450584951c9e394c2138fb310c6396224ac2e3015a04f424a4499845a0a64001873f0e7a1bbc3788ec11eb23bd4a06842709aa3cd425287e2892b5bdc24c85811dd10e7672d8f4b2dee3b9a034c14900060b8c012879d005602b41f987a90d5e1acc034813f073a396c7588f3d1e9604f40208427100e0f047938a05094a218c51189b115620f743db80090ff2) (q (ReplayFast.packedGroup 6 0xe3c06383f3183e0cbc1168c090d6e0e5c1ca994d2e3a13ba35bc2e3015a0aec9748a09073e5c4a2e8ca510013161c2774005800a002410f83cd05c602b415a838f018e0fcc758843b0bd627a49878a0107823b042e88ea90fa6089400645d1867a245a002c00900520b8c05683f302da174400283c1140a282495f8a23044608ac135828504da1dd41ed89a308820124773972b1e8900162e88009000a00a417180ad07e61adc317c26d1dcd00162e8800509523cfc2e8800900520b8c05683f31e9618bc35bc13f2d9918be1bf87d304d60a0cb888e5a8ba3002401482e3015a0fcc255c5eb027f04fc4f843a98fa60dfc13442b99ece3d943e982258d625672004c3f305720024753816d044a3b1c19e8445124228941ed877b0ef25ad497b87bc844b002475382b9079a00142548ed1044a3b6c01382e3015a1df2112c2e3056a0e3c063837f044a0ea402b800d088f208440686b687533b5c1478ea7071e1bc43728e5103c20acc0e78381171a0d047454225829200361998c2680130ae400284a9079a0b8c15a838f018e1ac437886e50752002447b800d08723d3c7ac87b306fe1f4c3c585b9101a0784d6d83351739003615c83a9001223dc00284a9079a0fcc37786f10dca10bc00682250fa6111c232837f0b72078425545b9852e5c42255c3f3000a23dc2178225079a1bbc37884a9088e11941bf8441175207441718e6b1c9e218c013816d07b6289c4df9344888f0b8c05682b5018e1bc4372862f0092015c0f084471d6e397cd6e802702da0a3469389951359111e37786e506fe690c14c822d11e62e746b0847d1ac9089609784ab05c602b435486af1c923b047c6802702da218c11282bf140a282451192cf15ae26fccc280cd088e18ac0228f710f3a4d3435d8ab10ba216e2112c8050fc63e1a006c42f05720ea400488f7000a12a417180ad001a265c7608f671f1a009c0b6837d11b21104112400d885e12a41e682e3015a3a247508e991d46009c0b687d306fe1b1c2209a3d144a281c0069725057e096440086b691ef0b8c05682b5018e1cfc39d86b306760d0446c844111ee10bc4cd80c51d123a84751802702da1f4cd1e8a25001a08ccc0c400d84ca0124006499b885e110417180ad132e3b047c6802702da08961129a3c932f0b8c1c0894b845a309a47bcf591d2e0e041358297145e6b6cc6548d98d8e3d6493e8e968d8f10bcbf286c71d123a840e6972104d6632a363d7e50dde1b9493e936d2e363b047c08f8d11e608b40e688d7174d002615c82e3015a0fcc004833d1d52009c99281cd1376092e4e5818680130ae41e686ef0de2119c1d483f30d8e09d422288d911ee24845129985001205b41258ebf13ee4bd4d39492193f6281c48bc7bd0eee5ad247bc8d9088a0b8c15a838f018e0fcc47b842f066a307247bc4451d863e240b69a73140a288c4ce83db0ef21ef246cc445079a0b8c1f986b10f5e236447b880d0f161edc3de89f714424bd4b5a877b07b605b475a842f1d8523de7ac842f1f1923664398439065223640a4973f1d8228bc73481cf173d23663578d6d10e61bbc37288f31ade235c7c288771276362a363c2e304523ba436387e31de51b1e1718797015a5c945058acd100a1abc46c43a985720b8c056834307822814504899d137e0ea443686c71d512366568882b0f8b1f14776486d84ea11143e0824c8f7b09d4222824c875302b417183c11402284c5048343108e001425487bd11b208ec11c83a90f9a23dc217832910da16342e4486d815a0b8c1e08a0b159a282450288070d5e21b47c18f7f008a1e5c9bb48f7815a0b8c1e08a09137e1b1c75a43a9815a0ad4063873f0e761accbab83291d6a3d3c013816d1346012413283a9003523663de80ad05c60f045048a05100e0ad468192c9051e0a34436973f1cba3984217809d1cd521b605683f31d7a3d547b6802702da10bc4368f828f7b09ac14c822d052e28bc3de842f352639723dec2e3068602b41e08a0114264cdc50288070dde1b944798d710f7a6a4c73547bd9446218cd1e816d1d7a1e44c0e42b985c602b43de8ecd05720f0450489bf0d8e3ac2436c86314461e744d18ab10f6e4b7215cc2b9000a12a417180ad07e63ac479e8f3f1e96009c0b6842f0fa60dfc7a6886d04ca098c0248441330a220e4d18a2690db0dfc1168d628573001417183f30d621abc1a182b906823ac479e8f4b1d2a05b421787d3070249f47a68235053208b414b84410f163d145178e5b330a20343c88a291e8e1254566882b0f8a3d023dec7bd1d991fee13c8ed68efb1df41e047bd85c602b47588f3d1dce0cf43de97251e8e1f8e1948c268f7f258c49d89928f7b009c17180ad0ef900160028eb105c602b4013822502da009c17180ad07e60f743bd82c10efb04fc504462f8e7e1cec35987d324fa099c0629544800b0b8c05683f3000a089c4db862f0d8f009c99246b78d621f4c132878b046a10ec3d58ed88c5f0fcc17180ad000a089c4f485eb0d623ad4753842f0c5e2894503999505820aec75f8801067a1ebc75486558fa61e2a317cec310c60fcc17180ad044e27a42f58ea714261bbc37297b107b25bc475484411d6e49f4d21837f1d1209ac14c822d06824cc447984771ac9089e50089db05820aecaee877b067a0f641ee844102da3a2493e8ea8800b) (ReplayFast.packedGroup 6 0x3d821a1c45507510ca63ed8c230d5e309437686ef0dca10a402288f30c1e18bc6148c2111ae16ac7b9407d800a009417180ad07e61bbc372814900fa3ddc19484291e8623cc7be828f11ae30a41168c148653009c09fced5013b04fcc67407d800a00940a28149101a009c17180ad07e61ac406589bb257e2af403e8f55319e3b3c3d786b70f163cf43c888d70f6e6b0203ec0ad004e051417180cb137e286c0638c270292203415a838f0d620cbc116823b0f161f4c03e8f451de2160413a833d074101f66098279051e3b9a002c025000a0b8c05682b5071e031c3588eaf00fa02747978145329a26fc50d8329101a309c197823b0f1605243e98f311dca0cf413c83a486533cbc063873b0e663ccc19a82458cc25cea04ec00507e63abc012807d1e522b1c795802705c602b415a838f018e0504ca689bb137e286c04e814b866a309a04ed2cf1e520ad404e814b0c56193c79681491e62649c72c81571d260d042c38f27051e0e820a5c14b02923cc20a5c99d257e0fcc0a598cf1d95052e40686b10f5e640c3c587d31dca0cf413c832318060e0c749409d901a0e3c3588b1b065e08b411d81490f162c6479887d304f23b9203ec02705c602b415a807d1d9604fc1f985eb1e4d01f635786ef0dca10bc7938f3700fa3cb404e86bb11e63cc414788d71aaa08b46c2407d804e1abc02289cf0c5617940a580cd13762af44d882451cb20a340e7807c848b179435786091e620a3c46b87e48297051409e8f2f0c0e3962012c00505c602b40a5802508420912012c00505c602b401282459e6a128c75740258296009417180ad056a0e3c1f986af08520e1c116823906523ac47a58ee71e9a009c1e08a05141226744df829d019e396c3158245008a3d02194c02502960ca41c3822d07e61ac4359858106863bd4563833d04ea3d9c9748c030ef2302a1a1c02502960ca42c0842905c602b415a86af06860f045048a01137e284c2e4877d1d523bdc778802700461f14067477d85c600940a583290b020d0c05683c1140a26741f986b10d661f0413a824d08820fc424f92e8865310a417180ad056a1abc7748f591eb63cf413a83292dee3d5472e80230c123d421c3c14b0852009417180ad070e3ba47ac8f5b1e7a09d41948d032dee3d541528e5c870f0b8c0a58429004a02b41f983871d823ac47548343100e160413a81412b990e1e17186b10d662b1c1c38f4b1dea3d9c2c0833d25d235dc3bc8c1a870f1abc1718c25004e02b415a838f0d621acc1a183c1183628241c389bf019e18ac022862f0b024ba46bb8779893e151c1f8462f9e9a1aec7a0414b85c602b40a58ea71db6128e013877c829700941f9800502960b8c0568f351dca3b2c1e0826d2e91052e1718029029627a42f5862f0445052e17180ad0d621acc9878a0107823d2c77a8281067a5ad415d8777093e68d41264025800a0b8c05683f3004a052c75a8eaf1d823ac421083c10ef23a9a0a5c005004a052c17180ad07e6128c35b87e3084a3e347a687bd1db91f8e17180ad1eb23cf476787bd87821de69ac85ea8d6f10a42108f5a89470014012814b056a1ac435786b7094610847aa87cd05321ea401197570f163d4402288312591128e00280250d6e009c17180ad07e61df425147758d621acc25a983089470b8c05686b11e963b6c7c085eb0f9a27a450084a3100220143c587a31f0d1ade013814b05c602b41f9832908421adc7a584ab1db5128e16082bf093e0cfc25146b78f220f0450292bf157a08ac1138ecc86531e447ac8f3d078268ac113414b85c602b415a83f31e6a3ca41e08a05257e2af479385eb1d9610bc79b83291e621ee43c8814a865310bc79b87cd05321ea401197571e5a0ca496442278f72052e147932a804b161c00282e3015a052c3e680251d823af41a183c11402284c2e48eb0804b0b8c05683f3158e089c24f84a306860f040128a011e62284c2e48f2689471ac435984a2844f009c26c82e3015a0ad41f9873f0e7a13bc35b92e9149e293452984d507be0cec1a18341257e28044df8ea105826534b8d8773027a08ac73482971db5052e39f84d9000a0ad41f9873d0296089c24f84d507be4ba419d8343068209a402e8ea0844f0fcc56386b10d66089c1a184a39e6a60c47b3422787e62b1c01384d905c602b415a838f018e009479a8f2b078228244df994d268a04f47498e5906fa306c2dc832e804b0fcc563802705c602b415a86b10d5e1acc1f884551e7e3d9c1e08a051412280495f89bf142617acca680cf0b923b4409e862b1ec610a472f80451ed200947af414b89b2001417180ad0d621acc7578ec106860f045008a13044e0fc40a5845509463ada113c0051d5e0b8c15a873f0e7a134c1ef82270a8209a4131805d04d64cc47444227800a3abc1ef82b50e7e1cf426982e3071e031c6bb99df045a098c1338eb106fa015c7448e4f051a4cc20a5c0ad05c63b041e08a011426281495f8343000a3abc15a83f30d5e3ac42f585c91d4e3af421482991d86052c01186091d71001617180ad056a0fcc39f873d0dde1bc41e6800509b2129426a86b71d6210d42c082271d820d0c1e08a0514022674509886d0b923aa475e87cd0532052c2dc972908ca151c6f94227800a129417180ad07e6089c52680088d8f08ecacd83348d6f136417180ad056a)))) (q (q (ReplayFast.packedGroup 6 0x9d41478ef0884b093c4fb89b90c6e0e1e75b97311d310016000800310320e3c06386b305720b741c3843f0672008c11287b70fa60aac88b85eb2f9e001421245eb886a000400183f3093e0f7c26185ed0bd63b1c76886378892301a2f6c9e913de4c3c52884a30b92124c7a745c9868a484a251cee9092716042774425871e00040018819070e10fc01182b9018e0ce411287d3222e0aac16e813f07e61accb6d97cf088210942f589f1137e4d142f589ef14823a5c4688e88884b3a2c763834718050e1e15c800100061ac435984fd070e10ec1f88005084a09ac13a828d05023b1cb7a8e50800b1bbc3788004884b000400182b905ba13f42848503070e10ec21286b10d660fc422096db10320e3c1f9873b0dda218400a801109460aacbf887c72b3e4a84341858d0b92124c0e2869d013d172651e8a4113d628642f58e8b1d8e0d1c99844a3857213f400080030a065b6c39d86ed25461a0c34e81410b1a2d72212c4250fa60dd4132801510c1109635886b307e25b6c40c83f30d5e1bbc37886e508d20de4212932111e2300c2e483471dee128c77c45c98dde1b9447886af1d463a94251c58f1a6d109660184251d163a8c7468e9d0bd61e7c3dd88d72c49109637286ef11e60d1c77b9abf1de10e1e0008003057213f4b6d82dd027e20641c783f3084a008c1c382ab222e128c7458ec71dae12ae09796ba8947000cb6d85eb13e226fc9a286ef0de2119c74996ff1d190e1e00080031032109415c84fd2db60c5c16e813f07e61ac43e983750f1621843c687b1002a02a4134844109560e1a1edcebf0c723ae21c3c13f1d4e3a2c76c8ecb1da604bc0b68639019a26ec4e08a23159a0f6c3bd882a8573000400188190dde1bc401482b908760e1c210c66506ea11941d4c4b72ccd0e1e011838f06520914d6942b989760032122c93f2a0500a6000800310320e3c21a843f001a0f7c33280230652009617a82f91d9d008e35895ac801b1ac435986ef0de2599c1f8800586ea0de42344001800200141c780c7056a0cbc0144005804a00143e98001056a0e3c06386b10d8e00a2002c0c70002008c01282b5071e0014014822d066a0524006807d851e304a006cef104ea304a002c0c70002009417182b5071e0cbc1948149001900060118001000a00941f98421084a04fc15c807d0b1a0912194c2ab222e340a122c421056a0e3c06382450666140c0a482ab222e34e2122c2e30d621acc37786f11aee13dc1f884690a8e358a0a2c6b10d661bbc37885150af611a41f884f709fa35da03ec145028215ec17180ad074e285c50992bf140217acb928ed902923b5c147807c828b1dd417181451da209142f58281025e4dfa15cc0050842008c0008025071e1abc19d8341067e0ae43e98775048a3b4474c8f6505024c5c40292c10c5618e4aa58f5e85730cf40028421027e008c17180ad07e612ac7634245ab261dd474c414585c602b47688f650bd64d64b92400d85c60ad41c780c70019032e1478636813b16746bb4023800a009417182b5004602740638ecd184e0e3c358822d04760cd440681490f16304c7a287d304f23b9a04ec4211d99008e011802985c6309a011c029043e009417180ad056a0e3c06383f30666052404e8f448003001417182b5071e031c1f9873b0e66000421080230cc20ccc09f814501960d0c6be41458e66031c39d86611db25cec76a40cb85c617ac14089e913e228044df82e3015a09147bc81450195091617180ad0d621acc4029a73332a5c94960849f067e18d41f88f6108aa3bba09fc029004e3a9a011c00500021094210802505c602b41f986ef0dca05244798023004e091409f8f76848b052417180ad0d5e1bb43728145048a3b5c7a285eb13e226fc066862b0c660ae47b64245848a0a14126c28f1d9909160a282e3048a3b34c6789eb142a0e9419e833f1dce1dd479f4245848a051437286ef029223cc17180ad071e01f412688d70652649476887750556355a194c14505c602b435789f113e627ac4df8a57142a03343f287df074a18ac31985e50f760d04a2f8e9b1ebe648c776424d8d621acc76e8f69319e12d43ba89e907e23bdc9878441067a1eec12642458f2a1e4476e407d8af60cfcae687770ee60eac50b8abd29ce4cac76e40239d763a9c7588ebd028a00a43ca828529ce15cc2c7857b1d8a1efc75b4001804a0b8c05680c70e761ac439980231d76051403e880d02923af4122862b0cba1eb43c587b70fa63aa419e8279074a5af450b80012dc50916012802300fa052475d82e3056a031c35786ed0dca09143198eb905735ed4a2f80390c2d091675d81491d7a0e3c35786ed0dca35f4197822d008a3ac475c860f051e17b46a0407d9d76031c39982e3056a0e3c39d8335048a3afa011c733018e1cec03e8661056a0e3c19a82e31846008c7a986351ead008e17180c70e660ad41c7807d066a1cec3308c23000a0fcc35782b9065210a402283831eee3df40118f6a870718cc8a24329804e0b8c05686af065205143198635329a3b647b78f7f1376182495f8e670506088a194c6af1eee3de476a93dd0c7204f47b586091cc50ae61f98ac705c6031c39982b5071e01f419a873b0cc2308c002832905720d0e7a386351e850ae63ed8005004a211c171838f051e10fc68182ab0566015c1a182b90c6a) (q (ReplayFast.packedGroup 6 0x198c7308371069e18e461a40cb85f21364115873d0d621ccc4a483210f16660c1918e691cce39ac065891f05924c5c61f834f1c990c8e35980372dcd0c86399873d09b22524063873b0d5e1ed411d8663184a362c611987f0d76247c7b742cf923e3e0a15cc22b04d60a3414882b905f2009c2148f271e8a05b4cd182cf1d290ae615c8f4c859f02ac025931d26890ae6399873d09b22524063873b0d5e3d1412786631e823d1c317891f0c7238c2127c73b0d5e1ccc02289cf0c0a1982115c6b110261ebc3c540298f9a00a414682911e89089635d8f6c80531f340148e65051e396a065c6af2592309435d8e608053000400180370d66015c00d80bd0f9a00a474e828f1d2900a6135800100061dfc01b82410d66015c00d82c70f9a001406580291f01032e135800100061dfc01b82410d66015c00d82c7000a0a3c7a58029869e30ea011d7e531b5003600687cd1d7a0a3c758400d87e60004001800d000a09ac0118e4f051a3ac2011c0c70e7e1cf439d86b30dde1bc439980370b72015c00d837306e20b3c163998312e6084c75b92c90f5e3afc1ed866305fa35cc66585351b01003613586b10d5e04fc75382f5050a0a0c75e8e4f33461f343048e891d7202ac09787a1045627c44df80cd07b6001e4099478800b0014000800300465afcb6d84fd1e7a0004001800d00465afcb6d84fd071e031c19c80cb0292127c16e837b027e00a41128007068a0aac6014007801a0004001838f2d7e031cb6d84fd06720524002813f05ba127c0658029044a0fcc003891509e60ae4527422584da1fea003c225000a003409f800100065afc16e96db093e0e3c06384fd06720524065802907e63b34136822313da1edc11180070c566112003c9f1137e27a498780cf01a2001c1cc824e844b0004001838f2d7e003406396db09fa0ce40a4837b017a206435886ed0dca1e2c11288370f5a4a8421e867b314a54fc7b08f631f9e3d7a014c3f300523b1c11185d113dd032e3e98225087d00a613583810645008e06584d900460c84006838f018e0ea419c80288753052421f82250fa60c8e76382851de10c8617c800d027e00141f98e95268a26ec15cd2bf2d9a3b32011c005001a04fc17c800100062064011826d07e6088c4f889bf268a3a52011c2f9071e031c7459345137626740118ed704a309e4191402389b21cf4399814900460ce44a48ed90b8a3b72065c00d000a000400183f301963b3474a8f3d015604bc18b93dd1e8d032e00682b8813b01e41908f50801b00040018819092600141f986b11d623d140068f3f013a3cf418797ed085e5afc1288f271e9a3a54773816d089609e419192df33090276002800d1e7e0004001838f09b20be42bb809d1032124c7a286b1045a08ec3c587d31dce09e4609400d8002000c40c8493000a3d1475886b10d661bc43728379001a3cf417c80cb045a08ec11c878b0fa63b9c13c8c03068e3a5405e801b00a6396c0f08530819700341bc88190d625afcb338c1b1d2a130c1a384391dce1ecc32a400d86f20c3c1d440058002000c40c8005043e032c16e82f905fa5afc249800d06f2599c16b84b7098600540548eb51eae3a5c7aa8f29088e009c147816d1dd2013cc428322801b001406582f90dde1bc4006842f08523d3c7948465080900360008003000a032c16e82f9001a108422444938d621f1c3d4878a88931bbc378824708d2318a210c6b1088a11247a797ed1e55003635886ef0de20034bf6825108ca3b9477584058886318a006c4391dd200341ef86648197001400080030e7e1ac437786f101960c3cbf6842f2d7e094423384212cce0de410984051dca3a34775844304063322202c0010006206400280cb061e1ac4bf6842f2d7e0944210966706761bbc378846704ea340c11a878b0f6e1f1c24986e50dde23cc74e8ea3080a3a4a249c27532924c3c509858d266110860008003093e12dc27b8d770af63bac74c8eb71ed23cac055804f004e5ec40b6888284a31bbc378842081970014000800310321ac406587d306ea1e2c11a823b0f6659c4a0b966681970014000800310321ac4065878b046a08ec3d485eb1a05032e002800100060fcc35987c70bd6032c24f82511dd23aa42518581004e294c52889bf14324d1474680bd2d7e08e400d8053075604f472942518196127c3e385eb0f6e0014000800307e60944b5f8d03095616042778d77149e189c4ce8c1d0b9265242228e9909863a4a212ceb51d1216040979949068e27d2128c5eb0002000c1f986b3045a08e416582c50036012412880530dca1bc40f086ef18062dbc1a29add0986119c60384451d5e073c72c4251893e12ac2498a4f14a6300c4ce89bf068a09441c38441098613d2065c7c70bd6001400080032db610941bc9667045a12842f68c03068e032c74e44ab9d2e12ac7aa45ed9d1212ac75e44f5980e300c22283471d2512862f58ee91d523a342c08027268a4c54b8444258002000cb6d87c70f6e1dfc002873f0d621acc37786f108d2084c1f88425045a599c9f084f51dca3ba47758443094235aa27ac6b10d660fc427a84492ec113d627a8f2a884b1bbc37884690bd600040018d03047217b42128e9909563d8a212cd030d6611241a28d07084a0b1c99d45ed8d621acc37786f108d20fc47728ee91dd6110c2508d188bd7) (ReplayFast.packedGroup 6 0x14034409d809e6212034c38f013a204c3588069350210ea04ec6b10d6612ecc1395a107e101a676d838f05566a24745834f1d9a1bb412b952b304e13dc25b84bb1da23b2c2bd84431b2500b6002800100061bb4377802d00d208a4116818b05f203f47ac822b0fb2095cd448297013a3a5c5179adb069e2ea2114c00d1825062e006818a844b0d3c9a29315074903f617c80cb85fa3d5a04ecf4b1e7a3a5417c834f183501a601680050002000c37686ef061e10bc03480fd00f6204c11580cb013901ee03d8f7e813b0c3c3d782410022027432140fd8dca00b421786ef11e6003407e8c1483133afc7c486bb1edd03f6034842f0d62000400197ed061e00b4006800507e603f47bf8ebf1f0e3ccc7c48f4702da218c3c8822715722b0498789db1366661496c84411de64ccc14b8e9f1cce073c69340fd805a1bbc0008003061e001437688130456032e3ec825705aa027627f932c80f73e2446b8f4680d30004001830f018e1cec357873310420bf40348045139e19840a08b4680d30bf4410802d085e1ac400080032fda0c3c26c800d000a031c39d87330cc601a404e86391ee23db47968f731e82200c3dc878f10c601ea04ecd030dca1bbc479821f0d5e35ec6bf862f013a3e347c18f731e6e200c3dc878f155220ac2f88ac51cd64c3c14b80fd0451027646b822480d3031c399873b0cc61b9437788f31d7a0f6c7618eb111ae35fa016c00d000a000400180c707e61cec35886f10e661b94016824f0cc6027418797ed085e5cfc0f0818905fa340c14c80691d82393c75c83db1006032c14240698dde1bc4233824d1cc23cb47a080691dd9093635786391af62e8435d862f039e39aa0c4c6e50de20784063824f0d5e3afc7338f6f1e663e247a380270d76073c0c48b9913920a64cae8ef2813b00b40068005013a0be40c5c94b1825027606387330e76093c3318f571ea2027431c82a51a9103f61a4886c8197007c09e8ac515962b3498789bf143a0a7406683a51d5202ac19d82990f9a4c5c744409d9eae39747ac8f5105fa04f400f87990c7200a456589bf01a100b60008003062600b417c8c2680d3073c2228b9e805b00b400080032d2218ac996891504561f34cc3831310261ea435886af0dde1bc437280692fda10bc28284ff08ce0784478864300220904acf89cf01963ac404e8ec481971bbc37288f1004e032c04e8f4d1e822b7c79340cb9eea3e3c56f8f38813b163c6318bd108fa3872034c73d0dde1bc439989451dd210a4794846735ca3cf2016c00100065a44315932d04561f34cc3800d000a1abc49d8935005a3ba472e8eb51eb23d6c09e801f053a01344fb89fd14ca26cc50f809c805b0004001822b0f9a1edccc38313102600341c786b10d5e0be4681959f145e273c0168ea91d6210942c080bd1aee66a42ce402d8d5e3094c6581cd0c5d0036000800304d6003413a827700d2032c189802c8197003413682751d9901a6006826d04ea3b34034800d04f209dc13a80050002000c063873b0d661ccc7588f4b1e8e396c7a28027069200dcb9f824f0cc63d043cc8639005230d456582c7137e006c9a280531d2901a6006827505fa3d1c16e800d04ee09b413a826b1d9a00b6b3b8e5a801b0034135800100061ac4754802d043e01a416e82f905fa4b2477482291de63bb4bf688130f5e3b940c58ee680d300b400680c70e761abc3998069019601144e7824f0cc23bc430382911ca5032e00680691de63aa401380051dea3bb43cc863900522b2c4df814101a101a60168001000600c61898c26805b003476382811dcd00a640186391055003613580050002000c1f986af001a009c014803100d2668c3e6800735a6032c14082831cb618247a3802d01fa27c47508f71137e02ac0978639019903f6357860907e61e6c016880313e227cc4df8acd105618e4b988e9a81971f340039ad304d6668c3578edb1d1603f45658ed91006093476986090195093612682858f3220aa003c6b1000d03f609780ab004e1ac44df8a6b01fa3b4c1268a1f019a3b74d6987ab10261e2a126c62b0c723b64409831726f903f64e389bf069e04bc05586b10d5e18243d38e510f16012c40980fd35a6199c0668ed50c56667a034c02900d100c601480310f9a01a6034824d1dad01a614082851e8900c6014826b00625c4403480cb9ca20a34766406985020a0c72d40318052009439f80c704d600140008003071e1cf437786f106e60dc44b9821300d2099c02b80cb05721ac435982c500625a2215ccc1d185614ec5f540cb9da20a0c72f40698de2000400183730e7e0dc410980050dde1cf44b980c700520e3c21f8031086a0f7c03482f9183e30ac5f585351da20a0479f40699d9e0a0479e40318d620b24d4083388053003413580010006031c39d86af0e6600a411580cb00d216e402b832306e2099c163998325921ecc33182b91eae3d6c7a882fd00610ae635886ef0de25fb42324069819600040018029045609ac15c83211cba399c735830f05fa4b240348e608643032c15c8001000600a4115800d04d61bc4372828d1e7a0c3c9648f4d03c23d1c7a082fd09290ae62178e5d051a3cf2065c001000600a4115800d04d6001406383f30e761ccc17c82b9019610a43d99983064639a47338e591cb60a3c2c08e650c32668c1278e5f1c9a))) (q (ReplayFast.packedGroup 6 0x2bac0c6818b121a0fac0a284e90ae614343a290ff114660043d28bf10a2a534c2358515048658740ce801d001e00d4133826906ce0aca00ec17f0039090e907844b2315088e0c5890d17e20634235890d12120fac28a814509d224042b9850d0e8a1cdc10681b30342647c45299d7241d084e28a87450dd60834486818b17e106364868c5683172434b4d404b88fe0e7c8ef401d88d6487c86a920f2206147c1e8819d003a00ec01a90771fde02ac095804b133105164808cae827f25d40b240cd89b631da034c4df188900b604a83b50565009634b861f2a325322006c69d2b6d002623584df000f0f3c9074005870667547bc4001849e01a41f9800d005a04fc0128007044627ac50a81410756084c01283f3001a00b409f8007044627ac50a800502820eac000858d1e9500060a28025001a0fcc016813f000e088c4f58a150002000c0a083ab074a27c44df8009096e0cec06686390316142426b86b10d5e0d240c682430eea10ec3d889851141090e2c68ee6819b4b04066880101520b6a0c5c4d7001205142cb8001000612dc03483f3001a00b409f8025000e088c4f58a1513e6295c39f86af0de2062c466814107560e9419d856d041602f416d87811002084c96099690c5618d40c685c30bca1f942c686af1e8608947a242138b1a3d1a0c6c58d1e81062e26b8009028a165c2848992828b01a41f9800d005a04fc0128007044627cc52b8acd13de273400286af028a3d9475b8f67048a1e6c4018829258218ac31a8f61044a3d8cb1387b90fbe1794ab795051ed2397c43b81cb0319051600481450426001403483f3001a00b409f8025000e088c4f58a1513e62b344f78a410002000c12185030afe1bbc39e89730de2062c15c82851a7e342c69483730a5e11a468d42b9869a3d2a121c57b031602f497c833b069a0d1416d8ec11dea1e1402e826908826b0a0c5c2b907450516109800500d2002426b83f3001a00b409f8025000e088c4f58a1513e62b3400080031a06090c142857b028a062c0a083a105730d2c1a68ea083170dccca94145871e05140c54285871e1abc7a38f4b0f36200c01492c11e8218acaa58342848700340128d03000a01a41f9802d027e001c11189f3159a0e3c3578f651ece091440192c10c5618d4aa58f6084270014034800909ae0fcc006802d027e0094003822313e6295c4f489db0002000c25d84fd04ae13dc6bb849f0dde1cf44b9838f07e61cfc378843b0316090c9998213050a1484664852319a10a167b28eb71ece3d8c7958f3f0f361ee43ef847725d5095e37786f108c909167b28f671ebe1e6c014418b8652090c21d40698012135c0068025000a0004001873d0dde1b94409893b062e340c0348973031613dc4c982450fde20f20c5c0050002000c0168025001a135c0048069062e340c409838f0d621accc13921904ae094c3c583f10f5610ea034c317127612dc2cb850e801300b4002800100061ac437686ef0316204c0348009086a4d1c3ec82848013062c1f9800d005a04fc0128007044627ac50a89f1137e27bc528800100060ae47a78387260a3d3c19d92ad093e002215cc18b07e60034016813f004a001c11189ef14a20014000800305720cec1a5834d1eb23a842bb92ad093e13ba15cc3f3001a00b409f8025000e088c4f58a15071e47ac99b42919a2214ec65c404d8d621abc02642858f161eac21f40698316135c01680690f4610fc136c6b10d5e5ba20c5c02d004a0e3c0c542279c42387c4bb8e1c844b1e9cccf4007801a001c60940398c0e5412003c24f005a001476d8007004a04fc0068001000609b418b84fd0a123b6401c82251d1500e676b878f0f720e3c35786b3017a0a141b9805d05b6006c76682b300723b4c0148ac9157a1f7c11388cd306e3b72142c38f055509b601680051db6001c012813f001a000400182251d160e3c21a82ab268e0dcc768834d1875093e0128c26844b04bc112424d92f63f12003c38f005a0094003800503163a9c3578c27194e140c2848c83195e09341218edd0d763b4c3048ecd1ca228bc0e78b7e849b1cf4377896b1dbe08a64bc8cb08317031c07ec339184d001e0168005004a00340008003000e304a026c9351141001e76d8813000e309c0268ecf0f9a3b1c1a487b7071e1ac435999bf01fa3b7c2c48c3b25fa0b1422097ce81fb1abc03ad88900d324d421f404d862e309a012c02d027e003400280010006031c39d86af0e660b7417a9ad3004a3a9c76d881300d21e8c0268ed3107a20fc27f893f0cba190c76e80bd0d761a8c745812f16d1013600387cd1d8e1abc3048e51027a0a7402689fd136601d40e78ecc80d30004001802d35a6204c00282f51db63a9c01282dd001a1ac437686ef00d203f43c587d92abe062c745834f1a1d03f617a802d0002000c002800d05ba6b4c012806901fa3b4c75386af0451062e07e8ed310261cf435886af0dde0dc44b9818b0f1608a63d58edd0d76354a0c5c6f12abe1cfc1b882131da2204c3bf825d107a141427f8cdf1a7103f64098edb0e7e1cf439d86b10d5e1bb437786f10f5a1e2c3ec955f0d123a2c1a780fd04ba0dc44b98ed10426062c3338ed50c9e172c421801109fe190a0c5cd1f1aa214ec66140fdaabe3a2c35792f11a1a5ed4333864f1da901a617a802d0002000cd69802505ba) (q (ReplayFast.packedGroup 6 0x125624a91bf350e0ba48a949d18d5e58c4c6349c790ca232a4dfd71b2e1e058a074c00f002a03a24ded33f09a926ee39a8739018926e614c87cd2ac926ce89489b313720b8417d912e937344ec1779122936744a4afa83011b6126be4d789b320c20bec83d49b3860a0be48f249afa3be41dc17e9224935b317462d8c5f14e231820b3c0bd02cd26ae0c189d4934b02dccd449a38e9643aa481cbcb17912236c13993f128d0bd63ac8903111a2512179c2f5227a0bcc17c904485eb422c8b182f523e9266e3ae988a9333266c4cc90f8933747644ccc99908160fe48ed4999a1f60fd487b4997a0c6265c4cc82e3235126664cb91c905f2416a4cbc2fb05fa0b948294347868e45f24cac6af340925febb98466924306c40d241d983b261bcbc249178b961d1a47bc10f2529156e02097bc870b68741c281090ab523661299ac691a31c3c20947e3836e4cf4129987708d205dca5a42df85be1f8a441c505189d21c643881cb039a3f72438cfaf03a243ca436c03334966632290d0430a41210e47f82b70a665edcae0483f931e5802209c75929b2365cd414407882643cc8e084072369104e20990f507f246e2209c41307f643c241bd1b120ba0bf48ea483196566b5a415cd9727cd1486290880390060c0c70c4803a0720bac82647e38fc644da3fdd38b2bde445a3f7c019002603823f1d1f705d646aa3efc0112cc1106e889841b0822104c876441ba212106c8ac42d9a9aa0b6216fc7df22ce0b7c8e647df85ca44aa3e2c7b32b4d1efe01b823c8f7b1c6ca0847b9a1f2441417290f28f6b15242d247b180aa4a923d0c77f2a191e7e09f993b2bf91e6e3d487f68e471f34b8887228f2b152c947477db56a506a3bcc6970ed91dde0ef81b12f9d1dd60378cc08ccb343c6ad86650a72318a3b9d5a9036e4e3c1ef99188ccb343c6ad99f70a7a1992391c1b729464a443fe470db43e0e0410846c78332076a361c053024604840fa94d32cf91ade9c597108ccb4ecc6624661acb2069232ac7872669190e1dc8c128c6f534c39c8fd88c5f22ec003896c8c4f18bc3138b868c5f18bc3138b108c5f08545b7429199760a44683462797d2085458c461f86720cbc2d387ab10266a3230cc3b32ff90f961f2887085070a0c143828d22710a0e8f1828322a1182607994f48bdb65b4ad8458fb1be025438a9551077e55540da81b10b1e57222e8c74f2f29172e39f817524ee02ec0b145c9812a171638a95468b1f0104ca78989034a10b42d34589801e0efc11995c88aff1c8ca1a457b920225fc4a34577acca076a0eec1b303b914c6af094d28a43410c89d91af05d241aa28dc74d11f625e424788af10ee527c46f44f5af0e119a277c59528a112ae0d09067086d07ee16b881d05aa07ec3a344a390f65114a2486c282630c0c09844a1980e1234632444b87a24ae42254495b50e0bc41819126892747048e188d32379112e2458473178911263779460888f11fc21ec3950b2510ee2a199ac884b5e449ae8e3a88431574aca44058f3200ac2da43db817a04821e8c3d117264ae45cd43d187a2346c23e8d3a87a311d495c8d22875719ec35343a9900e0d4c15f43a58efe5cd21d1c6f90e6605643b443a18e1a1be21c3c7a905461fe202dc6f900b64ca21c1c7a905461fda1bdc89f27d5043634e810c820f242448593e1020d0d8620a986708010d36800900312323ffa1a5c7092c790d0e926834324350d263d9995e868b003ca9143438952472a15cc25b08d1093eb2c81a0827f0044a89401db0026192003c007003a1cdc4c48fd916fd007600e8c82800f691c6278901000e22940e281a1049e32b42448879220e060c6534007b29e093c00e89091202243439b850d190a31ac24484e305721c241119867000e67045f982150ed604fc5924007800e316215cc1c503420ae4191c18319010c86244818310f6441a142c0f3187d093e480824f06422e0c486801d190e26249fd828517fe0854598424f92020c845c1890d18ee0074643824f0e6e25742a5854f0aa2319c61f8bff348e32ccb0d821501f21db4598869d19490c8639b8fd9120200744c48c86862726247ec430f8f4e1e949f342b9914a14346d6910c850b16842d283bd0a21063600980a0803b00740c6824f9202314a0c6c18d003a1d1439b991f1fb231444ae807f29a62fb20c6c285121a007403489010ae6143415c897d315e093c0c6851718890636486801d050a24042b9850d00d20ae44be98af119a093cc56890907d6242c3a2818d1b450ae600e8737323e3142142c7452a5e691c00e8c5100fe2fb2122c04f0f760d1c96d414591761c4ca9e87a511e9007600e814509d2240448685730a1a09144be8483049f093c90f4245920224342b9850d028a691c12289090e8a54bc1f58c7500123192127c95d24550916d23814517f601fc6564243a88e077200ec737323e1d1400e952f028a24345fd851b00fe31d2111c70915d5084e98693e6803b14540a284e9120224342b9850d12120fac00e921718c5063628a8da923d6483c25491bb17de083c1b09960803b1cdcc8f801c83172614b2c401d8446084c0c6846b0316243448483eb028a13a448085730a1a1cf439b8aeb003a4f9c122963d048610040b987b527164fda122c46b0a2a13a4486922910f2656c675401d8e6e240448482230426) (ReplayFast.packedGroup 6 0x23ecd4d4207840e0dcc8ae830520810dce180830321090a0e3fe87ff05060dcc144828b06023fba1b9c3732146080c8a543738526113c1018fa6850760cc14982891f910a064138e24840f42448b682ff24a5058ebf58d56817f09cc7e840a39082211434e875129d21abc00880bf02c62a54b6482d305ae4a743a387810f12132c21280a31145058e42086950ffa362c6818d791ac63f2cc408d831b1a328205fc00f10821c24357986125e2099454a938b1ad2116c051c19b08690076a7493bd0ea227dcc6a979b0e1202fc00e8011256e58c40b180a30502081c0c9c33903260cba140c751040e13e428189f3307a0ccc1b982da840f1ff4420955f0a42340c6bc82831fce3fcc1408fc681471d44384801d256e58c40b18013017e53a49de89f70ffa00b4422869d329e6354bcd96590d5e3ef40518597071a210419485212d92118427b84bb040d1186009801122c23f54b3c438dacb2165cca7979b277a13e428192cd040f11841c640a393e2028c19c8193a9866122051c84135590076a7498d530be02fc9de89f70ffa0074ca7979b108a064c103815d224a028c02b8059254a271cc31984508620ce481f8328840f064ca7498d530be02fc9de875113ee1ff400e802d108a1a74ca7979b0e121abc1c68891113e10c4266859d0c523ef42e888412d4a20ec98188130c3e02d40ba82070712172a2e8c6af29d21c249de994f108a1a7400e89f731aa617c0c980bf2f3600b41c688910862167431487fd0ba2176a314d86113ea153403081c28bb70ca44f594dd207d1746a7498d530be02fc9de979b329e00b44fb8193071a10c42ce84cd11221ff438486af06621744c308fbd0b951746c6a88450d3a5b24ca7979b0ea21abc164854d1226245a2e5c9f7108a1a74ca798d52f3653a4b628c631a92356c6ac8d4f1a863814d2b44cda9d263543a888450d3a00b44fb80bf0326133427c985f32de21cc9de87fd329e5e6c38486af31861674c3085151f7a10ac1988821183235246ac85d11aad1336c2f93bd0ffa653cbcd87510e121abc420838d1122227c2189aab0a8261844f5842bad925de21c6c7fd0e121abc87f9863332228720c9d4e931aa617c05f801d0ea2211434e979b277a1abc1c68193307a176a0c9c38d099a53a4c6a985f017e4ef44fb87fd108a1a74bcd87090d5e064c21584310b3a151c29f845d0b96187c0a980d32fd206ec89f80648b97210419489eb2e9e40fa266d4e931aa617c05f93bd13ee1ff400e979b108a1c24357815d0146005402b92b51186228c215843108c2445c30f89f10a8e14fc169438d908a1a74ca787510f0202fc44f87ab0f0653a4c6a985f003a00b4bcd86af0f3e244c29f9247143502fe3a8994f108a1a74c6a979b0e1253a43578e3b27ce10940218781143228841c684cd30d221642e587470c5249dc05f48598a9203fa1c6ce3b1442064c3848a19108a1a74ca7875131aa53a4212877f0f0221643c193e700864ef44fb87fd2f361abc46599911f7a318c6a48d5b1ab2353c6a188fb34ae343c080838902c60e34b64977926f65a0a510ca190e121d44c6a94e9084a530c3c187810efe4f9c71d8043277a27dc3fe801d005a211434e994f2f361abc0ce879f002e244c50d84f92c76099450ecfbd1809286e6b493f5207e13042904a19908a1a74ca7875131aa53a4212877f0f021c243c193e71c76010c4fb801d2f364ef489280a30bfa4a9400a8017119618a4572963d0d5e1334c34967893ef1d44ca788450d3a63549de870929d21abc1df89f7142a286450d8e3b084a064c3bf87810f060c3c159815d2c5a287426695a129862884513c5032eed2886bcd884105aa287e2908c26943b0efc155995f13ea5a3c0fa960c9437285444f985d30ad2866a7487090ea263544fb8a15277a0efc422979b2eca5e44218985702ba187c4208a17a07e309a22ec45d08be5e1a50ad2e3356127de0168c4e93eb5e1c9c588ca8bb755ac3cf401db1aa5e6c9de870929d2560c501801d29d21c243a898d52b0627e4b2c8845329e4ef4bcd979d140600b434e868b12ea372c6db8dbd1a2a37246e38cdb1b6618742e787dd11f61c0c4fe8d8f076e0a0cbe3402db29e176c658401d877e5f44aa88095005a06d415982b1324200722fcc7030fba4e6c03985f915d100b61db94e9277a5e6cc6a875114061c24aa88095036200b44fa98f313ee4b8c0699a988bb74ef42ed8cac93eb5934a9845db908a1a7465194e90bb61c0c64745dba9d2176c2e78c8e8bb753a438498d52cb225d442293bd2f360fcc4fa8a15193618743a783bf115e21e447d8a030d1654cc423884d142e514cad2851515c64efc2ed8924942f0efc244847118c65f445d485472b32055ca704a15b1aa326c422869d194653a46478c1313ea1d3cb2c8a15115e21e447d89750e061f74a2994352932145442684d909da16741db83bd1ac528562438c1294071d443849573061e10924fec53d01f253d24fdd6c90e8d27e6b269acf30461b424fbd5512aaa06c40cb9ab893eb5e6c65749f38e12591ca61842483bb1c540ee49f19bd20cbc68140cd89d20332034c06918a527be139918a93db46ec1a9922693d73ef44d98d0286470c8c5bc49e99ff209fc8ca49d593aa12042358b8e93ab346c2378b9286a3275486283512301275619e83412161)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb740cf93f300220e1416985208da310bc21686d09a37346cbc84d1daeca346e327884492271e0c3c4883c9037206c4894d17915e23ecd504d159be237d443b8df69a275d94384875132e534460ce993b30a1343e8a482e92375343683b8815a2920c0c91240e1806620540704d09806655025ccd4c31731341e47d88e088271d6435782dd08264f9c9ad84949a0b0b7444185108f7f1efc11e804103b533be16e8cee9a0762642ce441f8442121c20f4cfb9192698a67cc5392a9d2f965f2882717b933dea539a2e99e705dcb2d4cf19c3e209c7074cefa07e37a4a6192e081ab035457381b1036a036a675c827213512ee25d933c97d75de419a4b158d5e2faa4bfc1b70e2a13e4c9e853f323512f60db88bf2ac22c54c89897f291912e625c84bd08c933a629d8c6299c313e46704ce7b4265e42670c53f0b39337e1d7956c989b31349cd4cdb909a1a3c07997d291b3153446c4cd58b32477a15cc8c905712396458847711c9334645291f2999f562419c4cbf802232fa2fad8a90bea51b2666c3910a3e47822ffc5ff0fe92f065df85ab178107760bf81dc8c37186c076993099975414d2081dc977711dc5dd49ff9f6627fa664c6ff10ee1b0221ec48d08792c467ec999b0e722c42661d3bf183908ce1199896972b58745ca4cc188ee33c4c474cbf8c46555a65dc8b108ee308a557caaf1fb132e635388448f4f1c243a893e7084a4b8c3d382ac988b06dc02f85630cc92ece46387090ea21abc0df8bb30df1308e3a68c44984314b4611411791fe3082066d3b3022d017e550805e80d30334034444b8ae6112a401c80305fa6b52098c0ab026130763a68c1c99331bfca11477d93021df2202c63908090f9648783e4809b1eac026426d8f4a09b2640c4293059267e387899e807f00fcd1d415986de0564a26466b86e6688a1f5d68107d503de346866a81eb03dc07a4c5f8e3267ca42ac8bb10a931164be9a9e8db71d3436d4c2391fa50fa610c52f2fad307e3839ab2983b25f4c694c1ba672250a470c70111c130460c199c48db3145c36c40479786011c3534c0780fe2ce2602d45b2a365e1a5f8c7510e120ce419880b70b79278638189e097d749dc2de4be1a9b26a62537c1b314dd2f6e6d08cd501e633da44fc89f0b7d2f463a386452f212f2e4269a6712b119f60fb867c978b0c3c3fa4bc3833617025dac19130b52ece2b181bf254e687c98482108abf06dc2af86648cdf21343374ba5919263aa428c61d1749090e0d993d10485041e0838850975b59645b443b58a3e25e41da4b3fab0a1a9a1dacb3f0e5d083e0848565076a083c39c9a149753261445d87132d466a525d3c2c507112e8e38d889703323694d4781db296a2e8a5d2c68d2a0d267e0cb85c0822f06cc3a88ced108a267c3578713117e4f4ca5192a50322045c3009787203665d4233435b909a0d6a5d1d69311e52e860c88197021d2e7ea4085e2973b2134d3396ae97371abca61930282fb006c0c8817c97334c0441e4b97955e1da25cac10503664f44a23801b032a07725c7c195047210d25a9c4732459045e0d99585022e2d4c00d4b8d9e2a61848c04b8988d652525b8c0352b912d7e1b882a896bb06d404081e2853f119c479829f0e452d4e55a8b00804b1d4c0124b4f875a61625a3c6f9168b4e2ccdd4b4389fa08b416298c489eb5ecc0d9871b117e680c9e99799295a1acc0bb84f48cbf1a8c32f4b4191e24d0c47a4b3fa73a111a595d33f036e0f7c1f1846700365c4416587d735161352360d5e70d812c5645f81b732261192588c7150366500251fc715147d2c3e0ca99fe95d71ad448a887f30252b963f395e895bf0554b114add918e158cbb64adb8aca23deb0e88f695b31594cf2811b0dee0842568c6e90dd64fe2565c0333312038a1adc0f306b52b2600b81b12b012b1e198957106692b063c38aa8828b26140a24abda7a6159a55dd3f72aa52ade28b8ab69573562c0914ab78a3e366255ac73f04152abe39c820a955b0bdc1544aa98f1221723a0c6a3250904364c28857021a1d04aa94117ab0a045c00d4aa18e2a158c9ea952f343e64bc953873f26125dba337c0f30cdd09561169555012a0954c6c818f2fd263ca535c11b2c664a2a532d41f0dd6500a03ac0750661298e116985314a7593c1984a5188f62bfa525d36702d1290e0b0999a948310c4477408d811a635a51fc22d30e928f69d7980c9453153ccfe4a218d3a679a50ec00f3421286e2a1927b0dd658643b7820982b208224fbc98913ed286634c876e93f3215cc0a49f78a8a16924fac54d023657da407c8bb2d46203a4f8c03b20cd27ae39a87411289245e699884d01e650b23b9d9b909ee14fc3b948918a92167242cc54f34011e7e4c885a68ccb587408782108c53025cbcb461f8a46149c6ca45cb8aa6172a2edc7a90f6623ca2e8c80d0665172e0db93cb322d13362a096ac88c302947fd40db81aa036a22dc6510671112629a81ed11fe11221c6c90d0719112627197d6871b07dc2ae952708924a221bec7152ac22b9401a97a686e70254aa342838eaa683a051c37d262d0076a7487090ea263544fb801d005b28544fc401da9d24ef44fb87fd005a653c422869d2cb26354bcd801d076e16640ac816102be166c1de884101464a546138207050635646a48d5b1a9e355c6a186651a1e) (q (ReplayFast.packedGroup 6 0x128c084831502d20e24352884728da323a763cca3196230ec2b48695109a48ba762d7b31946187465887132766687445f81bf1a7630ec42696af173a2c1c6478a87254e1a943998b970df203b4c884ec1965a3a9c5bf85c51ad53a661cc89d09713108c99e44c1898227ea4e8c72f0a462e22251c109316912563a68e98837306e438a954709290d2e4c5834a892b32bc4c58bfb069725d42b98cad02ca5eea12ac255147d06e60dc8caf131632b20dcc975094616b45bf8caf126e24ec498893d1302123c26c8cb1193622bc76084ff0a0207dc6278c272f8a329c3848be113a20d2c0dc820d096e1252760ccb1115e326c247870718e6086c28e97a911fe2cb45828b0b15fe5ecc9538a3514be5fac6518c8f0b2653fc1c78c3b343a318c0d699410dc6091c3d38ca69d7715cc0b28d328b5b3a945bf44a38ae625d426c8caf126e260475584a309fe1424613945b31aa05945eb8bfb2f66133e5bf848f191e32c46538ca318e61d7c45786ab0b9e1474bd48b0516162a6452f81ad0b26318c1c89a1d1875128e35181290c56516cc6a81a117ae2dfc2478c4f191e32c465388af10f6060c2518fb7222216b42674eb7842e3002755cb7f1d4f086c5964ea5842e2fea746ce8d17053a8629d847128a5118e6238ca708c61b04238817f03c206dc62c4b87970e2fca74cc8fb32393a562e78e8f8ebe22dca8f872e9acf23ec4578d67284d2df65be8e8f28864ecc2918b749d1f2df4d4e8b769d1b086c5984e8b99ee602a739c74f278539a63a78e2e8d831bfc43b874d0d81118e47d936f08c6397a732cc7d345e31ea731caab07a1397e3a698869cab1c1c63f8c591a6a213423e96389c9b2cbc10d8b809c932ccc5988b0d0a362da2722cc9100e62e025a2c6f516892bd63a688770dfe2bd2721c813061a0d7496b976b107a21863ad81fa86eb1f4c1ba886085d3430417490a49c831fbc0fe441d883a318a1f4c17907d138fe8e382e922b907ee4099827120e07ea719cffd04f6488a718c32b016654726c3cd871e31389681790830d764222443c887183526863d599aa874f457484282e9238d0c96329832480531e641a782fd025e00a44d083a69c470c0c84540638f52018cba34e2190ca600270fc7d306ea4e22704d6732109018e3e6970b00c63822430c86127113876007975e8b7716ec5b14e19816e0c449624d7d9afa69ba310c96b0c4250c26becd7d0266431a70ac1352da50d1e1a39a449c2700dcc114e0f84f209d49114dc99b9240840998f9e9c1b0a4c13f918a9c1722ecaa9836d12d912a639b952c8887110c2548dcc9c13018489a4dff86be1682430c7d32ce2099400a938710c125be3d4931e86c722ec6dc40eb86c66054075896e9bfb3ba479e84451e5137d6d6d8f3c92df60544b7403382b600ccc0142eba37648941759148882310449284ddf9bbe66948c54ddf9bbe09c4cec91489bbf3f0c1378fee9ba74524138918a9b6f36dc929440f87ee45041fc90e887ef0fdc20791009b9f45747e1829322913726096813b1f59370613182610efe003c1204dbda1b6408418190a49b770984131801525dd36e64b5992d327d36de8ae82eb238d36d685282eb21810e8635783a092df45844b74da390321f1c3d48da310b900b6384802c9b63305c6d88c3e9b6732746508977193d36c61248c669b5309246314da5987663046414da386f256ca444c889272534feb64842b1a7d36866568d9f995e36764bb8cb09b332ccc4bd8b249b2f1f1c3e788f4847b5d3411e8241112a23ba6cac78733f50b5616e82d4868f0d1c860833d21650d1e1a083469a13342415944c990ce132440d4d93806e5d526c7c1bb08cd01e600f80789b1b1b9c37487d92b55362e113824d849a38fc4be8e409b0f000473d4d85a33a466435d90ee9b07360c7cf812f1f59360e09a813d2041360605080a50e362c026bfcf5b1ea21aec75a4d7d828e58da1cbcb2d072e30ea6bdc1cf030d0e665968c3b0732320a067c0ad05e2033a1b1c363103235e618595bc9ae3014c6b84d6f8c1a35ba52bc32b02ba039a192c15f064a039a3f0c60525c51eee19e87bb0fc2295ccbe4d758f5e0c7c8b74d7380563e6c2da40d180560bf431c840525a203426b8c157014135be3e382a5294935b63d69536981b30d464b80f917ed2dbe0648c9a96332c645b7806f181935ae10c8bfa9ad32cb4647806f16fd359e23197f88dc71bf43714d658fce268a6b1c8270db5356e6188d5b18d5358608485652bed35266a497c118f2148c62b4d5f85ba0f2a6a4cc6b191214bc62c4b8b8e721cdc2b2942481e703cc63f452b8a562e2c6178517185914ae6358c310a56316269dcd3b1a9214642938c789a9330bc28e8c409717146428f8c5694331c4450c4aaf83662aba5c3cc851a922de23bac775171601c45c3477580da1dd26aec74f272d356e15b8d769aab305464c8c169aa3354459480f91639354607780f1186d353e5fb8bf50b562fe26a4c21502ca2c92636c5ab18d9351e65085ab1929350e174908a9a83204c9a48d3fa5960b6a69dcc3118d614cc6444d35b0363212493c74f124d34ce5678bf3162e086c5b64acf959e349e5928217161934966138d219936209c6574d1f965a2dfc1c2c21517f507069a49326822b007427b82dd085a0e14046992f022a07042904385ac3a) (ReplayFast.packedGroup 6 0x4234835907b0a5e14cc1cd81cd18c630ec6098b89206505ae2b985d112ea165c2cd898f131232c427b8caf1c0a0b7c5bf8707115e1d7c4c8804709b2516c647816b194e1aac3a68af510ee1b0472f8d17038e2bcc57d8a971526583a16fc4f718e6140c6138caf09b2656c5fd980d0a6a07b4581943b277e12cc72f82b5194e1d4444d870b085e0b7a224cc550e1a2e12129c2531a064cf21f0c17f33650dee38a875103320dec68941b9a8b654940dc8ca7114a33a20dcd45b0ea61c242e08e3b2eca088ca8d809f21fe17f443287b082d702943578709113e2f0c04f805530fa5504217842d1c7504ce9d181b71d8104566d5846f1bb503de3af9574808f03dc6418133008e25d426c85970b3626244c78991003a329c2248b7f155613dc28181b91a4a21047da817f27e605ac3529a4107c2045461341b996fe1a8ca01816b037205a2555c8a51daa3b4c65941b981ba14440dc96ef1959112600e8ca709b21c54aa396b131d2076cab09a5302fe112428184f707c321046928b6307c22aac5ff444982fe112465686c11c692d8e692884107c22aac63b8e0324be32da555c6c1108754d447e8c7887c332cc68e8c291922579464e4233838a2aac23c8ddc83731bac374984308d20f8402e80da826703dc6418047132204cc0dc8ecb195a122462741b9826626444c789890b36165c023897509b2171427b850316fe08cc6598cb718ee309c248847d115e305c63393d703ce210c0dc8c3e846725d42cd8989026617145bf850309ee165c02380f70ba232c46398c27092211f44578c1318c64f5c0f38a47187606e611988f68267347c0dc87091322263c4c4859b0b2e011c4ba95610d8e11240998c6308e2313a224cc531c7232ca196cbed08e22fba099c70903c606d436381db032e5344ab0884518a232d45fe813318ca006c5b1832d089202dc63a84f917c20b7c61441b99322263c4c480f712ea136465381b909ee229465785d119623b54ae586c08373347c4c781db02fe32bc4c489751c0a06e4c5f94a71cbd3b4e6288b811a0e32d271cc47118cd38d662a847118d104ce5978cb516c604ca6e2cb81165e08545fe4d1d996a31d429a8bfc8e431c8471a8e388e43051c09b81411f2104ce0998141028e3e82099d06502763f92096c72106d604cc09647218e4205040a38f9c826704ec099901e825b3e740968faa97331abc5cc47219fc204ec830404781ee011c641470d83420c82023c04712ea13644c4898f13221c3400e8ca7114a1c840d08ce995d6330457a8dc5170a62448834cc198a60c845c14aeb98a232cc5c0818315d51c8600e8ca70e2a55840ed817f195a5824aeb8cae8e1b136402389751312263c2cd859701ee32bc2e88cb1165a313c47d8af5115e1c3443c8ca70e1221146608b7f2a762b845718a81277e2494390874f1936516c34b8c8f1ad2328c7f0813734153306aa3956119d22fea5d9c5350a76315a5b1c7152a8e55845fe853b18c9011e07b804719052bf6b5f962295bb0aa412d8bc4953f05945f9467d8cfa5e42473c8b118c519f615982a90c0a1f345b140478cfa25d426c85051312011c657801d194e2bd4658404792ea19f42cb8989008e19962828cae808f19946588b2d09b22bd465388450ea21c2427b8c73042a2fec386852f0a66318c0238c3a9137210468e84311a3519965bf87152ac2076cb04817f033251ca023c1bf2f7e199408d80468fa72f0c353470da3d2051c7f846db8a0a38f233ec0f70ba3320c0dcc991195903de0dc8ed30ae603dc4ba8cad094705945fd4259af664eccd0e8add037e158cd0f850f0fa61c3412c92a32c3a21741dd822d2fd217420dcced3037224542b980f7132632b4251850d189e2994a6393b30aba507c43c84831876318c378851f0cfa48c43a888a4894703dc6568ed3037224542b9899312ea13642e28b7f091e1b6c3518a6531aa143c6398ca701ba3074251816b15fa30ec1c78a5f0a32164a36dc0f7195a17145bf848f1da606e448a8573132625d464d8a9f18c61b6c65386af0ea219f463988e7176656fc44d4bb3871e21143a886d110e63b24bc8819b29c60acc56d8da491cf25d40dc89150ae603dc4c98ed3195a326c54f8c630b8a2dfc24786db194e1d44357867d18e6145cbd98ca329d2323c2e788450d161b44384870709b233042c988731d922974bc8935f0336239ca71877f01fe2b6cbf582af12c24c8a36dc8b1122a136461186db18e613f46924a9faf66328c30e874f0eba4ecc5d9952f18e6329c0f38a9e9db722c4a5c4ed980fe2fea76ac1a1189e2dfc1908ca69da706e407b8ece9da31c54ab04ecf995a2cb403f821b17f63b2e2e28b7e9d9321cc43b8e3b194d3b06211846481ef1c4c07b94031d813b1e294852317dd3a9610d8b7e81ef26140dc89150ae625d426c8ec1062a14346588c4f193623ec3a78ae517f6085c5bf94a318c66a449e289d12786329c5818b07071e21ccc4a94e914f22a1cbc88ca3191e16a407b4ae591f65ecc9d994c71946318c61d9a9134ae329ca748c8e862b1c4c6588c9b11f60c545bf85c517f655845d181db18c6329c0bf8195278a62745818ae5191d0c567528cb111f6326c48a857309b25ecc6518ec518c606b423a872f0a462c0c5828b0716164efc51a8a8714be249cca085931a4a091c1c784fd1d8e))) (q (ReplayFast.packedGroup 6 0xafe2e781c7838e55e214fd6e71b1d096695b938d04a7016404f41b999ee30720b5c36b078d016602a8059254904ce29494428163123c28d8c611872187c612872f07225252041c707115e304443d857e81033adc5c24047873e11cc2c9402d8ba2011c0168b7f0162123c0408083026632bc49b893b126224f42808c2709fe07dc76a8709132a38ec20984c1298e2072099c08301024ecc040808302d602c44668915132615742e8802d16fe1c1c0238c63116204cc627942715c6086c3f39623165a2acc0ab8845194d04ce6318081010605ac05888cd122a264c2ae85d1005a2dfc247804709fa309c10d8b2d298e2b7c6668c3a810702042e8802d16fe02c4383848f008e019c4ba8c73026632bc498893d130232c4457851d2f5223fc10d8aff160a2cb44eb97b3254e328c64797eb0b9e020c04781b918c606fcd0e93d11876006c42686b303e6082c30d8746837306b49ec80f703aa313c355817f3166329a099c5d118e6020405888cd005a2dfc0b5891513261434287813318c60964753413382d602c44668915132602042e8802d16fe123c4588c23194e086c4228b2d0d460cca058c02d0ba225d42cd8cad1962262c65788fb010202c47559aa92766326c6318ae50e5e313c58184fd277e28b461340b1810217440b5859b196232b44c58caf11f600b45bf804700ce25d426c8c7301625eccd548ca319361d3c7628c6308ea06b439793c316062c1443993bf13ae65ec41288230266329c71d94e902fe323c38281d48267147423a88b7035a1cbc5828a3508a20f541e989d7160623ec355870113363a3c0ea81f10ba617540c08aa2816317440168eaa810317442d6802d8ba205ac0238715005a32bc49d893d131632b40408bfb03661da4c5880b109fe14042ac93952766309c43683c7096e62f441840b182d617440408bfb008e1c540168caf127a1da4c588b2d131632b44c08cb1115e24dc4ba84d918e61474bd48b0516162a9c52f80b1189e120ca228593194e04dc1cc92b71c76157c5d080a718c60f3c86740b18ba200b4657898b195a26046588c732f522c2c52f8b07150e14740408bfb008e1c5449e876931622cb44ba8509184e5ee424684771826318c04d841f3442323ca8d8c3b0cde328a040c5d1005a0d2c657402d82d62454058802d119a264c0408a6f28ce1432040c133005b02c448a85d102d6011c4ba84d90b3632b46588ba30a1a313c0168bfb019a15644228c6331623a62016c5d1016232b45d18c4f122a05ac28685130b3632c43a88715008e4adc357897509b2020463181b7176a22fc25c8b0100360b2cbdd8095012e5ac40168b9b05ee2112040c7510e2a4adc48a89d104320e3c4228b2d0d4a057404a96b1010200b46d2933f17364912058c9150e2a17440b58975194e02c446686ff10ee264c0dc946718e6307457d8af915262a9cc5f988f02fe4e8c63141b9816204ce76c85d081631744653874d02d6011c26c859b195a32c409981b3016215649ca93b3096e318c3979a911606313c9df93b709fa680ccbd842d184e21b41e38802816306cc2e88cb111f61d7c3a686ab122a05ac02384d90a1a143c63993b733c20b7428e995b02fe00d421184310372318c2b4872f27860cec0878b0310ea21f4105943b0fce4efc0f381f5096665ec54d801b100a02c415f8089140a282c6478ab1159a57a4b5c41338ba2166c6588cad194e2454023897509b22fec29485fd193604cc14f8b2d012a025c6098c8f2a0a16ac1298c4f35221254631817f30b65e62129c71509fa094c692884105be318a14fc2190ba104ce2e88ca70bfa326c0b5859b19622fec2948cad122a1c54023850d0a1e35ac5968095012e02046098c8f34a667842d594472fd21b440db88bf27460a7c09946d198c615ac5a945fd8ba260fc5fd45d182d6320a2e5cc6b0e0e322447d8d35194e574c3a68af51a2e397c62c84910fb62bcc60593cd301234eca7843b18762397a2e0c5cf0e0617da2cdc98519590ccebd98333008d13062808c2703ee00d4a9281a1027e61bca7987110d92265420984b7103a29ac26043338d5e1c243a892b729d2211436899af02ba05842189791084a68c43c0833315b603fc4ae8d3e89771404613441f808e06cc04d8091010e66ccac386a6837306cc38a81b887c3026c60543b195f62a4c1f098be85bf11cc91a429f884610c42b682c708ce4aec1d8825d27c666f2129c8bf0b964e8c0db83df08620a7a0dcc8bf3442119cb8692ba826722fc099416b9322263c4c48573008e25d426c816b195e17446588c4f0372007465388a515ea3b542438095182506e62b9898909b225d40b585d1131e32bc6278879196222bc4c8859b0b2e011c1298b7f091254ec0dc8ae319364efc6ae4253965a32bc627887911f61364cad8bfb04a6326c3a7892515e62be49e68a2b301a50dcc7f8c7318c630ec27c92032f4e309c0738d2502fe032484c841f1b36304c25d852084a7656c5fd8715189e21e445788fb0ea6516ca8d8769191e328c345870301e2173c6268ea112a627f46098c63108e30ec12987e282d7263c4c4859b0b2e15cc4ba84d909ee32bc2e88cb11c0a0b7c5bf816b003a329c57a81cd0d8105ae4ba85970b36263c2b985d1131232c427b8caf1c0a0b7c5bf8c730a06309c596816b01ce21046928c9b0192) (q (ReplayFast.packedGroup 6 0x2dfc2d5861d2afa060c24494fd0606182a040cda1005a59640dc80b10102089c0e3802d09b2329c4528133196258141998cae837332c41138081016200b4b2c8ca7114a04cc0e384d9115e06e41968cae83735eccb029659194e286c0dc82f7057d06e62fe8c9e826713645998b1f16620cb46838b0c8163020411381c7005a02c409981b90eaa3f64a17965909de0b7c6448ebb18010b7e45782df18fa311c65397c516f10b7e45798d105be3aec5f68bf528ba2fe20dcc02d038e089c04080b1026606e4b2c84c105ee2a7c1f0816518010f86b0281650ba104ce58b8b25180e085c5989483161902c60408227038e00b426c80b12c0a5964211850d02664ecc260960907c238dc62a8cab1c6a517464a43e1ac0a596421181330982133c69a83e0899f5964c5e8af5194d12e67178c4b18fa6a4462e4423acb2520c65884ef115e2dfc64d8c4f2f8a329a099cc53190e324c65b8c9f097232a424197e08163071c5938b33164a2c7c058850d16621d3cbea8d670a2a1c1c9ca8b0c81632c7c59988af1b32071c593802d29062c34be28bac810332b411381c7005a136405880810a0a13dc2818caf0266581400e82f7194e21dc2118db312ee309c4138c79192a23f4aef9a2e8847329c1998ca118f230ac7458c948667329c43b86ff05ee23ec9cb8af315f64f3454997a50d7a14546a785a531fe0edcd364133964e2c5c5998b1b164625dc51e980a810300b4b2c8081098202c411384d909462c5c5998b2502662da2040c0b1044e00b40408715283606e65988bff09720592040c0b1037213bc5c38081326a2fea16fd8b917ed06e605882271a4e2c5a058c02d2cb2089c0e3802d09b2133c17b80b109ee329c0dc999b155e1714cd9815702fe108c59941b9922a089c0e3802d09b206e4b0297b31b420afe43b82bf05be31e464a962b294e62aa16fc877272e2bec5499a2f191d0afe43b86ff0d5632845bd8c8b192e1d7c457842315ea0afc9cb41b989b22ccc586897705bd02c62678227005a1364058999b0c6e2abc2e2851502ae2ccc5b49443164902c62678915044e071c01684d90abe15fcb0280b10a1e0ccc28d8c79195606e464a451b96fa146c65340b189b2089c26789150afe5ecc0e3855f098213f4a6393b30161130648a84c0816302c46448b85185632ac634848f1ac502c60588b791caa30c2058c0b116f915fe7248b248abf157c63e44cf844e15fc33284ce8aff00b4a41999b155e6b142e244cf844e15fc6578509184e133c277c4ef1905133e596802d2c0a2f5cbd984d9099e320a2bfc4ff195d089e0169659044d158638a802d0c6e2abc0d9854d0bda077a113c2271959106e20d97ab1965106e0e38c9d0db604a40168cb30a0e1d54141888301ce30a46538b810342533cd168183192201bc2d58f93007240c2113c61f1b3a089c2b097ab0b9622940168ca70c3e21dc0e3832d18aa1b441138561005a329c30f85cb2f56229419684d9038e3f643a4870b10ee04a4073857f18550cb643b802d1fb21d2438a84d915ea108c9cb817f15e65e9c9d381db279a0cb4a78853b0a2a2ecc62185a509f249e420d470baf5632846d98c4b15ea108c238817f2f4e31722e5c61f1b3a13640e382270ac200b47ec8749194e187c27b870b0252140c07388772f56172a385c8772f5632846d98c6f08464e5c0bf8af32f4e4f349d68c5c8c3f089c30f85608da31b4490690e3028e0504809965121391b460168643090e62da30fd7ab195d15861138129038e0ec42b085050a0e06840738c27194e032430dcb7f110612240c1902c8ac332c42b08977195d158665383b1044e158426c8aaa8bfb314cbe28b828ac3071c01685030ac1172e613857f838e00b406485fc8ac304a42b044639082349484d43b1838e326a113ccad0b9632242bf8715005a506c0169659038e13642bf85cb0762089c6d68d8b07c331f46438ca70e96579c73243b189b2071c2bf85cb07c2089e30d8c7d18d6321c1138ca70e9623fc69a939707622bcc5f993cd30190f862e5857f0e2a13646438227194e311c57a8463090e0f8230dc5cb09fa071c094802d01ce35dc63e8c87044e032469a85fd904e427484d983726e5172e01696590b9517465fa8bed0e06359a2e5ccb10afe1c54016941b0afe00b47ec8749194e136438a8caf10ee108ca84817f274e2fea2bfcea519050b7e16f84228ac334940738c271082626a2afcc9f193a2dec650851b1c5d071e01687531fb2071a280c8bf359913ee4be8cae89df25ec65841c7805a58040e344c192fa089a25cc24d190d12ce2b08106892b22ec389802d11e9071e3a9802d299a071a114c229190510b638086ab1906328c6478cb11d2a318a0e3c753005a1de40e3442392ee332220fc0f718c5071e5bf8cad06961d4c0169287038e13ec28285071106309c244941b2cb21ba43758ca70342060c647841f2ffe52c427796670f7224fc190441f99462cb4244821500de1d740c1887b19622fec63988af07a617a461d95e1035a58741068c6311b21d14bf18c13014a1ff4bf599c6838f0d2c0e38413965a4fec1c241c7882632bc01684d92cb2329c651875d0b9e21dc3a686ab0e0e368465888af0d822bd40e39396882700b49438c8e87a722bc48b434b9d56320a199c22716f2172c64242f78e9a39a216fc1cd15e9) (ReplayFast.packedGroup 6 0xd2a01cc02d076201bc01c8bfb2c0a59649fd9aaf3386320c6568caf194e0204247847716fe1724250408191ce020201ccbfb00de4fec6418cad005a59640379aaf33860ec46578089020a00e49fd83990a1e071c27d8ecf16fe541438a999b155e06cc7ec913300a60eac08896510e6e25ac462826903920f2404881df031e006a0e4c1c7005a41bc8fe920b231269b431c835324120c5c8d940898aca2e2c568876a807332b4016965900de6abcce18caf299e2e2c08293fb07321ccc388876f1432143c16e81c709f63b3c30680390c022dfc31b8aaf0366026c044996d0df209841e483db024223044b49189236648148fe80a907e2482c3e0880707520d4c3c991dd140a30bc61683d51561041603793fb073214ac0e28e4d09b213ec24785930436296c5b48cc3164502064be97a3184631b2037ccb106921d7c0378081038e00b40e499e72cb21a2c65386ab1936041464786fd16fe2cb426099dd0d3a21cc4d18a8b17f6318c65188b72865041601681c7010201bc1a481c91936596465386ab33ce1d7c26c8701083a0f840828bfb03562cb434e8c4f0162060c5598a8b1946173c1999a16820b0414040802d2cb2329c2d599e70d164e7c0e3850334ba21046929235039a07449dd910f0fb6290220ec349191d0cce4a78a9683930d240378081020a1c4c01684d933ce59649cf868b194e0ccc1d881c911f6107464785ab16fe677425e887313462a2c5488a4514fa18fc5fd8c27189e318c27c853b085a31ca20ec41d076107261d88333020a02040169659194e679c345939f069201bc0e384d919262e0c5ff8e0334a6677443989a3151629140e484f90a060c0c63b89871766314c0f684b1079e319a0e4c12901ce21046138d25039110b60f693b8883b0414040802d2cb2329c9cf81290692071c2819a5d01ce21046928c8f0b566a8c8474349869200b4b028b2c86930d243af83e1122a23ec1d8874f020a02040169659194e1aac50c99e72c0a01bc3898b7f17f6328ccdb90050c3a03c41cd84bd0fbe318c08f841d13be31ca20ec02d020a58140e384f92406039c6929aa7184d0e6e802843111de23c43069548870b2decbd58c9e869300b4b028b2d066701bc1c2420993426a52037c06f19610726064908e80df0414040802d00de07245bf9a0d3576055c55741c9866601bc08281c901021c4ca108209340e1ce4b0697b3005a58149eb9659194e0c0c1cd8c9318ce3294d2b8c3e866701bc08280810e2668340e383332f3a2dea199c1c9010200b40829a070e724f5cb2c8ca70e2650840e382090736327a104c06f005a04140409a0d2c320824a0341c980de5ecc0408105340e1ce4b068695005a5814b2c8ca70e2650840e3850334ba07245bf9605341a0234d5d8aaf34d235c20e4cc9b0e0221043af86ab1a4a323c2d5926724d248d44a781d10392580c65142bfb00a2bbc336406f965a041401680810e260cccd06913313ea0ec415f9a070e724f5c3999659194e1a2ca10806f357618dc55781b3276e014c2ca86792e2a1be445e88b9191e6774474834911510f860408713020a5084657406f96fe0204082802d2cb20afc0d083330762681c39c93d7194e1c4ca10806f083a13e41f0441d86660ec415f8105010200b4b2c8ca70e2650840e385111082349464794090b5623b48878183189d01be6498c6718a601bc23781ad13550cce5968105057e02040169659341a1a642b09a070e724f5c653871328420ccc27c8caf07c32dfc1cdcc4f083a31ca199c1050102683434c83b1057e1c4ca1081c7005a039c2888c2710823494b0c94090a860324bb38463211a304c4a8839b212e5b9483542bf820a02040169659194e1c4ca1081c70a06039c15f83b134ba21046928c8f0b56423c1998c26857f071c082850301ce309c64d8333010204143899421038e140c692884105be68340168b7f20f607340e89033057e3e92199c0c916590c56352999a820b02049cf810484530ccc5b9846b16e904166588c83010200b41f081c709b20414b2c960509820c546578229097213bc62780b1194d0c56082842d010200b41f084c11d8e666c0e3855f09fa15ac6578229062a48cc0b0858d23f1157e01683e1020a071c040999b108234946578229062a490c0b0858d241113067ec87332c0a1c4ca4687bd036e637ccbb442d87c200b458841058b5a0204389802d07c25eccb0296590ed61ccc39c842d117e06fc10586f9020a2e7a216ccaf2f662dfc2168ca687c302049cf83e0804300846bd43e189822cb4658855f07c20ec4657857f0b4b35ac641457f8e9e020438981c7005a13645bf999b0c6e2abc0d98fd90a2a19e408d87330ea21be445688bf29de15a458193bf272e249c653887f1a4a13f4627455f9962320c6b58c83005a02041f08caf038e2dfcccd8fd90d4e1d4416f850d2766313c28dcca73522318a16fc02d05bd02c63a780b089df31246469a9118b5133e3a789290c7513061148cae8847032467543e19d4e320a199c4750902310a196c1c500da2c62181c8fb11fe31da16fd99b3366171415fc43134b5089e0d088a5064106e6c2b867c8103020465641338b9e2bc2058c5ab0dfa21fcaf386bc810302c411381c7005a136404085070eaa5eaca1082831106309ca6796590df61a2c6538b2d2c1621ec64d8c8f1946)))) (q (q (ReplayFast.packedGroup 6 0xb4b4144d9805a5f3a267c02d28f901be4c4806e82671a3409944bf88fa3b6a119c48b04650c2e4bb86c081d70c2c07544bd82a638c21fbc40907ed12ee3298a568973165c66a44b7805a2e3a258c02d169d12be01698fa894300b4c07429b805a5aca019c29b0065125614b8d9288c75064468443f9172222221cc02d087110de016843e886b00b421b4431805a10d2217c6571ad910b60169942883b628c595441bb57206721f2c02d14c50f863a889f287b74e8c3bb43d5805a6ada1dac02d2ca90ec60db8ae687571acc56441d9806a07621d4c7232e8d0e6e45e9480871b0bc4ac6435b805a56e21a8c54f10a90d2e0169888869300b49574333805a5e82191c4e907690c8629c835a848b09e412242238ea2088a18bc3e52a9a23ca183c02d047210fc01d832e85bf00b4ca842bf805a1672113c02d112108964578bca838f06cccf09404811f023c2c441ab94de329a088d0fd23f61aec9034105856e209c0648307141a283c5228a7f2ff61cb4b7d41039cbe329a075c0b701d501be42c858e8073071435a8226805b00e403781c7005a001c0818105003a04443aa85072ffe1df49cf960b25aa2504b0f885d0efe3752088c103020a007401c806f000e071c01681110e2622ec317955333ce153c34e81452a7a23d445493a51551044600e8ca72c0a001c9c293fb0222651464d8c8f17f6318c6568dbf194622c40d79a54822300744528ca7000e4e140d08c4f16fe0c84575846f18c90416641802d00de040c08887551fb2071c2d68755285e3f64bd996590efa211c0828c9a8223040c01c806f000e071c016850d0222554c0d58caf189e320c4238c9b23fe3f64ca283150ea2329c6518c8f10fe51b4c4189a2835700e4286802d00de6abc5fd4111b55e04445fd4103965a01bc0d58103057e0b7c1918039000e4e149fd81c7005a32b438988bb0c5e554c2a7965933ce0514a9e88f5194e51344549817274a08943c4885d1432318c64d8c4f17f631cc6478c3b079e16ac07790d085bf13e49d58c28857f040c01682bf05be4e7c64242dfa9064e7c72642bf965a00b40378039057e1432081c1ab007201bc003810327f64e1419182df062e2cc45918b1f162e50f459043238a0e309a18bc03900de001c081938527f600b416f8c6311620c5c2388c7317f63084b0d80ef01e230fc5148ca4862f00e462742df820606ac27c8c2682072cb401c82df0a1a01bc01683170206311c3aa9483296e2de45d88c59035a22c4b2c94cf03420c8c6538c7b1d66698218bc02d00720b7c28694831d490b7e0d5806f005a12ec16f8b31164a01fcd578b1685bf00b403782bfb55e16920d5c03900de00b416e82df03560afc28889150eaa5964c8f841b165d0b7e1d881c705ba039c01c806f000e06ac9fd9385057e144468297ff05be59ac0649a59162e2c8415b8a3285bf00e4bd5802d2cb2068430d8ca6857f06ac1d881c705ba039c596802d00de605442381c705ba673c69292030a8a00e4003938527f603248468bfb18c60afc29b89f918750afe16f8caf194603c415f42df8d1e328a0d5cb2d19060864016806f05ba00e428581c70a261d541c68bfa8207522c69940818b561bf42e785f480730ec4037802d007259640408755273e1414a0d948b0efa533c3b686fb108e2b3c34e8102826716ac3a5813282071d846568ca7191e328c5bf81650d56173cc54946d0356233cb174081805a01bc0e3808102061c4cc8f99e72b5e203c39b9553062e13dc28193a928fe153cb338d25085e10c416f4317876200b4b2c80812c0a01bc08184950fb6679c34e868b0072329c6478ca3190629c4d3891fe85bf2dfca7c815d02c2287a081c02d01025814b2c83b100de071c26c82df09ee140c65388411a4a32bc18b960b0d3a1cdc3b7938514521b9c08182d3195a65145bf8c2718e6318c61d847d056e46fa18bccad10ee323c6518c730b56187434688fd099d0b7e01c8111995e32b403f8c82810300b41d8806f038e020416f850301ce210469283170e26647cad7947f0e6e153c2ca88732aa6599c0888c26862f071c16f85031a4a00b4b2c8ca700720ec41998a19062e666c3458caf184e32b46478b2d10ee402a199c3b1005a596416f8ca70e961aac0e385031a4a020401c833333361a2c6138caf18e62cb465181ed11fa0324320433380720c5e0ff8d1e85bf320c040803903fe01bc0e3802d05be1c4c45d991f33ce56bc39b9553159e0e6cc9586a70862215c55e408189ee320c0e384fd1a4a2104037890d09ee00b4b2c803903fe0b7c38988bb323e1254cf395af354a554c0408733044a12dc1cc83c7289a286433b91af23f6482437c9a6d0b225aac1a842dfb31600e20e4c4a108e611dc60a41118a4210bc84c88372cd60adcd2c4081807207fc03781c7005a13f42578d25078e048c1cc8d51219100e6016806f00721d54a67876d01021a743be8847291659641d8810596fe329c64798e319450206016803928361b9427f806f120214243aa877d097e522c28283b1038e34cc0738c27291633941e383991d562c946ad80c9209900e601c808117f600b4cf3869d2c0a071c389806f092a22ecc8f873712d6203c9d2873327f66abcce180890a1e4c8c950885d0f021fe41dd822d1559020601c8bfb00de4fec04099cb0695020603793fb05be) (q (ReplayFast.packedGroup 6 0x14ccc728ff12fd61a64361412188d20e0402e9317168e04842ee87650d010e5e2a584ae8413304c63180ef06420e6c5bf802d04120ebc2ce854d1a3d082623c802d072e25d46d085a1340e5b141248caf005a1ccc3899861231625d4596891d00da46447e88209014a464cab1971919610c3623c802d0b420c3412496c487370c84077993d18c62dfc0168d1f0a8616844ba8397995e30ec30d8cb0864303bc187d3fb1a3d0c368cb86572e1e60a2077c30f01de190c0ebc02d0f3d03be187802d13221684077853f130d03be187802d1322169c1d785a1341a03bc0eb85712d8a66cc2e28aaf006a35c450c8caf19622cb447d8c630642328a0ebc0ef061e681c399802d1322169c1d7871b30c24ef465386ab341a1d2439b978d028a4feca3f978b2aa6203c9d287f9289a2864802969f195e2fec3b08d510f72075c6d48c2d185e30d4cb28c3683af42e448e90b281df00b418789910b4e0ebc2d09a0d340e5e34bd68caf17f61ccc38d9861165a1ce439b802d072e0f9c25b81d7073630ec0ca8597005a03bc2298c63049242cc48e891b217242ec4d0830d32de4a6225bd9e10e3652d48028d8133122b2c5a084b704724a7cc22833688a700b40ca85970f720c24b9143e7b3c21c6c0ed954903c60654c9581b5003665bca4d4397872e313c6318c3b08da092407790b0872f0474bfb85970cc2076a187cc13195a0e5c016972d07ce114c1878ca708a6152cbd38caf0a2a05fc27cca8d19610c3e1cb802d2e5a3b4438a81b70d5e596418786b70b321512229d95b18e632bc5fd84af1da25e9c01a817f08a614d45468ca7108a06642cb85fc88a712bc6584397982632b422993fb1b42318c0d9871508f6656c2a695e1072e157c12484f888a7114c5fd44f98ad62e32229cc13195a318c27c802d075e16742a796090b4e25d428a81af08f61ad4360830f0a8a091c2298a35160a539465846c1994e32bc4018cb08d6b0f9c63944f987ce13e22fac02d0b3a169c4c4857089f331cc5968c3b0d6a318a1f3d93d2f5a0f9c357870f09f214fc0db9497176a515467095610bea065c32188450ea214ac2cb86b717f617f465a8b2f187a14f407787b08bfb32c45968c3b0a7a03bc86b8487189d165e09186991ae113e6bd684f917d25eb427c8cfd2f5a128427c83e70e1e1abcc9e9659061e61842a2859918c6334c23d968d1a0115163a8870f0a8a445c109c597042513e627c8c128a8b1c3c0cc837b0e964e34ab444f989f232b2187c751108a1c3ca5d87fd30da181418786c711464f9a27cc4f9327a0f9c25085450e1e1abcb2c98610b32318c3f18c3a8a8b1c3c357859d0b4e25d43a88cad2f5a318c1cb986108f62e346d8874511f617f4a2d97c90d2a048c215879487cf15143b98ed112fe5e9c1f394a88a8b5eb43608cfd0d82329cbd6993d0a8a190c25087c11a011516360993d09f216742a285152f5a33146538d010f7a200c66b46c1995a5eb4653993d09f21c8c32184a10c171b043058caf1007200c64c4723994e5eb42ce85150a8a1c5460983970d82200c3918b8c8d831b0465b480388f6318a3f1c47b049214dc8c646c18d8211ec63447c199a61ef6631847b0a72326467f453b8a7618fa3dcd0d9217a09bc85647b1a1ae42d413790a68f2b35446098397218a42fc85790cb08f60d4c6164779915e21dc9d094f08eef615421a470d97ba2f7c5ec80710fba401a35ad93301de28da32fc8fd0ef118066578b7f0eee3684b04801d194e1d3443b88fd0d6a5e8c57185a9277e248c41086012fd6197c6588c992ba61c34bd989ac8c03007465392a70e7232c464c86012c1a1c323bbc01d194e2624b0296012fd632bc43b8c631936323c3bb88e28ef3138c47047779aca2b8a3a5c239002200b43848751178616f23a2cc41049231a2391cc991b611c3629a852f17dd1c2e63a8c77193231e237dc91d201d1b6e65b8c6718a64f645c146d196622c5c5978b23287a2c7a285c0430a1506360c694d08d8332d46208c0118d264cc5188ae10d691afe2a289890b451ad6b048da111bd116e327845a8cfb2c5c5908b1d16662ca46a890de8cf32874166467798a6314464c8c548cdb355460c4665a862548232bc26304c2269c3ea91c500c24a92300cb7f195e30ec3008c628c835f244fd463f969214f459b463b915e54ea317c8af11f625dc43b97f311bd187e0d7853b27fa50da30dcad50a7228e4aa7460b8a7a14ec616460195aa14e451a8b0529e117f69e288b7160a2a9c51a9463187a513c61945bd8b7a064a2fac1b7118e2d1c3ca45d1ab9e2e6a2e5d86b1b8d0b361978339059a20ea2e4d361259a06340f045b390e610e22d6c26b08f60924d1f9196831b005c0c64075805a01d22d2c02d309d0afe1db8541057d165eb4f8e1303b516462d986be8a230b7407343218642284428844f594a60ce21d8c1b327a20ec427a458f83662e5410845898a9a23da2bfc00f002e106a2b5c599232d15863c097768abf5c6c55a98608a575a7c98680412cbd14863c387a109dd144e242806d1f61144645b853912b5143e8e295c88a1b00b4a49450ba5c6333a284c73927fd13fe2ae84fe8a0b41fc46b909c8a07495491544ffa7de2bf4cf8432d82520cb2040c68d010113f60ff8eba8107122404140638532018a27bc0b51c8108f601e823c89df) (ReplayFast.packedGroup 6 0x24840ed4173989e516c4c8802d01de0ee42ce8515131225d40b9820582fe07e20b9d45b005a00fc4c888a50116273c653887f0e2a03bc1dc801706761674af08515010e26244ba957f03620fa429980df133207e40a08e2507fe41d2045c401014e105200bc991131200fc01680ef0772022c10285f50b3a05cc42280b5045e0a9434c8a03002d0a96136813f068a64eca799a9684db1d4438486af005a088c71d878910ce60ac69f8b15066902d63a88709005a02d400885bc82e7167428a8ca702e619dc5b98c4308fa31420b9c1a1114a329c0b9887f24521a6c8864205811626444c48975007e00b407783b90e2a17d42ce8087336617140d9851502fe026c04881f90322211459f801a83f3329c1028cb0811726444c4803f005a03bc1dc808b03f25904a2d8c4f04da08c411780172ae61fd43e487cb0bf909b606390ff0801094e357802d271a1b2409f983d307605d416d86592eed07e607783b9132200fc04588a5194e26244ba81f5189e11246838b7e83eb313c0b9c4e318e5031ecaf87f5311a1582045c7531322262438a85f528b61da4a8d8087336617140d9809130de022c0c8801b03ea024c31187850f0e5e22049c7530bc61be4c3188cb10d62f42045c5ed2f5e069201fc0ef0772075c063803f01de08b41dc809301161c243a8874b30222f143e487cd04a60aa2045c0ef045a0ee40b9976901163424a8a834b30a505ce11683d52a1e471429a9515293a2d0cae4409381de08b41dc871101261d2ca2d80b58ea200b45f885d10325024e077822d005a0ee40309597250e02d4bb4995f0126027a05ac22d07aa1fc4924927305990186116802d07720184bb48093013e657c2a082c52c22419c03a409f8efe1e84255833280c308b401683b90d7e0f548e280592b921504b0889f1168501663f68711005a180c04984ab033e09b44e381730df100fe063802d01de0ee435f993d007e02d411781f9054a005e3578709002e43fcc31809f068a0164c2f82b100c2301204fc09f34d5005e38486af2c8a38ec00b81732a4a58d415841f981de031c01f80b5045e08c41dc802d0b3a516c152856b03f2131cae796452c8e0cd22b5d45b0e2200b435788450ea259045cd869908564a6419a90ff01c60064b2242a5914a05f676a8cac816b03bc1dc802d327a0aaccaf90ff0faa1f5c2fe81a10bb900fe07783b9005a169c4ba859d0a86145406386bf0fb602d400b817d007e55ccb228596807f516c50e945b0e2203bc3ed83b9005a169c4ba859d0a2a1afc01f8739098e1da419a86052c8e5e442b5417d818e02d41a280ef077200b4152817c89eb611c27a42a5805a516c3f88678816b1f6c07783b9005a169c4ba86bf0b3a150cc9e8515018e02d411782a5267e00fcd3595730f921f2c2cb85fdac8a38ec0b992a48b2f329c2248dc517ae1de2224c449196900fe0778231005a0ee435f85a728b61fb494b803f114a09b464087510c82135201fd45b01de1f6c1dc802d0b4e25d42ce85150ad61abc3a88641007d15ae6538cad08921bfc3bc40b5805a572405a951502fb55cc2ee40b5ae5200b4a2d809324fe1fb427a82cd33d2204cc1580e3016a41cc94c40c7805a03bc1dc8715327a021c0be80c687c731445468dca807f2114016803e82fb08b41f198d92b92026c00d82cb06620cbc06f9847308a657a063c0ef0e2a021c01683b9327a15ac06390ff114a657c118822f190205f2043c087349905f699f9299059605f2063c0ef077215ac01686bf2f5a64f42ce85a70bfa08c411780c71962189c0da81b100360b2c31e81db034a109406f85968c7b03bc01683b90d7e5eb4c9e856b0b3a17f4118822f0b4e031c65886270dea18fc0ec8e3b194e2fec6568c4f18c61bfc7504627877200b42d389750b3a145438a86bf2afe078c0bf986f010e189c102c471151a22dc63240c792ea1454016945b2fea026ccdb99e3294258846568bfb267e06a4378868b0ec616a4b048d510856204419a80c7196253bc5818b0914f2279410287250e5a18f464d463f877200b42d389750b3a145435f86f70dde22b4a5a954933c605fc04384710c4f329c42287512f2210940c880df1a3619145f5447188e253bc5468b0318a232443f3887f349111c63a68c6918aa32d4238887f2a7117f601682ab32be0acc3ea87d703b217722b5c02d01de0ee42d3859d0ad643fc452983d2ae609b43d292970ea21e2ca2d97c9336e62ec434842b137915ae01683b90d7e5eb4c9e87150ad608bc15281db03c606d40d8801b034a0b2c422803faf2200fc3f085979a360cd22b5c7150ad600b41dc8597036a5724b4785dd882a313a2cbc715005a0ee4abf99e303c600d404381d90f96178cc46951b09e915ae37b86ef2cae678c3c1987c8a7714ec59a85390c7d14de5aa8b3d0a6e2d322a2d70301dd14d621b8177086914ce3688b20896f03bc1dc8ce088a7003c5b843e783320f6a1cdcdd31fdd0e0e36f98a087030e0413d8287234a0e0c89043819fb6403413783831f990c8645e8717320d08261378fcc824345cc91f8287201903be01682090242190c077859d0a92189a090c121041203bc01689750b42152468f412186420824077802d2e5a347c9d98549037e4f549eb85a12722084439f874302421ba43b49a07195a2cb45bf806d09221c1c6588c731876))) (q (ReplayFast.packedGroup 6 0x5fcaaa97eb0ef232c2038c40307ee102c1fa90e4802f005c9cf80172f5602940a6807112ea141c0e094210e2203bc2d082df19be1454af08be318ca04fc64841c1802e5eac6e280a5802e01c44ba85073096005cbd5807112ea141ca1086e50dd21bac38880ef0506665c0528b2d16fe0cb4bf584911fe506ee3aa8283299e1a9a0a6c07112ea06ec21d8017029a5eac6e2414d80e2005c4ba81bb0382071428380ef0876612c2488755299e1ff4052814d16590706038801712ea06eca1481c11386141c077984b2f561d54a6787fd236e029438641c1af562c4a0ddc071002e06ec1dc87552f5625d46278b2d18262dfcbcd94cf194e068405281830a2506ee038897532aa005a0d3c53b0a6d05e6a489642823f1c3c1094071802e4e7c65680170a0e069c0e081bb002e141c0bc8c630eaa263ca6780ef3096029408f847b1ff601c45ec41c18a9263720d3c179034e005c28381bb0eaa263ca67984b014a1ff43ff8775201906eebd5801682f3005c28381790376069c00b850716720704bd5898f01de1684c258b130a920c3463141c1834e2ce4d3280168377069c00b850732f24c4c4c18b3b01de5ffc59b85ad1669069e00b81ff032f5eac68f4179875e263c2d341758e0e1224a294173890e48f20a6c06d1fe608543ff411f838a047c077413f84d611e40398249014a3fc47e8931134865c6c1aa411f84d611e4036846081df190c2d340c7a32e3f6c1439120816b536c64c405993d248f202ac055090e11b4671405599b211ec66e404d845a00b429080c732be0f5402c850e807f00b42d34017802e32ba01cc6db18ed005e01f965901de00e411683b9002e00fc38486af13221d2c05a889f00aa14fc2a3811f108a516c0269541037661f202ac02d2e0500e601f965901de0ee400b8227005a5cb44c88989007e1d4438486af002e00b407783b9007201540bc814d027e05cc0ba8231045e06ec0cb927317360cd40e082da832f516ca8d952530fa065a0a6c84504461e1c461814d045e069c136869930bd069ebb287510e121abc9c6951b0b7609640cbc45d056105e6016854482e71d4438480b504a6549456e82b2829b38ec3a88709016a094c12c985680ab00e44c88989007e1c2400b802d01de0ee476897a7036e021c0cb8191034e1674422801b009a08c414b805526c238842334055908a1d4438486af005a5e44212864f0c8a546c06b833501821d1c40d87871186178c0ec404d931200fc3a886af005a03bc1dc80b501ae116c19795d92f2213246a0403f81de0ee401f94fb002e0134016972c809b26440268054826f08b41dc84370a6a4924255949d060e4aacc29405581de00fc1168039002e00b41dc859d00aa60dc513834b30424714a2d951530ad015621b84350956116422b8455006a53aa026c03f01de08b401c80170772013402a82aa809b00b42ce81b70e2a264422f8455086a60dc5139821009a301202ac02d01de0ee42ce8515002e5e9c0bf81a7007e063c38a808731b226244c88975045a00e465384f501be614c4108055151a32b202ac843196900fe01680ef0772169c00b802d01de0ee42ce85150a92347c4c888a5131225d4653802d1da25e9c0db81a7012205fc0d283e302ee21fc200829708ce22b465894ef151a2c0c64887e7349100e625b8017802e00e407783b929f500e601f801701de08b401c811f0e121abc1dc89910e9602d444f8137108a516c0dc981130fa0154a8a41378d5e08b421884d9271a05e4c3e9810823f1c2401683e6807303bc00b83b9007253ea049c22d09560c1c01a8b5e807303bc00b822d007e00b41dc89910a42024c2ce854d018e657ca2d83d508a600e2049c017007e024a05dcb81170a02ec546411398ae31d423e870a81772db45bb852d16e9024e04980ef045a2644290802d077217d42ce8075238a492405d95152562615c1b88307095502ee07783b9132200b42ce807528b600e4939861906e212c203ac22d00ea0f54c3c4093932203bc116802d07721c54c6c83db0bea021c0c780390036037c16384b0807303bc11683b907ca60acc1084ee802f00b407783b90b4e00fc07783b912ea26244c88017067602ec01c87510e121abc19d802d01de0ee42ce88452bc214cc04980b5045e044c09f993b01c62e6c19a83770e425494303864109925e42089c0b50ea21c2401682231c765d94c15983b2d861f8458a81128127211438486af28b6546c09b813f068a54540e18175023e024c39090ff0ca25e4209bc7510e1200b41118e3b2eca5a9cc31864f0ca20964089c33506e20ac201cc02d114a329c2ce95e1007211246e28bed16e6545c6214039994e371401c8b7e8177005c19d8991131200fc01680ef07721c542ce80872bc2044c3a88533017602d4118822f1a26064400d82c7026e05341f08425066a60ec58a414d8a6600b404d81f51af904de3a8802d01665a845cd833481771d443578715010e00b41dc945b2a36267c09b81910036037c1638623066a346c87f983b30c6178c3a381d901761c8209bc845005a0ee4abf97650362193c32898ed0ead044e62781731322229401680ef0772167428a8017131225d401f808b045e0a9410282a5005a2294653887f06761674af085152afe06c41f48533133207e40a68137243a1a9c08990dd07fe434a152c09b33c6) (q (ReplayFast.packedGroup 6 0x26a49e68aed275a521c65887db1312140a064c62b0192209c42080e7210d01ae43b8ca710e606b423e87070ae63b24bc8817f0b52086c0358845165a075434e86a30d4a27646518c9b2f9a323a035c1c5190613f45fd821b165a5ecc651802d0a2e11f44588441119a019c0358caf0db2308c6278ca70d5e1c24c6a94e90ea22114b2c8c9b142a323c4c9874f00e6304c10780f710e63b24bc8935f033656243bf878101fe25844ae93231a7e1e9c0af818c81ef522438e406b922a1d549538c8f00d632c44c0877d085a5964b00884710e6329cc548c9a80d7173c039806b035a1c1c9d695d52ba2574c07b8b05160e1e442f986ab0e4e1ab451a8a87110a19a425f8ad3109a4c3cb6f41f98a5e06b4458847d275a2c1451a8451079a575462795d310e605fc21c41f5a75a2c0ca1d852f002e309c27083cf03ea12b40f382b70a6107d627081168297265c0a541d99be237b42d58dee831b0cdc54a8c2682f7452c20b9230824b09bc8cd411f82be666a06fd83724920b5a06ec54f095d030665784e9189d024ecda809322ee0bbc898409385ce0c048eb407592021d640168981128e0bd4092959b296101863488c8e80331e1ca0c80c1003201d406e80df005a024c00c80c100c207640db870f0d5e2ed408f85530791047e48388c9304a178437c40df8126006406083cb00c103760c683ee81af320c62784db18e501d646481b70e1e1abc03a409380320304464878703b206dc387941901ba035cab080932ad1037600c80c10e1e2324a7b40d7b3a255a200cc8c90f0e06dca0c825b0572119c00c99d128a90066030801905423b4200cc1d90efe1c3c35781b7174a030406b806101ba232495285e10fa200b41d6825b08ce0ae43c38785283232e406f986707de66cc00c856d05b624044c0862081bf23240db825b08ce0ae45da84c301be0cda06ec70f01ba20e43539a7c81af23240db825b08ce1e1c387941901ae4f24c3393a281af03041e3806081831c3cbe897ab28aa1d647ec819101ae5ac40ec877f01ba00b4a0c8759023e23240db870f0d5e171cb6c892d01821be419b85e12fd103763ac89351072171cb6c40d780c223243c381b728320f0c12e846719f6154cc334061836e1c3c357938b00c206dc4648787283211a423384b530ce5152030c8c90f0e1e140ec81b70e1e5064357806108c64e2c23484670bb257bc37c83290bc2035c26182d881af1c3c3ac86af1bd226cc21796d90d9624cc0c8941280c323243c381b70e1e50643ac86af03ea018494186cd30ce01d69c5846680c30764357870f036e176446486f90bc24e2caf781f50f0a50643ac807506720cc405b801b176a0644b4b872b01ba06dc38784672b42018203ac6af0e1e06dc2ec88c90df217849c595ef174a1e1ca0c8759023e119c158809503f201d406b819130ce037c4838b1481af06dc357870f11921be42f085d903b21d64365872b0c96037c0bd8747125a2bda03ac6a701ae037c32880750d9507e638781b70d5e4e2c4648467057207d419a84c326c24e8a0fac1f9065607d449a965883f320e40ec81b70e1e1d6435781f906320814b6c85d9313d08160fc8839119207640db870f0eb21abc49992770bb21be439585e103225fa493941f9907207643ac832f03ea24cc06041f5907206dc38787590d5e1b34b6c85d90a15030638786af036e2e94b6488c90bb21be43a3872b0bc20304a2c41d98eb206dc67641c39862322429e8bf283830bbc84f417382e6405418290aa82e70c0417f9026829f40dc828828920b104fe63984e1189d04de2a385a4823315242d2411390e253e4177838a81df36bc3d18628817740fcba789b2814b1ea45b2409fa9b220aa049d2a908cd018608c85c8807300e4621848718c900e6236847b18a1005e01c8017131e5df2026cc6327b231ca01cc02d0126005c1de80612e02150c2a880a50b4e25d42a4804d0071024e049804d802e0ef403097010aa215342a180a503ae00742d38549009a25d428a809f1959024e00b801d194e0ef403081d70b4e25d4b8085150a92150c2a880930226197c6274093802e0ef403097010a86154405281d70126169a052d9b30b8a06cc38a94652f3a02545cb814f2d31024e4ba8b81014a2dca030c061002e0ef40eb4075802605dc6c74061802e0ef4bb18cad027e03bc00b83bd003a167428a806100ea151c04980bb045a04dcc1b97770696608492480dd2f0502ee6578017003a329c5bf80bb1832536c33640bb994e124464c8cb08127005c00e8ca72f4e05fc27c8cae80eb018400b83bd0b3a1454077801d194e5e3c09f8571013e095403a809302fe21cc05d811302e632dcae98c6682e7582454695d708fa31a205dc0bb1705027e00b801d194e304c04f8173022612443004173970a200c5c1409f802e00746538c130dfe659cb5897eb013e32dc633830314a1027eb04874d10ee200c6a3957a80c3005c1de859d003a329c077978f027e150429f814d182608b451f808f00c2027ccaf8835311a1dda0a6c60b17f504fe077801713125e3a077c017077a169c627898912ea32b4052c017003a329c43d86ff077a167428a88a5014a06842248cc1115e514c54694ef0e9a5e4a052c017003a329c43d83bd0b3a14544529967195e0294c6f97eb0ffa05cc60940a5ac12005ccb386ff08e2) (ReplayFast.packedGroup 6 0x9f48bd40e9a3ca03a49004131826209d4707827905f648e2098c13123420a3c8c8413185f60b948be4101802e269201cc0170072052a014ca8904d6005c613857302ba35c40a589af06f2040414782752096467c85b91a10052468a080c10104fa460c8c38305208d040690091ef060a41a2074c27d230d035600b826b006a1efc964808d04821ecc367802d0b4e262406a871528ca329c3d480c315120a6ca10814d1959035601a826b002e1efc046824125921ecc367802d0b3a145429f854b194e261c38a94212f4e05fc65784f91959030e01a826b002e1efc04682410efe030c2dc8ed11b81030e016803504d6005c3df808d048216743bf854704ce01d638a8b5c806b00b42ce826b002e309c03a822d207e02dccd487810f0a00d43fb911706e2098c29f8042806b02dc135871b16ba030c88b87f90c52512c54281db006a4e0a061c37104c901d600b807501775ac44204075805a16742d3893500ea15042a380bb0116313a05dc02d0b3a01d42a385410b4e24e449a892f042609ac00b8c27011a14d421a84ef020263e43c395ff2976676c88b8de92e4e05a203ac02d0b4e24e449a892f0426167400b8075189e023421a8ac3005a16741358017184e37a4af9944b0ffa445c22a970f01d101d62d389350b3a005c61383f308021054a6b99d11bd257fc06a8cf28087005c05d8c268073059ccd440358dea1baca5e400f801e10541f9840124ea005c01a8c1b122500d620a83f3080249d4007898f002e244a007c41500ea00ec1f9808b080245d40c684cb007221bc3aa8753001e005c692400f882a0fcc045840100ea00ec0c684cb007221bc3a881a103661d4c3aa84c322ea00d4008800f24ea1e243c186f70dd6010cc9586650186309c12e824d19e1030e1f984150342666c20092750f12022c3c1818d098619943c3819d06720b14afd80c302c604c418a83bb0ff20a42098c1c31b92069a061c3f30116063416284150342100493a87890f06130c332878701860abcc3a87f5038619543438dc90cf9030e631846d1825010e20a83f30116100403a803b031a132c01c886f0ea206840d992750f0e003c0ce84c3006a004448787830dee1bd437589750ec6096406189732b5e0ae43fa8339058a0abc1e48043036a11b463140c387e6022c200841500ea00ec0c684cb007221bc3a9875522ea34941f9808b0802105403a803b031a132c01c886f0eaa264c1f9808b082a01d401d818d058a1bd43758401099600e4437876304b21d440d081b30ea649d43c3800f033a130c8ba803500221e0c37b88f30ff21954c3a85df0d02070c5b081310185058e0bd921e8087128c6ab403987e6022c20a80750076063401c8c27058a005c39a80430dd64f9c20084c3006a00440079275121e1e2437b81a103661da4afd86d302c60b1c0e1c17b0af2070a0b1c9730ce6217a01cc3f301161cd4941841500ea010c20092750f0e003c01d819d22ea00d400887890f060b740c6903f26ae207439a86eb0ed21b4c69282d70d3e5e341d987f90072081c91b816285af0b1c27684e7190d00e681f82dd07e60f2cd0387f72c42081c01c8162833b063413482c506ba285a03ac3f3082a10040bb807503390ae615c8c26859b0c04182903c85730634b45903e85230a440dac2d72d0904c6098841122b504c6204840d22d504b64ea846d08fe12145de40c3a0ee48841cd91490262435203ac0752f220fcc20a840102ee06d43ef801a80eb0fcc20a840102ee06d400d808b24ea243c15c807526961bc43a395f30186063203ac41507e610040459275121e0ae437886492be21b14c15841503660fcc045840124ea243c3c386f70dd60b3403a812c85af0e6c02c8417223209fc7e042cd802e376215cc4c5267e06d4688412d87e6022c20a840102ee49d448787590dd66a0c02182b92d1e4a0c378963f2be606d499f801b0e8e1924061958909a615bc95395ff065e0eb4641856f039204b459642c79b922cb215cc41507e6100493a898b05e905ee0bd840d081245a2159c71b11e50ac678e93191d590aae0af815b0c260aac18e92c8855705440af815b1d9a453c85187110c2e532c15589a706ca0da4d0e914b22aa080c3338cf485572d1430b4209863a0a54ba540c7818e0aac13d820885573fec1389158854b36bc41e880d157509b62cc8595002e309c13682a505ce350a152d16305da411212ec25d22c64114182917684bb0974711925a84bb0c0412e426d8b3216541c78017184e417c89882ff33f1097617f909a8397072c81641cd839a07447c9425b96de2cb212cc03531cd095645d88bf0ad1094e4bd84db09065254bd4407180e2103a117c4e91ce508b619889b3184d089e3bf9648844700b42ae93c681d309844df8dc100ba03a44d981698ca605a20f6c907327d005600b83bf2aaa025400a81ed2b9209a43bf9908842726342d3420585fe44b200ac0150afd07b6158990b0551075627784cf24ba090207bc75301ee681c65640f78e122f0c59681d501ee2dfa0eac7090ea60c4c53794972a36516c6588bfb18c6328c64781ed13c103de5968413196208545fd951b28b616246518c8f07a630ea035c1c500d6574c1878cb080d732bc0d6847d0e0e07144398877194e00b40358c83002e309c272801d1d922cb40bf80c919361b246b481d513a6))))) (q (q (q (ReplayFast.packedGroup 6 0x329c2d3898f0a2a00346568caf016a2dfa006c00f077e0054016859d001a00a40378095003100a6c6f800e801b5eac00783bf005a167428a955502fe02542a3854f0e2a63a4b58801d03ae0034aa88ca7035232b427c8deb192632943718c9e802b5eac01482bf001e02540f281b10e36021ca519549077e555400b8015011e57240168235267e006c2138d9b12220c5c16884d48053003c04a81432aaa05fc1df81c5002e00b438a98e92d62007403798df0b4e167426680872aa2329c4ba8015011e57240d481b1267e109c00d8a4b0d3a1d8c21584d511f2349465696092a6a0e1464986e31949003e0078c12803317142b8400f802e309c1358029076e00b400c800f0e36528c5ae81e32a92076c13081b100b2377c01d804f0072088403a948f189d01d600b8c271bbe0bfc17380db01d204849f488131f320a1c8284039809e005c6138019001e1c6c5ae81db00520edca51826b04c2078c0d8954900b200b46ef803b00ea036c01c82ed0176204ca8193e9056502ee7dd911504f6449a03ac04f002e309c00c800f0e362d740ed8029076e528c135826103c606c4aa48059005a377c01d8143131a221ca47875b24ea313c0fd80db209e00e41fa82ed224d013e00b8c270032003c38d8b5d03b600a41db94a304d609840f181b12a9201640168ddf00765eac420403b811a01d401d804f060a454c88f827b1f910236180808d1fea09bc7eb408d850e09c48c8407580ea023413d9153059a0bbc70d9126811b447c18282ef0072386c88a40759f920c1417780391c363eea02cc5db28e9013e01c83011f4a0a1c83d40399f2a40d413d903c801f5eac00780170175003e01c800f12ea00b4014826b002e309c18a999b0ffa057c01a82068073156c01c801704d64b240078975003200b401483b7184e09043c087af0f665dfc7688dc1023e25d44a1804f00b201d4046923920f20c14911408da56609fc7fa4075a31e4acc8c8404f809e0a4c13d80c2809f00d40634039805209ac00b99d30f520234120400f803200b401483b704d6005c007808d0d8e076c0c780390ffa0ea438c944b336e1bc437a80fb2ea601d402799d91f8609bc7e9404f84d661c400b8c2701de0a1c13d9035060a0bb488f804f222903be1359871002e309c07782ff060a0bb47e4804f1f7503be7ca826f1f2d01d61358017184e0e6c16680ef00ea3e7207dc15f01b65f72077c26b002e309c1668075207a09c48244075b0e2005c61382ff05da454c893804fafce21849f44039805200e42cc800f003200b41db826b002e309c03a804f01de03ec13f828b1b9e452c76691190b1e040481e82cd05da60cc721912682030544155967f214503ee7e08fef05ce0bfc1808fdd1f3a576cc1940ef809e01d401480390b32003c00c802d04d6005c613844f05260a2413e8e511f863ee42c780ef1f92390c7dd82ed1f2a05440af8fa7294259fa077c02d00323f0c01483b704d6005c613830505de3e547dd974f0ee636ea027c075003209ac00b92c9009d01d6007808d003200b401483b704d6005c61380752d0e09043c087af0186031c13d923924460c1417790791af246f2063d0091ffa0c141778fa31af23f7a061d19b23420c14177904b1af245fa03ac029076e09ac061807504c1030e00c8ed080ab01548b682e7239d015618082ef225900e6007808d003200b401483b704d6005c613803904821dfc3d787a900aa495c937923f05de0e0497991d280ab005c1358029076e003c00c80392592023412087a9009f5dfc01a400f809e0064016826b002e309c3df80551b9e08840079223050e3ff2007c01704d61efc00785ca809f01540278019018600d4007c01903b600b4b03977f2942512c3508817001e313a061c26b002e4b245e694712f0200d202ac26b31d21ff2027c019005a00a41db826b002e309c0278055018622648b940c3843e0c04840926f102635e202ac01900520edc1358017184e1efc02a82e70602030c14398332bb646f2061d0092bb63f7a02ac0290b3200640ed803b01fe005c13587bf2a9205448a891652152080c02a81b72ac211943878cf2809f09ac00b8c270f7e081c09082ed05fe44b47e38ed722a2390c13d911c803300a40aa809702c2056c01683b7002e04a406180c7009e0064b588841131a00d2074c28904e64122055c0ab051227ba055d11b04fa452200ccd750b320064080404f818e030c04b826b002e1ff44c680ee803335d413581c5002e309c2b98121003203a417f9165223a42a41ab804f040602ac07d821d13ce271200cc017184e5c3cb888daf0eb6006465f93cf01aa38fa090c26b210a410483c8e8105ce09bc0a78e4320950406135801710820e944c6893927025c4407480d5208241e4137904a81d3488c092915c81ab005c61382ed05fe44b476b81fa818f00a4061859902aa025c0b0815b005a0edc1358017184e1c5414d9421095e5ac400e87692f861ff4a828735018e081c8b7885b0d0a3494935909121c249943198c0c818f025c14d80348187290c014403984d6031c1d4812100720a241458ffa807351dc8ac403584d65fac656402984d6005c613802d0b4e167401a92c90f7e023412087810f5e1ea40618a89012e03540148039020204c4074814d235a0bbc8f7414d802e309c0a682ef230609f425c414da34e) (q (ReplayFast.packedGroup 6 0x2114a2d951b0d96019c3458c8f194616a42e04081801e32c402f8061195e005c61380810ee65e9ca4b8c73130e05fc65384e5061632b2040c00f1a3d01be64d884101ce108a030cbfb195e2cb400b8c27005a313c27680c9193601846318d1f0ea6313c47d8715340e516ca8d8cad191e328c457887901e231344a98c13109a04dc61d40618ea62fecd03945b195a323c3818ea080bf003cbd5805f001e32c40308c4f2f562dfc00b8c2718e604fc9ec8c631a3e263c00b802d0a921ed49eb969d2c3a693c28492cd06850186bd58b7f0eaa263c596801731de224c6538cad0e020184639821517f60b7ca678c631ad24eb40d681f908fa5442030d7ab00bf699468f40519322313c0258975131626146578c8319620304028805f18c66a446538219312a2cb202fcc8319621c6c0db97bb28066254a258c9b194e02c46474051990603046588caf005a313c651805f18c6014461d869504322134596922731be11fc6094051990632c4028983f1935014645f81b7194623ec6418529189e1c6c3b0874f0c3a018465386ab10fe4e649d88af315f61b8436b86dd116a22cc9e68a9d2aee2a4c9b5895703d607a463986bd02fe061442485530b620784551846901ea019c123805080c306dc45f83a10ea21abc641871b04324f4ca518845165a06440b080952036304c29587fa80bf23ec2949441035e6a44235872f18e6329c10c8b03160a2c1c5858845165a4efc51a8a8714be1a9435199410b26323c64d8247071e21445ce946d124e03b461d8847174e3492025c04b12ea320c5fd8017184e5eb4639898f27f626441be8caf196232b463188fb09ca4eb40fa8b03189e4efc53781028097012c6588bfb130232bc0308985195a519c639806f00be318c4588477184606aa037c56532b501862cd80611826313c4c08caf28ce31cc36c8c6329be017a030c9810182001c62789750e2a01845968caf03660e7c4c28cad10f200b4a338c730db2318c62285632a52017ca5f8ced04220dbc6684061995e06cc5509a5f28ce318c61d8ab718e600b426f8061189e1b6423583cf195a6894609844d088d018661d8c630366680ca568373195a304c3fe97eb0abe09248cd404b97f6011c596857312ea1c54b5897b31936328c0258c3b0ab268745248c7318c6079c0f988ff275a090c581899b194e066406b8117189d012e0238b2d2f66328cb588c9b12ea012c3aa898b254e32b41128c8e8097011c59681b3129a15cc4c98caf344a680c1d88c13189e0c8c6314047929a15cc4ba812900de264c38a8caf005a23ec004804718260f2402980c10096313a029cc3b0a4e04a40d9894d0ae64f6ccf081e332b6065402980a1038e516cb298c9b19461a3c66d86dd0c11014e0d980532f3e082ca76825531f9011e65780091876149c47d81b3129a29dc0f28087191e024402399e1038e594c65180613391011e0d981df02fe07940488a77191e021c61d802d0ae632bc0608c4f30de2a3c65380cd108a064463199372c6a57142358cbd13da462a004c02d036625342b98559344231cc6a48c6309be553c5858a5f008e304c05a81df189e029c004406f92ea262c65687550e2a1da4345806f18e61474bd48b05154e29cc040808f0d2e1a7c6518c8f28d61c0c2e78c13016a313c241936f04a65694653814710e6339a05ac1b3161e077c043818f021e5012047ccad010201bc63997a91616297c5838a87160a28d4581851d11fe1d5438a8769115e04a40d9875f1936023c65186a70c3a52ac609839f091a094c2c98c4f283268846538c632bd6079c253820b08a203b41c1408faf522c1455387150ed206ccbe4811b191e082cbdf870303ce318cbec88e5189e19acbf5408180de31ccbd48b0514e614743aa87150ed222bc0948573073230ec1298c4f2832329c03a8c9b0cd6336c6098ca30bf65f2464740758d2e1a7c65183d3191d01be3aa87150ed222bc09489072f3e4ecc9ca855918c6145461d847700de328c66d895919362c1c34f8a870cde323a037c57307321c543b4951b2f9219d464d8c8f0d5e329c665945d0b56313c78e866b0791013e0ad946e80772f3c2728be680731f343cd4035806a00e417c82fb211e426435d903280730444182902a802738cc6c24011805a005c4c787552842681c141965d0b42169c37286e70dd21bacccb80390a9a15041b683650fb200444a18947120a223a008d65d0f5e0904a488011002625140fe9301111d00e63aa802d002e263c1e2800f107e582c3be92d5303d00d68f68e2505fa442c92786bb24b100a65d784e51771006640c878a801f003c1df83b7002e32c401480390076006434e97b3341a0a0c3fe80351b423494420926f0b3249845fd853d1875006601d8039005232c400783bf076e0074653802d002e309c037939f0506263c3fe803502be30ec0278cad191e326c00c8ca2809f425492b8305009d01be00783b7007600a4658801d194e005c6928c3b009f323c64d8ca3109a04ca01dc039005232c400783bf076e007400680172f1a20fc3fe803500761a5461d8cad16fe328c248884d247500ee455885b2682009201cc00f077e304a014ccb1001e0efc00e8ca7001a005cb0292a728b6263c4c887491a4a304c5bf8cad092232b43178cae8033213404040159c7a1f74715400f83ae32c4016859d003a) (ReplayFast.packedGroup 6 0x36e20cdc2dd06c5066616e973c832f0b74ba5419585ba13da0c9c2dd0479064616e93f2831f2b1c613418585ba0e920c0c2dd0f8905ee16e92c482f30b743f7417585ba5d3a0b4c2dd349d059e16e940e82cb0b74d14416385ba4b520abc2dd26f1053e16e9542829b0b748b7414785ba0ed209fc2dd07d504de16e99d282630b74b36412585ba569a090c2dd22bd047ecde8c2682370b74c9f411985ba654a08bc2dd1039044616e9826821f0b74aff4105afd2309a081c2dd2e7d040616e974c81f7097c61340f785ba5d4207ac2dd2cd103c616e966681df0b7493c40ed85ba366a074c2dd2a15039e16e935681b70b7495e40d985ba38b206bc82f184d034e1958c26819b0c7c61340c98472309a063c31b184d030e1938c2681830c4461340bb863a309a05ac309184d02c61648c26814f0b7411f40a185ba090204fc2dd0789025e16e82d2812b0b7442040918462309a047c23b184d021e1978c2681070b7441e40818776309a037c0d3184d01ae06c8c2680c30b2c61340478436011c5bf40539d4a1d4c023c21900963f62004c05f009a00246578c83043201ac752400980be329c026806f1962245417b808100c22fec64d821b16fe06cc0238fd90c6e1ccc28a8009189e0304bea887f045e02c465693b118c6323c4568c5f2919002602386370a2a666c38a866b18260024656848d1931002638a88fb0012014a040c04d0432018203ac179184d013602f804d00df32c40378caf12f2320a037d39f195a25ec641405199de064c613404d809a2cb4028806119622cb45bf939f195e23ec0379aa91936085c5fd97b32766531c651869518c630ec29184750c362e744268c13191e1a9404c8cc71e923fdc2e681d31d1d01be389806f2806326a037cb7f18e601bc953851d273e32bc47d87130e661ce43a88ca7042e2fecbd98ca30c3a01d463188bf037e687437c820b18761734076884d0ce101d630e87010d561d3c26f88fb0ebe1cbc9e18e8f160621f443a85d30baa1f9c9df95eb124e07bc0f88823154606042c8406f991e1c149cf8caf09be147447d802d042e2fecbd98ca3173a173c61d9a1d18c611d479d8e8e80c3017c641405180be320c9cf8caf1962018462780512cb2130428d4061a73e32bcb588c9b0e9e23ec389802d17466784d018ca716ba2fec355852900c205fc0ca989d0036323cd2085ab0dfa57a45458a91276a4f3453a8af90e5e25545168c63115a1b7461394a331be034c20e806718e617dc26f95770c5a420a030da0317f61d3c9e9955503b6318c60980970e5e11cc6478b030c3e16ac37e87e7079a16cc35e404d965a018402f8cad02ca013464183f30eaa4a9c48a802d19622fec647806b115e5ecc5bf8ca30b9e01bc35587290e4e1ab465398d5108a2274c598c9b0d165e44212819b179654ccac4878d1876212c4249283343a2a946398c6315a62214ae9406f991e5ecc65185cf0e0601bc61d94c7343a107c639406f991e5ecc65185cf091e1c0c457875f0a4e2f2c36a895919365fac5828b0b31c22a6452f8c27035a0e44631859327661374639404d80be32b40b28755254e313c641848319622fec64788af2f66328c0358b7f00de329cc6a8c9b179630eca639a1d009901bebd98ca3115e1d7c43d8083030617a442681ad18766874631406b8096520a030c05f195e264c5968cad196201ac0b2806116fe666c5fd8637155e14540ab81dd151901ae45796052c020184641848f193627746474061acb2329a02fc05f00c25e340078061273e32bc5968017184e00b464d884104b6039c69280c909da246c6279099112e329c0358693191d01ae0308017184e003c9cf8caf005a2cb464d80c909da313c42080e704b6349448d909909ca31cc4ba832127be01ac5bf999b33c266dc802819535a20b4400d406b80c2005c613800f273e32bc0168b2d193603242768c4f09ca31cc4ba81c50876347a030c00f165a32c44ba802d195a3684030819734ca0a0c63980752bc21682030cda12f56003c68f800f002e039c613825b193636843aa8975005a6994bcd94cf037631cc6538c8f236e27d42d58c3b111a415a02fc00f002e309c6588b2d00be32bc03081ff00de01acbd6804b0c6e31ccccd9a510a2a5784272868b19360e4c082406f995e2cb400b806f184d01ae5bf8caf11f61d7c5968017184e00b4656806b189e13b4470863b10f205d40648ca715c22b8c28a8c9b0e121d4404f884515024efcb0e945b2a361a2c492963d191e328c38f95730bf2173c3378c13183e30ecad18c6280d732bc47d8b2d002e309c0478b0514f62be4a7880810a2a31cc2aa8c6300d633e45748c3b14ea53142d28ca318266014043408f915e32bc5968017184e00b45538a7300d6318c9d993d72d3a31cc0f384e5148e30ec08c811b0192304c6518087993651ac0474081995e005c61384e53016397c64d80f7194d01ae4578caf002e309c016847d00d61c7446f8c731d92329c2a181f72c32501cb0b819b0e121d445cc9567037a23dcae28c3b0a724152030ccb100be32bc47d800f17f601840408c63116e4f140d78b03160a1f9c9df8d1f195e2cb400b8c27010e32b4037c9912f1a01ba043ca73154e1d7c00b8c27010e329c355874d10ee540437f8a990d7a326c46e85e7011f516c64740878e2a1d441bd81990d8e))) (q (ReplayFast.packedGroup 6 0x87c35886af02ce08fc3f98003114e5a4401a8ca680eb64e445388eb0fd201d209bc1371d86102c7a64137881a106475841258d5e35fc24c40378d5e1acca5986ed0dca00dc30a81370546030e399873f002e1b9437686110e7a1cec3788a2f01366b24105836b0f85026e3528d32806f1cfc37686f10dca00dccac80ef0542183c00b81612fca60e41058d3281231bb437284f101225dc405d80ef0c29024610f86ed0dca024400b81af024a1ea430a80990a21024601e86ed0dca024430a99630f521fcc35786b1114e28bc0be4091abda087c2f2873d0d621abc37687330dca6564093860f02ba0394001851101860964135809101360a5c0f19939114e262c4a341e38e7a1abc37686ef0de21ccc372894904aa094c479824d0f2236b462781e32fb638a4773424d9ee63e243cc824c84b31bb437299590c1e057410f803d01c65f94b3e42538e7a1ccc4a486af1d5a3c647909a190562094a12ac73d0e66252439f86af1eaa3af47c18f6d03ce10642ba424d9f12093475142539e4a10646e1424d900a1cfc39995f914162b3441481ed03ce09e4714421f8d3e087a122ca2f1bea2dfa120ce871cfa39e473a8e711d0239b43ce88d7048908fe11f8e7b05c239d211fc2ed05c63c6210fc73b0dda1ccc372865b0cba1844307810301a5058e15188f4821f0104c3740d58dca1ccc1928766812f09b400b80972ffe017a04bc0970246035408780f91c12236c68740d58246058c46d80f901aa0bb411f4163843e0bb40b1423f85fe427a0bac233047e0bfc8ab817522f2236c8b8417591ae23548b94093805a024c0ba85a6847725a4c8040938126005a11cc239293a530421b86130b9508e61f9840126a6105210fc23920ed081e8048ffd05de3f7a102cc2d08f2300a009c0131c1a3ff47f7827d1fa507c679e9abf1eb5071e7a3827d1de5070637886ed0d6607c20ddd0c31b6a0c040e090c2830b00ccc018037031904861c58b7e821f0ba406a4093931e0252014c7af00820282007c017005a00a4049898f1312025400785110375024e0c2810f0052005c0908017005a03ac04981ee830b00a400b802d030a06ee1208d0c830b043c0bac05f0127005c04a809328a1025e1d3820505da025a0b1d12720a20bfc8dd410f802e00b4087801702ea144400b802d001e087c2d1854f008602543aa877d2c16058a0bac0171312048600785108053005c01481210a2204fe016800f1312169a090c029002e00b4087c0fd010e02540c2810f1026263c3c582f30f461eac8f340298052045e4c4805e81bf1abc3a8811a8053233400b802d0052581400783b7077e168425087fd00aa0254049c0930ef90156103817500a9035680c901505ce408204bc2e7208100a600b80290a2202543aa8185119a00b42d094cf284206ec049988d0dce025c344862513d61eacccc40978eaa005c016836b2d8e09b446d83a701aa4104173823a812702540a7836d0f5610b442d405580aa236c04940298052005c01685111bfe0632014c8cd002e00b404f824d0a22081c12e82a711aa071c08b80291fb2552439b8da1094203d44b54029802e071c04f802d0a22081c153825d1b3e005c0e388cd005a0484250994f05aa025c06f92490f021e2492c9175027e10c4a7c8028838f00b43aa81c6822f005c016824d0b42045ca0d8d20822f1b9408b87551a41045e08b97790235093600b802d049314440c6405580aa36da11fc23f212641e446a9094847f1414469907c840f081c11f4247846608f418282ed2fdd090e2888e7b1bea689a06fc8a501be0d22103c25d040e236c120c2cd20f60bfc8a9423f84ba081cb3988db102908f611e905105de41ea11ec23b05de424446d909a8477416446d905e84734144173903c8467140c92a922311a648a2118c0950a22689c5f290868237045c08d92cb012d0816102905882e705cc6de41c7838e251a117c9852aa5088e4868222844b0fcc1b0408b87e6022a00ac0151ab10886b4b822c80430fe401041938326005a10fc9f7001d087601e84bc810f37a4043421590d21e2a109c2790f75080e3e78d9483cb16ac0f240fda07e03f207ccbdb16ce2cec07c8b4a83fb0a1465241f39cc6112c0f983d081e703cc61841fb800607e60fc82e105de3c820fccf1905ca3d5a0fac581181505ee0a5817b045907ce1198bd283e3019400d41a1a4ee05ea0bbc02d082a10040d081772c8907be17581ef224e0c048df41ef85ce0bbc8a941ed9de63bdc48f8ee883cf1cf439d81e7059e3d52055c34d01561bec80940ab9236247c808408dad0e02ac0f6808d04fe0a4c88c41ed811a5a1c7e0827d1f71002e50089db07ae0f64005877b058107ae40380af05850176059805d003507a6725874683cf3dfc3a340198f8e00620cdc8db0be2126c55f87e481e303c40cd41e58d1a498a0f1c48309022e020f0d69f1c2607820efcb6916b216ac5ad41dda7ee1d1a0ebc1412d810756c828466826751b40998a83123235920e9ce1f12c60dd2029c02d0841011e3cc93508013017c641804d00121d44023400980a60022027c2dd009d071e16e81ec83870b740ea41b785ba13fa0dac2dd268106ce16e82a4835f0b7444c405985ba016206fc2dd01bd005e00b8c2683571434613416b85ba05aa070c2dd01c106a616e8e1c834f0b74bae419d85ba) (q (ReplayFast.packedGroup 6 0x252c00b80910de200bc9498001085200b41f9873f0e7a021409b98350006135478a8ead1e26395cbba84a5178e2e44239809d00410216378802f2526000410f8085016a00c478a8f1d1e4239d4bba98c8810b1cfc01a802d12960244378802f25260004214873d000613540618f151e265dd42528b76805f000401a8091085200b41f9873f0e7a02146ba8f151d5a3c7478c8f13005e04144a58031000613540574105806a02442148001010a35d4789802d1e321ecc10f873f0dda1bbc378819902060a5c77184673436053c79187d904564a64001823f094a0d4c09383891b21021600080910f6600b4042814d1e323c840fd8305026e39d2042c001006a024421483f3043e179400b894b010a000c05a81371e2a3ab478e8f131e4239d40138639080a303c63e8a69091627340c340858bca00d401680910f6600044a5808508520fcc39f873d056a135408298351e2a3ab478e81391e2502be25280ae820b1cf439f802d056a13541f985e5020a39dc73c8e6f1cfa04e6252802f015f005c05741058e7e00b439e82b509aa005c1f980ad020a3ae47b78f411e5a009c40284a5058231ac6048a050916092a082c73f005a1cf415a84d5002e0fcc01580991d7e3d1c79984a5015f31ac604848b08e6061c04ec00b139102660158639071a1012042cf511e323d5c05d9a750f3239ec001805d8c7202b46b94001806a0244214802d07e6179439f873d0d660e3c02e8099000613540008127013a07e44a58085015e18340828eb51ea23a5c7ab8f53005e1e64afc86312b1e2812082c035005a000c1c781f9002e10a410f8105094a3cb47998e931e5e3c9c31881390b022d6a082c035005a000c1c781f9002e1cf439f842909aa087c6f985811e823d0cc538f470c622d5a057c38f013a07e400b8127015e041475e8eb11d5e12940924105824e04140b68f2d1e623ccc7728793100a084a0b6c0170dda1bbc37886e5094a05b474e81252fb505b625280172bba2814511899d25d605b409282511dcd05b67a284451de104962c0828f1a5102be1c781f91d6a3d447aa8f291d2e3d5c017878f2bf220141098a051dd2272c24a81c5030d027609380d32cea0b8408182971d6a3d447aa8f291d2e3ba4017816d015e027412840018e7a1cfc01a8091085200b404c84d5000600041c7821f1cee39e4129814b094a16040498c6a8133017401a8001071e02443d9821f0dda1bbc09b8e7904a639bc04c8e83045600c4cc38199052e02ce0a787d8813339f401780350bca1ac437686e505f61e644a580990c1e39fc00c86311d0a16d4533971681330bec00b85810c1a3a041478c0a80bb00d4000838f043e1cfc39e873b0de21ccc949805d026e39e41298e6f03d20a342c081cf2d223a0c17d801712962e4a02ec05d005a091202ec73d0e7e00d40488429005a135400186f12526000439d873305c2252c02e8e771cf239bc0f484a5051a073c5c8405d806a000c17080c91296005c39e873f012210a401684d50d66034c04c80b300ba006c0248125049a3b9c7938277094a34b2126c28d03e904961708e591cce396c72984a5067a09d4222930681331b9437686110de24a4c00182e1002e1cfc37880748123049404c8091026e000c7928035005a3d6c170894b002e3b0c378824d1cd64a4c7a6828d039e16045c9424d824a02647b98091026e000c792802d1eb60b840698f890f323b0c01785e5024e3a8c1a095f9140a28049678a130b6a18c47be860d1f063d3414792fe824b024410f86ed0dca5dc405d861502b6144204cc091026e00b410f85e5024a0ac47568f1d269a00bc53689b5049a07ec2889675025204d4135809902a6395cb828e90849b00b478c873d0d5e1ccc06989491e42247c6544125812204dc001803d006a00b439e8733024a3d4417080d3129625247b78797123e4a045628a012bf23a6c359812700ba398412a8eec824b00b435781251afe329a09ac6b30dda1b94308860f02060212092c79d012204dc001803d006a00b439e873305c2034c4a581251292062435d891f100a093409a81271d1257e45058acd105104d63598e4f16d604d4744805d1d52095613b8d58849b1acc37686e5010a1a943084137843e571a092c091006a1abc3598017129604dc042812516d10416bf28494810b02140824137802e1cfc35786ed0de21b94308812516d2054c5178074824b354c1cf8e168123043c37286ed026e18543d48035043e17940928091043e00d437286ed026e18543d4824d05620a8c0168d7f04aa026c0614125849a0ac40168d7f1d0e095404d812503110956bb580cd05da000a126c38f049904de01a81371aea043c158824d849a00047434253805a361a126c2b1000202420f1c6af035e247c6bf8e2e826f1abc09b8ca6835f059c31c817d9ee6247c7a841679cf6247c74341378e7a1ccc01a802d129235fc0c485e50136049448f8cae824b3dcc743802b080a18e4000838d056202d4001409b821e35fc0c4809b060a3a1a087c6af194d026e6bf8189060a024673786bb1cf900d6016803532b21ac435786ef0dca02443d99939114e262c47a4091821e1abc6538037806e35fa03ac20b013500d603a802d006901d601686e50dda18543d486b10d5e1ccc03a810f145e049401bc137189d00d637286ed0c2a1ea408780370122) (ReplayFast.packedGroup 6 0x1041f985e50dca01e47ab80d3014623cc7aa828f03e1028e15a86ef0de2119c12b873f0e761acc0a487cd0146031414f810081973d6c35786ef0dca23cc07d8f5480f31bbc37884670882005c02086af0dca160403c8f371e66034c06588f31e6203ee1478d3681970ad437786f108ce095c39f873b0d6605243e68f350146201c062829f024d01e62c080170d5e1acc25281251bee37c40058a3b033e071424b88cd10ee3e0cb998f88809301d401a8021011e252c00b8001084e10cc016873f0e7a1abc03c800309aa01240698f571f123c847a38f330b02129422181251a2a37dc6e68f651efe1fa42229757348607b203cc075006a0084047894b002e00042138041005a00c47ab8f211e8e3ccc2c08079093a3bca03cc6b10d661bb437280fb2e8e5c3c30a404980ea00d4010894b002e00042138433005a087c39f873d0dda1bbc37886e5056a047c26a80cb00923cf473c8f151e823c9c056802b094a01dc0a489b91e965f6c1e0812f2df2282203bcf4d0d5e1bbc37288f30b0e3452024c21f006a000421984270042252c03a80cb005a0ad408f808f0bca1bb4372807700921854c22972680931cf439f82b509aa1ac40a487cd13725d1cb9597290f160cec02488010202160409384a500f1049e72c8e93051a3852080cf511cf639747ac8e97005602b414683c12e821dc203cc2bd140a26c40808e7b1cba360c14680788203005c2c08df280ef087c01a80010866109c010894b00ea032c15a811f005a0fcc2f28f251e3a3c647898e7510c600ac2528101029226e4b9597291e463a440248e57025607ac5028a2313620f6403c847900ed040601a802d00ea3c6400084271e2612942198f250042252c39e873f056a135400b86af0dde1b9447981c91a29032e01680170dde1b9406588f30202072409381351e31049e2f586af03ea34dc7ad41018dde1b94479873d0e7e0ad426a86af1e7a3c547a68f451e4e3b9c25282791a5634c443b8d2e81970ad408f8017029202cc30680cb1cf23c547a08f4d1e4e3b9c7a580ad0f3a218c4038fb314160f02065c02d019604d408081271ce104d639e873f005a0ad426a8f133436129462b41278e7a1cfc01682b509aa16040808ee51dda041677784a50c6637ba080c27503e9032e78c8f3d1cf63ba47ac827503ad02ce016810101663c6473d8ee91cba032c7ac41019cf23c547738e5b1e96032e05682772ded02ce00b80cb016639da065c73d0e7e00b415a84d5094a032c2c09a1b18ad032e6948dcd343611141468e5281673c4c72c8ee51e6a04f42c0857c80eb00d4010808f129600042138433008200b410f85e50e7e1cf437786f10e6602ec05a80cd000613544a480750166119c02e8f571e8e3ccc7418ef3094a11146e88d19000a09ec3068e6681671abc35986e50f9a5d5c1b496cf2e8e55840cf405d81663d4473d879900b902ce37786f108ce0274059891f01ca026473b80cb1ce103967968eed019712942228dd681673dcc04c8e86813b39e404c8f4080eb00d400084330e7a1ccc0168021019a252439f8427016a135400180bb1296087c2f280b3013a01d2059c6ed0dca183c30a8161006a0004010873f016a02ec4a5801700821cec3598057003603141b383c8813b1bbc37288f30052024404c8e871cee39e47408167094a235c70340918dde1bc423386e511e63dcc7a08f2d1dda3db448f802f888a235c6f340298dde1b944798f511eb63cf47aa8e7b1dd218e446b827d1a95008601a8001084e10cc37686e50052021430a8d7500521b943768035000210cc21380850c2a0a8437788f3005a087c0178021060a0bc47a88f5b1e7a3d54001863911ae4bcc6a5827d1dd1008601a80010866109c0148085004200b47ab807501864bcc00140858f52051a03ac03500023d1c2138f331de6111437786f108ce10cc37686e50c2a23cc03d8f7f0542071c691402f806a000401680290042109c37786f11cf639dc73c80c300064bcc2339ae51ce100a60108001005a00bc01480751cf63a0c17d8e74805f1bbc3728035000210cc01786ed0c2a00b4010823f0006010410f86b3046a610414b95c5048201d4059822a80eb01d40658f1880eb0be41828f20805f000402086af0d661bc43d480a133c6067a010c001008200b410f86ed0dca008401781fb01ca02dc09a815302ba070430a8299020100be10f86ed0dca5dc430a860f02ba1442010c0010dda1b940148021054635d430a4021800200a401a8427086600b435880211ea23d6c78c8f290f3a218c01781030292567c14c8e5d1eb2200477489ff053900be37686e5005d008637686e5004200be30a84bb0c1d00860008029006a109c016821f0e7e1cf437686ef0de21b94081940d02920a643089691043a000c26a838905c23c4c7918ee334363a4425283591b21000601a802d043e1cfc39e86ed0dde1bc437280910f6610a4000802f0c2a4a4c010808500ea04dcbb88197000613540fd8f151e260a643f980932eea12942338bcf17762f1a03ac08500420004016821f00ea39d411f830500065a4479040758e7e0084378802f25261b9437686110c2a1bbc151809d1abe0e8c03a40c385de0bb4741409d822e135a042c0210de200bc94986e50dda1844016821f0d4a090a010c035005e0004016894b0042030c78c4021806a)))) (q (q (ReplayFast.packedGroup 6 0x198c39f873d00ae00b4150802f0f66384c0cc9a7507e6000c26a80351cfa3d44013ceb91e5a3d0401380ae806b005c37786f108ce019431c803500ef01cc79e40358dde1bc42338073006a3c9a039cc0f18fa11cc62e40659cf239ec73781391ced015e39d87330d5e00044e780310cc61cfc39e8a2f00ae02d4063800309aa019473e8e791cf639bc73b81e9094a073c481406580621cec39986af0002273c3318057018e00bc39f873d016a13540018a2f0dde1bc4233806500e63ae473081cf1e8101ce05a8003002e1abc00089cf0c720264039894b054601d4114811480e7303c63e8c5d00e611cc72d40658e6628bc39d86af0002273c3318065189e252cc648f511e5a39847768f41094a09ec5c840759e82396c7a285f1013901963d98733145e1bbc37884670e761abc00089cf0cc61cf435883f33272229c4a388eb16f6019431c8f4080af00b402b406580ca11bc03b80751ced01de1fc84451d5101d63578001139e3cb472c8f310c7217c45ea40658d5e00044e7806500ea060c1fc8bc11e5901d63578001139e3ae475e8e4f0c7217c46f040658d5e00044e78e7d1cde060c5e04057945e1bbc37884670e7e1cf439d8733006600e4024844516ea37d41828e6f039e07a2024ce79060a3cf201ccf29060a39da019cee9060a39c2018c033017600f439f873d0d661bb4378802d09aa00c497980b70f02006c0a6815700c900ce05d97710d5e00044e7873d0dde1ccc3728049000600e401680ed129223cc02b82ef1e7a3d447aa8f5b11ae01d415b803300ee39742f88a611a8a0a547744077800200b479e97711eaa00cc37786e5017603b447982a103e100ce149827d1cba00cc77440758176012400182ef1e7a5dc47aa88d70d5e00044e78f511bf2381c2f889191cba3d74150815b022e357a02bc6ef0dca5dc4479873d0e662524024800301761abc799807b1eae3e242528e0709d6246c68a81171f1500e6024800301765dc401e86af0002273c02b8a2f00ea3dbc7a38ebf1e6606247bf8e6702ca17c40e78039094a2f2203ac0bb005a0bbc01c4057817661ec21c80ee809302ec01e92f3016e4d3c0b48781029a070201cd7710d5e00044e786ef0de23cf46bf8f511e523d543d9987b041228bc72e8df508ce3ba42f88445177d00c639f873d09aa13441af8d78805f1ccc39f86af0002273c39e873b0cc6252404d80b5000613540178031035e078c7ad8f37006b129463740318d5e3d5c7998189094a31c2017c6af0002273c6548e0318ee35fc2528f2c8043030c7ab82f11cf5002e74383051f11000600086af28b60112002ce871cee3a040178e708003179439f873d043e00d41f9802d000210cc2138021002e252c03a8031007201dc0028f1d1e323c4cd0c8c9f0c7239d4060800309aa12946fb8d3109e611cc0058a4c800b179410f803507e600b40008433084e00844a58075006200e403b8821011e1cfc3588733000a0124147828d04ea079c0f687cd0f1601e42dc805701625d5a03cc39d1cd5015e3e697290b720dfc12b4049806a00844a580171a72179410f803507e600b40008433084e00844a58075006200e42c68076800b179410f803507e600b40008433084e00844a58075006200e403b8017000a030400180490b1a34f2024c017051e0a342c68e1100ae01247968f311cb218c43068f2e80af3d440658e5d0c6218347a940058bca00142c08f511cf618e402b40059042384469e828f051a01e473e8f6d1cc2183400240798c6218e473f8e810c1a392a03bc0171e7a3c547a08f4d1e4e247c0248003018239e431c8e1100af35341cf80d08093005c39f873d056a129426a8df71a6213cc1ca999d149900c603a8021006a00042138433005a0fcc2f2873d0d621aa439989151292035c01880d30f6e000c0248f3d1e2a3d047a68e471e4e39e43ce8863094a02b401584f3149e293451192cf15ae2ac4500800b07ba16dc440880b10120aec0b781710d7222c4398833f067a51ea024c021006a0004219873d0e6600b44a4803100061ac406b87b7122a01d44a5842707e601247928f1d1e323c4c431879d094a13cc5278a4d14462ac400596f1100e1104d0d8f1b34863c8a024c73d0e7e00d40008427005a00842198733129200c426a800301a61ac406b80751296005c10f804900ae0a3c14682751ca63ba47388ee51dda3bc430685810209015e37786f108ce000c00b873300ae05243f480b303e61834a2b4057802e1bbc37288f30392302a024c73d006a0004016802108661ccc4a480d30d62035c48a894b00820fcc35986ed0dca1f3430a8057003602a403e8f551d023db42c0802b02825c7a01cc075004201dc00180311e4200d40008f47005a3d5c2c084331f121bbc37884270092119c12b894b002e1abc0e98f8700f234dc14780391efd01e603a802100ee000c0188f21006a00047a3802d1eae1604213804904ae1bbc378846706e2252c00b84330dca23cc3f499a30b723a7c733834f051a342a03bc0350002109c024844100ea00840478017086600b41f9821f0e7e1cf415a84d5014601e479e8f4d1e8e3c9c43184a500ee0f640a48a251e96281cca340a39e4a3c647898f2110c6129406983d91cea28940568a070582200441d40798e7a1cfc01a8001084e00b415a84d50dde0124010894b0866) (q (ReplayFast.packedGroup 6 0x140a5803186f24a840188721165900cecac88f480630de433f80bd00b500163898985117623d4c8f87530016007ca9e802100461d44c8a8737005a1ce470c84d5008a1ecc1178847003221cc4c287db0fe600c442b84b30d4e2d840028c4f135a01a423592208063647c3a887530016007c01e80e30fbe54f40108023322a00b400c83991332313a017c5670a0234ca00fc0210046647c39b822f0ea21c4c4c2820328d21d4c005953d005a03f4116801f016e60bcb098a1d06f2088495093870bae09a401787a505524c7a017cfbd055a304a015d0c9219a247486340279fd23f8c48e8fea804700b40134021b23e1cdc5d4822e8033261445d8713002e4e7c00c96a3036500664c2801727561c4c1a880f127f6002ca9e88bb005a010c0a581fb02f61ecc0c98511032a02e447a87eb0ea60772005c023031604fc38989850e824e7c40780232a7a22ec016801934125814ce58d612f66647c3b78737045e2b0411388a9004210cc47a8da3001635bc4a5802982262dfa010c01f0441006638989850e824e7c4078023005a0064010822d323e1cdca348379045d00864c280192a7a1ecc083802906f20082014d53d0f66261400c87130e824e7c4078023005a052c014888b27c20082014c03d003204349cf89852a7a22ec389990d2ae206043c3806f00520c54aaa83ab0835006600c898514410066ad78713130a1d049cf880f004654f445d802d005213047ec85670e7264b4560822711ea365c00c822d322a4a62014cb7f17f6085c6414023930a1c4c3a08023273e203a013c7550af5008e4c299e7130a22ec389802d02be1a9434e991f0e6e08bc7058ac1044e23d46cb8019070e0632010da47045d007e40c880d0459002e4c2802d28d208bc98f93e512de1e041168379044100166438c7f18fa329c63d81e518fe31f4653813318f5000e08b85a08003043c01680050006002c06687af00021cec376865302be08740a7998e80171ccc372876880071ccc37280210e66002c39f80051aea28bc066873d0e761bc40018d33041605acd6440038e66002c00280cd0f5e1abc00089cf0dca1daca01976b012a000c49a801e8043045c3b5401f9afe0bb473e80231cdd002e00280411aea1abc3598143033d001635786b3000a002c01080050d5e00044e7873d0e761ccc0168027085225246bf80290cc6026c00b80b5000600ac00f891f1c064b4c7a0401f9d0e007c7b9402b9296005c3578001139e10a46bf83f3093e0f7c0158e871e9a3dcc31c8072805720143578001139e247c3cb84f31926293452a8a01159a665441680ad0b5639f2014c02d0d5e00044e78005004e10a46bf8021007a02ec177800325e602dc014814d0382054470c4029816e4bcc05d803d0f02039c02781c0804f1abc00089cf005a1ccc01b873d000a64544a387b30d62262c45340238d763a1a010c0050d5e00044e786b10d661bbc3788f470042062421492cd07da008c0ea82953509008e75f8f570816313a010c6af0d66002e02084270349001601680051e663d1c3578001139e3dbc39d87330062198c37786f10016000c97984671de61114c668c5a80173d5c7998f470d5e00044e78f6f0e761ccc331873f0e7a0ad401084a509aa005c2c181d8800b1cec39986af0002273c01886630e7e1cf435986ed0dde1bc43728005052a4bcc001802d09aa0084005969f1292008c0568029004e0614c6d83a3018a511a014c8051ea23cb47a0817d094a0fd416092e709e5009e14a969f25e6000c0158639008e397464f8f5b000221dc01387cd070d009e37786e511e63d542f88e2680471abc00089cf0065002e9798003052a00b4010873d0e7e135439d87330d5e00044e786630016008c01380651cf9008e0008022804f1abc00089cf145e009c7a88df53191009e013801f802e20143cc802b0c72033c63e8c6f1382137cd65400b852a4bcc001802d005e1ecc399873f0042005c39e84d50d5e00044e786b10dda1bbc37886e507e6384cc9c88a703c2251c2bd88eb00ea04b412b8365079215b41d1820a800b00b400280350e761ccc3578001139e00c4331873f0e7a002c05a800309aa00a44a4801f006739f473d8e7702ce12946fd402980821abc35986f10dca10cc0d1401f8e7a1cfc05a84d500061bbc37884670e761ccc3578001139e198c4a4801f00523d440728f4080531bbc3788467005618e40238dfd1bc9007e39e873f016a13543578001139e000c399894900ba02b40d781ed00f2007c0be8047005217bc79e4029803e1ccc39f80b5000600042f8804703ce3d64151896e8017001401a86ef0de2119c39d87330d5e00044e780310cc61cfc39e80330072012407684451292002c1828f511eb6397431c83fb1bc237946d385f1010a079a005c6af0002273c73e81671bca16ac6f14005806a1bbc37884670e761ccc3578001139e00c4331873d0dca00b4150969f1292015c081804900b200a40058305123e001202bc02d0542015cb4f86af0002273c39f873d002e02d400184d500ba16bc2d58067008e39dc0b384a51c01019e37786f108ce01da023c0ad019e26dc4e08a01159a665402384a5123e3cda02bd69f00ce05fc37786f108ce1abc00089cf1cfa3d447968f731dda3d04048891f088a1f6c64f8de30c6a4eea01ac73b0e661abc00089cf0062) (ReplayFast.packedGroup 6 0x4374940b0942037421680010dd2005c0038511118e230437993fb000a00b4b2c85a700061dac3b7804504761cd400582a305421854aa486a70d125fdc0b4811d033e007a005c09f002d001e00086e9118e230400b8005005a581409f800d003a0efc1db87410942506c3b787fd0126002c0b080110026005407b80071c8a355a00ac02d0049004ec1b88a105aa1ecc0c64011802e04fc00086e90e821dbc005876b0e6a231c4608005005a000c11d8965012658141df87fd09420edc00780f7103e091c3d994308003005c002802d00261e0401080012c0a04fc1df96010ffa024c00c800f0f660044011802f0502005200cc0130efe000409f83b7077e0e5c13196010126581400287fd005a1e04010801700321ecc0c6815b011a355a00cc42d00261dfc000813f076e0efc01696010126581400287fd001a1e0401080171aae009c4b5885d2c161a7439a876f0dce1a0c0aa8018804f04fc1df9601012600b400b8d572c0a1ff400687370eda058400cce45000d000600084ae800f02ac00a82068003004c0168781004200642a7854b0002005c0f78783300e001c02a87a5004b08942778c4e800f00042a78019005a004c3c0802127f6005c00280070ea61db434b812301f206ea003c017002600b43c0802100320924000c03f0a96153c00c802d00261e04010980727f6005c00280070002027c01687a90f66091c11a82a101b22d441278113080e2eac15b8bce803f005c016801e800300042a787810efe4fec00b87150626666c39b896b10ba056404f8557137608d411b81b10cc215da003c017000e6944288400780261ecc216803f2cb2152c3c19807000e005a011c233005e0bbc24991d111aa474a003c001000a144496381790ea60fc493b8023000d0086c03801700425dec16a4019b00e005c016801902220084bbd401980261eac04985bf250e69443d187af0f5a005c002802d0032021c6c481a902f2194c68482388033004c3d787ab012616fc3a9883334a2601c9fd80050032024c00b81790c9a03540ca949d0e8e0d2c00340198126004cd2887a30f5e1eac3c19807002e00b40ba802d044a4fec00283970031004ec0393fb002e001401680130eaa10b4c0f942b2f565ffc0498111250e20fc100803f05061a5c3298097029a03b40128b7f039a072c7ce4025802e0484176887116fd004e01680130b4d008e924835a8027005c01380130ea6008c012802904125dc46c6876a804b00ac012402f805e63dc92088d3247100be017927111ae49ba017c8db11aa49b2012c00500264a1c01180a5002e00043a99a510042009c9fd802d12da153cb2c9601004a2b044508dc50342091a015c967095d00a6943896b095259644e740238042005c013802d00460632013c083036a242c4b5402380261d4cd28802127f6005c002802d095e153c2a596010eda1a5c329812303de06ec07c96ef16fd004e01186e50dce1bac38887150e12004c2578093001e009c0168021031a005c002854f0a9600a43b6851103221cd4b3d815b0666044c5608bb7114e05da014c15f0d4e069c074809f10a609a42ff82ae804f00b4010818d300e4fec002896b31ea1cdc484876d1142057c045801989de2d42009c0210032004a010d807002e03d44b8854f0339006600b8197077e1442009c0230e12601c00b8005002625acc7a89091142001c0e182a3052a3632009c02d000a008c38880a50126005c0138247029a1c242e18715300e329c009809327f6005c0168003072e00842a780191571004e00b814d000a00b41df83b7072e5c840508d570082044c01d8012804f005c0a680230e2a024c01680ed0051008e049980727f6005c002802d2cb21dac3b78003072e1cdc2a7896b01ea0564005818d00420efc34e80a7158222840e14021acb200b400b80f501260634022814d0006153c653839727f615cc002809f04d60a8c14a801f01da67d41238019345a562c07c901f204a40747c89029202e408c0e884450335007e0ed81130462689c11e803a80335964016818d008a001412393f1345a67d471281db022600ea005c15f0a21001601687131176261400580050032005c9d58351273e027c0788163028a06cc0c6978d0a2100664c299e711762614389800b000a008c1e4801f045e00840a2958b087e59bc47a87f311da54f4427885327be08540b180190cf6313c01680270fbe49cc163802b00620ff47e0903d22b200bc8a64031a0e23fb49089215005f04ec2c581de80570fd42048fbf228e40ec8a190a1025616140ef402780e2100a011c005130a691c7054021930a002c00283c911761c4c3b795912265007e45d89091216553447a4019854e23d2002c00b2a7a261445d8713005a00640108023323e1ccc39b87390ea61d44a34822f000a222c44a93e12b1600c4c8a8433003e23d46d180630296135401e851101c6252c01793b7290a59f40a59629073200ac0fe80f3004e00cc26f8b7f068e08148ef4033981201b45bb402b805636c4857403181fa08b405b98a524e610c200fcb1d1176645447a8da300c6052c26a962916460d1c59284df16610016c8f8737045e2614a3487510e660084011800b2a7a22ec389802d0406007c0198005026255c4018818e800b1c4c45d8985003e00ccc8f87510042008c39b822f040651a4399800b005a))) (q (ReplayFast.packedGroup 5 0x2dfc003800f17f500060048caf00222fec000801312ea012c5bf80050006002c9538cad1876318c3a881ad08fa22c465388df001a2b8428f8c23146231cc22883cd00a5004e004801117f658140004011995e0024006807f0041003e10b800c801752fc003d2a70001000e000856502121a94be140018002320c005802109f6003c001801118c5000e5bf800f18c63a9c2b181bf0006004c010800500165eccd0e99c3343e001c56082270e12228426f8ca7187621dc28c80148027002c65740118ac606fc38a8637000e687a007c00b195e008445884770006323c36c8c23189e005c60980190042323c381801114ba2a9cc47887308ee22c452c8003002e304c36c8c4f1846137c00e97b30036000461d8ca71946003ca57875d0b9e02045bf8013183d00766538b2d2f963a92008c001191e000c010801718261b6462788b108ee308c26f85170b2600441cc801b871e00140058c3b194e0e443848751108a63544a5801d02ba06e2008c38f0021006604480050016329c384820f003d005e23b84df0a2e513c5768a5f0b2610f41c78c3b0023159400b40078422001c106400b801a2604b2c8ca7085a260464788730042520ca5b8b7f18c606b44588ea72f6658046519a551935000e001941d18e5000e63980110016519c0018e8c8023002c0088001283a321a008c0011be5002e639800b165a0034a338ea4801b0004641400b922a31cc001c55d00a6006c0fb890d2f666abc53294c727660034a0f962327de03fcb0e89e300d606f4008955d1582002cc228223003206ac0aa8003182500860028cac803f0004384884513262b643e98ada800f1cfc003401d805a014200dc02d33e1006601680fc802f00b48f54015805a492a009c02d1e2d004608581092c96261434a400f805a0adc19d812909ca127c48a804d000a003c04a8011195a348465391c910ee0b54c1b9258802300b404a833b01be34848e4400f800a32b400798d5194d003eb588b7f190614641c88c1d091e25f4495400d805a06da001c0032d0e003405f8fc0801b0a2c8c240018002017a005c3f107da0184064801a80075a1c1448002800f257c292400193120002001c27d05263ee2000c0010dd2000ca05809280070374001800700021ba446388c50de61bbc37b93fb002e001401684a1001614440d4819534a21d4c943928504d2038441a8647251a4a6c2cf87b3055e027a005c005002e000446080030942002c016994f0025002e0168755303d000e25080dd0006001c00086f30dde1ba49fd8017000a00b4021800b01b6046408d80eb01ea1a243a98173001e03e2005c017005a0634a0585108007) (q (ReplayFast.packedGroup 1 0x12ca4180091fb2519ca5f9659195e00146398c63194e32ec656400180060002003c00d17f60864000400384360032000cb2d001200044c087551fb2) (ReplayFast.packedGroup 0 0x1a001c0ff800116fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41722 : (runProg 6 (evenMask 217) (s41722,get4 s41722 0) p41722).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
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
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [40, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [54] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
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
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6557 := (m.poolC false [27, 54] [40] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h56 h78 h92 h112 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4173 u14 14) u56 56) u78 78) u120 120)
  have u81 := (R (R (R (R Z4174 u14 14) u56 56) u78 78) u120 120)
  have u33 := (R (R (R (R Z4175 u14 14) u56 56) u78 78) u120 120)
  have u97 := (R (R (R (R Z4176 u14 14) u56 56) u78 78) u120 120)
  have good : Claims4 f s41722 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2681,Z6854,(R u1 Z3 1)⟩,⟨(R u16 Z729 16),Z3517,Z7678,(R u16 Z729 16)⟩,⟨Z1314,(R (R Z5072 u14 14) u78 78),Z1314,Z1314⟩,⟨Z1870,Z5730,Z1870,Z1870⟩⟩,⟨⟨Z172,Z2968,Z7001,Z172⟩,⟨Z1000,Z3680,Z1000,Z1000⟩,⟨Z1425,(R (R Z5151 u14 14) u78 78),Z1425,Z1425⟩,⟨(R Z2043 u111 111),Z6082,(R Z2043 u111 111),(R Z2043 u111 111)⟩⟩,⟨⟨Z329,(R u109 Z3134 109),Z7239,Z329⟩,⟨Z1113,Z3881,Z1113,Z1113⟩,⟨Z1554,(R (R Z5309 u56 56) u120 120),Z1554,Z1554⟩,⟨(R u43 Z2246 43),Z6414,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z474,(R u112 Z3293 112),(R Z7502 u92 92),Z474⟩,⟨Z1193,(R (R Z4918 u14 14) u78 78),Z1193,Z1193⟩,⟨Z1636,Z5487,Z1636,Z1636⟩,⟨(R u113 Z2507 113),Z6678,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2734,Z6892,(R u1 Z37 1)⟩,⟨Z894,Z3555,(R Z7735 u92 92),Z894⟩,⟨Z1338,(R (R Z5093 u14 14) u78 78),Z1338,Z1338⟩,⟨(R u109 Z1924 109),(R (R Z5785 u56 56) u120 120),(R u109 Z1924 109),(R u109 Z1924 109)⟩⟩,⟨⟨Z190,Z2993,Z7071,Z190⟩,⟨Z1027,Z3733,Z1027,Z1027⟩,⟨Z1467,(R (R Z5171 u14 14) u78 78),Z1467,Z1467⟩,⟨Z2088,Z6158,Z2088,Z2088⟩⟩,⟨⟨Z349,Z3177,Z7410,Z349⟩,⟨Z1135,(R (R Z4756 u14 14) u78 78),Z1135,Z1135⟩,⟨Z1578,Z5357,Z1578,Z1578⟩,⟨(R u45 Z2299 45),Z6478,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R Z508 u78 78),Z3324,Z7557,(R Z508 u78 78)⟩,⟨Z1222,Z4958,Z1222,Z1222⟩,⟨(R (R Z1674 u80 80) u92 92),Z5569,(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u49 Z2532 49),Z6723,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z2784 u120 120),Z6941,(R u65 Z69 65)⟩,⟨(R Z932 u81 81),Z3585,(R Z7764 u92 92),(R Z932 u81 81)⟩,⟨Z1360,(R (R Z5114 u14 14) u78 78),Z1360,Z1360⟩,⟨Z1967,(R (R Z5871 u56 56) u120 120),Z1967,Z1967⟩⟩,⟨⟨(R u65 Z237 65),(R u107 Z3037 107),Z7098,(R u65 Z237 65)⟩,⟨(R Z1067 u17 17),Z3799,(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨Z1501,Z5199,Z1501,Z1501⟩,⟨Z2178,Z6222,Z2178,Z2178⟩⟩,⟨⟨(R u16 Z367 16),Z3205,Z7435,(R u16 Z367 16)⟩,⟨Z1151,Z4789,Z1151,Z1151⟩,⟨Z1600,Z5382,Z1600,Z1600⟩,⟨(R u109 Z2325 109),(R Z6542 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u107 Z558 107),Z3380,(R Z7595 u92 92),(R u107 Z558 107)⟩,⟨Z1248,Z4994,Z1248,Z1248⟩,⟨Z1775,Z5640,Z1775,Z1775⟩,⟨(R u49 Z2588 49),(R Z6783 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z2838 u120 120),(R Z6972 u92 92),(R u65 Z128 65)⟩,⟨(R Z983 u81 81),Z3620,Z7808,(R Z983 u81 81)⟩,⟨(R Z1407 u92 92),(R (R Z5132 u14 14) u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z1993,Z6002,Z1993,Z1993⟩⟩,⟨⟨(R Z294 u78 78),Z3075,Z7163,(R Z294 u78 78)⟩,⟨Z1097,Z3858,Z1097,Z1097⟩,⟨Z1524,Z5248,Z1524,Z1524⟩,⟨(R u43 Z2224 43),Z6350,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z398,Z3244,Z7459,Z398⟩,⟨Z1177,(R (R Z4872 u56 56) u120 120),Z1177,Z1177⟩,⟨Z1616,Z5419,Z1616,Z1616⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6606,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z615 u92 92),Z3463,(R Z7644 u92 92),(R Z615 u92 92)⟩,⟨Z1283,Z5044,Z1283,Z1283⟩,⟨(R u107 Z1830 107),Z5672,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2651 u56 56),(R Z6819 u92 92),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u49 Z2699 49),Z6874,(R u1 Z9 1)⟩,⟨Z767,Z3524,Z7684,Z767⟩,⟨Z1318,(R (R Z5077 u14 14) u78 78),Z1318,Z1318⟩,⟨Z1879,(R (R Z5757 u56 56) u120 120),Z1879,Z1879⟩⟩,⟨⟨Z176,Z2975,Z7007,Z176⟩,⟨Z1004,Z3690,Z1004,Z1004⟩,⟨Z1429,(R (R Z5156 u14 14) u78 78),Z1429,Z1429⟩,⟨(R Z2048 u111 111),Z6102,(R Z2048 u111 111),(R Z2048 u111 111)⟩⟩,⟨⟨Z334,(R u109 Z3143 109),(R Z7256 u92 92),Z334⟩,⟨Z1122,Z3885,Z1122,Z1122⟩,⟨Z1563,Z5329,Z1563,Z1563⟩,⟨(R u112 (R u107 Z2269 107) 112),Z6430,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩⟩,⟨⟨Z483,(R u112 Z3300 112),Z7511,Z483⟩,⟨Z1197,Z4927,Z1197,Z1197⟩,⟨Z1640,(R (R Z5503 u56 56) u120 120),Z1640,Z1640⟩,⟨(R u113 Z2515 113),Z6694,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z2756 u56 56),Z6900,(R u1 Z41 1)⟩,⟨(R Z907 u17 17),Z3561,(R Z7739 u92 92),(R Z907 u17 17)⟩,⟨Z1342,(R (R Z5099 u14 14) u78 78),Z1342,Z1342⟩,⟨(R Z1939 u97 97),(R (R Z5798 u56 56) u120 120),(R Z1939 u97 97),(R Z1939 u97 97)⟩⟩,⟨⟨Z194,Z2997,Z7077,Z194⟩,⟨(R Z1036 u92 92),Z3756,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1477,(R (R Z5181 u14 14) u78 78),Z1477,Z1477⟩,⟨Z2102,Z6178,Z2102,Z2102⟩⟩,⟨⟨Z353,Z3183,Z7414,Z353⟩,⟨Z1139,(R (R Z4761 u14 14) u78 78),Z1139,Z1139⟩,⟨Z1582,Z5363,Z1582,Z1582⟩,⟨(R u45 Z2307 45),Z6498,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z512,Z3339,Z7569,Z512⟩,⟨(R Z1226 u56 56),(R (R Z4975 u56 56) u120 120),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z1731,Z5595,Z1731,Z1731⟩,⟨(R u113 Z2552 113),Z6736,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩⟩,⟨⟨⟨Z88,Z2801,(R Z6949 u92 92),Z88⟩,⟨Z941,Z3593,Z7772,Z941⟩,⟨Z1365,(R (R Z5118 u14 14) u78 78),Z1365,Z1365⟩,⟨Z1975,Z5943,Z1975,Z1975⟩⟩,⟨⟨Z263,(R u107 Z3045 107),Z7114,Z263⟩,⟨Z1072,Z3813,Z1072,Z1072⟩,⟨Z1507,Z5210,Z1507,Z1507⟩,⟨Z2202,Z6298,Z2202,Z2202⟩⟩,⟨⟨(R u16 Z371 16),Z3209,(R Z7444 u92 92),(R u16 Z371 16)⟩,⟨Z1155,Z4814,Z1155,Z1155⟩,⟨Z1604,(R (R Z5393 u56 56) u120 120),Z1604,Z1604⟩,⟨Z2329,(R Z6557 u92 92),Z2329,Z2329⟩⟩,⟨⟨(R u16 Z571 16),Z3412,Z7601,(R u16 Z571 16)⟩,⟨(R Z1252 u120 120),Z5003,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R Z1781 u97 97),(R (R Z5648 u56 56) u120 120),(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨(R u113 Z2603 113),Z6789,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩⟩,⟨⟨⟨Z149,(R u113 Z2928 113),Z6977,Z149⟩,⟨(R Z988 u81 81),Z3637,Z7829,(R Z988 u81 81)⟩,⟨(R Z1411 u92 92),(R (R Z5137 u14 14) u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2017,Z6018,Z2017,Z2017⟩⟩,⟨⟨(R Z298 u78 78),Z3080,Z7193,(R Z298 u78 78)⟩,⟨Z1101,Z3862,Z1101,Z1101⟩,⟨Z1532,(R (R Z5264 u56 56) u120 120),Z1532,Z1532⟩,⟨(R u107 Z2229 107),Z6366,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R Z404 u80 80),Z3255,Z7466,(R Z404 u80 80)⟩,⟨Z1181,(R (R Z4890 u56 56) u120 120),Z1181,Z1181⟩,⟨Z1620,(R (R Z5439 u56 56) u120 120),Z1620,Z1620⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),Z6622,(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩⟩,⟨⟨(R u45 Z631 45),Z3488,(R Z7651 u92 92),(R u45 Z631 45)⟩,⟨(R Z1301 u81 81),(R (R Z5057 u14 14) u78 78),(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z1841,Z5706,Z1841,Z1841⟩,⟨Z2662,Z6825,Z2662,Z2662⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u113 Z2713 113),Z6880,(R u65 Z20 65)⟩,⟨(R (R Z775 u80 80) u111 111),Z3540,(R Z7690 u92 92),(R (R Z775 u80 80) u111 111)⟩,⟨Z1322,(R (R Z5082 u14 14) u78 78),Z1322,Z1322⟩,⟨Z1885,Z5766,Z1885,Z1885⟩⟩,⟨⟨Z181,Z2982,Z7027,Z181⟩,⟨Z1008,Z3712,Z1008,Z1008⟩,⟨Z1433,(R (R Z5162 u14 14) u78 78),Z1433,Z1433⟩,⟨Z2056,Z6122,Z2056,Z2056⟩⟩,⟨⟨Z341,(R u109 Z3151 109),Z7281,Z341⟩,⟨Z1127,Z4735,Z1127,Z1127⟩,⟨(R Z1570 u78 78),Z5339,(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u112 (R u107 Z2273 107) 112),Z6446,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩⟩,⟨⟨Z489,(R u112 Z3309 112),(R Z7527 u92 92),Z489⟩,⟨Z1203,Z4941,Z1203,Z1203⟩,⟨(R u16 Z1644 16),Z5521,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2524 49),Z6713,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2770,Z6910,(R u1 Z45 1)⟩,⟨Z922,Z3572,(R Z7746 u92 92),Z922⟩,⟨Z1352,(R (R Z5105 u14 14) u78 78),Z1352,Z1352⟩,⟨Z1955,Z5826,Z1955,Z1955⟩⟩,⟨⟨(R u1 Z213 1),(R u43 Z3009 43),(R Z7085 u92 92),(R u1 Z213 1)⟩,⟨(R Z1040 u92 92),Z3769,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1489,(R (R (R (R Z5189 u14 14) u56 56) u78 78) u120 120),Z1489,Z1489⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6194 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z357,Z3188,Z7422,Z357⟩,⟨Z1143,(R (R Z4766 u14 14) u78 78),Z1143,Z1143⟩,⟨Z1586,Z5371,Z1586,Z1586⟩,⟨(R u45 Z2312 45),Z6514,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u107 Z542 107),Z3353,Z7576,(R u107 Z542 107)⟩,⟨Z1230,Z4981,Z1230,Z1230⟩,⟨Z1748,Z5615,Z1748,Z1748⟩,⟨(R u113 Z2556 113),(R Z6754 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩⟩,⟨⟨⟨Z113,Z2828,(R Z6961 u92 92),Z113⟩,⟨(R Z960 u17 17),Z3602,Z7785,(R Z960 u17 17)⟩,⟨Z1383,(R (R Z5124 u14 14) u78 78),Z1383,Z1383⟩,⟨Z1982,Z5970,Z1982,Z1982⟩⟩,⟨⟨(R Z273 u14 14),Z3056,Z7121,(R Z273 u14 14)⟩,⟨Z1088,Z3830,Z1088,Z1088⟩,⟨Z1515,Z5221,Z1515,Z1515⟩,⟨Z2206,Z6318,Z2206,Z2206⟩⟩,⟨⟨Z382,Z3220,(R Z7448 u92 92),Z382⟩,⟨Z1160,Z4835,Z1160,Z1160⟩,⟨Z1608,Z5402,Z1608,Z1608⟩,⟨(R u112 (R u109 Z2356 109) 112),Z6574,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩⟩,⟨⟨(R u16 Z582 16),Z3420,Z7625,(R u16 Z582 16)⟩,⟨Z1257,(R (R Z5017 u56 56) u120 120),Z1257,Z1257⟩,⟨(R u43 Z1792 43),Z5655,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2613 113),(R Z6796 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨Z160,Z2942,(R Z6982 u92 92),Z160⟩,⟨Z992,Z3653,Z7851,Z992⟩,⟨Z1417,(R (R Z5142 u14 14) u78 78),Z1417,Z1417⟩,⟨Z2022,Z6046,Z2022,Z2022⟩⟩,⟨⟨Z309,(R Z3101 u92 92),Z7216,Z309⟩,⟨Z1105,Z3868,Z1105,Z1105⟩,⟨Z1541,(R (R Z5281 u56 56) u120 120),Z1541,Z1541⟩,⟨(R u107 Z2234 107),Z6382,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨(R u1 Z423 1),(R Z3262 u111 111),Z7481,(R u1 Z423 1)⟩,⟨Z1185,(R (R Z4906 u14 14) u78 78),Z1185,Z1185⟩,⟨Z1624,Z5453,Z1624,Z1624⟩,⟨(R u49 Z2490 49),Z6642,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u45 Z638 45),Z3495,Z7656,(R u45 Z638 45)⟩,⟨(R Z1306 u81 81),(R (R Z5062 u14 14) u78 78),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z1853,Z5711,Z1853,Z1853⟩,⟨Z2670,(R Z6840 u92 92),Z2670,Z2670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u113 Z2720 113),Z6888,(R u65 Z28 65)⟩,⟨(R u16 Z785 16),Z3548,Z7703,(R u16 Z785 16)⟩,⟨Z1326,(R (R Z5087 u14 14) u78 78),Z1326,Z1326⟩,⟨Z1889,Z5776,Z1889,Z1889⟩⟩,⟨⟨Z186,Z2989,Z7032,Z186⟩,⟨Z1019,Z3718,Z1019,Z1019⟩,⟨Z1437,(R (R Z5166 u14 14) u78 78),Z1437,Z1437⟩,⟨(R u112 Z2080 112),Z6138,(R u112 Z2080 112),(R u112 Z2080 112)⟩⟩,⟨⟨Z345,Z3169,(R Z7401 u92 92),Z345⟩,⟨Z1131,(R (R Z4752 u14 14) u78 78),Z1131,Z1131⟩,⟨Z1574,Z5352,Z1574,Z1574⟩,⟨(R u107 Z2277 107),Z6458,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z501,Z3319,Z7532,Z501⟩,⟨Z1209,Z4946,Z1209,Z1209⟩,⟨Z1660,(R (R Z5538 u56 56) u120 120),Z1660,Z1660⟩,⟨(R u49 Z2528 49),Z6718,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2780,Z6934,(R u65 Z65 65)⟩,⟨Z926,Z3579,(R Z7759 u92 92),Z926⟩,⟨(R Z1356 u92 92),(R (R Z5109 u14 14) u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z1962,(R (R Z5857 u56 56) u120 120),Z1962,Z1962⟩⟩,⟨⟨(R u65 Z227 65),(R u107 Z3028 107),Z7091,(R u65 Z227 65)⟩,⟨Z1057,Z3793,Z1057,Z1057⟩,⟨Z1495,Z5194,Z1495,Z1495⟩,⟨Z2172,Z6206,Z2172,Z2172⟩⟩,⟨⟨Z363,Z3198,Z7429,Z363⟩,⟨Z1147,(R (R Z4780 u56 56) u120 120),Z1147,Z1147⟩,⟨Z1590,(R (R Z5378 u56 56) u120 120),Z1590,Z1590⟩,⟨(R u109 Z2317 109),Z6530,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u107 Z551 107),Z3373,Z7586,(R u107 Z551 107)⟩,⟨Z1238,Z4989,Z1238,Z1238⟩,⟨(R Z1756 u33 33),Z5629,(R Z1756 u33 33),(R Z1756 u33 33)⟩,⟨(R u49 Z2576 49),Z6779,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z2834 u120 120),Z6966,(R u65 Z118 65)⟩,⟨Z970,Z3614,Z7792,Z970⟩,⟨Z1399,(R (R Z5128 u14 14) u78 78),Z1399,Z1399⟩,⟨Z1989,Z5986,Z1989,Z1989⟩⟩,⟨⟨Z285,Z3068,(R Z7136 u92 92),Z285⟩,⟨(R Z1093 u81 81),Z3847,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1519,Z5235,Z1519,Z1519⟩,⟨(R u43 Z2214 43),Z6334,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z389,Z3236,(R Z7452 u92 92),Z389⟩,⟨Z1167,Z4859,Z1167,Z1167⟩,⟨Z1612,(R (R Z5413 u56 56) u120 120),Z1612,Z1612⟩,⟨(R u109 Z2361 109),Z6590,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z606,Z3436,(R Z7633 u92 92),Z606⟩,⟨(R Z1276 u17 17),(R (R Z5025 u56 56) u120 120),(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R u107 Z1818 107),Z5662,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2626,Z6803,Z2626,Z2626⟩⟩⟩,⟨⟨⟨Z164,Z2959,(R Z6996 u92 92),Z164⟩,⟨Z996,Z3672,Z996,Z996⟩,⟨Z1421,(R (R Z5147 u14 14) u78 78),Z1421,Z1421⟩,⟨Z2029,(R Z6062 u92 92),Z2029,Z2029⟩⟩,⟨⟨Z320,Z3105,(R Z7228 u92 92),Z320⟩,⟨Z1109,Z3876,Z1109,Z1109⟩,⟨Z1547,Z5296,Z1547,Z1547⟩,⟨(R (R u107 Z2241 107) u111 111),Z6398,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨(R u65 Z446 65),Z3268,Z7488,(R u65 Z446 65)⟩,⟨Z1189,(R (R Z4911 u14 14) u78 78),Z1189,Z1189⟩,⟨(R u16 Z1628 16),(R (R Z5477 u56 56) u120 120),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 Z2496 49),Z6658,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u109 Z663 109),Z3501,Z7666,(R u109 Z663 109)⟩,⟨Z1310,(R (R Z5067 u14 14) u78 78),Z1310,Z1310⟩,⟨Z1862,Z5722,Z1862,Z1862⟩,⟨(R Z2677 u120 120),(R Z6846 u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u49 Z2682 49),Z6855,(R u1 Z4 1)⟩,⟨(R u16 Z732 16),Z3519,Z7680,(R u16 Z732 16)⟩,⟨Z1315,(R (R Z5074 u14 14) u78 78),Z1315,Z1315⟩,⟨Z1873,Z5741,Z1873,Z1873⟩⟩,⟨⟨Z173,Z2970,Z7002,Z173⟩,⟨Z1001,Z3682,Z1001,Z1001⟩,⟨Z1426,(R (R (R (R Z5153 u14 14) u56 56) u78 78) u120 120),Z1426,Z1426⟩,⟨(R Z2044 u111 111),Z6086,(R Z2044 u111 111),(R Z2044 u111 111)⟩⟩,⟨⟨Z330,(R u109 Z3137 109),(R Z7248 u92 92),Z330⟩,⟨Z1114,Z3882,Z1114,Z1114⟩,⟨Z1556,(R (R Z5323 u56 56) u120 120),Z1556,Z1556⟩,⟨(R u43 Z2250 43),Z6418,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z475,Z3294,Z7503,Z475⟩,⟨Z1194,(R (R Z4919 u14 14) u78 78),Z1194,Z1194⟩,⟨(R u16 Z1637 16),(R (R Z5490 u56 56) u120 120),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2508 113),Z6682,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2742,Z6894,(R u1 Z38 1)⟩,⟨(R Z904 u17 17),Z3557,(R Z7736 u92 92),(R Z904 u17 17)⟩,⟨Z1339,(R (R Z5094 u14 14) u78 78),Z1339,Z1339⟩,⟨(R u109 Z1925 109),Z5786,(R u109 Z1925 109),(R u109 Z1925 109)⟩⟩,⟨⟨Z191,Z2994,(R Z7072 u92 92),Z191⟩,⟨Z1028,Z3735,Z1028,Z1028⟩,⟨Z1468,(R (R (R (R Z5174 u14 14) u56 56) u78 78) u120 120),Z1468,Z1468⟩,⟨(R u112 Z2090 112),Z6162,(R u112 Z2090 112),(R u112 Z2090 112)⟩⟩,⟨⟨Z350,Z3179,Z7411,Z350⟩,⟨Z1136,(R (R Z4757 u14 14) u78 78),Z1136,Z1136⟩,⟨Z1579,Z5360,Z1579,Z1579⟩,⟨(R u45 Z2300 45),Z6482,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z509,Z3325,Z7558,Z509⟩,⟨(R Z1223 u56 56),Z4960,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R Z1675 u80 80),Z5587,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u113 Z2549 113),Z6726,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2785,Z6942,(R u65 Z70 65)⟩,⟨(R Z933 u81 81),Z3587,(R Z7765 u92 92),(R Z933 u81 81)⟩,⟨Z1361,(R (R Z5115 u14 14) u78 78),Z1361,Z1361⟩,⟨Z1969,Z5903,Z1969,Z1969⟩⟩,⟨⟨(R u65 Z239 65),(R u107 Z3041 107),Z7103,(R u65 Z239 65)⟩,⟨(R Z1068 u17 17),Z3800,(R Z1068 u17 17),(R Z1068 u17 17)⟩,⟨Z1503,Z5201,Z1503,Z1503⟩,⟨Z2179,Z6226,Z2179,Z2179⟩⟩,⟨⟨(R u16 Z368 16),Z3206,Z7437,(R u16 Z368 16)⟩,⟨Z1152,Z4790,Z1152,Z1152⟩,⟨Z1601,(R (R Z5386 u56 56) u120 120),Z1601,Z1601⟩,⟨(R u109 Z2326 109),(R Z6546 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z559,Z3384,(R Z7596 u92 92),Z559⟩,⟨(R Z1249 u120 120),Z4996,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z1778 u97 97),Z5641,(R Z1778 u97 97),(R Z1778 u97 97)⟩,⟨(R u49 Z2590 49),Z6784,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u49 Z2902 49),Z6973,(R u65 Z130 65)⟩,⟨(R Z984 u81 81),Z3632,Z7822,(R Z984 u81 81)⟩,⟨(R Z1408 u92 92),(R (R (R (R Z5134 u14 14) u56 56) u78 78) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z1994,Z6006,Z1994,Z1994⟩⟩,⟨⟨(R Z295 u78 78),Z3076,Z7172,(R Z295 u78 78)⟩,⟨Z1098,Z3859,Z1098,Z1098⟩,⟨Z1526,Z5255,Z1526,Z1526⟩,⟨(R u43 Z2225 43),Z6354,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨(R Z400 u80 80),Z3246,Z7460,(R Z400 u80 80)⟩,⟨Z1178,(R (R Z4879 u56 56) u120 120),Z1178,Z1178⟩,⟨Z1617,(R (R Z5427 u56 56) u120 120),Z1617,Z1617⟩,⟨(R u112 Z2475 112),Z6610,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z3464,(R Z7647 u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1286,(R (R Z5051 u56 56) u120 120),Z1286,Z1286⟩,⟨(R Z1833 u97 97),Z5678,(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨Z2652,Z6820,Z2652,Z2652⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u49 Z2700 49),Z6875,(R u1 Z12 1)⟩,⟨(R (R Z772 u80 80) u111 111),Z3525,Z7686,(R (R Z772 u80 80) u111 111)⟩,⟨Z1319,(R (R Z5078 u14 14) u78 78),Z1319,Z1319⟩,⟨Z1880,Z5758,Z1880,Z1880⟩⟩,⟨⟨Z177,Z2976,Z7008,Z177⟩,⟨Z1005,Z3707,Z1005,Z1005⟩,⟨Z1430,(R (R Z5157 u14 14) u78 78),Z1430,Z1430⟩,⟨Z2049,Z6110,Z2049,Z2049⟩⟩,⟨⟨Z335,(R u109 Z3145 109),Z7261,Z335⟩,⟨Z1124,Z3886,Z1124,Z1124⟩,⟨(R Z1566 u78 78),Z5330,(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u107 Z2270 107),Z6434,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R Z484 u14 14),(R u112 Z3302 112),(R Z7522 u92 92),(R Z484 u14 14)⟩,⟨Z1198,Z4928,Z1198,Z1198⟩,⟨(R u16 Z1641 16),(R (R Z5504 u56 56) u120 120),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6698,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z2757 u56 56),Z6905,(R u1 Z42 1)⟩,⟨(R Z908 u17 17),Z3566,(R Z7740 u92 92),(R Z908 u17 17)⟩,⟨Z1343,(R (R Z5101 u14 14) u78 78),Z1343,Z1343⟩,⟨Z1943,(R (R Z5812 u56 56) u120 120),Z1943,Z1943⟩⟩,⟨⟨(R u1 Z195 1),Z2998,Z7078,(R u1 Z195 1)⟩,⟨(R Z1037 u92 92),Z3763,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1483,(R (R Z5182 u14 14) u78 78),Z1483,Z1483⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6182,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z354,Z3184,Z7415,Z354⟩,⟨Z1140,(R (R Z4762 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1583,Z5367,Z1583,Z1583⟩,⟨(R u45 Z2309 45),Z6502,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u43 Z519 43),Z3340,Z7570,(R u43 Z519 43)⟩,⟨(R Z1227 u56 56),Z4976,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1742,Z5609,Z1742,Z1742⟩,⟨(R u113 Z2553 113),(R Z6738 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2804,Z6954,(R u1 Z89 1)⟩,⟨(R Z957 u17 17),Z3595,Z7774,(R Z957 u17 17)⟩,⟨Z1371,(R (R Z5119 u14 14) u78 78),Z1371,Z1371⟩,⟨Z1976,Z5954,Z1976,Z1976⟩⟩,⟨⟨(R Z268 u14 14),Z3047,Z7115,(R Z268 u14 14)⟩,⟨Z1076,Z3816,Z1076,Z1076⟩,⟨Z1509,Z5214,Z1509,Z1509⟩,⟨Z2203,Z6306,Z2203,Z2203⟩⟩,⟨⟨Z372,Z3210,(R Z7445 u92 92),Z372⟩,⟨Z1156,Z4823,Z1156,Z1156⟩,⟨Z1605,Z5394,Z1605,Z1605⟩,⟨(R u45 Z2334 45),(R Z6558 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u16 Z576 16),Z3415,Z7604,(R u16 Z576 16)⟩,⟨(R Z1253 u120 120),Z5004,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z1782 u97 97),(R (R Z5649 u56 56) u120 120),(R Z1782 u97 97),(R Z1782 u97 97)⟩,⟨(R u113 Z2604 113),Z6790,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩⟩,⟨⟨⟨Z150,(R u113 Z2930 113),Z6978,Z150⟩,⟨Z989,Z3639,Z7833,Z989⟩,⟨Z1414,(R (R Z5138 u14 14) u78 78),Z1414,Z1414⟩,⟨Z2018,Z6022,Z2018,Z2018⟩⟩,⟨⟨(R Z299 u78 78),Z3089,Z7200,(R Z299 u78 78)⟩,⟨Z1102,Z3863,Z1102,Z1102⟩,⟨Z1534,Z5265,Z1534,Z1534⟩,⟨(R u107 Z2230 107),Z6370,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R Z405 u80 80),(R Z3258 u111 111),Z7477,(R Z405 u80 80)⟩,⟨Z1182,(R (R Z4899 u56 56) u120 120),Z1182,Z1182⟩,⟨Z1621,Z5443,Z1621,Z1621⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),Z6630,(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩⟩,⟨⟨(R u45 Z633 45),Z3489,Z7652,(R u45 Z633 45)⟩,⟨(R Z1302 u81 81),(R (R Z5058 u14 14) u78 78),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z1847,Z5707,Z1847,Z1847⟩,⟨Z2663,Z6828,Z2663,Z2663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u113 Z2714 113),Z6883,(R u65 Z21 65)⟩,⟨(R Z776 u111 111),Z3545,(R Z7695 u92 92),(R Z776 u111 111)⟩,⟨Z1323,(R (R (R (R Z5084 u14 14) u56 56) u78 78) u120 120),Z1323,Z1323⟩,⟨Z1886,(R (R Z5770 u56 56) u120 120),Z1886,Z1886⟩⟩,⟨⟨Z183,Z2985,Z7029,Z183⟩,⟨Z1009,Z3713,Z1009,Z1009⟩,⟨Z1434,(R (R Z5163 u14 14) u78 78),Z1434,Z1434⟩,⟨Z2062,Z6126,Z2062,Z2062⟩⟩,⟨⟨Z342,Z3153,Z7292,Z342⟩,⟨Z1128,(R (R Z4747 u56 56) u120 120),Z1128,Z1128⟩,⟨(R Z1571 u78 78),Z5343,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u112 (R u107 Z2274 107) 112),Z6450,(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩⟩,⟨⟨Z495,(R Z3312 u120 120),(R Z7528 u92 92),Z495⟩,⟨Z1204,Z4942,Z1204,Z1204⟩,⟨Z1647,Z5522,Z1647,Z1647⟩,⟨(R u49 Z2525 49),Z6714,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2777,Z6913,(R u65 Z62 65)⟩,⟨Z923,Z3574,(R Z7747 u92 92),Z923⟩,⟨Z1353,(R (R Z5106 u14 14) u78 78),Z1353,Z1353⟩,⟨Z1956,Z5827,Z1956,Z1956⟩⟩,⟨⟨(R u65 Z221 65),(R u43 Z3011 43),Z7086,(R u65 Z221 65)⟩,⟨(R Z1041 u92 92),Z3771,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1490,(R (R Z5190 u14 14) u78 78),Z1490,Z1490⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6195 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨(R u16 Z358 16),Z3189,(R Z7424 u92 92),(R u16 Z358 16)⟩,⟨Z1144,(R (R Z4767 u14 14) u78 78),Z1144,Z1144⟩,⟨Z1587,Z5372,Z1587,Z1587⟩,⟨(R u109 Z2314 109),Z6518,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u107 Z545 107),Z3357,Z7577,(R u107 Z545 107)⟩,⟨Z1232,Z4982,Z1232,Z1232⟩,⟨Z1749,(R (R Z5621 u56 56) u120 120),Z1749,Z1749⟩,⟨(R u113 Z2557 113),Z6755,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2830,Z6962,(R u65 Z115 65)⟩,⟨Z967,Z3603,Z7787,Z967⟩,⟨Z1385,(R (R Z5125 u14 14) u78 78),Z1385,Z1385⟩,⟨Z1985,Z5974,Z1985,Z1985⟩⟩,⟨⟨Z276,Z3063,Z7126,Z276⟩,⟨(R Z1089 u81 81),Z3842,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1516,(R (R Z5231 u56 56) u120 120),Z1516,Z1516⟩,⟨(R u43 Z2210 43),Z6322,(R u43 Z2210 43),(R u43 Z2210 43)⟩⟩,⟨⟨Z383,Z3232,(R Z7449 u92 92),Z383⟩,⟨Z1161,Z4846,Z1161,Z1161⟩,⟨Z1609,(R (R Z5404 u56 56) u120 120),Z1609,Z1609⟩,⟨(R u112 (R u109 Z2357 109) 112),Z6578,(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩⟩,⟨⟨(R u16 Z583 16),Z3432,Z7626,(R u16 Z583 16)⟩,⟨Z1266,Z5018,Z1266,Z1266⟩,⟨(R u43 Z1801 43),Z5657,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2614 113),Z6797,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨Z161,Z2946,Z6983,Z161⟩,⟨Z993,Z3654,Z993,Z993⟩,⟨Z1418,(R (R (R (R Z5144 u14 14) u56 56) u78 78) u120 120),Z1418,Z1418⟩,⟨Z2025,Z6050,Z2025,Z2025⟩⟩,⟨⟨Z310,(R Z3102 u92 92),(R Z7217 u92 92),Z310⟩,⟨Z1106,Z3873,Z1106,Z1106⟩,⟨(R Z1544 u14 14),Z5286,(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u107 Z2238 107),Z6386,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3263 u111 111),Z7482,(R u65 Z434 65)⟩,⟨Z1186,(R (R Z4908 u14 14) u78 78),Z1186,Z1186⟩,⟨Z1625,Z5456,Z1625,Z1625⟩,⟨(R u49 Z2491 49),Z6646,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u109 Z657 109),Z3496,Z7658,(R u109 Z657 109)⟩,⟨Z1307,(R (R Z5063 u14 14) u78 78),Z1307,Z1307⟩,⟨Z1856,(R (R Z5713 u56 56) u120 120),Z1856,Z1856⟩,⟨Z2674,(R Z6843 u92 92),Z2674,Z2674⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u113 Z2725 113),Z6889,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u16 Z794 16),Z3550,Z7704,(R u16 Z794 16)⟩,⟨Z1327,(R (R Z5088 u14 14) u78 78),Z1327,Z1327⟩,⟨Z1890,Z5777,Z1890,Z1890⟩⟩,⟨⟨Z187,Z2990,Z7033,Z187⟩,⟨Z1021,Z3719,Z1021,Z1021⟩,⟨Z1438,(R (R (R (R Z5168 u14 14) u56 56) u78 78) u120 120),Z1438,Z1438⟩,⟨Z2082,Z6142,Z2082,Z2082⟩⟩,⟨⟨Z346,Z3171,Z7402,Z346⟩,⟨Z1132,(R (R Z4753 u14 14) u78 78),Z1132,Z1132⟩,⟨Z1575,Z5353,Z1575,Z1575⟩,⟨(R u107 Z2278 107),Z6462,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z505,Z3321,Z7534,Z505⟩,⟨Z1213,Z4949,Z1213,Z1213⟩,⟨Z1666,Z5539,Z1666,Z1666⟩,⟨(R u49 Z2529 49),Z6719,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z2781 u120 120),Z6935,(R u65 Z66 65)⟩,⟨Z927,Z3581,(R Z7760 u92 92),Z927⟩,⟨(R Z1357 u92 92),(R (R (R (R Z5111 u14 14) u56 56) u78 78) u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z1964,(R (R Z5858 u56 56) u120 120),Z1964,Z1964⟩⟩,⟨⟨(R u65 Z231 65),(R u107 Z3031 107),Z7093,(R u65 Z231 65)⟩,⟨(R Z1063 u17 17),Z3794,(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨Z1497,Z5196,Z1497,Z1497⟩,⟨Z2175,Z6210,Z2175,Z2175⟩⟩,⟨⟨(R u16 Z364 16),Z3199,Z7430,(R u16 Z364 16)⟩,⟨Z1148,Z4781,Z1148,Z1148⟩,⟨Z1591,Z5379,Z1591,Z1591⟩,⟨(R u109 Z2322 109),(R Z6533 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u107 Z554 107),Z3375,(R Z7588 u92 92),(R u107 Z554 107)⟩,⟨Z1239,Z4991,Z1239,Z1239⟩,⟨Z1768,Z5630,Z1768,Z1768⟩,⟨(R u49 Z2579 49),Z6780,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z2835 u120 120),Z6967,(R u65 Z125 65)⟩,⟨Z971,Z3615,Z7793,Z971⟩,⟨Z1400,(R (R Z5129 u14 14) u78 78),Z1400,Z1400⟩,⟨Z1990,(R Z5990 u92 92),Z1990,Z1990⟩⟩,⟨⟨Z286,Z3070,Z7141,Z286⟩,⟨(R Z1094 u81 81),Z3848,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1520,(R (R Z5243 u56 56) u120 120),Z1520,Z1520⟩,⟨(R u43 Z2217 43),Z6338,(R u43 Z2217 43),(R u43 Z2217 43)⟩⟩,⟨⟨Z391,Z3237,Z7455,Z391⟩,⟨Z1173,Z4860,Z1173,Z1173⟩,⟨Z1613,(R (R Z5414 u56 56) u120 120),Z1613,Z1613⟩,⟨(R u109 Z2363 109),Z6594,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z3439,Z7634,(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1278 u17 17),Z5030,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u107 Z1819 107),Z5664,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2628,Z6805,Z2628,Z2628⟩⟩⟩,⟨⟨⟨Z165,Z2962,(R Z6997 u92 92),Z165⟩,⟨Z997,Z3674,Z997,Z997⟩,⟨Z1422,(R (R Z5148 u14 14) u78 78),Z1422,Z1422⟩,⟨Z2032,Z6066,Z2032,Z2032⟩⟩,⟨⟨Z321,(R u45 Z3108 45),Z7229,Z321⟩,⟨Z1110,Z3878,Z1110,Z1110⟩,⟨Z1549,Z5297,Z1549,Z1549⟩,⟨Z2242,Z6402,Z2242,Z2242⟩⟩,⟨⟨(R u65 Z449 65),Z3271,Z7489,(R u65 Z449 65)⟩,⟨Z1190,(R (R Z4913 u14 14) u78 78),Z1190,Z1190⟩,⟨Z1630,Z5482,Z1630,Z1630⟩,⟨(R u49 Z2499 49),Z6662,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u109 Z664 109),Z3503,Z7669,(R u109 Z664 109)⟩,⟨Z1311,(R (R (R (R Z5069 u14 14) u56 56) u78 78) u120 120),Z1311,Z1311⟩,⟨Z1863,Z5723,Z1863,Z1863⟩,⟨Z2678,(R Z6847 u92 92),Z2678,Z2678⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u49 Z2688 49),Z6858,(R u1 Z5 1)⟩,⟨Z750,Z3521,Z7681,Z750⟩,⟨Z1316,(R (R Z5075 u14 14) u78 78),Z1316,Z1316⟩,⟨Z1875,(R (R Z5749 u56 56) u120 120),Z1875,Z1875⟩⟩,⟨⟨Z174,Z2971,Z7004,Z174⟩,⟨Z1002,Z3683,Z1002,Z1002⟩,⟨Z1427,(R (R Z5154 u14 14) u78 78),Z1427,Z1427⟩,⟨(R Z2046 u111 111),Z6090,(R Z2046 u111 111),(R Z2046 u111 111)⟩⟩,⟨⟨Z331,(R u109 Z3139 109),(R Z7253 u92 92),Z331⟩,⟨Z1115,Z3883,Z1115,Z1115⟩,⟨Z1558,Z5327,Z1558,Z1558⟩,⟨(R u43 Z2251 43),Z6422,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z479,(R u112 Z3296 112),Z7507,Z479⟩,⟨Z1195,(R (R Z4920 u14 14) u78 78),Z1195,Z1195⟩,⟨Z1638,Z5496,Z1638,Z1638⟩,⟨(R u113 Z2511 113),Z6686,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2751,Z6896,(R u1 Z39 1)⟩,⟨(R Z905 u17 17),Z3559,(R Z7737 u92 92),(R Z905 u17 17)⟩,⟨Z1340,(R (R Z5096 u14 14) u78 78),Z1340,Z1340⟩,⟨(R u109 Z1930 109),(R (R Z5792 u56 56) u120 120),(R u109 Z1930 109),(R u109 Z1930 109)⟩⟩,⟨⟨Z192,Z2995,Z7073,Z192⟩,⟨Z1031,Z3737,Z1031,Z1031⟩,⟨Z1471,(R (R Z5176 u14 14) u78 78),Z1471,Z1471⟩,⟨(R u112 Z2093 112),Z6166,(R u112 Z2093 112),(R u112 Z2093 112)⟩⟩,⟨⟨Z351,Z3181,Z7412,Z351⟩,⟨Z1137,(R (R Z4758 u14 14) u78 78),Z1137,Z1137⟩,⟨Z1580,Z5361,Z1580,Z1580⟩,⟨(R u45 Z2301 45),Z6486,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R Z510 u78 78),Z3326,Z7560,(R Z510 u78 78)⟩,⟨(R Z1224 u56 56),(R (R Z4962 u56 56) u120 120),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R (R Z1676 u80 80) u92 92),Z5588,(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R u113 Z2550 113),Z6727,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z2786 u120 120),Z6945,(R u65 Z71 65)⟩,⟨(R Z934 u81 81),Z3589,(R Z7766 u92 92),(R Z934 u81 81)⟩,⟨Z1362,(R (R Z5116 u14 14) u78 78),Z1362,Z1362⟩,⟨Z1970,Z5907,Z1970,Z1970⟩⟩,⟨⟨Z244,(R u107 Z3042 107),(R Z7108 u92 92),Z244⟩,⟨Z1070,Z3810,Z1070,Z1070⟩,⟨Z1504,(R (R Z5204 u56 56) u120 120),Z1504,Z1504⟩,⟨Z2199,Z6230,Z2199,Z2199⟩⟩,⟨⟨Z369,Z3207,Z7442,Z369⟩,⟨Z1153,Z4797,Z1153,Z1153⟩,⟨Z1602,Z5387,Z1602,Z1602⟩,⟨(R u109 Z2327 109),(R Z6550 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z565,Z3386,Z7597,Z565⟩,⟨(R Z1250 u120 120),Z4999,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R Z1779 u97 97),Z5642,(R Z1779 u97 97),(R Z1779 u97 97)⟩,⟨(R u49 Z2591 49),Z6785,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩⟩,⟨⟨⟨Z139,(R u113 Z2921 113),Z6974,Z139⟩,⟨(R Z985 u81 81),Z3633,Z7823,(R Z985 u81 81)⟩,⟨(R Z1409 u92 92),(R (R Z5135 u14 14) u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z1995,Z6010,Z1995,Z1995⟩⟩,⟨⟨Z296,Z3077,Z7191,Z296⟩,⟨Z1099,Z3860,Z1099,Z1099⟩,⟨Z1528,Z5257,Z1528,Z1528⟩,⟨(R u107 Z2226 107),Z6358,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨(R Z401 u80 80),Z3250,Z7463,(R Z401 u80 80)⟩,⟨Z1179,(R (R Z4885 u56 56) u120 120),Z1179,Z1179⟩,⟨Z1618,Z5428,Z1618,Z1618⟩,⟨(R u112 Z2478 112),Z6614,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z3465,(R Z7648 u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1287,(R (R Z5052 u56 56) u120 120),Z1287,Z1287⟩,⟨Z1837,Z5685,Z1837,Z1837⟩,⟨(R Z2653 u56 56),Z6821,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u113 Z2708 113),Z6877,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z773 u80 80) u111 111),Z3527,Z7687,(R (R Z773 u80 80) u111 111)⟩,⟨Z1320,(R (R Z5079 u14 14) u78 78),Z1320,Z1320⟩,⟨Z1882,Z5762,Z1882,Z1882⟩⟩,⟨⟨Z178,Z2978,Z7012,Z178⟩,⟨Z1006,Z3708,Z1006,Z1006⟩,⟨Z1431,(R (R Z5159 u14 14) u78 78),Z1431,Z1431⟩,⟨Z2050,Z6114,Z2050,Z2050⟩⟩,⟨⟨Z336,(R u109 Z3147 109),Z7263,Z336⟩,⟨Z1125,(R (R Z4733 u14 14) u78 78),Z1125,Z1125⟩,⟨(R Z1568 u78 78),Z5333,(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u107 Z2271 107),Z6438,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨(R Z485 u14 14),Z3303,(R Z7523 u92 92),(R Z485 u14 14)⟩,⟨Z1199,Z4938,Z1199,Z1199⟩,⟨(R u16 Z1642 16),(R (R Z5505 u56 56) u120 120),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2522,Z6702,Z2522,Z2522⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2759,(R Z6907 u92 92),(R u1 Z43 1)⟩,⟨Z920,Z3569,(R Z7741 u92 92),Z920⟩,⟨Z1350,(R (R Z5103 u14 14) u78 78),Z1350,Z1350⟩,⟨Z1947,(R (R Z5819 u56 56) u120 120),Z1947,Z1947⟩⟩,⟨⟨(R u1 Z200 1),Z2999,Z7081,(R u1 Z200 1)⟩,⟨Z1038,Z3765,Z1038,Z1038⟩,⟨Z1487,(R (R (R (R Z5187 u14 14) u56 56) u78 78) u120 120),Z1487,Z1487⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6186,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩⟩,⟨⟨(R u16 Z355 16),Z3185,Z7418,(R u16 Z355 16)⟩,⟨Z1141,(R (R (R (R Z4764 u14 14) u56 56) u78 78) u120 120),Z1141,Z1141⟩,⟨Z1584,(R (R Z5369 u56 56) u120 120),Z1584,Z1584⟩,⟨(R u45 Z2310 45),Z6506,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u43 Z522 43),Z3351,Z7573,(R u43 Z522 43)⟩,⟨Z1228,Z4979,Z1228,Z1228⟩,⟨Z1745,Z5611,Z1745,Z1745⟩,⟨(R u113 Z2554 113),Z6739,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2807,Z6959,(R u1 Z91 1)⟩,⟨(R Z958 u17 17),Z3598,Z7775,(R Z958 u17 17)⟩,⟨Z1381,(R (R Z5121 u14 14) u78 78),Z1381,Z1381⟩,⟨Z1979,Z5958,Z1979,Z1979⟩⟩,⟨⟨Z270,Z3052,Z7117,Z270⟩,⟨Z1077,Z3817,Z1077,Z1077⟩,⟨Z1513,Z5215,Z1513,Z1513⟩,⟨Z2204,(R Z6310 u92 92),Z2204,Z2204⟩⟩,⟨⟨(R u16 Z373 16),Z3211,(R Z7446 u92 92),(R u16 Z373 16)⟩,⟨Z1157,Z4825,Z1157,Z1157⟩,⟨Z1606,Z5395,Z1606,Z1606⟩,⟨(R u45 Z2335 45),(R Z6562 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u16 Z577 16),Z3417,Z7608,(R u16 Z577 16)⟩,⟨Z1254,Z5006,Z1254,Z1254⟩,⟨Z1784,Z5653,Z1784,Z1784⟩,⟨(R u113 Z2605 113),Z6792,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩⟩,⟨⟨⟨Z158,(R u113 Z2934 113),Z6980,Z158⟩,⟨Z990,Z3641,Z7844,Z990⟩,⟨Z1415,(R (R Z5139 u14 14) u78 78),Z1415,Z1415⟩,⟨Z2020,Z6030,Z2020,Z2020⟩⟩,⟨⟨Z300,Z3099,Z7201,Z300⟩,⟨Z1103,Z3864,Z1103,Z1103⟩,⟨Z1537,Z5267,Z1537,Z1537⟩,⟨(R u107 Z2232 107),Z6374,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨(R u1 Z414 1),(R Z3260 u111 111),Z7479,(R u1 Z414 1)⟩,⟨Z1183,(R (R Z4904 u14 14) u78 78),Z1183,Z1183⟩,⟨Z1622,Z5448,Z1622,Z1622⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),Z6634,(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩⟩,⟨⟨(R u45 Z634 45),Z3491,Z7653,(R u45 Z634 45)⟩,⟨(R Z1304 u81 81),(R (R Z5060 u14 14) u78 78),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1849,Z5708,Z1849,Z1849⟩,⟨Z2664,(R Z6829 u92 92),Z2664,Z2664⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u113 Z2718 113),Z6886,(R u65 Z24 65)⟩,⟨(R u16 Z782 16),Z3546,(R Z7696 u92 92),(R u16 Z782 16)⟩,⟨Z1324,(R (R Z5085 u14 14) u78 78),Z1324,Z1324⟩,⟨Z1887,Z5772,Z1887,Z1887⟩⟩,⟨⟨Z184,Z2987,Z7030,Z184⟩,⟨Z1016,Z3715,Z1016,Z1016⟩,⟨Z1435,(R (R Z5164 u14 14) u78 78),Z1435,Z1435⟩,⟨(R (R Z2075 u48 48) u56 56),(R Z6130 u92 92),(R (R Z2075 u48 48) u56 56),(R (R Z2075 u48 48) u56 56)⟩⟩,⟨⟨Z343,Z3158,Z7398,Z343⟩,⟨Z1129,Z4748,Z1129,Z1129⟩,⟨Z1572,(R (R Z5348 u56 56) u120 120),Z1572,Z1572⟩,⟨(R u112 (R u107 Z2275 107) 112),(R Z6454 u92 92),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩⟩,⟨⟨Z499,Z3317,(R Z7529 u92 92),Z499⟩,⟨Z1206,Z4943,Z1206,Z1206⟩,⟨Z1653,Z5526,Z1653,Z1653⟩,⟨(R u49 Z2526 49),Z6716,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2778,Z6932,(R u65 Z63 65)⟩,⟨Z924,Z3575,(R Z7750 u92 92),Z924⟩,⟨(R Z1354 u92 92),(R (R Z5107 u14 14) u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z1959,(R (R Z5832 u56 56) u120 120),Z1959,Z1959⟩⟩,⟨⟨(R u65 Z225 65),(R u43 Z3016 43),Z7087,(R u65 Z225 65)⟩,⟨Z1042,Z3773,Z1042,Z1042⟩,⟨Z1493,(R (R Z5191 u14 14) u78 78),Z1493,Z1493⟩,⟨Z2155,Z6198,Z2155,Z2155⟩⟩,⟨⟨Z359,Z3195,Z7425,Z359⟩,⟨Z1145,Z4770,Z1145,Z1145⟩,⟨Z1588,Z5375,Z1588,Z1588⟩,⟨(R u109 Z2315 109),Z6522,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u107 Z547 107),Z3359,(R Z7578 u92 92),(R u107 Z547 107)⟩,⟨Z1233,(R (R Z4987 u56 56) u120 120),Z1233,Z1233⟩,⟨(R Z1754 u33 33),Z5622,(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨(R u113 Z2558 113),Z6760,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2831,Z6963,(R u65 Z116 65)⟩,⟨Z968,Z3604,Z7789,Z968⟩,⟨Z1397,(R (R Z5126 u14 14) u78 78),Z1397,Z1397⟩,⟨Z1986,Z5978,Z1986,Z1986⟩⟩,⟨⟨Z277,Z3065,(R Z7128 u92 92),Z277⟩,⟨(R Z1090 u81 81),Z3843,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1517,Z5232,Z1517,Z1517⟩,⟨(R u43 Z2211 43),Z6326,(R u43 Z2211 43),(R u43 Z2211 43)⟩⟩,⟨⟨Z385,Z3234,(R Z7450 u92 92),Z385⟩,⟨Z1164,Z4848,Z1164,Z1164⟩,⟨Z1610,Z5405,Z1610,Z1610⟩,⟨(R u112 (R u109 Z2358 109) 112),Z6582,(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩⟩,⟨⟨Z589,Z3433,Z7628,Z589⟩,⟨Z1267,Z5021,Z1267,Z1267⟩,⟨(R u43 Z1802 43),Z5660,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2616 113),Z6801,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨Z162,Z2952,Z6990,Z162⟩,⟨Z994,Z3656,Z994,Z994⟩,⟨Z1419,(R (R Z5145 u14 14) u78 78),Z1419,Z1419⟩,⟨Z2026,Z6054,Z2026,Z2026⟩⟩,⟨⟨Z315,(R Z3103 u92 92),Z7225,Z315⟩,⟨Z1107,Z3874,Z1107,Z1107⟩,⟨(R Z1545 u14 14),(R (R Z5294 u56 56) u120 120),(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨(R u107 Z2239 107),Z6390,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R u65 Z437 65),Z3264,Z7484,(R u65 Z437 65)⟩,⟨Z1187,(R (R Z4909 u14 14) u78 78),Z1187,Z1187⟩,⟨Z1626,Z5458,Z1626,Z1626⟩,⟨(R u49 Z2492 49),Z6650,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u109 Z659 109),Z3498,Z7659,(R u109 Z659 109)⟩,⟨Z1308,(R (R Z5064 u14 14) u78 78),Z1308,Z1308⟩,⟨Z1858,Z5714,Z1858,Z1858⟩,⟨(R Z2675 u120 120),(R Z6844 u92 92),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u113 Z2726 113),Z6890,Z35⟩,⟨(R u16 (R Z798 u14 14) 16),Z3551,Z7721,(R u16 (R Z798 u14 14) 16)⟩,⟨Z1330,(R (R Z5090 u14 14) u78 78),Z1330,Z1330⟩,⟨(R u45 Z1892 45),(R (R Z5783 u56 56) u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩⟩,⟨⟨Z188,Z2991,Z7036,Z188⟩,⟨Z1022,Z3721,Z1022,Z1022⟩,⟨Z1439,(R (R Z5169 u14 14) u78 78),Z1439,Z1439⟩,⟨(R u112 Z2084 112),Z6150,(R u112 Z2084 112),(R u112 Z2084 112)⟩⟩,⟨⟨Z347,Z3173,Z7406,Z347⟩,⟨Z1133,(R (R Z4754 u14 14) u78 78),Z1133,Z1133⟩,⟨Z1576,Z5355,Z1576,Z1576⟩,⟨(R u45 Z2297 45),Z6466,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R Z506 u78 78),Z3322,Z7537,(R Z506 u78 78)⟩,⟨Z1215,Z4952,Z1215,Z1215⟩,⟨(R (R Z1672 u80 80) u92 92),(R (R Z5547 u56 56) u120 120),(R (R Z1672 u80 80) u92 92),(R (R Z1672 u80 80) u92 92)⟩,⟨(R u49 Z2530 49),(R Z6721 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z2782 u120 120),(R Z6936 u92 92),(R u65 Z67 65)⟩,⟨(R Z930 u81 81),Z3582,(R Z7761 u92 92),(R Z930 u81 81)⟩,⟨Z1358,(R (R Z5112 u14 14) u78 78),Z1358,Z1358⟩,⟨Z1965,(R (R Z5869 u56 56) u120 120),Z1965,Z1965⟩⟩,⟨⟨(R u65 Z232 65),(R u107 Z3033 107),Z7094,(R u65 Z232 65)⟩,⟨(R Z1064 u17 17),Z3795,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1498,Z5197,Z1498,Z1498⟩,⟨Z2176,Z6214,Z2176,Z2176⟩⟩,⟨⟨Z365,Z3200,Z7433,Z365⟩,⟨Z1149,Z4783,Z1149,Z1149⟩,⟨Z1592,Z5380,Z1592,Z1592⟩,⟨(R u109 Z2323 109),(R Z6534 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u107 Z556 107),Z3376,(R Z7592 u92 92),(R u107 Z556 107)⟩,⟨Z1241,Z4992,Z1241,Z1241⟩,⟨Z1772,(R (R Z5634 u56 56) u120 120),Z1772,Z1772⟩,⟨(R u49 Z2586 49),Z6781,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z2836 u120 120),Z6969,(R u65 Z126 65)⟩,⟨Z980,Z3616,Z7796,Z980⟩,⟨Z1403,(R (R Z5130 u14 14) u78 78),Z1403,Z1403⟩,⟨Z1991,Z5994,Z1991,Z1991⟩⟩,⟨⟨Z289,Z3073,Z7143,Z289⟩,⟨Z1095,Z3849,Z1095,Z1095⟩,⟨Z1521,Z5244,Z1521,Z1521⟩,⟨(R u43 Z2222 43),Z6342,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z392,Z3241,Z7456,Z392⟩,⟨Z1175,(R (R Z4864 u56 56) u120 120),Z1175,Z1175⟩,⟨Z1614,Z5415,Z1614,Z1614⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6598,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z613 u80 80),Z3460,Z7642,(R Z613 u80 80)⟩,⟨(R Z1279 u17 17),(R (R Z5032 u56 56) u120 120),(R Z1279 u17 17),(R Z1279 u17 17)⟩,⟨(R u107 Z1827 107),Z5669,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2648,(R Z6808 u92 92),Z2648,Z2648⟩⟩⟩,⟨⟨⟨Z166,Z2963,(R Z6999 u92 92),Z166⟩,⟨Z998,Z3675,Z998,Z998⟩,⟨Z1423,(R (R Z5149 u14 14) u78 78),Z1423,Z1423⟩,⟨Z2038,Z6074,Z2038,Z2038⟩⟩,⟨⟨Z323,(R u45 Z3115 45),Z7234,Z323⟩,⟨Z1111,Z3879,Z1111,Z1111⟩,⟨Z1550,(R (R Z5307 u56 56) u120 120),Z1550,Z1550⟩,⟨(R u43 Z2244 43),Z6406,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z455,Z3277,Z7492,Z455⟩,⟨Z1191,(R (R Z4915 u14 14) u78 78),Z1191,Z1191⟩,⟨(R u16 Z1631 16),(R (R Z5484 u56 56) u120 120),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6666,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R Z665 u78 78),Z3505,Z7672,(R Z665 u78 78)⟩,⟨Z1312,(R (R Z5070 u14 14) u78 78),Z1312,Z1312⟩,⟨Z1867,Z5726,Z1867,Z1867⟩,⟨(R Z2679 u120 120),Z6851,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u49 Z2694 49),Z6864,(R u1 Z8 1)⟩,⟨Z764,Z3522,Z7683,Z764⟩,⟨Z1317,(R (R Z5076 u14 14) u78 78),Z1317,Z1317⟩,⟨Z1876,Z5750,Z1876,Z1876⟩⟩,⟨⟨Z175,Z2973,Z7005,Z175⟩,⟨Z1003,Z3684,Z1003,Z1003⟩,⟨Z1428,(R (R Z5155 u14 14) u78 78),Z1428,Z1428⟩,⟨(R Z2047 u111 111),Z6094,(R Z2047 u111 111),(R Z2047 u111 111)⟩⟩,⟨⟨Z332,(R u109 Z3141 109),(R Z7255 u92 92),Z332⟩,⟨Z1119,Z3884,Z1119,Z1119⟩,⟨Z1560,Z5328,Z1560,Z1560⟩,⟨(R u43 Z2252 43),Z6426,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨(R Z480 u14 14),Z3297,Z7508,(R Z480 u14 14)⟩,⟨Z1196,Z4921,Z1196,Z1196⟩,⟨(R u16 Z1639 16),Z5498,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2512 113),Z6690,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2754,Z6897,(R u1 Z40 1)⟩,⟨(R Z906 u17 17),Z3560,(R Z7738 u92 92),(R Z906 u17 17)⟩,⟨Z1341,(R (R (R (R Z5098 u14 14) u56 56) u78 78) u120 120),Z1341,Z1341⟩,⟨(R u109 Z1931 109),Z5793,(R u109 Z1931 109),(R u109 Z1931 109)⟩⟩,⟨⟨Z193,Z2996,Z7074,Z193⟩,⟨Z1034,Z3739,Z1034,Z1034⟩,⟨Z1472,(R (R (R (R Z5179 u14 14) u56 56) u78 78) u120 120),Z1472,Z1472⟩,⟨(R Z2098 u120 120),Z6174,(R Z2098 u120 120),(R Z2098 u120 120)⟩⟩,⟨⟨Z352,Z3182,(R Z7413 u92 92),Z352⟩,⟨Z1138,(R (R Z4760 u14 14) u78 78),Z1138,Z1138⟩,⟨Z1581,Z5362,Z1581,Z1581⟩,⟨(R u45 Z2306 45),(R Z6494 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R Z511 u78 78),Z3328,(R Z7568 u92 92),(R Z511 u78 78)⟩,⟨(R Z1225 u56 56),Z4963,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R (R Z1677 u80 80) u92 92),Z5590,(R (R Z1677 u80 80) u92 92),(R (R Z1677 u80 80) u92 92)⟩,⟨(R u113 Z2551 113),Z6733,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩⟩,⟨⟨⟨Z87,Z2787,Z6947,Z87⟩,⟨Z936,Z3591,(R Z7768 u92 92),Z936⟩,⟨Z1363,(R (R Z5117 u14 14) u78 78),Z1363,Z1363⟩,⟨Z1973,(R Z5915 u92 92),Z1973,Z1973⟩⟩,⟨⟨Z247,(R u107 Z3044 107),Z7109,Z247⟩,⟨Z1071,Z3811,Z1071,Z1071⟩,⟨Z1506,Z5207,Z1506,Z1506⟩,⟨Z2201,Z6294,Z2201,Z2201⟩⟩,⟨⟨(R u16 Z370 16),Z3208,Z7443,(R u16 Z370 16)⟩,⟨Z1154,(R (R Z4809 u56 56) u120 120),Z1154,Z1154⟩,⟨Z1603,Z5391,Z1603,Z1603⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z6554 u92 92),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨Z568,Z3388,Z7600,Z568⟩,⟨(R Z1251 u120 120),Z5002,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z1780 u97 97),(R (R Z5647 u56 56) u120 120),(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨(R u113 Z2602 113),Z6788,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩⟩,⟨⟨⟨Z141,(R u113 Z2924 113),Z6975,Z141⟩,⟨(R Z986 u81 81),Z3635,Z7827,(R Z986 u81 81)⟩,⟨(R Z1410 u92 92),(R (R Z5136 u14 14) u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2006,Z6014,Z2006,Z2006⟩⟩,⟨⟨(R Z297 u78 78),Z3078,(R Z7192 u92 92),(R Z297 u78 78)⟩,⟨Z1100,Z3861,Z1100,Z1100⟩,⟨Z1530,Z5261,Z1530,Z1530⟩,⟨(R u107 Z2228 107),(R Z6362 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R Z403 u80 80),Z3252,Z7464,(R Z403 u80 80)⟩,⟨Z1180,Z4886,Z1180,Z1180⟩,⟨Z1619,Z5431,Z1619,Z1619⟩,⟨(R u112 (R Z2482 u111 111) 112),Z6618,(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩⟩,⟨⟨Z618,Z3472,(R Z7650 u92 92),Z618⟩,⟨Z1292,Z5054,Z1292,Z1292⟩,⟨Z1840,Z5705,Z1840,Z1840⟩,⟨(R Z2654 u56 56),Z6824,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u113 Z2712 113),Z6879,(R u65 Z19 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z3533,(R Z7688 u92 92),(R (R Z774 u80 80) u111 111)⟩,⟨Z1321,(R (R Z5080 u14 14) u78 78),Z1321,Z1321⟩,⟨Z1884,(R (R Z5764 u56 56) u120 120),Z1884,Z1884⟩⟩,⟨⟨Z179,Z2979,Z7018,Z179⟩,⟨Z1007,Z3710,Z1007,Z1007⟩,⟨Z1432,(R (R (R (R Z5161 u14 14) u56 56) u78 78) u120 120),Z1432,Z1432⟩,⟨Z2053,Z6118,Z2053,Z2053⟩⟩,⟨⟨Z340,(R u109 Z3150 109),Z7274,Z340⟩,⟨Z1126,Z4734,Z1126,Z1126⟩,⟨(R Z1569 u78 78),(R (R Z5336 u56 56) u120 120),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u107 Z2272 107),Z6442,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z488,(R u112 Z3306 112),(R Z7526 u92 92),Z488⟩,⟨Z1201,Z4940,Z1201,Z1201⟩,⟨Z1643,(R (R Z5517 u56 56) u120 120),Z1643,Z1643⟩,⟨(R u49 Z2523 49),Z6710,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2769,Z6908,(R u1 Z44 1)⟩,⟨Z921,Z3570,(R Z7745 u92 92),Z921⟩,⟨Z1351,(R (R Z5104 u14 14) u78 78),Z1351,Z1351⟩,⟨Z1950,(R (R Z5824 u56 56) u120 120),Z1950,Z1950⟩⟩,⟨⟨(R u1 Z206 1),(R u43 Z3005 43),Z7083,(R u1 Z206 1)⟩,⟨(R Z1039 u92 92),Z3767,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1488,(R (R (R (R Z5188 u14 14) u56 56) u78 78) u120 120),Z1488,Z1488⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6190,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z356,Z3186,Z7419,Z356⟩,⟨Z1142,(R (R Z4765 u14 14) u78 78),Z1142,Z1142⟩,⟨Z1585,Z5370,Z1585,Z1585⟩,⟨(R u45 Z2311 45),Z6510,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u43 Z531 43),Z3352,Z7574,(R u43 Z531 43)⟩,⟨Z1229,Z4980,Z1229,Z1229⟩,⟨Z1746,Z5614,Z1746,Z1746⟩,⟨(R u113 Z2555 113),Z6751,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2827,Z6960,(R u1 Z100 1)⟩,⟨(R Z959 u17 17),Z3601,Z7778,(R Z959 u17 17)⟩,⟨Z1382,(R (R (R (R Z5123 u14 14) u56 56) u78 78) u120 120),Z1382,Z1382⟩,⟨Z1981,Z5962,Z1981,Z1981⟩⟩,⟨⟨(R Z272 u14 14),Z3053,(R Z7118 u92 92),(R Z272 u14 14)⟩,⟨Z1082,Z3823,Z1082,Z1082⟩,⟨Z1514,Z5216,Z1514,Z1514⟩,⟨Z2205,Z6314,Z2205,Z2205⟩⟩,⟨⟨Z380,Z3216,(R Z7447 u92 92),Z380⟩,⟨Z1158,Z4826,Z1158,Z1158⟩,⟨Z1607,(R (R Z5399 u56 56) u120 120),Z1607,Z1607⟩,⟨(R u45 Z2337 45),Z6570,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z579,Z3418,Z7623,Z579⟩,⟨Z1255,Z5009,Z1255,Z1255⟩,⟨(R u43 Z1789 43),Z5654,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2612 113),Z6794,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩⟩,⟨⟨⟨Z159,(R u113 Z2937 113),Z6981,Z159⟩,⟨Z991,Z3652,Z7845,Z991⟩,⟨Z1416,(R (R Z5140 u14 14) u78 78),Z1416,Z1416⟩,⟨Z2021,Z6034,Z2021,Z2021⟩⟩,⟨⟨Z308,(R Z3100 u92 92),Z7206,Z308⟩,⟨Z1104,Z3866,Z1104,Z1104⟩,⟨(R Z1540 u14 14),(R (R Z5273 u56 56) u120 120),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u107 Z2233 107),Z6378,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨(R u1 Z420 1),(R Z3261 u111 111),Z7480,(R u1 Z420 1)⟩,⟨Z1184,(R (R Z4905 u14 14) u78 78),Z1184,Z1184⟩,⟨Z1623,Z5451,Z1623,Z1623⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),Z6638,(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩⟩,⟨⟨(R u45 Z637 45),Z3493,Z7655,(R u45 Z637 45)⟩,⟨(R Z1305 u81 81),(R (R Z5061 u14 14) u78 78),(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z1850,Z5709,Z1850,Z1850⟩,⟨Z2669,(R Z6839 u92 92),Z2669,Z2669⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u113 Z2719 113),Z6887,(R u65 Z25 65)⟩,⟨(R u16 Z783 16),Z3547,Z7697,(R u16 Z783 16)⟩,⟨Z1325,(R (R Z5086 u14 14) u78 78),Z1325,Z1325⟩,⟨Z1888,(R (R Z5775 u56 56) u120 120),Z1888,Z1888⟩⟩,⟨⟨Z185,Z2988,Z7031,Z185⟩,⟨Z1018,Z3716,Z1018,Z1018⟩,⟨Z1436,(R (R Z5165 u14 14) u78 78),Z1436,Z1436⟩,⟨(R u112 Z2077 112),Z6134,(R u112 Z2077 112),(R u112 Z2077 112)⟩⟩,⟨⟨Z344,Z3165,Z7399,Z344⟩,⟨Z1130,(R (R Z4751 u14 14) u78 78),Z1130,Z1130⟩,⟨Z1573,Z5349,Z1573,Z1573⟩,⟨(R u107 Z2276 107),Z6457,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z500,Z3318,(R Z7530 u92 92),Z500⟩,⟨Z1207,Z4944,Z1207,Z1207⟩,⟨Z1655,Z5529,Z1655,Z1655⟩,⟨(R u49 Z2527 49),Z6717,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2779,Z6933,(R u65 Z64 65)⟩,⟨Z925,Z3578,(R Z7757 u92 92),Z925⟩,⟨(R Z1355 u92 92),(R (R Z5108 u14 14) u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z1961,(R (R Z5834 u56 56) u120 120),Z1961,Z1961⟩⟩,⟨⟨(R u65 Z226 65),(R u43 Z3018 43),Z7090,(R u65 Z226 65)⟩,⟨Z1044,Z3774,Z1044,Z1044⟩,⟨Z1494,(R (R Z5192 u14 14) u78 78),Z1494,Z1494⟩,⟨Z2169,Z6202,Z2169,Z2169⟩⟩,⟨⟨(R u16 Z361 16),Z3197,Z7426,(R u16 Z361 16)⟩,⟨Z1146,Z4772,Z1146,Z1146⟩,⟨Z1589,Z5376,Z1589,Z1589⟩,⟨(R u109 Z2316 109),Z6526,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u107 Z548 107),Z3372,Z7579,(R u107 Z548 107)⟩,⟨Z1235,Z4988,Z1235,Z1235⟩,⟨(R Z1755 u33 33),(R (R Z5628 u56 56) u120 120),(R Z1755 u33 33),(R Z1755 u33 33)⟩,⟨Z2575,Z6762,Z2575,Z2575⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2833,Z6964,(R u65 Z117 65)⟩,⟨Z969,Z3613,Z7790,Z969⟩,⟨Z1398,(R (R Z5127 u14 14) u78 78),Z1398,Z1398⟩,⟨Z1988,Z5982,Z1988,Z1988⟩⟩,⟨⟨Z283,Z3067,(R Z7129 u92 92),Z283⟩,⟨(R Z1091 u81 81),Z3845,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1518,Z5233,Z1518,Z1518⟩,⟨(R u43 Z2213 43),Z6330,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z386,Z3235,(R Z7451 u92 92),Z386⟩,⟨Z1165,Z4851,Z1165,Z1165⟩,⟨Z1611,(R (R Z5412 u56 56) u120 120),Z1611,Z1611⟩,⟨(R u109 Z2360 109),Z6586,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z593,Z3434,Z7629,Z593⟩,⟨(R Z1275 u17 17),Z5023,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨(R u107 Z1815 107),Z5661,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2617 113),Z6802,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨Z163,Z2958,(R Z6992 u92 92),Z163⟩,⟨Z995,Z3671,Z995,Z995⟩,⟨Z1420,(R (R Z5146 u14 14) u78 78),Z1420,Z1420⟩,⟨Z2028,Z6058,Z2028,Z2028⟩⟩,⟨⟨Z318,(R Z3104 u92 92),Z7227,Z318⟩,⟨Z1108,Z3875,Z1108,Z1108⟩,⟨Z1546,Z5295,Z1546,Z1546⟩,⟨(R u107 Z2240 107),Z6394,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R u65 Z440 65),Z3265,Z7485,(R u65 Z440 65)⟩,⟨Z1188,(R (R Z4910 u14 14) u78 78),Z1188,Z1188⟩,⟨Z1627,(R (R Z5469 u56 56) u120 120),Z1627,Z1627⟩,⟨(R u49 Z2495 49),Z6654,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u109 Z660 109),Z3500,Z7663,(R u109 Z660 109)⟩,⟨Z1309,(R (R Z5065 u14 14) u78 78),Z1309,Z1309⟩,⟨Z1859,Z5715,Z1859,Z1859⟩,⟨(R Z2676 u120 120),(R Z6845 u92 92),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2731,(R Z6891 u92 92),(R u1 Z36 1)⟩,⟨Z883,Z3553,(R Z7733 u92 92),Z883⟩,⟨Z1333,(R (R Z5091 u14 14) u78 78),Z1333,Z1333⟩,⟨(R u109 Z1918 109),(R (R Z5784 u56 56) u120 120),(R u109 Z1918 109),(R u109 Z1918 109)⟩⟩,⟨⟨Z189,Z2992,Z7069,Z189⟩,⟨Z1025,Z3722,Z1025,Z1025⟩,⟨Z1466,(R (R Z5170 u14 14) u78 78),Z1466,Z1466⟩,⟨(R u112 Z2086 112),Z6154,(R u112 Z2086 112),(R u112 Z2086 112)⟩⟩,⟨⟨Z348,Z3176,Z7407,Z348⟩,⟨Z1134,(R (R Z4755 u14 14) u78 78),Z1134,Z1134⟩,⟨Z1577,Z5356,Z1577,Z1577⟩,⟨(R u45 Z2298 45),Z6470,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R Z507 u78 78),Z3323,Z7547,(R Z507 u78 78)⟩,⟨Z1218,Z4954,Z1218,Z1218⟩,⟨(R Z1673 u92 92),Z5549,(R Z1673 u92 92),(R Z1673 u92 92)⟩,⟨(R u49 Z2531 49),Z6722,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z2783 u120 120),Z6937,(R u65 Z68 65)⟩,⟨(R Z931 u81 81),Z3583,(R Z7762 u92 92),(R Z931 u81 81)⟩,⟨(R Z1359 u92 92),(R (R Z5113 u14 14) u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z1966,(R (R Z5870 u56 56) u120 120),Z1966,Z1966⟩⟩,⟨⟨(R u65 Z233 65),(R u107 Z3035 107),Z7095,(R u65 Z233 65)⟩,⟨(R Z1065 u17 17),Z3797,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1500,Z5198,Z1500,Z1500⟩,⟨Z2177,Z6218,Z2177,Z2177⟩⟩,⟨⟨Z366,Z3202,(R Z7434 u92 92),Z366⟩,⟨Z1150,Z4787,Z1150,Z1150⟩,⟨Z1599,Z5381,Z1599,Z1599⟩,⟨(R u109 Z2324 109),(R Z6538 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u107 Z557 107),Z3378,(R Z7593 u92 92),(R u107 Z557 107)⟩,⟨Z1244,Z4993,Z1244,Z1244⟩,⟨Z1774,(R (R Z5639 u56 56) u120 120),Z1774,Z1774⟩,⟨(R u49 Z2587 49),Z6782,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z2837 u120 120),Z6970,(R u65 Z127 65)⟩,⟨Z981,Z3619,Z7799,Z981⟩,⟨Z1404,(R (R Z5131 u14 14) u78 78),Z1404,Z1404⟩,⟨Z1992,Z5998,Z1992,Z1992⟩⟩,⟨⟨Z292,Z3074,Z7149,Z292⟩,⟨Z1096,Z3854,Z1096,Z1096⟩,⟨Z1523,Z5247,Z1523,Z1523⟩,⟨(R u43 Z2223 43),Z6346,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z395,Z3242,Z7457,Z395⟩,⟨Z1176,Z4866,Z1176,Z1176⟩,⟨Z1615,Z5416,Z1615,Z1615⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6602,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z3462,(R Z7643 u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1281,(R (R Z5043 u56 56) u120 120),Z1281,Z1281⟩,⟨(R u107 Z1828 107),Z5671,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2650 u56 56),Z6813,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩⟩,⟨⟨⟨Z167,Z2965,(R Z7000 u92 92),Z167⟩,⟨Z999,Z3677,Z999,Z999⟩,⟨Z1424,(R (R Z5150 u14 14) u78 78),Z1424,Z1424⟩,⟨Z2041,Z6078,Z2041,Z2041⟩⟩,⟨⟨Z328,(R u45 Z3121 45),(R Z7238 u92 92),Z328⟩,⟨Z1112,Z3880,Z1112,Z1112⟩,⟨Z1552,(R (R Z5308 u56 56) u120 120),Z1552,Z1552⟩,⟨(R u43 Z2245 43),(R Z6410 u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z459,Z3291,Z7496,Z459⟩,⟨Z1192,(R (R (R (R Z4917 u14 14) u56 56) u78 78) u120 120),Z1192,Z1192⟩,⟨(R u16 Z1633 16),Z5485,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2506 113),Z6674,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z724,Z3506,Z7676,Z724⟩,⟨Z1313,(R (R Z5071 u14 14) u78 78),Z1313,Z1313⟩,⟨Z1869,(R (R Z5728 u56 56) u120 120),Z1869,Z1869⟩,⟨(R Z2680 u120 120),Z6852,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41722 ok41722)
