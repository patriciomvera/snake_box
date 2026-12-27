import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s34744 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539301) (lf 7453277321781414592534) (lf 90117)) (node (lf 12819112095) (lf 9150341748868272947224) (lf 12819112095) (lf 12819112095)) (node (lf 44535120453641) (lf 13690830906) (lf 44535120453641) (lf 44535120453641)) (node (lf 58830516477995) (lf 936842188833816618) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 92919001325701) (lf 1116976279532273688) (lf 7969930276531855818784) (lf 92919001325701)) (node (lf 2751782949) (lf 8855464059666025971736) (lf 2751782949) (lf 2751782949)) (node (lf 53331750412365) (lf 981884780365168694) (lf 53331750412365) (lf 53331750412365)) (node (lf 974965) (lf 7674593206973476683784) (lf 974965) (lf 974965))) (node (node (lf 3288604689) (lf 15033491552) (lf 7453367408067613327408) (lf 3288604689)) (node (lf 12819243183) (lf 11274764328) (lf 12819243183) (lf 12819243183)) (node (lf 66526426882133) (lf 1053954470104891464) (lf 66526426882133) (lf 66526426882133)) (node (lf 3318163) (lf 7453178237092054122508) (lf 3318163) (lf 3318163))) (node (node (lf 1677910037) (lf 1117004867103031372) (lf 1677910037) (lf 1677910037)) (node (lf 69823216705567) (lf 1144014369366392876) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101264032) (lf 9371972926716181774420) (lf 15101264032) (lf 15101264032)) (node (lf 3211577) (lf 7674566191972782178324) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1204359) (lf 3359091) (lf 7969930271034297679894) (lf 1204359)) (node (lf 15100813457) (lf 123155503644696) (lf 15100813457) (lf 15100813457)) (node (lf 120410282221763) (lf 15704342600) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584194661) (lf 5534689829625983565832) (lf 7584194661) (lf 7584194661))) (node (node (lf 1155085) (lf 123154631229468) (lf 1044931881579446308) (lf 1155085)) (node (lf 97318121808009) (lf 3892674588) (lf 97318121808009) (lf 97318121808009)) (node (lf 132506252353741) (lf 8265096208204882935862) (lf 132506252353741) (lf 132506252353741)) (node (lf 1859763) (lf 882780300064096264) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 17046683655) (lf 1044946176975650878) (lf 1812111379)) (node (lf 132503030849705) (lf 1116985074618155048) (lf 132503030849705) (lf 132503030849705)) (node (lf 66526963769369) (lf 1008926169741606984) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211535) (lf 7453232280287582666764) (lf 3211535) (lf 3211535))) (node (node (lf 119307280507029) (lf 123154631229526) (lf 119307280507029) (lf 119307280507029)) (node (lf 12752126112) (lf 1008918473160097836) (lf 12752126112) (lf 12752126112)) (node (lf 15772442787) (lf 1117024657037197398) (lf 15772442787) (lf 15772442787)) (node (lf 3162439) (lf 7453277320681902964756) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483134469) (lf 3506557) (lf 7010510430214329516058) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 1026904284635545624) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12249124497688531386380) (lf 128657088397396) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 140203907735787) (lf 7231799291609604079624) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 139275) (lf 360459) (lf 7453340380972290916390) (lf 139275)) (node (lf 90068884478223274941366282) (lf 17046683676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698586323) (lf 8855464076158700388406) (lf 14698586323) (lf 14698586323)) (node (lf 2089207) (lf 5682263784414951669772) (lf 2089207) (lf 2089207))) (node (node (lf 46731190509587) (lf 1116992772206690358) (lf 1044949476047454278) (lf 46731190509587)) (node (lf 3691307031) (lf 1026913080728797224) (lf 3691307031) (lf 3691307031)) (node (lf 12765696388194831515674) (lf 8634031101774372962380) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3277083) (lf 7969903243938975268876) (lf 3277083) (lf 3277083))) (node (node (lf 50031738740763) (lf 1026943869403299936) (lf 50031738740763) (lf 50031738740763)) (node (lf 55531042021443) (lf 131948912230444) (lf 55531042021443) (lf 55531042021443)) (node (lf 15638225063) (lf 9150666047623862812768) (lf 15638225063) (lf 15638225063)) (node (lf 3539277) (lf 6125012669280108625942) (lf 3539277) (lf 3539277)))) (node (node (node (lf 188423) (lf 10201686040) (lf 972862188216320026) (lf 188423)) (node (lf 88858040197222780681601030) (lf 8855392002071987912728) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6376005711) (lf 139652607492186) (lf 6376005711) (lf 6376005711)) (node (lf 1974385) (lf 7674566185375712411656) (lf 1974385) (lf 1974385))) (node (node (lf 1695883) (lf 1105978) (lf 127554489663526) (lf 1695883)) (node (lf 11068532859376786292748) (lf 1026943867054456860) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 119311307415701) (lf 131948912230458) (lf 119311307415701) (lf 119311307415701)) (node (lf 2089087) (lf 5903633720499123699724) (lf 2089087) (lf 2089087))) (node (node (lf 84022336846697872777953286) (lf 123154631229512) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8120623145) (lf 704556) (lf 8120623145) (lf 8120623145)) (node (lf 69825364451415) (lf 9372062994310682837068) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260711) (lf 675621314274443284) (lf 3260711) (lf 3260711))) (node (node (lf 1279039888305635340) (lf 756688302966538264) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1026937276495052932) (lf 1117024657037197356) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1108016365787725990) (lf 720652914045222924) (lf 1108016365787725990) (lf 1108016365787725990)) (node (lf 3473755) (lf 720658410059857942) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 155659) (lf 3457387) (lf 855766398881218582) (lf 155659)) (node (lf 1318945) (lf 83567715909656) (lf 1318945) (lf 1318945)) (node (lf 48933166948361) (lf 15033172026) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411962059) (lf 127557845344344) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 756683911430455428) (lf 2953019399) (lf 7305658340891777351716) (lf 756683911430455428)) (node (lf 2751782921) (lf 819747494782369820) (lf 2751782921) (lf 2751782921)) (node (lf 62128917192783) (lf 1008906378532159542) (lf 62128917192783) (lf 62128917192783)) (node (lf 974947) (lf 6494019600652427411464) (lf 974947) (lf 974947))) (node (node (lf 10805715085) (lf 15301959780) (lf 7674755358550294872112) (lf 10805715085)) (node (lf 16040452267) (lf 11274993704) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348761) (lf 1008922871206674504) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178761) (lf 6125039685380314759180) (lf 3178761) (lf 3178761))) (node (node (lf 48929945346057) (lf 981901276328181844) (lf 48929945346057) (lf 48929945346057)) (node (lf 96114251522628260181950494) (lf 131948912001068) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1859683) (lf 9372026969911710318676) (lf 1859683) (lf 1859683)) (node (lf 3359035) (lf 6125057704176870785044) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335435) (lf 3408249) (lf 1044953870872805398) (lf 1335435)) (node (lf 2885984291) (lf 136349643374616) (lf 2885984291) (lf 2885984291)) (node (lf 129207314768067) (lf 116561923440716) (lf 129207314768067) (lf 129207314768067)) (node (lf 7315693613) (lf 6493920521460625080328) (lf 7315693613) (lf 7315693613))) (node (node (lf 24740957888517) (lf 139647305891868) (lf 936838888755429412) (lf 24740957888517)) (node (lf 792726454291169416) (lf 131948911886364) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1080987069898670284) (lf 1026920777310191670) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 958565) (lf 891787499318853640) (lf 958565) (lf 958565))) (node (node (lf 10134659219) (lf 100064618414134) (lf 1044943978355015748) (lf 10134659219)) (node (lf 132503030800529) (lf 92364748685352) (lf 132503030800529) (lf 132503030800529)) (node (lf 136903762026649) (lf 1053965465221333064) (lf 136903762026649) (lf 136903762026649)) (node (lf 3326223) (lf 7969759128750899150860) (lf 3326223) (lf 3326223))) (node (node (lf 88520954912905) (lf 131948912230411) (lf 88520954912905) (lf 88520954912905)) (node (lf 5033746499) (lf 1117004865827602476) (lf 5033746499) (lf 5033746499)) (node (lf 13134604257418382426148) (lf 8855446081551400173658) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3293511) (lf 7453367392674450538516) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9463472261) (lf 3408255) (lf 7453250302382673575962) (lf 9463472261)) (node (lf 55528357404677) (lf 1008889885857742872) (lf 55528357404677) (lf 55528357404677)) (node (lf 114912724082829) (lf 14630469718) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175194319) (lf 7969669054559328321544) (lf 16175194319) (lf 16175194319))) (node (node (lf 253963) (lf 116557561364524) (lf 7453367402570055188518) (lf 253963)) (node (lf 1053937981793255562) (lf 128649974464540) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14698569875) (lf 9371999931821271629878) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988264583256) (lf 6272559594774731063308) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 117108257235091) (lf 119856096297018) (lf 7969930299621600002122) (lf 117108257235091)) (node (lf 105015642841239) (lf 8412724196293774934056) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698496154) (lf 1144026463994560588) (lf 14698496154) (lf 14698496154)) (node (lf 3490077) (lf 936825694615896076) (lf 3490077) (lf 3490077))) (node (node (lf 85232590957989897477251082) (lf 1144037459715145824) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 55530236715013) (lf 1080983764853276716) (lf 55530236715013) (lf 55530236715013)) (node (lf 16577798343) (lf 9150666049822886068324) (lf 16577798343) (lf 16577798343)) (node (lf 3375445) (lf 7231817313704694988822) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1237127) (lf 83572212432920) (lf 738678306127511584) (lf 1237127)) (node (lf 10846928735012479320070) (lf 1008889885857857560) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449731147) (lf 136354475212896) (lf 7449731147) (lf 7449731147)) (node (lf 1657386792662171696) (lf 6272631650169745866760) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1433759) (lf 589835) (lf 7453340383171314171946) (lf 1433759)) (node (lf 3288719403) (lf 1117021358502264860) (lf 3288719403) (lf 3288719403)) (node (lf 117112082825364) (lf 1026943867054456890) (lf 117112082825364) (lf 117112082825364)) (node (lf 14093884496544902398014) (lf 7231799293808627335180) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 84023517546408279781031942) (lf 131950455947336) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 171531867439144) (lf 15704342572) (lf 171531867439144) (lf 171531867439144)) (node (lf 105785658223678075989245982) (lf 1053958868151484500) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162411) (lf 7010456383720266088468) (lf 3162411) (lf 3162411))) (node (node (lf 2214846491) (lf 1026904284635299864) (lf 2214846491) (lf 2214846491)) (node (lf 47833655337027) (lf 12214403126) (lf 47833655337027) (lf 47833655337027)) (node (lf 15638241449) (lf 972858891627593748) (lf 15638241449) (lf 15638241449)) (node (lf 3318163) (lf 7453223278585886048278) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548883) (lf 3309935) (lf 7674728322658879438870) (lf 548883)) (node (lf 10625473221738958618640) (lf 1080947480969183256) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1663051) (lf 16643981370) (lf 1663051) (lf 1663051)) (node (lf 130857656139946) (lf 5903588682303826657288) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 106507) (lf 229387) (lf 1044926384021225508) (lf 106507)) (node (lf 3288670217) (lf 981877083783626780) (lf 3288670217) (lf 3288670217)) (node (lf 62128917192777) (lf 1144014369366540342) (lf 62128917192777) (lf 62128917192777)) (node (lf 1007699) (lf 792708307516522504) (lf 1007699) (lf 1007699))) (node (node (lf 11879456905) (lf 15704612970) (lf 8781560002974881234992) (lf 11879456905)) (node (lf 1450033) (lf 128654135607336) (lf 1450033) (lf 1450033)) (node (lf 53332287332425) (lf 1117009263874179144) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293449) (lf 7453205258689818394636) (lf 3293449) (lf 3293449))) (node (node (lf 1677893641) (lf 1053958870366240852) (lf 1677893641) (lf 1677893641)) (node (lf 17114325167) (lf 5771952172) (lf 17114325167) (lf 17114325167)) (node (lf 1876195) (lf 1080987063388209238) (lf 1876195) (lf 1876195)) (node (lf 3506491) (lf 7674584206371291693076) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597603) (lf 3506553) (lf 7231844337501482516506) (lf 1597603)) (node (lf 11476967587) (lf 7822239225953552613400) (lf 11476967587) (lf 11476967587)) (node (lf 8634058123378647646346) (lf 128656551526476) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129856929871) (lf 7674512142180183867400) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 80999653353768227677749252) (lf 92368037019688) (lf 7010528451209908797478) (lf 80999653353768227677749252)) (node (lf 1044931881915941000) (lf 14227767324) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1080987069898670224) (lf 9150566945342316298294) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8121147479) (lf 909801897828368392) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403111059) (lf 981884783653765174) (lf 936856480941473860) (lf 10403111059)) (node (lf 12282388643) (lf 918826688732299304) (lf 12282388643) (lf 12282388643)) (node (lf 1117015867454554264) (lf 1117018059967332424) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3162391) (lf 7969786150348663422988) (lf 3162391) (lf 3162391))) (node (node (lf 720660063086346376) (lf 139647305891926) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15235326147) (lf 1053958868151468076) (lf 15235326147) (lf 15235326147)) (node (lf 128108474179749) (lf 9150612001129799385178) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162443) (lf 7674737328758622568468) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000375941) (lf 3539327) (lf 7453367395972985421850) (lf 10000375941)) (node (lf 125905424130181) (lf 1116976278525247512) (lf 125905424130181) (lf 125905424130181)) (node (lf 936861435992506508) (lf 16107044950) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114718443) (lf 6051225685288554807304) (lf 17114718443) (lf 17114718443))) (node (node (lf 81605370723245044590002182) (lf 128652189450284) (lf 7674755353052736733222) (lf 81605370723245044590002182)) (node (lf 26941055131661) (lf 128649974579228) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544308436063486623812) (lf 1053954470104891450) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16712122584) (lf 7305577262904345001996) (lf 16712122584) (lf 16712122584))) (node (node (lf 116558434312338) (lf 131948912001035) (lf 116558434312338) (lf 116558434312338)) (node (lf 135802505322647) (lf 9371954888128416448552) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690034767) (lf 9150593979034708475980) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244321) (lf 5682272796012252938260) (lf 3244321) (lf 3244321))) (node (node (lf 119857371897994) (lf 1080989264223535204) (lf 119857371897994) (lf 119857371897994)) (node (lf 125908377182403) (lf 1117015860944044076) (lf 125908377182403) (lf 125908377182403)) (node (lf 15235342503) (lf 9372026982006338224234) (lf 15235342503) (lf 15235342503)) (node (lf 3490133) (lf 1044919786011836438) (lf 3490133) (lf 3490133)))) (node (node (node (lf 40134926016521) (lf 83571944112152) (lf 7453250305681208459296) (lf 40134926016521)) (node (lf 11745435815) (lf 1143997876692238360) (lf 11745435815) (lf 11745435815)) (node (lf 14027448523) (lf 136354743648356) (lf 14027448523) (lf 14027448523)) (node (lf 132507192074417) (lf 7453223270889304653832) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1187857) (lf 14227767307) (lf 7674755355251759988778) (lf 1187857)) (node (lf 3154468903) (lf 918826688060948520) (lf 3154468903) (lf 3154468903)) (node (lf 52232775720983) (lf 1144039658134208570) (lf 52232775720983) (lf 52232775720983)) (node (lf 140204243271870) (lf 1044917586317459468) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 6715326495144419672198) (lf 139647037456456) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638576050203) (lf 918834384642424876) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332689952801) (lf 8265123246295321624660) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309867) (lf 7969687075554907602964) (lf 3309867) (lf 3309867))) (node (node (lf 2080595991) (lf 756688305114120216) (lf 2080595991) (lf 2080595991)) (node (lf 12027628456416746422278) (lf 119858981978166) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 136905372803301) (lf 909811795379175450) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473761) (lf 747680007824130070) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 891795195900248086) (lf 1138821)) (node (lf 123705863954585) (lf 112160387203096) (lf 123705863954585) (lf 123705863954585)) (node (lf 99740291233317385855918090) (lf 704584) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7584194667) (lf 7231754255613330292744) (lf 7584194667) (lf 7584194667))) (node (node (lf 1155211) (lf 9328721948) (lf 1044928583044513828) (lf 1155211)) (node (lf 128104447402149) (lf 1080956277062172700) (lf 128104447402149) (lf 128104447402149)) (node (lf 101553901350691461298454544) (lf 8855355989767643299894) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023651) (lf 7305793433487435923464) (lf 2023651) (lf 2023651))) (node (node (lf 14027202705) (lf 16643981319) (lf 7453376422963449479230) (lf 14027202705)) (node (lf 11216124826914795126824) (lf 819747495050919976) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 48933972287513) (lf 128649974693960) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244301) (lf 7453223273088327909388) (lf 3244301) (lf 3244301))) (node (node (lf 5972959257) (lf 1117009265149542484) (lf 5972959257) (lf 5972959257)) (node (lf 1564849) (lf 131948912115756) (lf 1564849) (lf 1564849)) (node (lf 1925347) (lf 1117018059967332438) (lf 1925347) (lf 1925347)) (node (lf 3277119) (lf 1044926382947483668) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1044923084815204378) (lf 1409359877)) (node (lf 12013854883) (lf 8633895965198249279512) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921869) (lf 14227783764) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503521126143666798638) (lf 5682272789415183171592) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 79174300680324) (lf 1053934681110429736) (lf 7453277330577507614758) (lf 79174300680324)) (node (lf 58827831877675) (lf 15301640220) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107603027) (lf 8855446061760190873654) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 972852292611670024) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 1026920779927552054) (lf 7674755370644922777670) (lf 14161240211)) (node (lf 3691405351) (lf 9371864816135868874792) (lf 3691405351) (lf 3691405351)) (node (lf 1794139) (lf 1144050653250650184) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 7674728317161321299980) (lf 3326231) (lf 3326231))) (node (node (lf 972865490711117960) (lf 1080983766665396314) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 14161633475) (lf 119852807929900) (lf 14161633475) (lf 14161633475)) (node (lf 125909249589412) (lf 9372063002007264231514) (lf 125909249589412) (lf 125909249589412)) (node (lf 3375437) (lf 972858889681436692) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221666949) (lf 756688309341978648) (lf 7969903251635556663322) (lf 13221666949)) (node (lf 1026913085091496068) (lf 8412634115505134338072) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 114362968211596) (lf 125358956118106) (lf 114362968211596) (lf 114362968211596)) (node (lf 140203773485231) (lf 6125039683181291503624) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1433745) (lf 136348770959404) (lf 8781559997477323096102) (lf 1433745)) (node (lf 59926403964941) (lf 1008922871206674460) (lf 59926403964941) (lf 59926403964941)) (node (lf 12544308436063486509076) (lf 1008922871206674490) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1007707) (lf 666609716973174796) (lf 1007707) (lf 1007707))) (node (node (lf 1237015) (lf 9060401224) (lf 1237015) (lf 1237015)) (node (lf 1107989974220161174) (lf 475180) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 69825498701911) (lf 9371972922318135263308) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227941) (lf 7305586274501646270484) (lf 3227941) (lf 3227941))) (node (node (lf 18143888236557) (lf 1144042957541720170) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377182341) (lf 1144039658134208556) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365787955398) (lf 909801899774525448) (lf 1108016365787955398) (lf 1108016365787955398)) (node (lf 3490135) (lf 7231844335302459260950) (lf 3490135) (lf 3490135)))) (node (node (node (lf 79791760605864921497911300) (lf 1008889888475185176) (lf 7453376406470775062560) (lf 79791760605864921497911300)) (node (lf 12282355879) (lf 9371927857734559154200) (lf 12282355879) (lf 12282355879)) (node (lf 16040714443) (lf 139653681234026) (lf 16040714443) (lf 16040714443)) (node (lf 132507124957360) (lf 6494001586253917896712) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 5435957261) (lf 1138774) (lf 936842187290312746) (lf 5435957261)) (node (lf 7449468967) (lf 1053934678895329320) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151126) (lf 1144050653250650170) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3187075) (lf 6272586616372495335436) (lf 3187075) (lf 3187075))) (node (node (lf 819742003734659206) (lf 1008918476045942860) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 94905178124557991190806554) (lf 1008906378532012076) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1585320401457250336) (lf 9150593983432754987092) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211569) (lf 7010483405318030360596) (lf 3211569) (lf 3211569))) (node (node (lf 6375596055) (lf 8264898033328603856920) (lf 6375596055) (lf 6375596055)) (node (lf 44535120453701) (lf 131953610063926) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117024664621449384) (lf 909818392448942118) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3391845) (lf 7453250300183650320406) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 155653) (lf 3359083) (lf 792716004097916950) (lf 155653)) (node (lf 10671579287) (lf 9371702677753190219800) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964745) (lf 14227767354) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288176133265261609034) (lf 114357061795920) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 92919001391241) (lf 1143997877296545816) (lf 936836689732173856) (lf 92919001391241)) (node (lf 22542605918217) (lf 9150638986443679940632) (lf 22542605918217) (lf 22542605918217)) (node (lf 62127843434573) (lf 1053942375476838454) (lf 62127843434573) (lf 62127843434573)) (node (lf 958563) (lf 7969741112153366380552) (lf 958563) (lf 958563))) (node (node (lf 5436088337) (lf 15033524320) (lf 7969876242132420296752) (lf 5436088337)) (node (lf 16040468655) (lf 11274879016) (lf 16040468655) (lf 16040468655)) (node (lf 48934106603545) (lf 1080976068271767624) (lf 48934106603545) (lf 48934106603545)) (node (lf 3350935) (lf 7969687071156861091852) (lf 3350935) (lf 3350935))) (node (node (lf 18143619768329) (lf 1144026464867303500) (lf 18143619768329) (lf 18143619768329)) (node (lf 11732412989545260630046) (lf 123151745237036) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101198496) (lf 8855491114249139077204) (lf 15101198496) (lf 15101198496)) (node (lf 3227961) (lf 7969714097152671875092) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1335431) (lf 3391859) (lf 936831192174034966) (lf 1335431)) (node (lf 1008894837821472912) (lf 125354526933016) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 129206375243971) (lf 16107044936) (lf 129206375243971) (lf 129206375243971)) (node (lf 7584194637) (lf 5682263782215928414216) (lf 7584194637) (lf 7584194637))) (node (node (lf 24740957921293) (lf 125353654517788) (lf 7453340379872779288612) (lf 24740957921293)) (node (lf 128104984289445) (lf 4832198684) (lf 128104984289445) (lf 128104984289445)) (node (lf 123709085556881) (lf 9150539923744552026166) (lf 123709085556881) (lf 123709085556881)) (node (lf 1728691) (lf 1044942874816839688) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 17046757502) (lf 936853182406590526) (lf 1812127763)) (node (lf 16174686383) (lf 1144006672785031208) (lf 16174686383) (lf 16174686383)) (node (lf 66526426767385) (lf 1117012562409111624) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244303) (lf 747674510265991180) (lf 3244303) (lf 3244303))) (node (node (lf 88520954929289) (lf 125353654517846) (lf 88520954929289) (lf 88520954929289)) (node (lf 1597507) (lf 1026932871938015276) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 1144046255204073558) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 7969786154746709934100) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 7453232287984164061210) (lf 4630618117)) (node (lf 1351717) (lf 918817891968155672) (lf 1351717) (lf 1351717)) (node (lf 12249124496039062568972) (lf 131955623329876) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507192090831) (lf 7305586267904576503816) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 253969) (lf 1138732) (lf 855775194974240806) (lf 253969)) (node (lf 90068884532267570048622602) (lf 100060390408220) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14295916739) (lf 9150611981338590085174) (lf 14295916739) (lf 14295916739)) (node (lf 17114783927) (lf 5903624713299868942348) (lf 17114783927) (lf 17114783927))) (node (node (lf 46731190542357) (lf 1116992772475125814) (lf 972886377472131142) (lf 46731190542357)) (node (lf 7986405399) (lf 1116985074618384424) (lf 7986405399) (lf 7986405399)) (node (lf 120410684874907) (lf 8855392030659290234956) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293467) (lf 909804096851623948) (lf 3293467) (lf 3293467))) (node (node (lf 50031738707987) (lf 1080987064931844192) (lf 50031738707987) (lf 50031738707987)) (node (lf 46734412161093) (lf 136347495612460) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577847529) (lf 9372026976508780085344) (lf 16577847529) (lf 16577847529)) (node (lf 3178833) (lf 6272586621870053474326) (lf 3178833) (lf 3178833)))) (node (node (node (lf 319495) (lf 819738704393715736) (lf 6125057710773940551712) (lf 319495)) (node (lf 10846892702916925472774) (lf 9150539907251877609496) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7449747535) (lf 125359358771296) (lf 7449747535) (lf 7449747535)) (node (lf 62129856946257) (lf 720650713478463496) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1302663) (lf 475147) (lf 7453277332776530870314) (lf 1302663)) (node (lf 11068532857727317475340) (lf 1053967664244621340) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 118761551708356) (lf 136347495612474) (lf 118761551708356) (lf 118761551708356)) (node (lf 69826438225983) (lf 6051207673089068548108) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84023517438318590189256710) (lf 125353654517832) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8120623129) (lf 14630469676) (lf 8120623129) (lf 8120623129)) (node (lf 69825364451407) (lf 981901273039814740) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309863) (lf 1044917586854330388) (lf 3309863) (lf 3309863))) (node (node (lf 1279038238836817932) (lf 10200776728) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1026937276964839556) (lf 1144046255204073516) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1108016365385072806) (lf 936825696159399948) (lf 1108016365385072806) (lf 1108016365385072806)) (node (lf 3490139) (lf 1044923084546768918) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286731) (lf 3162479) (lf 1044939577221431318) (lf 286731)) (node (lf 53328528793629) (lf 83568655433752) (lf 53328528793629) (lf 53328528793629)) (node (lf 48933703852041) (lf 15301640250) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407411765419) (lf 130849736343646) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 756688309476966532) (lf 2953019403) (lf 7453232293481722200100) (lf 756688309476966532)) (node (lf 3288670245) (lf 92362869375004) (lf 3288670245) (lf 3288670245)) (node (lf 53331750395977) (lf 1026920777310076982) (lf 53331750395977) (lf 53331750395977)) (node (lf 974931) (lf 7453250292487068925960) (lf 974931) (lf 974931))) (node (node (lf 11879456909) (lf 15704342535) (lf 7969903263730184568880) (lf 11879456909)) (node (lf 12819226791) (lf 119858042454056) (lf 12819226791) (lf 12819226791)) (node (lf 66526426882121) (lf 1026937269984591944) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211529) (lf 7010483400919983849484) (lf 3211529) (lf 3211529))) (node (node (lf 5972893719) (lf 1008922873824018516) (lf 5972893719) (lf 5972893719)) (node (lf 12819292335) (lf 136347495383084) (lf 12819292335) (lf 12819292335)) (node (lf 7181475939) (lf 1080983764853276758) (lf 7181475939) (lf 7181475939)) (node (lf 3391803) (lf 6493992585651732906004) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597579) (lf 3424633) (lf 6051252716781923729434) (lf 1597579)) (node (lf 2886000675) (lf 139648178307096) (lf 2886000675) (lf 2886000675)) (node (lf 8043708269824413548682) (lf 13690912844) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315497005) (lf 7231790284410349322248) (lf 7315497005) (lf 7315497005))) (node (node (lf 42333143932933) (lf 11275395112) (lf 1044949473765752868) (lf 42333143932933)) (node (lf 1044931881915957412) (lf 136347495268380) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1008921229322190992) (lf 1080963973643943990) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958549) (lf 1044943974328483848) (lf 958549) (lf 958549))) (node (node (lf 10403094675) (lf 918834388870463542) (lf 7674755369545411149892) (lf 10403094675)) (node (lf 16174686353) (lf 1008898681950765096) (lf 16174686353) (lf 16174686353)) (node (lf 136904298930329) (lf 1117015860944044104) (lf 136904298930329) (lf 136904298930329)) (node (lf 3178773) (lf 765688908775505932) (lf 3178773) (lf 3178773))) (node (node (lf 119307817394325) (lf 136348502523990) (lf 119307817394325) (lf 119307817394325)) (node (lf 13356277955) (lf 1144026463994478636) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 9150593986731289870426) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342663) (lf 7674728321559367811092) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000343173) (lf 3441023) (lf 765696605356900378) (lf 10000343173)) (node (lf 10773096719422698307588) (lf 1026904284635660312) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 112713566560397) (lf 15033172054) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194287) (lf 675614717204676616) (lf 16175194287) (lf 16175194287))) (node (node (lf 385055) (lf 9328836652) (lf 7674728331454972461094) (lf 385055)) (node (lf 128654538793098) (lf 5771952156) (lf 128654538793098) (lf 128654538793098)) (node (lf 981901281160872082) (lf 9372026953419035902006) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 136905775456473) (lf 6493920523659648335884) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 117108257235077) (lf 123154631229498) (lf 972891875030270032) (lf 117108257235077)) (node (lf 100617327796375) (lf 8634085125178692206632) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410617757850) (lf 8412697194487219961932) (lf 120410617757850) (lf 120410617757850)) (node (lf 3522845) (lf 1044949472155140108) (lf 3522845) (lf 3522845))) (node (node (lf 85232590957989897410068490) (lf 1144037459983581280) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042086981) (lf 1117012562409111596) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577798311) (lf 9372026978707803340900) (lf 16577798311) (lf 16577798311)) (node (lf 3391829) (lf 7453178242589612261398) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1368199) (lf 918817896196046872) (lf 7010510433512864399392) (lf 1368199)) (node (lf 100616656707747) (lf 1026904284635775000) (lf 100616656707747) (lf 100616656707747)) (node (lf 6375989319) (lf 139653010145376) (lf 6375989319) (lf 6375989319)) (node (lf 1657386792661942320) (lf 6493992579054663139336) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1695903) (lf 1138760) (lf 7453367404769078444074) (lf 1695903)) (node (lf 3288719399) (lf 1117024657037197340) (lf 3288719399) (lf 3288719399)) (node (lf 118761551593620) (lf 1144037459110920250) (lf 118761551593620) (lf 118761551593620)) (node (lf 14093884496544365527102) (lf 7453160222693544607756) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 100615582834835) (lf 131948912115723) (lf 100615582834835) (lf 100615582834835)) (node (lf 171531867439128) (lf 16107044908) (lf 171531867439128) (lf 171531867439128)) (node (lf 1843297) (lf 1080980466318360660) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 7231817312605183361044) (lf 3195179) (lf 3195179))) (node (node (lf 2214846487) (lf 1080947480969052184) (lf 2214846487) (lf 2214846487)) (node (lf 47834058006599) (lf 112162400469046) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712081641) (lf 972859990736568342) (lf 16712081641) (lf 16712081641)) (node (lf 3375457) (lf 738672808569372694) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548899) (lf 3342703) (lf 1044942875756363798) (lf 548899)) (node (lf 87046200935750735069642768) (lf 100065759117336) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 58829979623499) (lf 17046683706) (lf 58829979623499) (lf 58829979623499)) (node (lf 130857655943338) (lf 6051162634893771505672) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 221195) (lf 1138716) (lf 7231889378995314442276) (lf 221195)) (node (lf 10920688686960707141640) (lf 1008898681950502940) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 101553310987325458780586000) (lf 8265060179407863906358) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811091) (lf 1044931879700398088) (lf 811091) (lf 811091))) (node (node (lf 14026940553) (lf 16107233392) (lf 1044953872617635888) (lf 14026940553)) (node (lf 62125695672361) (lf 131952670539816) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526963769429) (lf 119852807929928) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326217) (lf 7969714092754625363980) (lf 3326217) (lf 3326217))) (node (node (lf 5972893717) (lf 1080980467862077524) (lf 5972893717) (lf 5972893717)) (node (lf 17114325151) (lf 123151745351724) (lf 17114325151) (lf 17114325151)) (node (lf 15772459235) (lf 1117015860944044118) (lf 15772459235) (lf 15772459235)) (node (lf 3522875) (lf 7969732111551181389844) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7305631313796454940698) (lf 7158066364012550996100)) (node (lf 12013838499) (lf 819738700836945944) (lf 12013838499) (lf 12013838499)) (node (lf 8634058124478159274122) (lf 131955086458956) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826572574799) (lf 7969660047360073564168) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 81000833945388945089052676) (lf 92368305455144) (lf 7453250308979743342630) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 704540) (lf 1400875) (lf 1400875)) (node (lf 1080987069898653840) (lf 9371927874227233570870) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8121147447) (lf 7969930263337716285448) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 1008906381149601846) (lf 1044949475913236548) (lf 12013723795)) (node (lf 12282388627) (lf 8265060171711282511912) (lf 12282388627) (lf 12282388627)) (node (lf 136354006204568) (lf 1144039658134208584) (lf 136354006204568) (lf 136354006204568)) (node (lf 3227927) (lf 1044931879968833548) (lf 3227927) (lf 3227927))) (node (node (lf 972865490711134356) (lf 1008926172627337306) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 13624729795) (lf 1080980466318344236) (lf 13624729795) (lf 13624729795)) (node (lf 127558718603460) (lf 9150639022727563657306) (lf 127558718603460) (lf 127558718603460)) (node (lf 3195211) (lf 891794096388620308) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074117765) (lf 119856096296967) (lf 7674728324857902694426) (lf 11074117765)) (node (lf 92370051022980) (lf 1143997876692123672) (lf 92370051022980) (lf 92370051022980)) (node (lf 936861435992506508) (lf 16643981398) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16040943823) (lf 7453178234893030866952) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187979) (lf 131950455947308) (lf 7969903258232626429990) (lf 1187979)) (node (lf 59926672416811) (lf 136347495497756) (lf 59926672416811) (lf 59926672416811)) (node (lf 12544308436063486623764) (lf 1080976068271767610) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16712007896) (lf 7453151215494289850380) (lf 16712007896) (lf 16712007896))) (node (node (lf 954846693886673028) (lf 112159514787912) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135801968320663) (lf 8855464068462118993960) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825498701915) (lf 8634103159368411021388) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277089) (lf 5903633724897170210836) (lf 3277089) (lf 3277089))) (node (node (lf 119857170497674) (lf 1117018061242564708) (lf 119857170497674) (lf 119857170497674)) (node (lf 125908377247941) (lf 1053967664244621356) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577847463) (lf 9372063010803357253738) (lf 16577847463) (lf 16577847463)) (node (lf 3359063) (lf 6051252714582900473878) (lf 3359063) (lf 3359063)))) (node (node (node (lf 40134926082057) (lf 83572212547608) (lf 7453277327278972731424) (lf 40134926082057)) (node (lf 12282306727) (lf 8265123213309972791320) (lf 12282306727) (lf 12282306727)) (node (lf 14027448519) (lf 139653278580836) (lf 14027448519) (lf 14027448519)) (node (lf 132507191877809) (lf 7674584199774221926408) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1140957193) (lf 14228217940) (lf 7969903260431649685546) (lf 1140957193)) (node (lf 4228243499) (lf 92364748455976) (lf 4228243499) (lf 4228243499)) (node (lf 48934106488855) (lf 1117021358502264890) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114775742) (lf 5903651734897633214476) (lf 17114775742) (lf 17114775742))) (node (node (lf 711652314142883974) (lf 954875280517398604) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11585104751532957909034) (lf 954863182198259756) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332287299617) (lf 8412724220483030745172) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457325) (lf 1044919785877618708) (lf 3457325) (lf 3457325))) (node (node (lf 4228112411) (lf 7527028270378879615000) (lf 4228112411) (lf 4228112411)) (node (lf 12027664488512367419398) (lf 123157516910646) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 132506789388457) (lf 84670247845914) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490145) (lf 1044926383081701398) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 7674755344256643710998) (lf 1204357)) (node (lf 15100813471) (lf 116558433779736) (lf 15100813471) (lf 15100813471)) (node (lf 99740291233317385788735498) (lf 14630469704) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742821) (lf 7453115184498247565320) (lf 7315742821) (lf 7315742821))) (node (node (lf 1269899) (lf 116557561364508) (lf 7453277329477995986980) (lf 1269899)) (node (lf 97318121824393) (lf 1144006672784883740) (lf 97318121824393) (lf 97318121824393)) (node (lf 123709085573325) (lf 9150503894947532996662) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023635) (lf 7453367386077380771848) (lf 2023635) (lf 2023635))) (node (node (lf 7674638256168252833928) (lf 16644104312) (lf 7674755366246876266558) (lf 7674638256168252833928)) (node (lf 91882494582086001678942224) (lf 819747495990444072) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526426865689) (lf 131948912230472) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260685) (lf 7969732107153134878732) (lf 3260685) (lf 3260685))) (node (node (lf 5972893705) (lf 119855827861590) (lf 5972893705) (lf 5972893705)) (node (lf 1564833) (lf 136347495497772) (lf 1564833) (lf 1564833)) (node (lf 1859779) (lf 1144039658134208598) (lf 1859779) (lf 1859779)) (node (lf 3309887) (lf 8781397857995132813332) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 7453223280784909303834) (lf 2483101701)) (node (lf 15235080355) (lf 8855256894083166552088) (lf 15235080355) (lf 15235080355)) (node (lf 42336231399437) (lf 119860995244116) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503584177088541343790) (lf 5903633718300100444168) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 918813498284261508) (lf 1080956278606266408) (lf 7969786164642314584102) (lf 918813498284261508)) (node (lf 58827831894059) (lf 15704342556) (lf 58827831894059) (lf 58827831894059)) (node (lf 5704933443) (lf 9150593966940080570422) (lf 5704933443) (lf 5704933443)) (node (lf 17114800375) (lf 1044953869933281288) (lf 17114800375) (lf 17114800375))) (node (node (lf 7748434236364146507923) (lf 1053942377691824182) (lf 7969903275824812474438) (lf 7748434236364146507923)) (node (lf 3691405335) (lf 8265096200508301541416) (lf 3691405335) (lf 3691405335)) (node (lf 52232909840411) (lf 954875276960628812) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162395) (lf 1044942875085275148) (lf 3162395) (lf 3162395))) (node (node (lf 1269787) (lf 1117012563684425818) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 123151745466412) (lf 15235375299) (lf 15235375299)) (node (lf 127558718357668) (lf 8855464099248444571744) (lf 127558718357668) (lf 127558718357668)) (node (lf 3391821) (lf 1044953870738587668) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221798021) (lf 83571943768088) (lf 909811793433018394) (lf 13221798021)) (node (lf 125355399856260) (lf 8855355973274968883224) (lf 125355399856260) (lf 125355399856260)) (node (lf 1695823) (lf 128657491050586) (lf 1695823) (lf 1695823)) (node (lf 17114718415) (lf 7231844327605877866504) (lf 17114718415) (lf 17114718415))) (node (node (lf 1695889) (lf 12214919222) (lf 936839988267057190) (lf 1695889)) (node (lf 26941055082509) (lf 1117009263874179100) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530437) (lf 1117009263874179130) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007675) (lf 1044916486805815308) (lf 1007675) (lf 1007675))) (node (node (lf 30238247673875) (lf 9328836680) (lf 30238247673875) (lf 30238247673875)) (node (lf 1107986125593821334) (lf 589868) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332690001951) (lf 8855491109851092566092) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162407) (lf 7453160227091591118868) (lf 3162407) (lf 3162407))) (node (node (lf 15944730714125) (lf 1117024658312331376) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026937276964839618) (lf 1080992560946429996) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1108016365787955366) (lf 666609718516678668) (lf 1108016365787955366) (lf 1108016365787955366)) (node (lf 3359067) (lf 7305631311597431685142) (lf 3359067) (lf 3359067)))) (node (node (node (lf 79791760605869319544422404) (lf 1008889888743620632) (lf 7674755349754201849888) (lf 79791760605869319544422404)) (node (lf 6715398561535624495238) (lf 8855446045267516456984) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16040714439) (lf 136355548954736) (lf 16040714439) (lf 16040714439)) (node (lf 1085498367650955440) (lf 7231871349203642138632) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 2214731785) (lf 14630838362) (lf 7453340386469849055280) (lf 2214731785)) (node (lf 7449600047) (lf 1080956277062205480) (lf 7449600047) (lf 7449600047)) (node (lf 1777753) (lf 954875276826345544) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 7010456379322219577356) (lf 3195139) (lf 3195139))) (node (node (lf 1253401) (lf 1026932874555457612) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 1026920777309929516) (lf 1564735) (lf 1564735)) (node (lf 1585320401054597152) (lf 9371954912317672259668) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244337) (lf 7231844334202947633172) (lf 3244337) (lf 3244337))) (node (node (lf 6375858207) (lf 8412471985918548705304) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964805) (lf 136351656640566) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925227) (lf 936839989810561062) (lf 1925227) (lf 1925227)) (node (lf 3424613) (lf 7969759134248457289750) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 286725) (lf 3391851) (lf 1044931880639922198) (lf 286725)) (node (lf 12819095707) (lf 10200907800) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852101) (lf 704570) (lf 48933703852101) (lf 48933703852101)) (node (lf 109412288176133265261609002) (lf 127557308473424) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 6198790635083801870468) (lf 1143997877564981272) (lf 972865486751203360) (lf 6198790635083801870468)) (node (lf 3288670247) (lf 9372062965723380514840) (lf 3288670247) (lf 3288670247)) (node (lf 53331750412361) (lf 954863182198407222) (lf 53331750412361) (lf 53331750412361)) (node (lf 958547) (lf 747672311242735624) (lf 958547) (lf 958547))) (node (node (lf 5436219409) (lf 15301927012) (lf 7453376415266868084784) (lf 5436219409)) (node (lf 11745452199) (lf 112161460944936) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348809) (lf 1117004865827602504) (lf 53332287348809) (lf 53332287348809)) (node (lf 3482023) (lf 693631314737446924) (lf 3482023) (lf 3482023))) (node (node (lf 2214797335) (lf 116554004594699) (lf 2214797335) (lf 2214797335)) (node (lf 11732696719070832476190) (lf 125351036928044) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 123709555343520) (lf 9150639019429028773972) (lf 123709555343520) (lf 123709555343520)) (node (lf 3277113) (lf 720657310548230164) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597575) (lf 3252619) (lf 1044949472826228758) (lf 1597575)) (node (lf 1335331) (lf 128653061865496) (lf 1335331) (lf 1335331)) (node (lf 129207314784459) (lf 16643981384) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584194605) (lf 5903624711100845686792) (lf 7584194605) (lf 7584194605))) (node (node (lf 42333143965709) (lf 128652189450268) (lf 1044939578160955428) (lf 42333143965709)) (node (lf 128104447385737) (lf 5771722780) (lf 128104447385737) (lf 128104447385737)) (node (lf 132505178579089) (lf 9371900852629469298742) (lf 132505178579089) (lf 132505178579089)) (node (lf 135255098540210) (lf 7674737322161552801800) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 3422740499) (lf 17046683659) (lf 7674737355146901635140) (lf 3422740499)) (node (lf 11879653521) (lf 918826688061177896) (lf 11879653521) (lf 11879653521)) (node (lf 136904298930389) (lf 1144034160575987784) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260687) (lf 1044926382410612748) (lf 3260687) (lf 3260687))) (node (node (lf 119307817394327) (lf 128652189450326) (lf 119307817394327) (lf 119307817394327)) (node (lf 4765294659) (lf 1053954470104891436) (lf 4765294659) (lf 4765294659)) (node (lf 59930162520133) (lf 1144050653250650198) (lf 59930162520133) (lf 59930162520133)) (node (lf 3227975) (lf 7453340371076686266388) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483200005) (lf 3359103) (lf 747682206847385626) (lf 2483200005)) (node (lf 55528357404707) (lf 954846689523990552) (lf 55528357404707) (lf 55528357404707)) (node (lf 12249124497688531337228) (lf 136353669906516) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 132507192090799) (lf 7453160220494521352200) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 385041) (lf 100064886702124) (lf 1044939578295173158) (lf 385041)) (node (lf 90068884532267569981440010) (lf 1008906378532012060) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295916691) (lf 8855491097756464660534) (lf 14295916691) (lf 14295916691)) (node (lf 2023607) (lf 6051198665889813790732) (lf 2023607) (lf 2023607))) (node (node (lf 10182728842672787832836) (lf 1144014370239397942) (lf 1044953874094030918) (lf 10182728842672787832836)) (node (lf 34638307581975) (lf 1144006672785260584) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698561738) (lf 9150539935839179931724) (lf 14698561738) (lf 14698561738)) (node (lf 3375389) (lf 1044946173620207628) (lf 3375389) (lf 3375389))) (node (node (lf 85231410240267290920763402) (lf 1080987063388209163) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55530505183301) (lf 139646433148972) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040927431) (lf 9372063005305799114848) (lf 16040927431) (lf 16040927431)) (node (lf 3244369) (lf 6493947550754970746902) (lf 3244369) (lf 3244369)))) (node (node (node (lf 581639) (lf 83572212318232) (lf 6493992592248802672672) (lf 581639)) (node (lf 10846928731713944436742) (lf 9371900836136794882072) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5302214727) (lf 128657893703776) (lf 5302214727) (lf 5302214727)) (node (lf 62129856716849) (lf 1044923083607244808) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433735) (lf 1138746) (lf 7969786166841337839658) (lf 1433735)) (node (lf 11068532859376786243596) (lf 1080989262411497500) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 118761551708308) (lf 1117012562409111610) (lf 118761551708308) (lf 118761551708308)) (node (lf 14093884496544902529118) (lf 6272568601973985820684) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 84023517546404981246148614) (lf 128652189450312) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8120508441) (lf 15033172012) (lf 8120508441) (lf 8120508441)) (node (lf 105785658228184424664121374) (lf 1008922871206690900) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326247) (lf 6051225691885624573972) (lf 3326247) (lf 3326247))) (node (node (lf 1279039888305586188) (lf 83567715778584) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1630279) (lf 1144050653250650156) (lf 1630279) (lf 1630279)) (node (lf 16175145189) (lf 936825696562053132) (lf 16175145189) (lf 16175145189)) (node (lf 3539291) (lf 6272631657866327261206) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548875) (lf 3260783) (lf 7305793441184017317910) (lf 548875)) (node (lf 53328528777241) (lf 1008889885857513496) (lf 53328528777241) (lf 53328528777241)) (node (lf 12101460469257547055112) (lf 15704342586) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 129207851638955) (lf 5460866824533992112136) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 756688309946753158) (lf 9328492572) (lf 7674593222366639472676) (lf 756688309946753158)) (node (lf 26940786647049) (lf 92363808899100) (lf 26940786647049) (lf 26940786647049)) (node (lf 62127843418185) (lf 1080963973643829302) (lf 62127843418185) (lf 62127843418185)) (node (lf 974899) (lf 7453277314084833198088) (lf 974899) (lf 974899))) (node (node (lf 14026940557) (lf 15704580202) (lf 909823888060923952) (lf 14026940557)) (node (lf 16040452263) (lf 123156577386536) (lf 16040452263) (lf 16040452263)) (node (lf 48934106505241) (lf 1053958868151468104) (lf 48934106505241) (lf 48934106505241)) (node (lf 3227913) (lf 7231844329804901122060) (lf 3227913) (lf 3227913))) (node (node (lf 18143619751945) (lf 1008922874092453972) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819292319) (lf 112155286896684) (lf 12819292319) (lf 12819292319)) (node (lf 6778806339) (lf 1117012562409111638) (lf 6778806339) (lf 6778806339)) (node (lf 3440955) (lf 7305649324896429572116) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335443) (lf 3449251) (lf 6125039693076896153626) (lf 1335443)) (node (lf 6644129827) (lf 819738699897421848) (lf 6644129827) (lf 6644129827)) (node (lf 8634004080183119200394) (lf 123158993305676) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1957999) (lf 7305577260705321746440) (lf 1957999) (lf 1957999))) (node (node (lf 42334217674757) (lf 11274616843) (lf 1044953871812329508) (lf 42334217674757)) (node (lf 1044928033423917192) (lf 12214255644) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1080978823360118928) (lf 1116992771199778870) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023543) (lf 7674755336560062316552) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 954863185889493046) (lf 7969903274725300846660) (lf 12013707411)) (node (lf 1080961229026295952) (lf 1026913080728682536) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 136354476007636) (lf 1144037459110920264) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195157) (lf 1044928581433901068) (lf 3195157) (lf 3195157))) (node (node (lf 119307280490633) (lf 136348770959446) (lf 119307280490633) (lf 119307280490633)) (node (lf 13624713411) (lf 116554004594732) (lf 13624713411) (lf 13624713411)) (node (lf 13134604257418382180388) (lf 8634103167064992415834) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3408201) (lf 7969876226739257507860) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11074084997) (lf 3473791) (lf 7453277323980437848090) (lf 11074084997)) (node (lf 10773348921001831055364) (lf 1053925882802536472) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912724033677) (lf 15301640278) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203907735759) (lf 1044917586049024008) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 647199) (lf 119856096297004) (lf 7453376409769309945894) (lf 647199)) (node (lf 128654337392778) (lf 123151745351708) (lf 128654337392778) (lf 128654337392778)) (node (lf 1744981) (lf 9372062982216054931510) (lf 1744981) (lf 1744981)) (node (lf 136905708339416) (lf 7010429357724455305228) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 83572884127876) (lf 125353654517818) (lf 1044953874765119568) (lf 83572884127876)) (node (lf 105015642742935) (lf 8855446054063609479208) (lf 105015642742935) (lf 105015642742935)) (node (lf 120410617757850) (lf 8855419052257054507084) (lf 120410617757850) (lf 120410617757850)) (node (lf 3178785) (lf 972854491634925580) (lf 3178785) (lf 3178785))) (node (node (lf 120407194820755) (lf 1053967666459263076) (lf 120407194820755) (lf 120407194820755)) (node (lf 117111747289283) (lf 1026943867054456876) (lf 117111747289283) (lf 117111747289283)) (node (lf 15637995687) (lf 9372063007504822370404) (lf 15637995687) (lf 15637995687)) (node (lf 3424597) (lf 7674539171474529533974) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1630343) (lf 954846692946640920) (lf 7453232291282698944544) (lf 1630343)) (node (lf 11342766243) (lf 1080947480969527320) (lf 11342766243) (lf 11342766243)) (node (lf 7449731143) (lf 128658162139236) (lf 7449731143) (lf 7449731143)) (node (lf 1657386792527724592) (lf 7231862342004387381256) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1695919) (lf 13690830859) (lf 7674728333653995716650) (lf 1695919)) (node (lf 4228259887) (lf 1144046255204073500) (lf 4228259887) (lf 4228259887)) (node (lf 48934106587159) (lf 1053967664244621370) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204310388927) (lf 7674521151578461880332) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 100615985504407) (lf 131950724382792) (lf 100615985504407) (lf 100615985504407)) (node (lf 1405189058061467672) (lf 16643981356) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 53332690018385) (lf 1117009263874195540) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244331) (lf 7305604288900155785236) (lf 3244331) (lf 3244331))) (node (node (lf 4228128799) (lf 92369177608216) (lf 4228128799) (lf 4228128799)) (node (lf 47834057990211) (lf 116560447045686) (lf 47834057990211) (lf 47834057990211)) (node (lf 16175145129) (lf 765696606900404250) (lf 16175145129) (lf 16175145129)) (node (lf 3408225) (lf 1044925283570057238) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 7453376400973216923670) (lf 77978150488493595035746308)) (node (lf 10625756950164884619280) (lf 10201022488) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 99739700883462732043010058) (lf 13690830920) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 129207784521898) (lf 6272523563778688778248) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 352267) (lf 100064886702108) (lf 7453250307880231714852) (lf 352267)) (node (lf 97318121824421) (lf 1026913080728420380) (lf 97318121824421) (lf 97318121824421)) (node (lf 101553901283135817486237712) (lf 8412634131997808754742) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 679987) (lf 7453340364479616499720) (lf 679987) (lf 679987))) (node (node (lf 11879587985) (lf 16107044875) (lf 127555160752176) (lf 11879587985)) (node (lf 62125695672337) (lf 136350717116456) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332287332377) (lf 123151745466440) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178765) (lf 6272631652368769122316) (lf 3178765) (lf 3178765))) (node (node (lf 2214797321) (lf 1117009263874179079) (lf 2214797321) (lf 2214797321)) (node (lf 140200551833759) (lf 125351037042732) (lf 140200551833759) (lf 140200551833759)) (node (lf 15369789635) (lf 1144037459110920278) (lf 15369789635) (lf 15369789635)) (node (lf 3211583) (lf 738671709057744916) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1089541) (lf 3219847) (lf 7453205266386399789082) (lf 1089541)) (node (lf 15235063971) (lf 8264961083723387158552) (lf 15235063971) (lf 15235063971)) (node (lf 1679437) (lf 136353133035596) (lf 1679437) (lf 1679437)) (node (lf 69826572574767) (lf 666607517949919240) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 81000834017446539126980612) (lf 918826692289069096) (lf 765703202426667046) (lf 81000834017446539126980612)) (node (lf 32438747504683) (lf 14630469660) (lf 32438747504683) (lf 32438747504683)) (node (lf 1728595) (lf 8412724203990356328502) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 936823495592640520) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161207443) (lf 1008906381418037302) (lf 972885277960503364) (lf 14161207443)) (node (lf 100067571941522) (lf 8412634124301227360296) (lf 100067571941522) (lf 100067571941522)) (node (lf 136354476007576) (lf 1080992560946430024) (lf 136354476007576) (lf 136354476007576)) (node (lf 3277079) (lf 7453340366678639755276) (lf 3277079) (lf 3277079))) (node (node (lf 972861642219094152) (lf 1026940571136852058) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 14161600707) (lf 1117009263874179116) (lf 14161600707) (lf 14161600707)) (node (lf 127558718603428) (lf 9150666044325327929434) (lf 127558718603428) (lf 127558718603428)) (node (lf 3260747) (lf 7674755343157132083220) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221601413) (lf 83564762955787) (lf 7453376403172240179226) (lf 13221601413)) (node (lf 125355601207458) (lf 918817892639277080) (lf 125355601207458) (lf 125355601207458)) (node (lf 114362968260748) (lf 17046683734) (lf 114362968260748) (lf 114362968260748)) (node (lf 16040943791) (lf 1044919785072312328) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187975) (lf 131950724382764) (lf 909818390502785062) (lf 1187975)) (node (lf 24741897609229) (lf 1026932871938015260) (lf 24741897609229) (lf 24741897609229)) (node (lf 102762974708232082422267924) (lf 1117004865827602490) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1040507) (lf 7674512144379207122956) (lf 1040507) (lf 1040507))) (node (node (lf 116558232961156) (lf 116557292929096) (lf 116558232961156) (lf 116558232961156)) (node (lf 855784546461073558) (lf 9371972902526925963304) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332690034719) (lf 8855464088253328293964) (lf 53332690034719) (lf 53332690034719)) (node (lf 3293473) (lf 6272568606372032331796) (lf 3293473) (lf 3293473))) (node (node (lf 981871590588432522) (lf 1080992562758418538) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111747289221) (lf 1080989262411497516) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040648871) (lf 9372063014101892137072) (lf 16040648871) (lf 16040648871)) (node (lf 3408215) (lf 6272613643467817746454) (lf 3408215) (lf 3408215)))) (node (node (node (lf 79790579942186610048679940) (lf 981868287690473483) (lf 7453340377673756033056) (lf 79790579942186610048679940)) (node (lf 11745419427) (lf 8412697165899917639704) (lf 11745419427) (lf 11745419427)) (node (lf 16040730831) (lf 131957099724906) (lf 16040730831) (lf 16040730831)) (node (lf 132506789224625) (lf 738665111987978248) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214731789) (lf 1106006) (lf 909820589526040618) (lf 2214731789)) (node (lf 7449468971) (lf 1008898681950535720) (lf 7449468971) (lf 7449468971)) (node (lf 52232641372183) (lf 1117024657037197370) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114710206) (lf 6051225687487578062860) (lf 17114710206) (lf 17114710206))) (node (node (lf 819738705199775878) (lf 112159514869836) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11585104751532957909018) (lf 100061329932332) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1585320401457315920) (lf 8634085149367948017748) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522861) (lf 6051252713483388846100) (lf 3522861) (lf 3522861))) (node (node (lf 6375596059) (lf 756688306053644312) (lf 6375596059) (lf 6375596059)) (node (lf 12027664488512300269574) (lf 125356540198966) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835899561) (lf 127554355683364) (lf 136904835899561) (lf 136904835899561)) (node (lf 3514795) (lf 6494019608349008805910) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 7969903249436533407766) (lf 1335429)) (node (lf 10805780625) (lf 10201251864) (lf 10805780625) (lf 10805780625)) (node (lf 120410416455883) (lf 15033172040) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742797) (lf 7674476113383164837896) (lf 7315742797) (lf 7315742797))) (node (node (lf 1400971) (lf 9328836636) (lf 7969786163542802956324) (lf 1400971)) (node (lf 128104984289447) (lf 360476) (lf 128104984289447) (lf 128104984289447)) (node (lf 132505178595533) (lf 9371864823832450269238) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023603) (lf 7674728314962298044424) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 16643981323) (lf 7969903271426765963326) (lf 1204243)) (node (lf 11216124826914795094032) (lf 1008898681950650408) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 66526963769417) (lf 136347495612488) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293453) (lf 1044925282898968588) (lf 3293453) (lf 3293453))) (node (node (lf 88520954929301) (lf 119856096297046) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819243169) (lf 139646433034284) (lf 12819243169) (lf 12819243169)) (node (lf 1859747) (lf 1080992560946430038) (lf 1859747) (lf 1859747)) (node (lf 3350935) (lf 7453250299084138692628) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3441021) (lf 738675007592628250) (lf 4630585349)) (node (lf 12013887651) (lf 9150404799263056248856) (lf 12013887651) (lf 12013887651)) (node (lf 44535388872717) (lf 123159530176596) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503584176538449985582) (lf 6051207670890045292552) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 112159850864778) (lf 1080956277062172683) (lf 792724800190939174) (lf 112159850864778)) (node (lf 58827831861283) (lf 16107044892) (lf 58827831861283) (lf 58827831861283)) (node (lf 5704933395) (lf 9371954895824997842998) (lf 5704933395) (lf 5704933395)) (node (lf 2040055) (lf 127552476397576) (lf 2040055) (lf 2040055))) (node (node (lf 1220629) (lf 1080963975187660854) (lf 7969930297422576746566) (lf 1220629)) (node (lf 4228309031) (lf 9150539916047970631720) (lf 4228309031) (lf 4228309031)) (node (lf 12765696389844703002698) (lf 8265096220299510841420) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195163) (lf 7453376395475658784780) (lf 3195163) (lf 3195163))) (node (node (lf 32437539397651) (lf 1144034161180262490) (lf 32437539397651) (lf 32437539397651)) (node (lf 1613893) (lf 125351037157420) (lf 1613893) (lf 1613893)) (node (lf 16040927459) (lf 9150612004428334268512) (lf 16040927459) (lf 16040927459)) (node (lf 3457357) (lf 5903651740395191353366) (lf 3457357) (lf 3457357)))) (node (node (node (lf 7231862348606289805445) (lf 83572212203544) (lf 1044946174559731738) (lf 7231862348606289805445)) (node (lf 125355601207428) (lf 954846689658306584) (lf 125355601207428) (lf 125355601207428)) (node (lf 5436465227) (lf 131956025983066) (lf 5436465227) (lf 5436465227)) (node (lf 17114718383) (lf 7305631303900850290696) (lf 17114718383) (lf 17114718383))) (node (node (lf 1302667) (lf 12214255627) (lf 1044949473899970598) (lf 1302667)) (node (lf 59926672416781) (lf 136347495612444) (lf 59926672416781) (lf 59926672416781)) (node (lf 119311307530389) (lf 1144030862041055290) (lf 119311307530389) (lf 119311307530389)) (node (lf 958573) (lf 8781316788803793485836) (lf 958573) (lf 958573))) (node (node (lf 30238650343447) (lf 119856096297032) (lf 30238650343447) (lf 30238650343447)) (node (lf 1107989974220062870) (lf 13690830892) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 69825498701903) (lf 9150639015030982262860) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211559) (lf 7674521155976508391444) (lf 3211559) (lf 3211559))) (node (node (lf 18143888187405) (lf 1144046255204073483) (lf 18143888187405) (lf 18143888187405)) (node (lf 954875284410613892) (lf 1117021358502264876) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1071984269831225510) (lf 666609718919331852) (lf 1071984269831225510) (lf 1071984269831225510)) (node (lf 3391835) (lf 7453205264187376533526) (lf 3391835) (lf 3391835)))) (node (node (node (lf 79791760605869320014209030) (lf 1053925885017407512) (lf 7969903254934091546656) (lf 79791760605869320014209030)) (node (lf 1384489) (lf 9150593950447406153752) (lf 1384489) (lf 1384489)) (node (lf 1712209) (lf 139654083887216) (lf 1712209) (lf 1712209)) (node (lf 132507124760752) (lf 7305658325498614562824) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 3288473609) (lf 14630469643) (lf 1044939578966261808) (lf 3288473609)) (node (lf 11879702699) (lf 1116985074618040360) (lf 11879702699) (lf 11879702699)) (node (lf 53332287348821) (lf 112155958018120) (lf 53332287348821) (lf 53332287348821)) (node (lf 3252619) (lf 7231817308207136849932) (lf 3252619) (lf 3252619))) (node (node (lf 18143619768341) (lf 1053954472319729740) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823216705591) (lf 1053942375476805676) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709622460577) (lf 8855464092651374805076) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309873) (lf 7305631310497920057364) (lf 3309873) (lf 3309873))) (node (node (lf 10805829787) (lf 8633832914803465977880) (lf 10805829787) (lf 10805829787)) (node (lf 40136939708425) (lf 139650191573046) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030211084331) (lf 909820591069544490) (lf 61030211084331) (lf 61030211084331)) (node (lf 3457381) (lf 765694406333644822) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 548869) (lf 3441003) (lf 7453340372176197894166) (lf 548869)) (node (lf 12819095703) (lf 819738698689380376) (lf 12819095703) (lf 12819095703)) (node (lf 44535120437257) (lf 14630469690) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288167125515646877738) (lf 118755510960216) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 684626317392527492) (lf 92368305192988) (lf 6494001601647080685604) (lf 684626317392527492)) (node (lf 26940786663433) (lf 11274616860) (lf 26940786663433) (lf 26940786663433)) (node (lf 62127843434569) (lf 100061330079798) (lf 62127843434569) (lf 62127843434569)) (node (lf 1007735) (lf 1044926382142177288) (lf 1007735) (lf 1007735))) (node (node (lf 9731940489) (lf 15301640203) (lf 7969885249331675054128) (lf 9731940489)) (node (lf 12819226795) (lf 116559507521576) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769431) (lf 116554004594760) (lf 66526963769431) (lf 66526963769431)) (node (lf 3514795) (lf 6051252709085342334988) (lf 3514795) (lf 3514795))) (node (node (lf 1677910025) (lf 116557561380948) (lf 1677910025) (lf 1677910025)) (node (lf 11732696719070564040734) (lf 128649974464556) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123709555343520) (lf 9150666041026793046100) (lf 123709555343520) (lf 123709555343520)) (node (lf 3309881) (lf 1044923084412551188) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1204363) (lf 3375481) (lf 972859989193064470) (lf 1204363)) (node (lf 2617548835) (lf 131951596797976) (lf 2617548835) (lf 2617548835)) (node (lf 129207314800843) (lf 17046683720) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315693645) (lf 6051198663690790535176) (lf 7315693645) (lf 7315693645))) (node (node (lf 42334217707533) (lf 136348770959388) (lf 7674755351953225105444) (lf 42334217707533)) (node (lf 128104984289417) (lf 123151745122332) (lf 128104984289417) (lf 128104984289417)) (node (lf 132506252353681) (lf 1008906378532274230) (lf 132506252353681) (lf 132506252353681)) (node (lf 991349) (lf 7969885227341442498568) (lf 991349) (lf 991349))) (node (node (lf 5570256915) (lf 17046790270) (lf 7969885260326791331908) (lf 5570256915)) (node (lf 16174686377) (lf 954855485617012776) (lf 16174686377) (lf 16174686377)) (node (lf 123709622493337) (lf 1026943867054456904) (lf 123709622493337) (lf 123709622493337)) (node (lf 3293455) (lf 7453250294686092181516) (lf 3293455) (lf 3293455))) (node (node (lf 119307280507017) (lf 131950455947350) (lf 119307280507017) (lf 119307280507017)) (node (lf 5033730115) (lf 1080976068271767596) (lf 5033730115) (lf 5033730115)) (node (lf 13134604257418382426180) (lf 8412724223781565628506) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3260743) (lf 7305793440084505690132) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 7010528444612839030810) (lf 4630683653)) (node (lf 55528357437477) (lf 83568655663128) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912724082885) (lf 139652204838996) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114734831) (lf 7674521149379438624776) (lf 17114734831) (lf 17114734831))) (node (node (lf 647185) (lf 9328721964) (lf 7305793449980110340134) (lf 647185)) (node (lf 95668988559498) (lf 1144014369366392860) (lf 95668988559498) (lf 95668988559498)) (node (lf 14698569923) (lf 9150639002936354357302) (lf 14698569923) (lf 14698569923)) (node (lf 2039929) (lf 6124985642184786214924) (lf 2039929) (lf 2039929))) (node (node (lf 10182981044251920580612) (lf 9328721978) (lf 127556637147206) (lf 10182981044251920580612)) (node (lf 105015642841255) (lf 8265123222106065813544) (lf 105015642841255) (lf 105015642841255)) (node (lf 14698561690) (lf 1117004865827684428) (lf 14698561690) (lf 14698561690)) (node (lf 3440925) (lf 7969930265536739541004) (lf 3440925) (lf 3440925))) (node (node (lf 85232590831888008332066826) (lf 1117015862219309152) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042054213) (lf 1008926169741606956) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040927399) (lf 9150639028225121796196) (lf 16040927399) (lf 16040927399)) (node (lf 3342673) (lf 7010456384819777716246) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1122439) (lf 83571943997464) (lf 7453223284083444187168) (lf 1122439)) (node (lf 10846928735012546469894) (lf 981868287690981400) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 6375989323) (lf 131956428636256) (lf 6375989323) (lf 6375989323)) (node (lf 1657386792662171728) (lf 6125057697579801018376) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1695879) (lf 1105992) (lf 1044931881982099498) (lf 1695879)) (node (lf 1433647) (lf 1144039658134208540) (lf 1433647) (lf 1433647)) (node (lf 972894631594852500) (lf 1144034160575987770) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 14093884496544902529086) (lf 6493929530858903093260) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 84023517546408279848181766) (lf 131948912115719) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 171527438139416) (lf 15301640236) (lf 171527438139416) (lf 171527438139416)) (node (lf 105785658228184424395685918) (lf 1026937269984608340) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3408169) (lf 6125012668180596998164) (lf 3408169) (lf 3408169))) (node (node (lf 1302559) (lf 83568655302680) (lf 1302559) (lf 1302559)) (node (lf 43435608825923) (lf 12214288438) (lf 43435608825923) (lf 43435608825923)) (node (lf 16712016101) (lf 127552745070604) (lf 16712016101) (lf 16712016101)) (node (lf 3277151) (lf 6493992586751244533782) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 286739) (lf 3285391) (lf 7453367393773962166294) (lf 286739)) (node (lf 53328528777233) (lf 1026904284635430936) (lf 53328528777233) (lf 53328528777233)) (node (lf 12101460473106039078920) (lf 16107044922) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 130857656139978) (lf 5682227753418909384712) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1138699) (lf 1105948) (lf 747687704405524516) (lf 1138699)) (node (lf 2751766537) (lf 918826688060915740) (lf 2751766537) (lf 2751766537)) (node (lf 62128917192781) (lf 1116992771199664182) (lf 62128917192781) (lf 62128917192781)) (node (lf 1007715) (lf 7969786148149640167432) (lf 1007715) (lf 1007715))) (node (node (lf 10805715081) (lf 15704342539) (lf 1044946176036126768) (lf 10805715081)) (node (lf 16040583343) (lf 125355600674856) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882073) (lf 1080980466318344264) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260681) (lf 7305631306099873546252) (lf 3260681) (lf 3260681))) (node (node (lf 2214797333) (lf 1026937272601968724) (lf 2214797333) (lf 2214797333)) (node (lf 17114325175) (lf 116553870278700) (lf 17114325175) (lf 17114325175)) (node (lf 6778806307) (lf 1026943867054456918) (lf 6778806307) (lf 6778806307)) (node (lf 3473723) (lf 7453223277486374420500) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597587) (lf 3473785) (lf 7010483408616565243930) (lf 1597587)) (node (lf 11208532131) (lf 7527091320773662916632) (lf 11208532131) (lf 11208532131)) (node (lf 8634058124478226456714) (lf 125358016593996) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 69826572574827) (lf 7453151213295266594824) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 42334217805837) (lf 11275427880) (lf 127554355445796) (lf 42334217805837)) (node (lf 1044931881915957384) (lf 589852) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8855446076609906966672) (lf 1144014369366655030) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8523817079) (lf 7969903241739952013320) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161191059) (lf 100064886964278) (lf 7969930296323065118788) (lf 14161191059)) (node (lf 3959873587) (lf 1053934678895558696) (lf 3959873587) (lf 3959873587)) (node (lf 123159866671256) (lf 1080989262411497544) (lf 123159866671256) (lf 123159866671256)) (node (lf 3227925) (lf 7453277316283856453644) (lf 3227925) (lf 3227925))) (node (node (lf 119307817394313) (lf 139647037456470) (lf 119307817394313) (lf 119307817394313)) (node (lf 14161584323) (lf 1008922871206674476) (lf 14161584323) (lf 14161584323)) (node (lf 125909316706469) (lf 8855464095949909688410) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457353) (lf 7453376399873705295892) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221568645) (lf 3506559) (lf 7453340374375221149722) (lf 13221568645)) (node (lf 125905424130211) (lf 1080947480969412632) (lf 125905424130211) (lf 125905424130211)) (node (lf 114362968260804) (lf 15704342614) (lf 114362968260804) (lf 114362968260804)) (node (lf 140203907735727) (lf 5903651732698609958920) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 647215) (lf 123154631229484) (lf 7674737338654227218470) (lf 647215)) (node (lf 26941055131685) (lf 125351037042716) (lf 26941055131685) (lf 26941055131685)) (node (lf 46734814781461) (lf 1026932871938015290) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712122600) (lf 7231790286609372577804) (lf 16712122600) (lf 16712122600))) (node (node (lf 954846693886673028) (lf 128652189450298) (lf 127557845106776) (lf 954846693886673028)) (node (lf 135802505322663) (lf 9150593959243499175976) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690034775) (lf 8412724216084984234060) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211553) (lf 1044953870201716748) (lf 3211553) (lf 3211553))) (node (node (lf 86871821664394) (lf 1080989263955099748) (lf 86871821664394) (lf 86871821664394)) (node (lf 125907840311491) (lf 1080987063388209196) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040878247) (lf 9150666053121420951658) (lf 16040878247) (lf 16040878247)) (node (lf 3473749) (lf 693636812295585814) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1122313) (lf 954846689523597323) (lf 1044926383752790048) (lf 1122313)) (node (lf 100617059377319) (lf 1116976278525362200) (lf 100617059377319) (lf 100617059377319)) (node (lf 7449862223) (lf 131956697071716) (lf 7449862223) (lf 7449862223)) (node (lf 132507192074449) (lf 7305649318299359805448) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7600842271574581133446) (lf 14228185172) (lf 7453376411968333201450) (lf 7600842271574581133446)) (node (lf 7449485359) (lf 11274649640) (lf 7449485359) (lf 7449485359)) (node (lf 52232775721031) (lf 1080989262411497530) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114775790) (lf 675616916227932172) (lf 17114775790) (lf 17114775790))) (node (node (lf 100615985488019) (lf 136348770959432) (lf 100615985488019) (lf 100615985488019)) (node (lf 171531867324440) (lf 17046683692) (lf 171531867324440) (lf 171531867324440)) (node (lf 53332690018337) (lf 1144030862041071700) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260715) (lf 7453178241490100633620) (lf 3260715) (lf 3260715))) (node (node (lf 6375612447) (lf 756688304174596120) (lf 6375612447) (lf 6375612447)) (node (lf 98530627489893313900199942) (lf 12214517814) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712016041) (lf 909811794976522266) (lf 16712016041) (lf 16712016041)) (node (lf 3440993) (lf 7453232285785140805654) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1106053) (lf 3408241) (lf 7674737329858134196246) (lf 1106053)) (node (lf 10805829785) (lf 10201137176) (lf 10805829785) (lf 10805829785)) (node (lf 99740291179273090748661770) (lf 14227767368) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071985919098699946) (lf 6493884492663606050824) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 614411) (lf 9060286492) (lf 7969759141945038684196) (lf 614411)) (node (lf 92919941079177) (lf 1053934678895296540) (lf 92919941079177) (lf 92919941079177)) (node (lf 101553901350691461298487312) (lf 8633995060882726027318) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 111830139851395718072385586) (lf 1044939576281907208) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14027071633) (lf 16107266160) (lf 7453367415764194721854) (lf 14027071633)) (node (lf 11215841098488869093392) (lf 139649252048936) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526426865737) (lf 125351037157448) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195149) (lf 7231862344203410636812) (lf 3195149) (lf 3195149))) (node (node (lf 48930482233353) (lf 1117009263874179083) (lf 48930482233353) (lf 48930482233353)) (node (lf 1144019320927797406) (lf 128649974579244) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15369789603) (lf 1080989262411497558) (lf 15369789603) (lf 15369789603)) (node (lf 3244351) (lf 7453232284685629177876) (lf 3244351) (lf 3244351)))) (node (node (node (lf 872488965) (lf 3375485) (lf 7969714100451206758426) (lf 872488965)) (node (lf 11476983971) (lf 8412535036313332006936) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921925) (lf 139651667968076) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438324303) (lf 1044916486537379848) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112709673787525) (lf 1008898684568207400) (lf 7305703377987562766374) (lf 112709673787525)) (node (lf 32438613270563) (lf 15033171996) (lf 32438613270563) (lf 32438613270563)) (node (lf 5839167571) (lf 8634085132875273601078) (lf 5839167571) (lf 5839167571)) (node (lf 8523800631) (lf 1044949471886704648) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013756563) (lf 1026920777309929483) (lf 1044953873959813188) (lf 12013756563)) (node (lf 1499191) (lf 8633995053186144632872) (lf 1499191) (lf 1499191)) (node (lf 1117015867454554264) (lf 1117024657037197384) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3293463) (lf 7453367388276404027404) (lf 3293463) (lf 3293463))) (node (node (lf 972865490711134344) (lf 1053962168901124186) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 15235342531) (lf 1144030862041055276) (lf 15235342531) (lf 15235342531)) (node (lf 1044961022799544484) (lf 9372026973210245202010) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3342667) (lf 7969930269934786052116) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074183301) (lf 83572212072472) (lf 7674755346455666966554) (lf 11074183301)) (node (lf 1026913085091496068) (lf 8265060162915189489688) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 112713499443340) (lf 123159932829786) (lf 112713499443340) (lf 112713499443340)) (node (lf 140203773485263) (lf 6051252706886319079432) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1302673) (lf 136347495268359) (lf 1044946175365038118) (lf 1302673)) (node (lf 59926403964965) (lf 1117004865827602460) (lf 59926403964965) (lf 59926403964965)) (node (lf 12544308434414017740820) (lf 1144026463994478650) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007723) (lf 7969660049559096819724) (lf 1007723) (lf 1007723))) (node (node (lf 116558434312324) (lf 116557561364552) (lf 116558434312324) (lf 116558434312324)) (node (lf 1107989974220161190) (lf 12214255660) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332690001999) (lf 9150611993433217990732) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195173) (lf 7231799298206673846292) (lf 3195173) (lf 3195173))) (node (node (lf 18143888236565) (lf 1117021359777448042) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907840311429) (lf 1117018059967332396) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577519783) (lf 909801899371872264) (lf 16577519783) (lf 16577519783)) (node (lf 3424599) (lf 7010483406417541988374) (lf 3424599) (lf 3424599)))) (node (node (node (lf 79791760533807327459983364) (lf 981868290979348504) (lf 7453367399271520305184) (lf 79791760533807327459983364)) (node (lf 12282290339) (lf 9150566928849641881624) (lf 12282290339) (lf 12282290339)) (node (lf 13893198023) (lf 136355146301546) (lf 13893198023) (lf 13893198023)) (node (lf 132507124957392) (lf 1044925282630533128) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 3288473613) (lf 704523) (lf 1044946175633473578) (lf 3288473613)) (node (lf 4228243495) (lf 1026913080728453160) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151174) (lf 1144046255204073530) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204243271870) (lf 6125012663782550487052) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 819742003801809030) (lf 981896878281670732) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 11585104749883086422042) (lf 981884780365135916) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1585320401457315872) (lf 8855446078252865290324) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3178801) (lf 6125039689778361270292) (lf 3178801) (lf 3178801))) (node (node (lf 4228112407) (lf 8043537104443686584344) (lf 4228112407) (lf 4228112407)) (node (lf 113263053914246) (lf 128655075131446) (lf 113263053914246) (lf 113263053914246)) (node (lf 136905372803241) (lf 909818392046288934) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375461) (lf 7010528442413815775254) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1597573) (lf 3506545) (lf 1044946174291296278) (lf 1597573)) (node (lf 15100813465) (lf 119856968712216) (lf 15100813465) (lf 15100813465)) (node (lf 129206509478091) (lf 15301640264) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315742765) (lf 1044912088490803208) (lf 7315742765) (lf 7315742765))) (node (node (lf 1663115) (lf 119856096296988) (lf 792723700679311396) (lf 1663115)) (node (lf 128104447402121) (lf 100059182366748) (lf 128104447402121) (lf 128104447402121)) (node (lf 132506252353743) (lf 954863182332723254) (lf 132506252353743) (lf 132506252353743)) (node (lf 1859795) (lf 7969876220142187741192) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 16644137080) (lf 909831584642318398) (lf 1543675923)) (node (lf 11879702697) (lf 1053934678895444008) (lf 11879702697) (lf 11879702697)) (node (lf 53332287234073) (lf 139646433149000) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162383) (lf 7231871351402665394188) (lf 3162383) (lf 3162383))) (node (node (lf 84122774184073) (lf 123154362794070) (lf 84122774184073) (lf 84122774184073)) (node (lf 1450145) (lf 954875276826345516) (lf 1450145) (lf 1450145)) (node (lf 15772442819) (lf 1117021358502264918) (lf 15772442819) (lf 15772442819)) (node (lf 3547567) (lf 7969759133148945661972) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3473789) (lf 6272640667264605274138) (lf 1409392645)) (node (lf 15235113123) (lf 9371765728147973521432) (lf 15235113123) (lf 15235113123)) (node (lf 12249124497688531386436) (lf 125358553464916) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16175194347) (lf 6272568599774962565128) (lf 16175194347) (lf 16175194347))) (node (node (lf 112159649513604) (lf 1105964) (lf 1044931881713664038) (lf 112159649513604)) (node (lf 90067113590792198824411146) (lf 16643981340) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107619411) (lf 8634103147273783115830) (lf 6107619411) (lf 6107619411)) (node (lf 16712130743) (lf 5534689831825006821388) (lf 16712130743) (lf 16712130743))) (node (node (lf 15944596496403) (lf 1080963973643681803) (lf 936857580453101638) (lf 15944596496403)) (node (lf 4228309015) (lf 1008898681950879784) (lf 4228309015) (lf 4228309015)) (node (lf 12765696389844703002650) (lf 8412670172889455689804) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3244315) (lf 7674755338759085572108) (lf 3244315) (lf 3244315))) (node (node (lf 50031738724379) (lf 1144034161448697946) (lf 50031738724379) (lf 50031738724379)) (node (lf 55530236715075) (lf 128649974693932) (lf 55530236715075) (lf 55530236715075)) (node (lf 15638225095) (lf 9371972933313251541088) (lf 15638225095) (lf 15638225095)) (node (lf 3490125) (lf 6051225692985136201750) (lf 3490125) (lf 3490125)))) (node (node (node (lf 73735) (lf 10201653272) (lf 936833391197290522) (lf 73735)) (node (lf 1368103) (lf 8634031073187070640152) (lf 1368103) (lf 1368103)) (node (lf 5436465223) (lf 136354072559706) (lf 5436465223) (lf 5436465223)) (node (lf 9372026984762365821102) (lf 7453205256490795139080) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1433739) (lf 12214951990) (lf 972868785286086694) (lf 1433739)) (node (lf 11068532859376786292772) (lf 1117012562409111580) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 117112149942421) (lf 125351037157434) (lf 117112149942421) (lf 117112149942421)) (node (lf 208915397509228) (lf 5682272791614206427148) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 47832447000599) (lf 123154362794056) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691323417) (lf 14227767340) (lf 3691323417) (lf 3691323417)) (node (lf 52232909938767) (lf 9150666036628746534988) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227943) (lf 7969669061156398088212) (lf 3227943) (lf 3227943))) (node (node (lf 1279039888305635348) (lf 1144050653854679160) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1026932878448541828) (lf 1144042956669141036) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1108013066850189478) (lf 675616917771436044) (lf 1108013066850189478) (lf 1108013066850189478)) (node (lf 3440987) (lf 7674566193072293806102) (lf 3440987) (lf 3440987)))) (node (node (node (lf 92918464454789) (lf 1080947482513244184) (lf 909815091967901728) (lf 92918464454789)) (node (lf 26940786663461) (lf 9371954879332323426328) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535523156041) (lf 139654620758136) (lf 44535523156041) (lf 44535523156041)) (node (lf 132506722107568) (lf 7453232278088559411208) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 5435957257) (lf 14630871130) (lf 7305793455477668479024) (lf 5435957257)) (node (lf 11879702695) (lf 100066832859176) (lf 11879702695) (lf 11879702695)) (node (lf 48934106603593) (lf 1026932871938015304) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293443) (lf 7305604284502109274124) (lf 3293443) (lf 3293443))) (node (node (lf 13745439023113) (lf 1080976070084001868) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823216705583) (lf 1080963973643681836) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101264080) (lf 9150611997831264501844) (lf 15101264080) (lf 15101264080)) (node (lf 3178809) (lf 7453205263087864905748) (lf 3178809) (lf 3178809))) (node (node (lf 10805829783) (lf 8855193843688383250456) (lf 10805829783) (lf 10805829783)) (node (lf 48933703852103) (lf 589882) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076604459) (lf 909820591472197674) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506533) (lf 1044928582104989718) (lf 3506533) (lf 3506533)))))))
set_option maxRecDepth 524288 in
private def p34744 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbc48f852e582324b82971c7a30f6720d43d952e1813a0bf4077442f813e10ba96fc115044515a63718568a5bb06fc42b522f81a248bc0b152db82164b62219c09f08654b6603582ff01dd498e03e926304294b4e0f9809325a54b5e19e91f0a5ab0d1490252d382460d1492f52d1858a003c0e252cfa4c21db2966c287063a46748f852c988ba017c1d492c8a597017c964c40107e11c8e39180d0a58f1f0c24a51f9a3f20342391c72324c201e2943c05f007608a494382c48e531ca406852c580be060c0b152c38bfe106a37ec05f0df94b0638f80d0a3e747cc13152bf830e4812958d2b101a1208e41d88230d2d4af602f8283007601d295dc37107054ae6930877a87ef0eac1fb52b7830603ec14382eb24094ad60f392b2a40b017c91d87e90ec609840078005240948ee02f87110e6e48ea916d22d04cd4ace3718386a5631c943ccc80f0f314abe33a832ca55b15c4905c0d124160852955c12303e202541b88345038a4a74918873ea427005406892130df54aa63f487708f571e743d552a78462094a390c72101a14a969318210a547015c950c22f04a54a7e9308718a53b048c0b042bf86e20afa94dc4bf0a9e14fa8f2c06b23c94a6604a82bea52f21243c5c83b0f154a569188750a527203c3b7529185824a3e058928d8ee21fa438e528b8132042c9285289843e161a943c771002a1fa437f528585fe09ea941c6df105220ec41c47078e0e1f428f2c2ff23c94a0642487dd90761f7293fd2310ed920ae416882aa4fb1c9c06847cb90761f2a8cdc76923360c5a93dc27306ad1ba635a85590dd149e61028396a4ef01240838067248549d6197837d06e949ce0849226908b211c42291cca4e3068c045526f88ea03ba936c04b011549ae0838702a3d7035c06e91eaa4d30344909876aa4cf20cc3b451a3809a468a932c8250ebd498e3a89261904a1c3292dc063050e496a92fc06101a248bc0b44789908e1e2292ec0eb072d496e01c8074a4b320d438b516f8d2e1b7c8b78820a4af1ba492ac6df22de2112929c10d24a3014c05c524f812a018c115924505821d74926c8350ed548b6916875ea497018c9225229878a462a381c099009202e2380c7ab01a21c0c39446f98eb61d8c37c87010e121ea491447a58e46034237ec0d10e3e1c8c37c86fd0e121e94914d22900f1492641287a4a48f1d8c3f487a8a48b08ac131524382f6021a920c3a909ea0fd291fc1872445464e0259192a47b018407e8291030e034438f87230df21bf43848733247701d40018160a2f701348bd523981620c5c38b8779906a1de291bc09f246b11c40775233a45e0342915d22b01a148c64128732a45f1ccc916c8250e4548ae392918f02c11df6380877ca453001c1f85227813247aa398c8330e614896030803b01f6060c911c07523db03448f68708a443203c3a0521fa33a0c5a900d2010eb548760f88160a437019c043521990661d6a90bc0670109485641a873c8f4320cc3d05213906a1c828fcd1f90e4d4846031828504c208443ad88330e99483e108920d81a2482e8f6874c83a3026c0e85209825205c2903c735101e1d82902c16100ea480e398920190661c228ffc211028a1d3c396c8350e59097604e825ca3fb01248fdc1a3010d47e613091f78e021d8a8fac849100b20ec40251f38ec60344380872684bb0c1c165425584aa007412e51f1845609828f7c31701a21ddc8f6c8330e3d47ae02880b8a3d3035c06c8396a3cf01ac18591e5845e09ea045c0670115478e426881b8cd21c16382881aa3c31abc373915da2ba1b228efc01f0062094a8bcc04f22f14776088832c83ab026c0ea51db8c8e1bc28ecc51d092246ba11dc23904761a92383c7071061475e106857683bf06fc0ef51cd8d5e472a2bcc6df0af2473441c51d58d7e1b428e9c233006547462bb86ab096e1fbc3e684d2a39f1adc37451cd90761fb28e5c6d50dd14726252867c8f9b20b43e651c78bd6471635e86cea3871f8c3fa87908fb7211c3ed51c18bd61b328dfc7c90fa7211c3e9432386560c8c07751bd8d7214240af84f8a3770c1c16351b9860a0b228dbc3d3089d46d6212844ea3671b543728667236321144238814a35f1b248d6c575096720ac41687ee895312a406d84b2a3571aac27f84b709a146a600d802f07b9469e11882c6a34b019c08882a10109468e03382a50115468604f8477076610ca8cfc129029946763ad919b90661dda8ccc0db01d6088a8cbc3ff1d55465603683f6a327019c08781a9010d46463d3918f901e1cd28c6c5bf0b921a928c5c6a90b5a08d636f87fb105a20f2119c233046a1a928c4c06d08ee0fda8c1c067022e460a7d9cfb91ec213cc7d9449788ba125a8c3c10f03fe068c1115185821e019c8c1c1af010d460635d86d0a2ff1af4368517d80ce04441508088a2f7019c1528088a2eb027c1d69174a2f3019c0898088a2ef019c0898086a2eb111c238842aa2e711cc1fb51718a7a1b7c3ed916f908e20da8b6c309059545ae11b82c6a2d320a43fcc83b0ff1459e36c862b22cb0b7c8b1c6df0ee6207441f51618d461a6c139835aa2bf1b642098540a2bb209c8adc8471089456629586d0a2af130c2628032a2ab2dac30f8c74a2a71b642a784bf0a79329e8a98c870a3a329a8a9c5070a163222364c6a70d91454624684911aa1) (ReplayFast.packedGroup 6 0x23205dc099017502f604c80bc82eb01a40ba417380d205ca0e7c09b039d074e04d81d28ed31af48e0475b8766462238fc11322f51c5e027918489070124083921a87db0c3c937408787da021c24190c08ac70a1c08082eb00c6063492d870910661d6c9224483874243a4115904f012643ec17592091f4a120c79a80f705a200fc0ed92908907413c9048fa521d208ac04990fb05d6026408480d11d2a03f495d817b24b61c24419876905820b3c92890a281a3042403491fc810f0fb404391f126320bb406884832086394c7809049206a0a1c04882d104560b0437f90d4890707cc24180630ac63a2c793907101fa0a1c01b81d9032a1c3695280748ac7024c176837104560b142b18287222d158e1768e5f2422386a241c09305da42cc73f906d1e420dc407e81d9006e0b442b140d1a60641247938e8b24123e740c881db21663a2c14380fd00c607cc049803905da496c384870b0e1a20cc41a88250e3e1c5c3bd80d101660c7421a845b0cc2120c98890f0a6070bb404a93032086394c780822b01fa0a1c1688778a607025490482ed03e60dc498d822b058a1db44129302a63b38bc0ed8e1aa63702547908f9705a204840ed82c30e820712904c1ff00d2067490451f1810e47c498cd04d21721d7e871809306e20bdc115875ea627024c09081d7038947c604383ed23e23a2c98983a0a4c715cc2059262a62f167c0195313a1660a1c07e806305da026408492bb02f606747ce833d24b61c24419875b04c2089c92890948ee720743b951f1a3e20e82987c51d06d91d7e162876d104a1d7a929c1ed050e03f41158063012a0bb404c818d24b61c243868833104a1c7c3b487510ef603441608215063a0b3c244903b24a6415a984c18d03ae4b4639a8210a3e30254176808707da4b4411592bb02f6067498188250eda0b141b88e531ede4b5c90091f0a6070bb43afc75f23e3018c19e930723e14b5e07e925aa5a30424176808707da39fc821805f01fa0dc495d817b033a3e5c148803900ea1c2441987690abd4aee0ff929580d205c40849294a53b042405c5295803602e604c80b8a51f01a40ff81a302e1490e17b876b812608ac1b882c50ed620d43ca81f3067a4aea043c3ed010e0e82908c0f705a207643b85205823a04a439e919ba33607640eb8ed2a3373c440ed8f7e8ee302541b882c50ee21fa438e873d000602c286ac2ed21a9445e3b688250ebe018c17692d6a1ab040418b4779a3360b023b1c33d26111d0e16882cf1e311cf604a81f306e24c4c0e24703821e1c0a39ac0950ea61d3c40788350ede1cf496846ff8ef21daa043c06903fe068c0b8801b010d158e94782c2810f01a40d1810f010d0fb62b183ed218243ec82790e9200e0bac0f8822b0dfe41d4080926b1e6a07641a0818524211bfe115812303e2024c17580630dfe3cd416882c10eda20943af834121a91bfe175806306820a148f88761101e1cd40b0818124e63e921f6c3ed209a42e48719001012607cc1b882f704560d1498b43ed85da49ac3a1911720923fe4793809303e6048c1a280f707da425437f907103b20614393c1f30e7e4a5410846ff809a019c0879243068a1cfc39a880f0ec24a721f6c0f700c6019c113827f05b6010413087630eb61fa441987270dfe1c7439b877701a2005405a816906360e8c1f6848321de45cc878511785da02541159205222e3f2a902c22b012a018c176834526060d14115809500c60bb41b8920505894c0e78082d105824816902876c8e870bb485990431fde3c8404a81f306e2048c16882c30ee21fa43a181c503b2076c83692b1a3263e5a94ec06305da0a141335205904a1d7c86a511786e20b143b688250ebe018c176930521ab0a148f8473f83e6018c1a2929c8ac7158c987904e8e6700c4017825b236e05521fbc075007a0fdc88b4563a606481485c90b31cfe410c7f7930502fd157e04a8099058a08a4928908a82ff048c0f980fd00be0dc404a82ed02fe072c86a855f24be05a42b187370f360e222afc5610abe4ac41c4417f80be1cfc4128733253a060c0bf906d262b49cc7cb5205a6064c1417b93151ca641347e580fd050e07dc95b9205206a05fc9398f6ea62b0bdc04981f3262a0dc41159317858a1dac41a879525754c5687182f703e63fe474592bf850e4afa989c74105894a4e32086f48e834a4c3a05311822e12b2981d303261e07cc9829311217242cc73f8fef05da0a4407e8187257648ec3cdc7e90f354c460f982f7260e4c4474690011e5e061c0799204a6230bdc0f993091ff23a2c95fc0fd257d4c2617b806303e64aec98491f0a60f0a14983530fa18243ec74a900705d603f41438187261b07c4985c34124094c263af88250f2d4c1e1448e8ca60b0cf419f8feea607410c8278e53209a3f2c17b8287068a03f40c381f724092ee62ac8bb88f6f1e743db51a5809a4692042c04b01091cee419873a82fb047c0be8160a60300bc00d83e08113019c044517d809a45f297fc1ff01dd4bf60b5813aa5f708bc12b5269a4d20b128b6c09d22d94be60279176a5ef043c90d47258e4a0342955c06325554bd608c847301dd4bce1538088a3f701a48fd4085833e0212978c66509294bbe3d087088e03017c04b870125914b3602f92cca5db13840a752eba52a0852974c3a9258548b691680d0a5cf)) (q (ReplayFast.packedGroup 6 0x2c494682c086370254167929a816b0ba404383e71e420b4407b80b5252209f408792571f2e076c090803f01621c6438a872f24ce0b04114908b009a485c0bd8144816b3c8407b82d105d202d47cb81db007e48e2116c19100e902d679080f705a237e46fb82e9232639fc01b92a502f606740d580751fde434c384870b0e2207c409190fb0e62499c92c877d06760d0c0b182c1016a0c6c276822d0c4645ba952c201006e03dc16882e9062e1dec9308075030e496c7f7529b84521de2948c2911cfd0ec61d883af0d4943ee03a920323f90f9e9358e7f05220f9c3ca908a87cf4c54125c2e9059e01140bfc2290582092c3ac876c810f021c19b817f07ce43ec82690e305e60dc411582c50eda4a1e9328268a4eb49543725257821e06a40259216a1e7076c1ae43e787ce0e823afc83d0e671fcc2ba43e782fe0a14043817f0ebe41241f38f2706aa03dc87481f301260bac031833724ae3a2c01b92750eba47dc90c92590e2249f43bb807900ea116c18e92630336121c05990f321e210d43999285822e12aa93ac2eb066e099a931c1ff03b63e740ce925b825205ca92bc10f0346487e90f909524a7013490d521f81ee0bac11382db243e09823afc17f05d60f9c043833704561d7c78082d124a60b023afc22b05d61d7c929c76d24ca49461428260a2334994908475f858a0b041b882d11e690f9e0bf926b07ce43ec3af904c87ef060c8fe43e7a4d605fc043833707ee41248748e8b03e60a1c07e83e720e220cc0c68ff91f3a014488c817b034243cc92790f123d7043405c5119866e20cc8f58ff887cf43a40f98093066e49cc7ce812107ce089c877d0950f2b014c94e47338afa43d423090f087cf49cc7ce803901fa0a1c175806304c21d748fb871124fa116c03c801507460f9c8ca90ee87ef05fc175926b00c6021c19b80950e661e5474a904f20ea0a1c07e883303d2158c90890071f4a47dc034871124fa116c8f5817b034201f41fb911d080644623cac22b05d60cdc92882871ca60dc490e82c5249a1e52928c22b05d60cdc908875d0ec247dc92687530f0a1c4416283711ca640d407e9253106607b47b78fcb23d605ec0d0807d042a4c3c82c51eb825247ac0b94733866e494474a8287242247dc38892730e663e92928c337260e08ac17592110eba47dc9268711058a0dc472992731ede1cce0c892d68707495c162435d82421cf21aac3550d3a0d72161d24707e105fe04383372086430485990b906e20bcc0bf8f2105a20b0c3b78799243905fe82190c103e642cc17983712172021c19b809924d639fc07e817f1fde01a492d906d070649443ca8f97249a014409482c5044a08a4019908b0abe02fc0868732a4b7410c0f9837102120bcc2af92578ede1e641c1525183d24c22927c05f24c51de617487788ee30bcc3b84733803e1cca91cc091247147ce03191f2a45b018c91652458daa495a920c04b2435489604a92868e03119438051e185d64b3237cc0650df1473e0f592248e7b0bcc39e42bf812a0afa8cbc2ed0639211e04b92c29087025c974456988de15a2420c2f725a520fe233924082fb07ac0be483b80da4bca41cc06d25e920d60f592c4906707ac95b482d88be4b2a412c2f1249d207636d927490271b548f048118daa473a407c40b232d01e602f807880eb017c03a407b80be01ea03bc05f00ed01f602f807c8c0f1b5c30346058dae1812301c6d70c0514f636c853c8b571aa42d541c581260712130c06304c102d604880b48583025416041c78126071a0e5c09303950fc603283f0816302440584417812e105a1f7c06507dd0fd603283f487e701941f941c981260722132c06304c909a6031826884c7018c131426780c6099a0b4c06102d1058e030816282cb01840b2416780c2059a0b0c06102c1105604b84148833025c20c40b3812202ca26ac6ab09a9136635584d889af1aac26b44d38d56134a162c0950589106e04b841a8dcb1b5437243738db60dca2a0c6d90a8114fe36c853e86f31b6c1bc43778db60dda1bac6db06e9134635584d08dcf1b5437346eb8daa1baa161c095058516b635485ac8b4f1aa42d345a98d5216a2042c06901091f5e41687d68ff720b43fd480b907620e23ddc83b0f751e0e41287828eb320943ac472f904a1cba3fac83325811ec6419880a8f3f20cc3d847938f3e1e4a3bac79f0ee91d2e3cf874a8fe71fd43f947e38fea1f8a3ecc7f50fb11f463fa87d08f7f1fd43df47498fea1d22404c81d10111ef640e87bc8f5f20743d747fd903a1ff234bc8470d2d200e42388028f3b1e7440947c78f3a1f1a3f4c7e910211e1e3f487868fcf203c3f34785901e1e123a9c80f0ea5005641a80148eaf20d43ab46df90861b7a41ec8410dbd20e641c86de906f20dc36f4821907e1b7a37dc83d0dbd1a5e4108696802b1bec00a470d81f6017c386521d86e207cc1798382831b017c0f480fd031a0a1c01c81d70e19484603192e6a3fb048c030921ca3e307a498951c1820e012490b51bb80d64a128dcc6d925351ba636a86e8a34f02748dc5189813a46ea8b9c09d234d45ae03691728857027c21540bf813202fa13dc06b04f510b604f842c8863027c21842c7813a0b1a164c09d05910b2e04e82caa22f02748b542cd813a0b320b8c06902e105de034817682f301a40bc408d80ce) (q (ReplayFast.packedGroup 6 0x1e3c3b9875705c513b60f481010e621d3410881d9049749ac79340f7816a0634142904905d6158c07880f701fa3c9c745804909da092a2b1c087016a063482485630e3a3c9c1428e8b006e01d4385872d05d64c347fc8779104937de00d81728ef306747ce81210ef1209617582851d1600dc03a870924324c347fc820104ce3a2c01b80750e161cb419b8171241204747ce877983b6051238ec18d016a412414285630e390d461a883490d491d5e11382628e3b3a2c0a3929c8e07164c30a41478126018c01a805100a6015403a8f9d212a43ac3858121044e1cb43ab8015028e0f041264563831a41243818f270ac600d4025804d1f3a425409081db05b602c40a2872f0e31158e0c680b520924bdc0d18ff9050a0bac276c34123fa1cdc8fb8266849747ec7fc418d816a08ac0c682d101ee02541428778831b02d40c68f01050a13b40bd8563049606542418e528ac705ec08492731ede06441a18e5289db02d40c68f0109da158c0f7905a8b93067c90d456382020a1418d903b00a602549358e530ac63dbc913810d20ae2094927905d00ea01f482c803d080241446fc90548ac70404175806325ae1c2438787110fea1d4c3be80b9042a0c74086848920ad13b60c68f01206a02d414287031ca613b43ca903a831b02d4043871d031a158c0bd8185031e3bac9748ed28ac70a14115810125960bac9698fe91c36158c7698057233e06847a0901d007a3cdc2e492cd00f9172602b84031e8a3cf42d88df70b92137c94a501d82020bac80ad2cd00e93fa614292d30456040496581e904120134993919b1d5f067c8cf418d8e3a02d4043926b1d5e065414381e9020213b40c680512536489c06b80db021a44ac927882500ea01f401e84011fd204a480a81a102e54056896931322753fa67f4900f202a407c6fc901ca257406c89591490342467a895c28702024c9403a807d007a100c895931322714c9617592cca5370a1c94648258202025417580632535063614384ed03d2040404a82eb00c606347c78053017204347da929b10493abe757817b030a063c72292e91c5d3abe0808285063639c402981e905d64a34722932703ae02e4717810d1d5a467c0d08eaf0ae64c9410a5329a5ce4842993c28502020bac10893258ea24c8e932924aa6430d048fe433b85aa0cea98fc12102894c6e21e80b2816b410c05a90b2a633043401a803d219a44027d7c789106d209607880db00fa20942008faf26270eac8ca531180620f7a987d07d0e21092e1259034a21b1184886530989ea05a2981c0ef061e4442963c7f5258d41f63be831c8e3b02d4142824b816a08ac1748087049603f438e907d1e220b4401b82c10eda49849768074a5e701d401b925b25a541f61cd80868e3b092c043871d20fa4bb60c88f7f02f6061c7ee92e9840e496a83ec71d049603f405a822b05d2021c276906725d24a347ee820702524bcc086907b25da068483e840b00fa1c2490c826125eb0cdc0bc52ed821a41ec094805302e20cdc90891f70e2201d403e803d081641dc976907ca5e713b4833805301711d060e2874105894ba638e824b016a0ba47bf92d7259b1c24948d21924951c7612580b5010e1c74939819125214a56119825aa52303f418d87951f1d3ea693080788e3b1c743ca84ed040208ac174928d1fd206747c792d70e1248641308337253a006c0bc471d8f2a1c72412c0fd25ae01d401e8fa88e3b13b4100822b05d249cc4128f8f25ae1c2490c8261066e4a52276c0fd05d20b3c276424b816a08ac04a871d2522092c78882d101ee1de2125c17b259a03c407b8e1b24a63c6412591931da54b361158095259a4ba470d52cd82f6043c92992cca5d30b443bc52918e3a05ec94884831cbd446688c876ca5231c74962927325214b1608492b782f60d0a3a1c45f23e51c7605a871d01e203dc95b8f111c361d0c02691fb25a54b0e1d283f08e8703dc11582e90e863c64160876d24ca098419b92d3049648247694825a51a3fa41258f5a8e3b02d411582e9010e4adc4128f111cbe0b44160876d2552499438e8261066e4b14961928d1fba081c967c12902e14b16788919b258a3dfa412d2cf1c360b4441252cfa3264b3a973c7610f0a0d9a967c10f259a013490d81a325a60b4496752d3a51a3baa967c22b05d20b04954871d251a3d6c775803f03b602c2966c22b2597025418d877905a23c62962c03f01614ade05a92b700a249cc72f810724364b0e0cf92baa56f4adc9358e5ea583188440552bba51a3f7295bd26b252338bc12587951ce14a361a09211240e47f21a1c049243502d605a906d06864a3494852a58b620f82946c27d0516435c845804d251a05ec8d1528d820207a417485511e420764108874f24b2493416880b1000a0b022a8c10701110f9e3ed85510a790d0e05a906d02020f9c73f834300be04040f482e9012a065418d908b00a648e47cb928d007a432405c810d21a23fbc03e929b8e121c3c38887f50ea61df410a848906394a3602f810105d2025403a87090e1e1c443fa87530efa02e410a831d021a1224868523983d2075c01c870ca1a716c412a50cd889a02ea7f7c40b0802434c86b90cd1bf313842d88df787560f82276c22900760b04967807487cf02d4836810124d60d0e79081d905a20ba404a9239000a1de219dc0410452) (ReplayFast.packedGroup 6 0x1d7416a924d05810f9e178822b023e05840e4c73723ee09a2093c28105820cf488c408780820bc4115809500c6011c04387590abe1de479e8dd71bb23a5472f83710e7a1dc439a82c5024e0b64109876f249a4884390883707ce072279ec2f106763cf48be90a29e7b0bc419d822b21e64aac7d08fe9033e469479e90668ef30284178822b03b2466c72f907500960dc4162876d24621cfc7ee9205033e05323acc2f1045640043ac8e9506e243cc3bc82c48eb30bc419d901d21460a8402692710eb119c6181867106594076178822b06e21cf487992ab058a04743b692651fde068c94791a5066e3e3c908827d24ad400605082f10456076c0d48e95263a02d61b882c5016a1dba0d4d2431f4a012c92b81a904fa4a348cf90069fdf3d6c92b827d260a48423acc759200d3fa679e8f7e9f433cf47ee47798ede38bc05ac79901691d66946874f84fa022238dc33d24211c3603492fe810f021c020455f83e607a483a447fa4d602e472f805103ae38ba043c04705e208ac04383839e6a09361b881f3067a0e0a043d28b24d639c474a82810ec5010602390432166010473f80871e4209343ac906d03d21c6c18080f3006e017c049870d042209f43a8874f0ea60a3c9309259242a435c8458077016202cc23f872505ea0ad486c91f10ce23e5c196855f0232434223fc43508b611fc86881190cea12b23acc047073a093238dc1d9073a41b2126c0411cfe021c79080f32166410c86082f306e209341d1877920d9157e02b84071fde43221d1c39f008d093604390431e42011c0ec839f20d902d690e833724124c12043c0411cfe021c023928b051e422a043c047008239fc82180b520da09341d1803b010d0e8e0f4870c838b0dc4179873b24ce071400782c4849b042c0eb92271f2d07161b881f3038902d602380412166410c7978e7f2516422c01d810b05e60dc42af876d24c201ec98a855f0eda1d6401d82290242489412683bf017201548644041808e42cc05a83a31e42410c38d804120d93cf617983710ef11c6e790827d2166495c7cb871b1e5f0e74860471ba1e60894114908b009a094a1d1c0b504fa011c0888049011102d682190b3016a41b49358f21008e01061d180f503b207a402082d501621c6c3a982109d1b166430a4b198ae6124a412d30524391de60f492d08e87044490d40b5808e0e7405a417f807e05fa395c64301dd0e8e8be908a831b04441a140b5a166410c02390c106e249ac79080b521160a84026927106aa4c1458c40b5845243cc9584087a516422a023c087016a4134023817b031a3a340ca8187032241cc80087791f4106360bd90b9031a0a0488791a32135063685c818d01e205ec87182f124ee20920c6c17b21c649dc797818d20e6063c0c28fa125d240020c6d0b905e206340bd92f6808f02d482690e32172021c0238e8d260e4a34800839b20e607a41d1872f1e5d0e8e07d872b07464422395c0fb03d2081c04982f100c648e48868fa124fa04a48fb92f524210fb6094817887470bc498c901481a3081c03483ec808f02d485c90e305e241340689073008e09f4140910f2136013438f91090112022c0838f2f03b21cac22f83a322091cae08181e90126018c3fa87a50e9a48c410993210ae640040d3910a8747118c2e29110808f02d406890732172438c8268087251a400402380f101ea040c79791090092486c0cf904d20e63e840eb812121c60e8c84d871f221d0e8e17880f781ee4a443954047a1724134946900120e607a404982f10e86067c7d0812103ae011c797833b21363cf40c683a29e7b069c88580db0226020c8848a8d080a0ffc880931322090e8e04482a5221d011e103806704560bc404c81071e7a44148f9822b05e2018c886910922d6492c1d183ab0eba005402391009e7b0bc4031920f08b611b49814743a17241349469001040e41cc0f4822b01260bc42418f2f031a486c06d8113221237fc3a191049bff05cc6fcc02f2329034605a90b9021e034413e8281213613b6026808881a3043c05a90e321720bc4826928d2002068c27680d1104b3cbc07c910925f24404021921b009a426c0bfc2d502fd13b605a90e32172413494690010346043c17880d11e5e486c0c6c04b009a3e8484d814583b60cea068c0b521c642e4826928d01a2400207bc045028902d604380b5031a03dc0bd84ed1d1606540c3819120e23fe47ce87798402496a3b9c3b107c113b60bd84ed20e2063c0c28f9d25d23fe23abc20702e513b69628f27021e05ec14284ed1ff2487c087817b066e4a3c2b1c01b243513b60c091931f3903de05a818d050a412404380f720e207a42768e8b0ac63c9c397c03703b21c322b1c06305d6024c142810103d2158c878814723d5158e87a8461255913b6838904903d2040414282eb06f613b49908ff9040e158c0ec82110ea24994133904920e20404175828509da4c847fc81e903b208443a8872f0e9e48543aa877d062e0b743b9833706721d5a3b9c1d9033e3e7401f931e8eaf412483881d903d237f46ff8171023a071438ecfaf06e5158e175828509da4c847fc81e90202158c38e819f1f3a075c396c2110ea24994133471d89063c9a2b1cf2705d60a1427693211ff207a4080837b0672120c0cf8f9d03ae08443a8874f0eaa499490a877d23e20c5c18e83730c4a)))) (q (q (ReplayFast.packedGroup 6 0x2d474a4087808e02141158063008203040e28e531d620e740fa8461010e3a520e2c04700820214178817b234a07147b7817fa0760a040bf8612838b011c0208085028b05ec8d281c5073a0bc4109872704963cd40a290a2849708ac1408770838b045495b40c1822a0bc40bd8ead1f6a46948538281032605fc8a48f3f0e2e012406040858082021473f83a3032a41b20c6c3b7076a1a92042c047008205ec08892410109021e04a82f306e249a2042c0411f2e02140c7906c810b011c020817b234a422c7cb90430452021479090f31e5d02160bd818c8083011c0208087018a02141258e8b01f603cc8388f2721de0e74141822721d20cf40e2424b810a021c1d1907101ea092a060c44f017502160438047010a03ec060839f20690306043808501e603ec0628041008e03041268f1087070a24908424d8e6a049e1ce8f348183021c0789227010e02140208047024e0a24180809901fe03ec11580c1018a03c4031839d1efe41ec09080392576081c41c907924961d7400a83a520ee015486641a987620f72093c087010a03ec020822b018a011c1d1907506e20b143b692652516419c141924a810b021c0208047010a394c093904f24d63c0407a83e6824f45f481d833d05024ca2042c0470732021207bcf1102fe419a059c2a7011102160438041016603dc093872d010a386c07a8e5e824f02cc020822b010e03140a3805101e202143a7928d0b92401a042c22b018a03c41b882c50eda1dbc93287990e3609f4042882481ef03dc0598047008208ac04380c5024e051e1268e94824f031492b82a72242495c13e813d04560dc495582c50eda49947f79211066e482207bc0b3027a01041158087018a011c07b87790706011c020808701660314078813d08fe03de80081a91c36157c3858146816701041158087018a011c05981270ed63e94090917d21460a0407b472d9e6a03d483a435d9efe03d476942138e823e9479a817f2145049e74a835d1c5d02ce059821323364a2c39381d7024d1c9e1408f8e842702cc13e822b2002084c3858e1b1e6a49c4140804d0ee11c2e13e928b0e160a04738470b809249c2109c22b0abe49ac79a82131dd5157e1158e951c8a084e1b8873f24fe0b12059c21304561cf40594213828e400493587631e69051e115873d1d2902ce7d281d720e902c632686ee810f021c0238041042602c4824828901663c9c1ce907103d21cba059c2892092042c0a380b88163084c04390491bfa0104023831121d20bdc0f98289067a4c3416c8ff90abe3c9c01b80750e121c2c39d921924b2098400787270162071c8b380b28e4f076493190708abf0bdc144833d0abe0b6611392bd24020982109c0470732011c0438e8b0082084c1408dee8427021c0238e8b00821d64023808700824124874872d05b242548d2804d05423c9c19e81111be241c40ec87271ff2084c0b68a888e5b021c7938041008e4124874833d03e60bdc18f82d9212a01346f8907103b21cb26f8d27124ae0d547ce81db151137be8be90948eb343a416c855fa516425216cc33d05ee089c0e2d2e704c1021e0208047010e157c0e287591e020a2401b8df11bde0dec178822b00ea1c2490c926724220b14160832f06ea0b647d747598512071479e82f1252107160e2839d03ea07a483f41c585120714178809500c60e743ac80d702323cdc757803700723c4479f8ed3249e3d040d092f31e861c2423087f49d5f0bc480a475986020bc43ac87092432484419b8f37040e018c04a87f508b63abc7a2c02702f13cde17892d30e5e3e823acc0750eb200f401b8f371e8a0a8c869501d875645aa3acd2bd00ea00dc78c41c5873a0a24180809902160bc403180950eb21c243fa845b1d5e1cc47d08fe9247207127f4c10b244d3e869868fdc9d5f01a410380ee8eb30a2408587588abf021c2af804700823abc82782891e0200dc03a870924321c6a79ec709257a4a2c81d4eafa09e0a24085833d242247dc388875980ea00d405c455f810e0104178809500c6011c3ac810b022a04642af8dd71e6a446c01b828900ea1c243fa8461223d376601b8407087a01dc94f80b29baf0bc439ac22b06e20b1414487348eb3021c02082890eb1221e38987c709311dc678c90f31f1d1d66020808705e208ac3ac8735058a0dc479a803720291cd617887348eb3010404387590ee241d491c92271f491dc617892731f4a00e480a475985e21d06115873d86e20b1439ad3230ed9021e0238399010d1c5632b86ee8c2749ac7804481868205821f3c39d2069084e03382a1110e03bc54b832d0c86184a108c019011107262c985b2838b4c847ad417d8c82184a093c28120cd021e02082f1045602540318047010e044408581150232394c74a8e5f1c36157c756837103b21cd43a082c5038a084c001924d0e2a1c8424080b2810f0104178822b008e021c8278e53024e40d40f6926b1e0205f47e581c9067a08449438750839307747b7804b1d5d05f6093903505e208ac031834507ce3dbc0e4817c87cf0d149358f01024e40d40f682f1012a018c02583e7207646940d6905920ba1c7c41d905720aa15cc22f920a87cf0bc411582d505821db4932874f2421049e178822b24d63c041f38fcb0346469481d82d5024d0f9e178822b068a07dc1f38f6f24ae09f415092112076) (ReplayFast.packedGroup 6 0xcbc2b586a701ba034c04c809d0c3e0ae47fd90d70a3a06fc4ae49b5931e2734875861f057226d40df90d6a233027c04e87031211444631686e69ef3230c7a28f790a2644427fdc6db0c3e3ebc7fd51118d4e1b6c46f89090d6618a42e4510f8c7e19e2886c37b0de13de628986a70db63de436f879311be02742b586a701ba034c04c910d1ff70cbc15c8f6906ee0cfc7728ffb03b2076c7ea8f550356088a886c09f013a1c0c4884f79813e02743818f78a2170f8422b51099eea0764762510783ba3ef2882c2b921ad440e04f80992203128422a50ff8b1616a287ac09f01361522817d02f114941de04f809d0c3e18a483b50f38972134a875c09f013643aa878c4b70a06134a877c6b902be140c0a184f9237e134a875c4c10a9516f62de86a4a1d3026404d902d1ece077477b50e3904243663828666a1af1b6c04e809b06ee37b47d7478f90121e3a40dc81b1041434e41087fd0b4d43464df837d12611cb63968604a19b495437350c9813e027430c86230c4241de4be870312f540be0df89b69ef3230c30f891091ab027c04e817c91a323544ea862511a1235630c861f11a93da636d871c93a32744310861b13a927464e6861913a13c2e7b490771ef2076c7854f699ed240ba860c62310791e1e3c38710a1731e4c1ba4939813e027430f8629127224ea859c4b108a9429e2a9853e92731c0c49c50a38e0e134a84dc09f0132115284ac7051041422e6fe84d0a0ff1b64405507b8d4e1b2441490798ff2202c34785a89e8b03747a24f699ed2077477d507783ae07647664f1383b63c4a83ad20302c141ce344869309ed1c7630f82b90e3908f611e823f0d4941c623283a907ea4b8c20d506d88d20ea41fa506782464052233c09708ce1fd282ec2f703f61e9282dc20101dd415e17e91729d27415c7498289217d4166087804d242d415e14282911d0d21164228826a0ab0f1c8c55051887210dc767504f8cd24136382882e838b07141f741899dae062475f5049a50214fa821c11702123b5219dc45f08020cec1f94f9b85d60bbc7cd503b8fe620f281ac09d060e03ba80fc11f02463b0280ac061245d401e02d80328dff1b1435242e985d20c5c37f9298a0030ba411482cf05813fe623683f09fdf00740444fcb8cca0c727dac203026205e27d2c1eb2466059a7d0c2ff05360cb27cec7e3109e1f84404862f0c061a243724f978a561b4a7c7c4b709fa134a7bfc5771edf1fcc427471b8d7e1c6a0abc12b039d05460ab801b02a13d0631786e69e7f13042714f3d861245ca403c5251e410f8e2d387fb100d0f6e1ed801f07c53cde41087050cd93cd61d683dc9e5f154c2bb4f218982139278cc7cb0ff2169c34984d09e2313042744f0189820f4c2744eb18f761fb2757c3270cf13a568b182e29d1720844048606875f1a7c2da85b300b60ebc1ee4e7f864e19fa72fc4250a95394e1e985b89c8b12842c34e2f89a637f63e8883c9be31f343c64def8b26183a6ebc4250a892a263a4883c904b1f2c2ac87798fda15d23b8c59700651dae24787598c4611023a7c5970b2a00ca3a0c4c10a891cfe10281ce8e7b129c2c1464f8c9e03ba39dc39b0b051cd61de844e8e5f0814023472d90122082393c137039d1c6e2f886ce8e17164c2da4613906e1e241bb45c9a5061b222d0c0970122123c220455f897215021f3c30724f10ede03187a9249247dc3d2800b04c50e8e00d825287130dc41c4435d885e10cc1d6845886870fc419dd2ef00f1093603084f5107e46440b4424b8b32183a109c03d07fa0fc40e2d2ef00ed05fe0bf9107081243fa0bfc3fd0806440a05dc0490175051e098928e828b080c09881ce824f0a8c95740f7867e0582059c111009e02ca079c1f7068a058205ac12b010b07f40e74047839e074409c85448083011c0208085016a3a2c1cf819520e1030619680ed095902d60bd8111073e41c40c792411f39021e049806305ee07cc8fc4085808205ec0238085010e02d407d80f3018240d41db81871bae3f74974907481830304780927303223dba060c14524e6375c09340b5810e03c4020817b018202d4729903501ea0d0c78040b58182021c042804102f6011c05a80f70676397a07bc08701e201040bd9240816b0bc40bd824d234a03c40bd808d243609f4024835d016a03d407b40c18182051c8c98e52828f0e8c060c08505e201040bd80470182394c7b791a502fd030604380f1010a010402380c1073a0f9c178817b028e469493582130496071439343e7873a0bc40bd8147234a460c024808d04fa084a060c047073a021c0238041010a030407c82f102f6051c8d283e71e320a0410943e7810a49ac0a343a3810a011c1ce9193028d021e020808707460f9c0ca903487cf0e8c043804107ce01040428087074606546eb907488ff168498b43e7832a4bb21dbc191032a3dfa0a2c39d05e21cd40c88fa4810f0214020817b010e05147298e5f049a0cee0a3818525d23912126ce5f031e38ba0a2c04702220214020817b2482051481a818f1edd05160bd91a502220bc495b919b016a0cec7c7818f20cd02d6769818f1e21021e04282f1045601040238087016a0514729839d028d05160a28f6f0302064c7e590590afa461a0e2c1932239021e023808505e208ac04380b5a32602d4729414785e208ac0a340b5873a)) (q (ReplayFast.packedGroup 6 0x21ec2be80ad0082426c4be897510d60ae40af8fc28083034c00c921b013e00ac04e809b0bf61c0c885804107c225d4435815f03791e36462878d0572233c46c86d10a4a442c46848d9813e02744e648d19e8a026401380190a56053c87a899d131225dc43b80af0286057c75f48cf813e026c2a489b6918b43d41bd90d1116b1aec379478d814e0cbc7a280df01ba02741b9878d0f9a227c1cb86bb21ea1b444ce85250a56262443b88a7828643c244fd0b106823fda34bc08f112a1a5c46c88a7116a227c46c910313b61894453832f037e3a3488289d6916b3d1406f80dd013e026404e809b130202bc45a82b913ae43d44dd81bf1dbe0cfc2cc8efb0c2e19441cb48b58132027404d8ef9037e227e87a89ba811f1a5c047891e90a71b048ed47e58d5a44322abc6ab0a9b0cbc228c37d1ed10fa612385ac811f155c04780a7112a3d141f490eb08a222721f4c08f113a155c04780a7112a3d141f48451813611444ce43e9814e3d1404c802b0032153446589870d9e256c1f48975015e0f0c1ee8ee906823c7a2abc09f0136152404788951e8a155c3f28853133921ee04d8099223643a41a091071ea1214e05386d1013e026c04e80410a76214c04c911b0d9e00ac00c88cb134222744d280af0aa61c0c4ba89b107c21bbc45a845290a703740698019013614a44d0889d10e6088c90d820d118a0d0481647e5933a232c053809d01360ae444e81bf207e0d047e147d5891a199a2abc6bb133a26842a989b0837b026404d80a912ee254c29d8e391f9a101c7e440a981523bb421b8ee8815310e421d9010814f1f948e2408f8d7a023a051d0090682430a047c0e101ba43d444a8f4501a600ac00c809b0d9e1b443f280a70a52465490d82230faa21ec0af88c5011e22842a7889e811f07d404f8099011e02740df81bd119a214c4d98557041a3f547708fdd1fb60ad415b80a301520ea490948c59f7a065471c487b90ee153c43d47d5813602b43ea92dd10ed1f560af8fe1032a392a053c6cf0fca43d444a8f450136029c44d898d1312153c228c1bf015b3f3c1a09044814f3d1444a90f508a21b3c3f286d109f612dc3ea80ad0d561b6c2a7855912ba26fc377862d014e26e4312849121c5029e45a809f013200ac00c86610be20f8422980a6916b038406988b38cde12c23eac6b9065e3d1406f80dd01a6026404e809b11661f541a09045216a0cfc15c82d105aa430c81790bd211e0e5c46a82a306591f5625b86ab0db6034c04f809d013613e47e78ffd0faa0ae416882d5104640bc8018feb0b12185c151867091673bbc1a08f228fcb037c01485ef04f51146197809b119e223446488cd037e12e42a7853f1f9e0cfc85c87e487d7123c3af40ad815a0fa607080d3013e026401580190bd6179c25883e108a102b64b086ab0db6255c4bc83c32115029e015801907ba027401480a712fe254c2f885f711a225ec12b88b505722312053c0e101a60264047802b00320274014809b232a12ac1ee80a7113225b405785f10bee258c12b88b30796091c78b40a78786122c829901121da449479c81f10246018415a82b707d20fac05680a72425153604f809b0d36153244ac09f013624ac44a8902918b0f1c1239092912b231444a492da07615da462c1bf126a231449c86db013624bc8dc854f0fc637cc41e492b8d2e250c7a28931125614948bf492b925a22540df88c501a6009c00c809b12561aec368852b10c6053c90d81431c46061c7a8492b928a06fc04c809d013624bc2b0904b1e0a0ae4057893b221624aa498c09f0136240e2a489308d2f237c7a288c30d2e43ac449890311fd25ce10f81b292070cbc35386db01be0264014809b037e25cc36f90d70f26447c1ba82d105aa0cf419f8fc11f7e240c7e24973899a027c04c862b0c5241dc88c845707a626d2481c29504f523464be88d513051a5e46186971e8a224c46889030572187c19790d7037e43d44c449038572187c19786a70132009c00c809d1ed2435c481833f1dca07640ed8fd51eaa087c0a749038d4e03740698099013a26842808ffa91a31a5c48188c31e8a224c35386db013e026404e809b11a22644381910b131e25cc31480af0dbe1e4c88f81bf0a922622468c8c31e8a224c35386db013e026404d8e8d11a225f431580af0dbe1e4c88f8549205d234635986a72206234440588290d92145c4b2511f865e3b7c19f83749d1b027c04e8e8ca23b456c373510b813e0274381809900560064885511b9dbe0d0477b4f798fa2134234bc6971125255e31590768d2f230c35386db1ef21a5c49c892d106e43ac3ed8931037e46e449746979ef223cc7a288c31ef21a9c36d89570c521b7c3c9832f21d61a5c1ba81bf11fd1a5e8758f4511863de435386db12ae18a440588290d661a5c0df911a8d2f43ac7a288c31ef21a9c36d89570c52202c41486b30d2e446e4ce85070d911a5e1be837b1e8a230c7bc86970d4e1b6c4ab8629106e1f6c04f809d237226c437989cd8d32185234bc6a70db6255c31488370fb60cbc359869721d627344db902f237226924e6c6db0c5220dc401832f0572162c7b490d70c0a0dec0df862d0dea434234bc6db0c5220dc04f809b13220ae42c590d70d2e06fc25a854b1311255e2b586a701ba034c04c809d223227344c88ffb0a3a255a4e6d0eb1222) (q (ReplayFast.packedGroup 6 0xcf491645438272150c0ea4fa9821e02327d3c19501f601d27cec59f0846183a7adca87153a091c55c423b813e01a41a9834b04761a941dd80329eaf015405c4e339c66061c7af4f538a0614242878d789e7b013c90d49d78222275a791c01f23293c5e31385a69e1f12e42684993844e264a781c8290f9646aa77fd03b0af53ab60f5810120293aa68c883f49d43132c3524e6183ba075c7814e5d83f2393e27a81629c7344a420391409c5b038c01081ce9c5716cc712c69f09d1388e72d8e6107f2397270ec3f91c8d3846010801702aa149c0a64e0f8b2216ca383c7070d91273e07e828705d61fd480a8709000601d24e1c403080245324e0c22b23e5269e178924a85b30a0c16c499f80220fd24c9c27f1371262e756843b1c3925c68a0840b228925a63d39249231e1e94004816292bf162c30d85a892b316442da49558bf216442dc45e185ee4b522eec5e10d32177249ec025002e4a92499c9332066076c787493383ba075c77f49298e620582469c6af0dc922ee212860e90ff07c4833487990f2389470681d91c4521e643c8e1103b6393a43cc1dd03ae383a3c3c013000a0d0a26ac6bb0d9d057643f917f0f0e0574294886710f217ac45d878682bb47142f38929027a1e1c8bf84d5126613ec2f5815d12d2264c4e789a7078e12dc26987cf0ffa234c1f4c62907d124ce2f589c289ab1e1c8bf8929027a13ec49e895f131627041e38621133e12dc26a87cf0f921ff43e985a720e61004499493d8922239a494c9290f0e009400b893d1c7222c249ec92910fe45fc27d806900ce219c4af89550362256410491d0925321fc3c3806900ce24a449e81b112e2239c3c3806d00d6009400b8401080e431c1f085f50b620e7c79e88aa92e300e407f86c7051201d4387878506dd24f643f878712e22164144893c92e317dc43c8866927b1e1c036806b004a005c4338401080e21e486385f107c124a647389291267019c01280171c723a82494c78700da019c1fc8ea890ff008400b817b10fe054c45bcf17112d22c603688b10802101c7d348b180da019c71683f91c55225e03480671e4521fe034917f00d622c41aa837b13b213ec3c3887f12be25644b886e9109e1fcc8eb889690ff21fc034806708020fe47258ea10302138471a48b1a38a22c44af88b7125122c68e2817b0f0e22c424888b7127a17dc77748b78f0e0d7c0ae48b192660d7c2f788b682bb17bc2f588b082b705740ad92129ea3188449648bb80da019c8a384011d7921fe036806900ce3aa40c3901890f321e4248887e916322c424888ba9e8b12dc2684213874a084a79ec06d00d6019c73e9089051a42da79cc06d00d2019c75c8e4b09e63aa23c3c78722fd3c8e7748f23031e3cd60c28e209e4701a477480671e3f38ec0c08e249dd306540c881871ea505a6134920702d11e1e3c3817b00d23c5c7748187032a3f8278bc0e301aa088a774c06900ce392c0c28e6299c30e5c1d04787a38a039c06a806b00ce1e1c2f785eb10b212c475a828921b51e1e8e286c701ce0354036806b00ce009400b852919c217ac2588eb521b644fc14485e707c244c401e83fd06da1e1c03d4ce181ce0354774806b00d23382782d1cb0e671ccc4274efb8d7e1b3a481c90310bd3bbe46d885f06be22aa776c5910bbd3ba62f584b09dc322543bc4edf8fa61faa71cc5e707c1338686d8341204522ce07380d5116527660358069071e0d524ebc2a70119273600e827a937f1c3c3d3840107de001c03b49b985d647ca4dbc187261526d637c8262934b069c0b9499d874a0fec1f74991844e263e17c826293133ea43e24983809e022a4c0c5990c2d25f632985990bb125ee1d6842a92f307b490749778d861bc24bac23b04f525b629d81ca92c307c4091816892af01840fc927c928b07dc08f818101ed250e1dd86a492770bc4134493980b20f7a49ac79d0c7124c61ec80570b7124be110892e8c1311e430483bb08591c7635886ad0de61bbc1bd865119c23674358868d0d0e1a9c38e8bc090131e443f1853e8fc320243f0435d86ba1152497c4a30b0524ae5118ab9028630fa481c88f028623ba46cc06902e6009c07748d190521fe42d348cf8c8e233636086ee914b189c45248c9878e23162c585a691531b0c1c786f2914b0f142d348a3898215f42a380b51e41227e1009034913b18642a9889d0d261a2c30191f50dc922762a986191f3a1a5a44dc6af0d9122563108511078e3c62267c693099e16aa446c5930e063cf4307487b884a115a435c5b50b66016c79a485d8c5602bc3c6c8210f7a11121f1c6210c5e162c1f186028d2f154c29e41bd80aa02fa056c7fb1031029e29486d0811f1f4c27c404191ca3d1444a808f0d2e0104465917f111a027c013801901361494295814f1192217425b814302be43bc7a88f5b0a7615244664041814e3d1406f80dd013a010444e80ad114a0ae40de86d10d760e5c454837d113d06f6069802700320274292852b029e215c90d815f1eaa064471f40ad913a034c04f802b004e006404e870311b2228c36885250a56226c0a788571132486c1f0815f078e3d5c0c88e408083029c7a280df01ba026c3c68539037e010436886bb11b20e5c05681bd057226942b089d8837b027404d903f067a411a020c09b0132446c057802700320274292852b029e) (ReplayFast.packedGroup 6 0x30529bec50718314dee23c92d6a6f31b6436b8c5aa6ef1acc3588beea6eb1acc2e45373a6e6285c2848c18a6e7147c2828a1ca6e34dc4630854f18a94dc62ac855318914dbe1bd83a0a6cb4d9c9b2536d8dd231f29b5c31107414da63158c30a6cf1484283851d148d4d969b2850f0a4634529b2ca490a1629a29b1c48d0f194d8617b82d89b671b6436b8db2a487490c22b535f88ae0434258535d85fa0b229adc3ad08592276209889ca6b314a43694d5b9ab6187c30c8be2a6af153c3bc9152974b2e9430e861f0c322e9a6e7cdcf0c3e18645f04bdd97ba187430f8ba897bb2f743158d5ca6ab1b1413985910bd2176a93dc6c524f54d4e23a84b091a7158446953518bbe176c9a7c47b23294d362ac85071f854d2e2b086e4a69308cc1295257897e495a9a3c3c71a514d1628e912a9b9f373c3128bdc9ab737443128bde97b715648eb4ba5974a356c3158bdaa6870eb42184ba58c4618945d253418fae1f7a99fc4bf0a7908d611a88c4a67b1b142ce86a4a677042c33e53398ac2154c6c953338d3e1a6c999525d81da497299bc48b0ae94cd68b486c8a66709dc2f145c98d4e1722998c5611b1d4cbe2858d8e9273130449c532d8b2e093c2da532b8b2217942d953298a3a305249cc4e31e420eb449c4fc98d8a3f22993c4c100b6015c27451ada35a226a992c62910154c8e1e3931f9ef2231298ec3c711923de67bc87fea63712e425b8d8ca4d349a4364531986c6288a98bc511078e134298ac3cb1e314c36587836117e925e60818978a61702bc0f2530789ea3b6294fd29f0ffd4c1600e91baa607156437252ff8d7e0d5a979c61b0c3e2d9a3b8c5bb0b6a0f5c3b852ef8be619fa8cbc7f30fb21f4435a84b70ab2465a976c6c506b5422e355908aa5d30c9c33e52e78942160a966c6bf25994b8e355851722554b76250857ea5af1aec37745f78bee135296ac053017d4b4e10f8580a5a318b475749438772250a4b8c3c3184119ee2f292990bba19ec4b89018a59b17dc36752cb8a02144c6c752b78c364ada962c61f0c3a2d72221c0af08854afe18892bb88fa19fa6a9c47901dd2f4e5e986290c4e2e925e9cbd30c56354a95bc61f0c3a2e8a958c6df015e1d2c0f252ad815e4aae41e87bf08854a961ee85b8a53f1f4426c51219e32448294dc47d0afd4a662c885e50b69459e2389166a52f11c421652918486462a6fecdfd09b14a361e58f44a50f15644965281876611dc216527f8dae162c30d9279846a16a293bc44708e2138c26184c1086549ce28586c8a4d320a43ee9152a4c7036c219525988e215fa92bc5610a79495635a85612489493e515836317f9492e1b18bf6a48710cc2388458a473083477f509b813e00cc0a6909a896715dc25986c8a4671a9c3548c70a387470c1bb47798fba1de2917c02f003e054a912c36514550eee1dd8432a43f145c364508988fa160a26bc4d71d171f443ff47e19d161a0c34286070fc21502745c8371d161f6c844520f8d860d5a902c6c10bc547ee1dd83ad0b6547e628b8c22a3eb045c25851f188f2197a8f2c5e71c1d47862488efea3b720148e8c8170ccd46fe2f391c4a34f124461051a58d7a17628cfc2f7136d466e283851d1a0d465e26884f707f215d28c8c36117e5460e1e38f191051459e23c867ca01340240db515d96020d845f3514791361b243588c54a27f0f1c8d5513b8fa220c444d5139a3b23082898c62f102544b635386ab18893e960308fa49d171b5c745512b8daa202c890c8291135447e31086dea2371a1c40551198c32372288bc3611425443610483a0a217124433651078a2213f460c5105861219e2881d2970dcd371e6e786211b8d43c635786b317f943be36d86d7181943b62888513184943a636a86d718f1435e86b8c6d0c3231ba86bc6210c3631d2061c3fd018526fe07f89be936f0a244db50d5820a3f2a82ec06320b90cee07f833a849b07e4126438985e60e22868c2eb257d1c0607f8700a18703f48f049c388fa270a44ec62f113925b60fa896c9193186c46440f981f24c6a85ec4b721dd049e08c812681ef07dc07b45a18c4616826ecc0f91bb10afe17982bea17304048cb484788d2211a421c465108515a60fd8568907f019441f502f852e40ba7e7c05b1f9d3f0622e8fc09f4306bc7d4483b82223e822a8c111107501260248550a16f0c1488b50b580a6096a858c42f085a130484dc3ad09d1424e0d29198a1131a4c2a05077a2c60b82839c5250da1419e2f791c4a0a7179c26a504b871e25da823c8170cd1411631085a6a07f0d544a04ffb8f0e0992116c0fd1369030e1d2803d05120d047fd87090f4248641f880cf04cd00e61a081870512047c01c822d02c2032c061903b84ce480403a422d80720a2439b918f23ee1c3c13380c5045940de9018076a0671a8c1ad502f809a4a8280cc29523c940260bb83ed0371400e08680bc9ffb0b3c86a49b58f0e26d27fdc18700f53fde113828104c124ee115893a9fd7015c0aa4f13976218946c14e619cc23c4c81b4e39832638824e1c4011c7125c636285910bb1203e4b88eb7101e3aea4b8c9c312e13f7606780cd04c2481c0b34107844e0bdc13040bb820e02ea7e7c2a30b6208c412b4fcd8982151a7e4c6a507623f162ce80329f871abc8ae86e49f830e9c21b84149f7f08dc8d34fbd85ee))))) (q (q (q (ReplayFast.packedGroup 6 0xff4899499b920226bc2ac85531335220e441855910e151fe4ef85591355250636089010d7a277c4d585590d8a0394071806b00d22504a3d8397014538b67168546a8fb1e2c1b9547b80d601a47f8c33f067a3fc2a3cc155036951de350869906b551d6010801702a951ce9fa83e0a147428c36454719c820d0427a90c6a7eb1644036806b27e9435617790d4871307cc1c450d1868243429f0c61b27c14efe30d93be918b186c4624ce78daa339aa37c6bf22b1056e030815aa56b0bec95a4f518d523d42915c061245525a60308968a8db0cf408342c38586263aa35c407007a01da4dfc7610e1e01d441ac00504c507160c189bf0802463c41a80110006071243fc09310fd4c963549324a0f31aa483c414fa352053aa34c6bb0dde0c3c45a54678d62143c36454658d8219743785463897e51860df853ea8bf1f2c9cd4323864619f2a2ec05907b9516e35d9158a8b3045c93754578442514aa2ac52709c9193e326864ea8a70e4c1c880eea8a3149c969544f863e0e82422c8451135513650d8365160d512e2a98810a893036406d865ea88f184485b85e2a88b026404f8456a887026c04f854aa88305ac1ad543f8d361a7409d543d87a616caa1dc6c504e64d42a1cc59507a216ca4adc50f0a46256a2e9c5d30d4950de0d682aea12f164c4359096990b1b142ef4a73990a29caa1ac4c1098a07524e4d339139236aaa19c5590ebd367e7b48d9ea8631914a13867c85bf0ae416f542f96061474586542d80ae094aa0bc3d308b1503e36d8c1299cf1b6436d8ce6a54b0f4426184e8a1cb18fc308509da16e50aa84bd40f25493cc604f94169e5312dc6894f1b9e36439479882d521393c6e78d82cf05b63ca278dcf1b05a2425aa15c75b0bb950a617e82caa84f0bf41818610a84b164c94c863f20ae1842a11c2fd058d508615c8372a76b035c9da541f840605caa00c5930b6a5004a0ec05b0b6503e62f2910e8087010c07c541b86be2fea719ce33032206047245419840604c40b843a3805a0e8aa0bc3ad00654a966f78593280a007401892a4a82b501c5b65367826a05e23abc35b0eae0d5a642d3670a3a3212a09c62d0c21504627a887ea81f164c6f7861504625012647c4291bdd32166428c890a26323a9ffc67f27fe19e2a06c6c527fa1a92a05c35b281304d43524dfd8d5637f2a03cc11057231daa02c6150c8a0b1aa01cb930a262e3aa00c5930c2a4a9c2da53fd86624ff25cdcb9b17a214445da53ff88ea12aa9fec3330065363672684f51d55273e03189ce939315646c649bd8dd236324d7c9c9137a153c4d753fb8d460d5a9c2c50b143929ce9c28ca294d3287c2b08a1c94cf299c539856114d129e653c854f14e14fe619a86a4a7ef1afc9f9412d825a04bc35250498d5e41229fac5e70d7a177a9f9c33306ad4fc65fe8361162d1de62a98778a7db122c9f653ef8992151a9f6c3c327d7144489753e9898e10b2808c62f23654036628850b184529862878a609723404452fd00d0a32140c68e4a4d94be145c28d8a4c94bf34342918a5e94bb145c2918a5c941328245c8852314152826285850f14112eb65d685170a022e425d6cbad0a162e3a9f3c4b9274d4f9627f8519143940466b68a630a1a3442806ca5109fe29ba720d0111c82100480653e38d5e1ac46d153e18b16180a9efc2af24a60aaa6c5c4b9096e362a9eec6b10b91413e317904f11354f6e1e593daa74f4e9c41b50498d6a1adc65646e58d6a158425f90490dc94f6e1e38d04a7b30f141f453d78946126c0775319a6322fd29eac6b11b354f4e2838d669f8b166c7e253d19896142c60e53cf879a13a234ac6950a7d48969128b16a79b0d8c513408f811e209a87fc61b21fd4d0625f9340a79718bc8b4527f827a3e3a8b4c6290d52202c41b927f102e200c33482cf277d2ec6314861b176143fe364916921fd4f263e98826a6831ae40af854f2681340e1e583c71a054f1e1e28c1ca6834d0429f511da23a20529e2c6b5097e158482491ca9dc314447704f7f9efe472a9e1c5530ab2362a9e0cdb72372368a5dcc5531771299e2a9855914cd4efe2c58604846b1b5c11a53bd848e27b29ddc0ad0cd936b636c86d71b593b862488ee0a3a322548e85341a68213e2265c03109954c8e1e38c14a56f14449914bd3a56e2f4a9dcc6a924fd4ede74585aca63f0f2c98f53b581d612aa9d9c62d25ad4ec618486f4a75f04d40ba53ad903e15d29d5c6c10de11de63bc853ca7530c4c334473588221cd29d3c7db0a7d2096288882523554e9629786d2903f1fcc40f53a3891e122c68753a186f622d29cfc3c32115374e36a86d71ba54e76358870723554e6e1e191aaa7330d8458553978c5a1bba2dbc5910b6d4da621f8d418f7a1f3a5cfcb9f0c5618745d84b9f9a82187c5cf52c5a58a4da45b453958972457a9c9c62f0ccd4e4600e803107b9429e345908a8dff164437f4f138972429a5d9cf130c32187c5d9538f8c4a17229c6c597049e16e29c5c49106263cda9c4c31305bd4e1665d8511191d4e0e60e851718794d9e6508517191142ce04c809f01a60384859519b8922285a876d38521da466c9c14f53a70a43b49b38a631ea635b29c2d389270e4e129c4cd651af2142c68453878a02145c68a53859a5613fc6c953839ada1414688538182e60d529bfc48f0922) (ReplayFast.packedGroup 6 0x24ce13982ae8f4702bc222453fa2123d9220acf072056076c7ba42bd897e14fa15dc1db1e11084694c80190052094a0b1c9331ed9056e70a815b1c260b3c70b415b85a20b54735412381a60842055d24907e102960f881230752119427a853b049a20fc83887a30f4e48543d9918f12da071c20a816305760af405280ab02b5385670a8e6905b63a2219ac031005e0cd2712c3d31c4a394aa80c6d70c3a202aa7fc4c70a8953f622c8455077a10441f1441d883a1512a7dc09d013e1c0aa7cc049036153de3108668a9eb0d0497554f38ae207bc10a54f198a2124460c54ef88f21512a76cbed06c22c1aa75c22705060992a74cb0d18c6091c5b25459848e2d7a53fc5170a36285a190c70900e908d630d823484df0c8413782ae94f3192ca2c4a6794ce29e453f54e785720ddaa72c6b70daa0df486654e38b32194430854e1891a3cda4bac5e312ea0d1c35254df848e257a4bac30b12e953760968032a9b70d5c1ad8207281605ca988c01d2621536602880bea9af1b6c2e454d58ca2412aa69c48d0cd953461e984e2a99f194496b53bb8c420a3c14893bb0b5944861e186272241533636086510bb53f269fe8fc8a997522414692b892ef25041c789770742087432751af8d62153c8d754c98a4e13aa99ac8c90a2e4cd2a63c05909c553161be832f06e5530e3558a1aa1cb166487254c1825604bc2a354bf8942113aa5ec63f049552e619e94b8a977027418494589def07740eb8ef6a9730bdc13353fb8d364feaa5bc30b04f552d623689b4a96707b40818728a9630c2416450bfa9620a0414590bea96342841429090a95f09cc15554ada8a61bca3f0c6d70fc140c62bf81170b013c36355880a8d9b14943664efd9dfa076c0eb8f0c9dfb3bf40ee90309edb3db47684f679ece3b1aa27c11322d600ac00f80ef01120e2ca274f719dae3dc40ec8f82a9533dac0ec8f7a9edb3df40ec8f6c9eef11b4a544f679ece07647bb54ab9d9e3b1c768846d044e52a61d283fb058540e60ee81db2071529e1238c70a94b145c58154a397ea091c5ab54a18c4a3cdaa4fc5ff12c95276077802904f5522601d9488a93700ec03b4e49830a06540cc8e48a93300b48c45497805a0532a4ac12d0299524e0bd8172a92316c484b548f847a462295cd2b9062d523691880f6a91716643085489851a01d2a42c9390a9544361bd910ca90718943108b94a903149c0dc547f88e24d6a7acc4011eb151ee0e7941f8036507aa3cc32f06e93cd60c782091dd23cd2a39c05b00660f4484b5471869a0e82174c229059e0ba2a0fc02f07bd5016198933ca5d707ac9758160a7eb044c0465309944228742ac8a2aa4e34a3c00d9270a5e308dc182827aa4ff04c4a0f525982ee05d406b8562a4730edc1f89235801a004c8f94b1987fe2c628edc46f08c615d2482c59112094746237863ca2cf04a40ba513b840e05da86fd2590a89125622e8494a12f016c12d503f84ee094a7d9c4b70a0244ec2694f398c4238b6354907b0d121a1c93c4b37a66a16b24efc27306a927662d99405088e425a4d5c6d52199266e2cc824b0eb6178a321d1670c86183a4a0c21712470e341d04913864e17cc33c49058bd216d2480d1db0c0523ee02d8f3091eb1b6c91c422d85d608b2477c623166d22fe0fe809b022e48d245bc10525e11c8e02f8722852f0a5c117827a87070d041c148b388d62672279c45f09e62672447c46507520fba11fc2cb058e08fc307488383f24c22383c5930c2105762f4825a81cf124431091d0807321c401c815d11de039c266c5292301039e47a890111ce14140ae88ef120a236c35c887101ce0354035806712360d8445584cd0e0e0abc19388bf122612c431284911c0a1722383c5050d9220c43f980e300d601a40338021002e008c38381b109ba073c44791d912260c9c2f9825b05511c1e28280e3004208242bb854f11f6073c260888e899b240447a88e70a0a21c40348067036e082436488310fe615dc2a788fb098252120aec4cd10e200e403480670042005c0ae84d50a5a51e20aec8e7099a23d448288db0d7200e44a08025002e1c1c37788b328e60572383c90111ea13f4266891b0e0e220a0aec06d00d601a4033815d116e51c2482c9d9007123863e587ac916f0f1c9fa8904911f153ca40488391ea21c4480806900ce14b4477927f036921c601c887113b2236a438c03911ea217c4808363123605748c0854f11f638b4297403991ea21c401c890112461564441892309f61564422488380d601a4a41487191ea220c438817b116d220e438817b291121c6438815d123521c6438803911062404010801728fe14a40aa488390e200e427d890100d601a403381b10412220c4ef947f0aee1fac8ad86e906f651ec81f4883920205742ac892290e3220c4804039928224040348067111e06d401c887111c2220e440888302b923862848e3290e31b444d5403980d2019c0da803910e21484719403980d2019c0da806d00d6141c71988831e72437c81380391f65223e010801702aa23d4716899b02ba240448d8507111e23ec071802103aa41840df88e0a913008400b814c9c5b1304716548788da089c16151b9837e46e2a42c06900ce06d40db80b50a8d2506360890111ea248c2ac89410a0e01ac034884529070deca3d835511b552062a388fa935f)) (q (ReplayFast.packedGroup 6 0x44c2769444aa8f0134a225545a2f63b142e682811d8d550e033811101dd548619b834d2a423afaaa0c0932a6954fe02d92faaa7b03c406a807d293601dc1448ec5006a3b1c1178f30aa7701bc08a81b1163205ec08c8ed501e2036c24993131da24b2420087ab1db61c4c03e949b00ee09f41448ec5006a3b1c97dc5b125f5124e08c8ed5022a3b0c0788ecf20a251ac20387130f8e124ca9cc5711db154de765829102f603c47d39489006a0014762951d0b6226e4763822f05320962a9ac1cf1d8154ce30582c885e7025417987a4aa63171c76d5509aa123b74a97c46f1db14b9690c82669633401c70680c7019e116c0bd8b1920770cdc98991951d9e1b140c6803d06963b1c144903aa00f069c80351a385d60bc476592e51d91401e0d191a3200e3b528d1c45f08c63b44a848edca00f06e40b6806908b6513c58cd1851da1223e2e08eda892b0ec480340ab815609fc76c40ab8206019422e809701563b2c3e1888f2a3a1e92055c10307521174059905113ae12540f58ebf034e3b5c58c80ab0f8941f61a68ec6892b02cc7678111054e040c1d4806508ba025c1f892490f8a1e9424a82e70cc20cb2447c45d075202aa13fc0971db60fe476780b31d961f0c38b8ec30206117c03281ef0fea09fa3e1c2eb05de41f4763427f8e2e3b0c2b881ef012e0fe47678edb01663b2c027810308be1d34a96808b234609f414f8ec51d8e089c4dc414784fe089c175845f00ca041406d84791db23b4c04b81471d8607bc2b887f50f4a1d343e19249111e0fe47678f3d2a5b05ec10a488f88be124c447905109ea13bc79e952b9d7e156e0d38ed6828f025c22f80650e2e156c3d4924923ee1e9413081f903ea0cdc75f81471d81156e1d483f08933156c24c524782f23afa8c2c46b1db13f764ce8ecf22f213ce14f8eda82cb45dc763810f1f423dd476b8ecf05d6062c14283411fba3b1438f8ed509e61e9c3d4918f23ee059400782609fbb0d040c582271fee3f743b287ab133945de7cd907d8b8e3b727cdc62d230a3e6c75f91771d9641f40bd92471d8e0a7c8c2862d1f363afc8bb8ecb20fa05ec9238ec7035e3b5c236810f1eea3b3c4ce87a7231e54ac19b833f1d9a0c2c4e6552b82ce54960fc8ed8a48f0bbc23695130682099c3b08765231e1eac4cf8164a2ef461423680b3054e3b3c7d08ed7133a1e9c3d4918f23ee45dc0bd92471d8e0be41a08269001e0592923c10f248e0cdc982524782ce07dc9875177854e3ea283ec10f248e45dc90b907d1da9491e0878f3d1d9e46140268ec5248e3b1c14f808ca48f09fc44387a923ee26427cdcedd230a043c0d18f3d1d9e549476a871f22ee3b14046801b054e0a7c9478ecb1d8e3e6c19b8887248e3fdaa92c1a32a4a54a64eb8ecaaa4f3b1ca8194aaaa4b3b742369185021e068c79e8ecf074a1c5c1f792490f8a07fc3328105093215ac1115185a60e3afc08781ff034605cc00d9177242e3b5483e82a71d95021e8c293071d7e07fc08781a302e649fc0bb88d900363b0419b8303061e0c241869177242e3b2c7668ec91d8e3b5413e81050456021a8c2c0eb1db213bc27a8ed71d7e06bc0b9801b23091c36087870d2a474c1c75f550581fe01e2987c39d1d991c5e20083ff07f2383476b87171d9d41f6a82930f1c19156e200846d105a0fcc83e855b1db127364e68088a60b0a6c9828088aa4306148fe4543866e0e341ce8ec30a8607ac0c2901f02c1547e1d38f751d9d270604a89c0aa3b07bc76c550d832a26dc75f8321067a3b34a8d80932a1a3b02a8dc7f523e61c240028fa6aa33025404b8ec91da611c481a432184ce48b490c80010641545e316825f07ca1c7c2ee551384fe0a1c76d8ec51c1a467438f8ed4a33b0a148ce95132a2b1dec86a551388da492493283f10026263a8cecedb2a263834152804d05f20ffc0458ed7034e3afc1a090d5233a099aa89c10505f20a1ca88c401296951fe223947eaa1f111c76748b7916e18e421a85fb08595436098873eaa171d6c76855098b8a3b6aa83c75b1da543468688ebea0fb00341778665020a117c0328729258e1e7483e8638a55742dc764507d87520e946ed8ddd0c3a4aaa7fccecb05de199413e8105080241f43d487111ff2001c03c530f85de041413e8401296a3b1c33282991d8a00ec9878078aa0b0bbc332827d020a0a7c1528ec71d8a2644932877b0639540e8be944585023b12443c3a508da0fd22e1c46301fe0a44332888700f916f62e185bc9fcf055c27240b1816203ba194c3290cfe044c1584e9f9fce3a7c200912e9fcf0fe41fe8eb29dcf18a43138baa9dc73b8c16a82cf1dcd3b8e77182d11fcd44265028a9d02862d7a4c4c0ff13121252848c1ff02e541c623787f4a0570a2403e4ff180b2055224ac43709293dd602780889ee311bc8e74f6da1220a3c74340a39fe2028a10cc2190b013d961be8f049e3f189c5c64ee99dd23cd478f4f2788020fe47514f09873e225a783c39f0b053be610f83a0931b1b6c36b894e930f261c28085131341261e4c3850713193bce25c814309a53a360df8ef29d130ae404f8099013a026c0578f271df2104c0df894e9cc339847b849d19d1a274270bc3d32889252636c86db12910ba608282e890a7214c32383990cf13856070802b2329260604f809d130125b634e86a10bb1) (q (ReplayFast.packedGroup 6 0x61c70642d79d7e383416b87a71d7d0b5e0c38ec304023b3476c81fd1d8203a416b827b2a620cdc76e91fd070e1cda16bcec304023b340fe901f1d8200446ed8ddd044a08bc11b8ec51d920dc454581e50e961b7c16b82bf291a1db23d3cf9b1c1a060c07d801103ce54bc7b887a70002000c01d922b1d8a0bbc17a8ecb20ae3b223d3c18300223dc407d81e70f4e01d400490748f4f52ac02f801103ce03ec7b890fb24463b0417d82051d9918ee01d8ec48b9703ac06b8f230111159e06b80e9139900460f380d701d209f42e58ebf040e07fc7668ed91d8618ec00887a704f6007490b81a71dae54c42b78edd1db611bc3718f750b9a3b3c2b38ed08f4f09f431d80110b963afc06b816d242e0134762828b1db6097c765463b84fa035c0bd863b1c1a485c0268ec505161e5ea948eda8c774bdc2e5c27d0c76172c7068187002118ee13e80d701d209ec00e863b02f6485ca558e0c8c7709f4074827b003a035c04480108b9709f406b8edb0b8e173476e8ed100e2059e0bd808c80e311b406b8f751d9e0cdc0438ec300e21e5c76a407188da0e9408183f91f4a0fc476687a7040a463c80f88831db1004676d8e0d00be079c06b80e90b8e17342e58edd1da211b40088ebf040e080c0ff8ecd1d823b6476182fb0dc6024c07d82130e4249f4767924d0fd218ec330807104f64bc41128ec9057e0c4c1968eca80e3038c06e8277051e0d2c0b784951d89004676d85c71dba1734768846d1c1a01c40088ed880e33834074827b045e2672008ced109ea3b740f3833702ce1ce43d583f307ea01c4006801124560bec1c68ecc8acf13bc459856729771f9c3d354ab832a3b0c0ff946d830e3afa97bcebf03fe4ad60ca8ec287e713d41f94fef8e121cc407b4f71866e035c074827b25e208bc7648ec5012a0bd495a8f711fde383295ac33f1d993e960f382fb08da4c1c4b48fa5251f00341fa523b80b616c412c5179a6263b3a7b8c2011d863dc476c4fef84da3fba8bbc0891c1941667648fc185ea3e6ea988edc9e7b081c0bc4ea99daa37fe8b58ed0870f1e6c95a425f870e097c76a438781663b3c0438ec3069a3b34aab83370b9a0e1c1fc8ed0870f17342e38ed11dba117c1d282fb07e21e9c3cc955d070d26761478ec492af03fc0ca94f28633089c13283190ec1125e44f80871d8606140f589571d8e125c113826492af021c761818509e61e5e0438ec303d645e43cb8ece913f021c761818503d60a041458edb1d8e3b2c0598111260a3b3c8c283370f2f0e9476c84f51d52059a2a1c5c1069e0d1c35280b31d9e0e948c280871d8602ac1fc8ed307e21e9c8c785428633021c761818503d60c622b1c33f044e0a0417b826109e31d84932918f0f4a00240b044978ec20c668c7930702cd097e33a883a82cb0cfc75f4147809e4bda043cedb021e05947688f9b028e3b7476680871d960a9c33841658aaa05940d1c5c51db90596087917b1d8a059413e84971d9a51b43b0918f054e3b2c19e81a31d7e1e5c12f8ed68347043c8bd8ec502ca09f424b8ecd28da49943bd82a71d96435476a847303fe068c6ff425f9d9a062c0fb816709e23b620b2c4971d9a097c0878fa11eea02340448ed71d9e068c00f95471d7e0d541a28b1b080a45ac76a4087a2ee3b1c2b18ed7063246140878f751d9e45dc7638f9b1dba1f0c043899d02ca1ea475f91f712ad158e18c8fa0828f3e6c76e889f1d8e3cf415282a71d8a3b2c2b18475028e3b5279ecf9b1dba4614043889f1d8e043c7d08f751dae3b3c4ce87a923ee0e7476582eb02ca3afc4abd27103460cdc82c88cb9fee3b1244fcedb0b9a171c7688f9b1db9125e24b85628f2f07dc17687971c1a03f44db818705223b1c91d879b0efa0e1c18e90b71d92025491e86332aa51e5e176831103ee043c0d79253011a3b64762889f0f2e0e1c3718edd0b8a1754155489f84fa499408384f31d8d1c368b98ec48633043c8bd8ec504fa51b4932877b0ec2463c3ae924d054e3b2c19e82f71f363b7418c8ec9013a0c2444f80eb03fa07fc386954d1d81227e184809d021e019ca5d8ed5028e03ba18ccf9b021e45ec7628ddb1bba0b3c8008319062e186408290e28ac7043c8bd8ec500ce080444f8ec912ae0a9c76582cf0ac63b447cd8edd061e461407780871195158e033810f113e3b248bd8ec512ae0a9c76582f1044e09f412f856304c21d7492690010b8a3b742ff950692af019c087820122f63b1412f8fa11eea022476b8019003e03bc140830f1dba4654a554497892e15562e68ec6892f11dc76984731daa116c2e28edd092e3b2c2a880b3054e551caa4449785f2043c8bd8ec5044e097c0318ed3012e3b6476a8285020a19944ab8ecf20a2158c130875d0eca49943d987c70f4a3f042aa849692af3b14113825f021e3cf40d185631d7e09848fb89568ac70cdc0878ec706823afc94781a30ac5543ea8784acaabb1b8c76c555b83ee01841a281690f4a497caacd265001e09a20b4c009001605a24dcc0950456264c4dc8ec504fa0a1c2768e0c92c309a49038960aaaf07ac0f695559d7e0d3476655538baa3b72aa8c34d02f250260999408845308a4178828304c548069008078aa9f05ec0c181711d7d491e27a9246aa9b258475f554b8bf60b22aa4cfa11d9e114c8288ed7164b1014592544584fa) (ReplayFast.packedGroup 6 0xcf4908926520ba3b6218cc2fd024d0b5e23d80110606550c00c85511db5003676382271da2263c3b292650f56003476c84ef09ea54aa006c46d05f2018c44383f51d9e00340278ed9010e3b0c0f787a501e204040448ecb054e3b6a103c119054e023400880670246080476e8089003e02cc767871f1d8a081c76382271bfe3b64a228f77131e3b5c3b281a70f563afc27a8886840f00440338119054e048c1008edd1db211bc38f8ec5260a173419b825f1da2125c75f4201860649ba0cbc0fb032e01da0f3c76524321eac38483f1000e01ea0b3c46d00ca0bd404a816703f6068e0838ecc82cf11b417a809500ca03fc39487ab0fea1c2420080110dfa20b41f9827d000e3afc03b817b02e605dc016801b066604d414786ff04ae3b12083c0ff073a3b0c0f7920d12ad03ce1458ec480233b640798e0d02ce3b5407f80111d8e079c06b8461020e05ec9298ec50346264c3cb410782ce3b540798e0d010e3b0c2b8846101fe0044763806303ce041c75f820704063b3476082f70126482a083c1671daa11840798e0d020e081418c8ecc820f004476380f31c1a041c1758ecb22fa3b141138ec106824c84140873723ee0992083cec10126407c0b38ed508c203fc0088ec703ce0d0491540f381e6059c76a81071da203ac203917881e7059c76a80f308ba3b4c083950a81e7059c76a80ff04023b0c0798ecd040e3afc0c28ed90ae2081480f801129ea3b1a079c1671daa03fc0798e0d0346080476181071da20044763806303ce03ac06b82f70e4a1d4c76c8571042a05ec16b91948633004476381671daa03fc0d181e705ee041c7688345245a09f42e541a3820e3b4407580971da60ecc8ca40f384023b0c0b38ed501fe004476381a3012600040048ec10406081475f8ecd030640dc07941a39db6041c76881a302ce3b5407f81071da20044763806303ce03aca5582f90f4a4984a3591788403059c76a80ff00223b1c0f3808703fe08047068ebf233e3b3207fc0ff0206159a083c0111d8e0c6475f82071d9a0bdc0b38ed503fe3b0c08181071c1a100422f8841851226d2083c0111d8e018c0b38ed506323afc0ff8ec30206117c1018ec10126079c1038ecd05ee1e949328841034e041c19b92589083059c76a83191d7e07fc7618ed90ae23b5c2c283ff090313bc68a4319a60e0c62083c0111d8e035c929808d1d8a09f4083431982ce3b542408ec30206117c4208ecd040a3b0418c818510fd0c660088ec705d63b2c0b38ed509023b0c22f8103038a38340088ec722fa3b141408341063121060b38ed509023b0c22f810300223b1c17b955a8903059c76a845f00223b1c04381fd040238347608ed91d9a03fc27a884082cf059c76d42d7803e486a14dc2c71d91059e0b38e0d010e3b0c0088ec705ae3b2c175810105350b5e06b80e9054e4aba14dc1671c1a1c7c76280871d860044763829b030a3afc103820309023b347608ed924ca024c7b8905c853700447638ed91ee20b5c04980091d82080c1028ebf1d9a0a6c1a2920700223b1c0b38e0d0e3e232a16bc1671c1a1c7c76280111d8e018c0f3872524fa463c8fb848105ae3afa240c0111d8e081c766833d1fed0b5e0b38e0d0e3e3b140088ec700c6079c14d901f040a158c766429b80223b1c0f3848082cf004476381671d9a081c102829b1d7e3b0416b918f26410b5e76d81671d9a3b6414d820504023b0c07d89bf1da2273c760809300223b1c03181e70e1e4af476282d70e49273e23781a285af004476380e905d60b5a4dfc1671d9a0814760809304023b0c07d8ed9040e3afc80f829b1db6004476381e701d211ac27a8e5d139e463c765870f257a049c76241679db6004476381e701d6035c17b81671d7e080c0ff8ec11db23b0c04980fb1c9e26fc76586751f4a1d3410a856b09613e960088ec700c6079c3fa8f7188de11ac76e8f238b8a3b424dfce4f02ce3afc0ff8ec301f6080c76080931db23b6c0088ec703ce03ac06b8287137e08542b584b100223b1c17b806303ce198433790b91dba41c43bb49bf9c9e059c75f81ff1d8603ec0088ec705ee1d4c4df4e4fa5ee059ea5580111d8e0d1417b81e71c9e059c76180fb136d393e0088ec70e6e47dc14480111d8e0d1476d81e701d2178408380fd1d8a0b5e0938eca853708041038ec303063afa008c2d700223b0c04381ff28da3832008c2d7002208247278e0d0536061475f82070741393e0ca82d780220b5c545cecb139b0a7476d47a781d6035c258476d820203f42b3cec3010e383216bc3110022159c16b8ed11166173415842d78ace0b5c39880110eda3b343d388b385323b6a3d3ce0d00e23b123b6c1e7040e081475f901f1c9e3b6216bc70905ae38342b3c4f300210b5e0088edb053a0a647658ec501fa52220b3c1ff03fa3afc8fe8ec080e303f417694cb059e4aaa008c071002238342b3816d01ae0232008c07103fe3b0c0ca816700e207fc76180fb00be3b641038ecd0022079c06b80e900ea1c3c38892610ea61e143be82d704f64bc41178ec91d8a3ff41798ecb08de11841968edd0ce63b5216bc07103fe3b0c76c801103ce0cdc0b689f506da08542ac88a92449059e03880e901c6037401d803d1d8a3b3c117827b0d8a0d2c0b7849480e30b5c06b8edb02ce159ca988edd1d7e17340388ed0870f)))) (q (q (ReplayFast.packedGroup 6 0xa6c185838900c204cc76883a71daa117c392918f2a4217521d3c1bb05360c2c1c4809302663b440688ebf018a00840138011023208040778ed90276116ca088207073a3ba21c4c1331da2034475f811d0042009c016801101e203fc3b681f301de3b54765813b08e20a748dd8ed91da60cdc126429b81a206eca1f802d1db60a6c3b68ecb053a46ec19983588537034475f8ecd1db6171c76e80fd00c204cc768846d03e20314049927d0f360e24016829b01a23afc04981f1018a01843064389860a3b24aae8388827750fc4b685d90d3e04ea099c13308c23b1a1c3c0d106823afa1c2c301060e3b2c76481f58eda0a1c4e0413381a23afc1a0813283970a2476341659d9a40d476441339bf23b640688ebf08b607e42398ed501fe047406284771da6025c915817b01b6006c90d8386820f481c49d40fd82ca034606885691db9034606881071d960c0417e82ff1d9a3b2476380fd0eba0cf449d40fd82623b0406881071d960c0476682fd1d920dc417f8ec7045603f407680c5023a00bc9269215058a072c2fd85ff0a7210cc7694107826a04cc0838ec70ba204c476080d1020e3b1c1858ecd060a3b241b880fd0eda024c06281f51c1a017c23687250f3255741c241f581a2041c763830b010e4daa083c0d101b2006c083827d050e45da0e3c76d13263b148ce95171da9041e017876f00c61db407e80d102623b0404980c524fa47dc0838ecd01fa04c476080931f79041e1838ec90456263a07ec1310ba63b02068c02f01a203f48ca8ed081fb041c76985691dba03f401380210022034407780f1038e3b342a18ec700c604c47608093026a0314017846d074e3b0c0f4927d245a1fa42b283370bf618f43708396820f15a476e80fd004e008400880d101de03c42a18ec700c604c47608093018a00b423481070dc207d476883a71d8607a493e89c10fd23b24aa5863c874f03c404390430e2e52d470641f581a237e2083c5691dba11a407e80270042004406880ef01e2071c76685431d8e04c476080c51db2024c0fa922d066e0e5a07ec13502663b6c07e918d1da103f6013801101a2150c76385691dba544c76595430c6d03460e38ecd0a863b1c03181311d82024c062801b004e036c22d80fd0ab6041c76883a71dba034423c8ed51db23b4c0fa83a90f4a492420d41078ab609f42a18ec701fa041c764845b01b6018c0988ec10126031423b847b1db23b4c76e81f50a761ca43db88472a3e18de1448e0c8ab703f40838ec908b6150c76381311d82031476c81f5138103f60e38ecd0a8607cc2ad8e0d01fa03ec76585d5873a3b0a2adc0ff1daa11cc0438ec302023b2c10385dc874f544c76582892a063832083c1311d82174c22d81c71d9a150c763806302623b0404980c5003649f43d2872923ee49243db85d51dba0e9c23b84711da23b6476a841b00260e944c78ecf2a263b2c76d80b3020e383220dc45b01b60fc441683ff1c1a156c90d43a782623b0404980c508b6150c76380630e521edc2ea802d05923b4c22d8093018a018c39487b70bf637bc1d3853b1db10e9e22d802f0036106c20c83a7086a0f7c76745d588b600b423d84791da23b64769853b075217520e3c1c70ad304d409985bd1db515962a3843284af54cc76441f38042009c00880f101fe03bc23a8ed4838f04c476081f3018a04740108027005a004476e825701e203fc0778ed508e611c47688ed91da61b8c29d856909de3b5c0e3880d0f6a474442185fb05923b220e3c0ff1daa3b642388ed30a76031c91087e7038e15942b5820f21263b0a2b4d06d297615a215fd17d1c19095e76e85431d8e018c098802f04ae1b1415f876f0bf63b7476081f30126031493e87e92aba18f215fc1311d82150c76380c5005a0b24764833d0c6d095e76e81311d8207cc1bd85431d8e018c09a8133018a006c01686a50b3216441648ec904560dc439082bf111e270413e82571d8a091c76c86f70dc633c2447c02f0edf118c2368ea88e43024c062811d0ede49349108721039611b423485391da24684769463783e6018c04983711276320c3b092650f321e9431b83888a8704d4099854306a6223c352460da4fa1e6c90e45d788da09f42798e0d08021bf22a1c1350266150c2e8ced10ba2175c3524543826a04cc016827b02623b0406284f31c1a18342e985428c1b03f454545d5aa96106a2a1c5cf09e6383476e846d00ca09f40498543244600ec76d82991d89174e0fa8ed88a8700440bd8176818b03142e98edc818b255c316824b05de3b2c46582e7005a03144e6827a818b255c17a8ec90c1a0bbc76582fb1d9a18b42ea8ed11196033c06580c5023a0cdc199834d069e1a9475f84c90bb2258470682070a863b524b0c18704260584767918f22ea3f3c3878ed51d8a1004a4d45d58baa3b4c23b8df88bab10444ab88cb0baa092a4abc8cb0ba63b7417a8fbf1d9109fe200827f1c19174ea9888ca8b9f173c2e948cb9d8e0bdc76682f129323b22443c01102f121fe198933326791e5e17c84f512c11cde030806320fa3afa2e5c46308da11a476a8ed11da6027c41c455183ee018407f870900121fd417b8497aa623b1a03bc0ff00ee100476884618b9a3b6a003c1f700c203fc00080070006058439c92310f5620b476885d51dba0fce23182fb0f490ece04a80ff0512) (ReplayFast.packedGroup 6 0x854006875124923f7209dc0631dba1c7c76280b304be549a079c013002205e40d38ed7010e3b0c033875b1db207bc0798ed508e6513a079ced308fa03cc76582a701660444767845320a2551459240f383121f0c18880871d8603fc009801101e63b4409d817b042a3b643a6875b02f23b4c2338737074103ce009801101e60ffc4d28ed681e703cc0c4c0872a723b0a079c0871d8602ac769801303123b3c033804f1e6208943e1847d0022079c932817902e60cdc0d380f324a23b1a0f3c0ff002600443a89493042906260098011134a0fe422f87c301fe06247638285247106260438ec31dae15cc0558ed307f211f4079c087053e027c033801301e60a2c762822f22f6013401980d901160ee414b823b036503ce2c38b2a80cb13cc0438ec301563b4c1f2818924920804765806503ce3b3a032c0670026013c7ba8f3101b608bc079806483cf117c0f3420188be02cc100418983121d440438ec3034e3afc0f580ff2a7254b20c4c4f3010e3b0c0558ed308be275c04689830116093476580db1d9e007c3d4924905de19941fc87e90f8a22da032ced100ca3b1c8ce8ec503122642032cedb010e3b0c0558ed3013e1994177862d00ce117c03280ff08fa004427990d50ef61df4924824d034e3afc0f5927d064622f2126c45f1306080676781e787f24b0a0c4d2652a29031e0fc81fb2aa901ee2c985b880c701ec7658edb08fa018c06c904302263b0c70685c71d8e062476480c705d606543b6833705b21c32063cecb1d86383476380c71d7e004c443418980f63b2c23e8edb00c6410c76181131c1a171c76380c71d7e004c00892f500f63b2c17582910eda18b423e8ddb1bba484486192650ef60c5c16990e2818f0d0441940639d9611d400880631dae079c0c480ef013a3b2406385c71d8d062676b806700d201b470681b503123b442018866818f0a1476b89a7050a0bac3b680c683cf1db4173830f06120c347668ec91d8e0cf41429211018f499490c877b0e120c5c1678ec50e3e38340cd807d08063c8a031c66f08ea12c4765857d1db23b0c7b881ef0b8e018c76340c3a1a23832031c76d0022018c1758285137254347648e0d013a0c2403380ee80f73b6c33784750022046410385c70b8a38347638ed100be12b4258828900f63b5c2be8ed91d863dc40f780fb032a084c76784471da6080404b8ebf2a3601a48d1407b8512100c0cd80c31d9e111c769846507520fc40f387ab134e1c4c764807b063218ea061c03d074a00440cd8289018601ec75f870900d21e8406880c707e108060c280fb051217841cc8ecc83e74acc7664169802600442778173034a3b5a09dc013002205ca099c2ff04f60d3475f818708c23b4400895311dba172c10980fb0ba9041e0998ec9020e04e62e68ed0826718b4208824b1f7d047639f8ec0820f0dec1d480650f621e7c3d0926708d2025c42185ff020e1db480087f51d8a0a648f3834d0c7a0fd475f81f12789041e234879f075217fc20b884306f61ec43d0863d07e20fd431c85610d6a1234311866d2362472a07ec1d51d81034608c8200818f027c7698edb08ca3c8a062ce0d092e031c06680cf136d004e0998ed1230a3b6401681071d8e03f4185813b066e09ec009876d1515004e0098ec101fa04ec19b802d020e3b1c1858139026e173c0b48ec9012a3b7413d80d11d7e07e40998ed109ea0184062811d0042405439485d70f563b5441f8ed3030a22fc7614169919a0f9a09dc1071d8e03f418580d11d7e07e40998ed109ea031408e88830e721eac126813a81fb041c7638ecd01fa05a43b68ecb05fe09320b4cecd02663b4408e80d11d7e03f444187390f5607e427a80c502774a3c92f4107870e04ec76581331da2041c0688ebf03f213d4062811d049a05a492f410782663b440688ebf023a0bf41808ec91d9a0d140838882838f4c3c761413b81a23afc0fc81331da213d4062811d0eda071c70680871d8604ec76e81f3030a40520f9c02d012a025c7648ed30c1652c209dc76d01a23afc0fc81331da213d406295130275071e3b680d11d7e03140fc89b682770edc91a83f4802704cc76880d11d7e0184062809303e204ec76381c71d961db476c84f508d65044394817b0f560fd400983a523e63b3c13e8287130638320e3c1c71dba04ec76380d11d7e07c4062802700220c0c0f982692a8626dc7064269838e3b740688ebf03e2024c0998ed100c2031422d847908ea1ca47698ed91daa1eac1d484f504fe0fba0e3c13b1d8e034475f81f1012604cc76880c508da0a6c15f8ecb0eda071c1348e0d068a0e1476642bf853604cc768813b1d8e034475f82fd06023b24766822b068a1e5c76c429b82763b1c0688ebf05360d04126429b81a23afc09d8ec7068209a60998ed108da034475f81f1018a024c03087290f5649f48fb813b1d8e0474915922d04d2544c00982271d960fc47628073057d09360998ed101a23afc08e8021004e004407880ff01de3b542388ed9049a3b4a09dc1bb02663b44016829b06160e241d38ecb027609ec19b918501a23afc0f88093018a0474915923d030a159a09dc3a71d9606ec14d830b0712034475f81f1012604cc7688061018a54c476e813b09e611b414c8e0d0fea3b14384818729110e9e01683a7139a46ea1d3c09301a23afc0f880c50376)) (q (ReplayFast.packedGroup 6 0x5e204ec0791d8e00347068065050e0bac04e876d136a100c76b80130022547476180c3018f549475f40c3834a05ca04ec0791d8e0194175800d1c1a0a1c3b680130022026c0bc8173066e05ec190409b80ca01e4763800d018501e60068e0d00ca1db404d82e7061a3b741828ec9013a3b542308ed1080201e47628edb06223fe4a9f8ecf007a0a440068e0d03ce1c443be90d480f300ec14682cf257201e204ecedb0272026c1868edd08da0c1407680650eda003470685c104e209d40638ed301fe3b3c01e83a507fa02741a140ff84ae4394a3f40c79dba3b240068e0d082217fc30b809d165e0ff4767923b1d8a0b3c57c409d801a0a44706409b80d601940068e0d0022026c76a92371da6118476882911db2026c76a8065001a38340098011013a100c0318ed71dba03fc06381ef03f23b0c75f81a502e103fe17783a908ca025c3b6800d1c1a017c00980110f4a49f4924879b107e0fd475f9247069a0cdc0f9409d88ca025c04d8ed500ca1db40068e0d1db6018c76e82ef0dfa003470680130022031c0fd81f91d9a3afc08381710e1205ec03e409b9db60194188800d1c1a173476885c71dba3fe404d8291001a38340f38035007a00ec1008ece8137199422f800d1c1a10043b687090e261e843e3849880cb3b2c76d809d0aaa0034706828900ca3b54765809d00da0034706801101363b140918ec9024e03fc769809f01de0c0c1808edd1d9a118c1d940ff81363b140918ec91d96049c07f80651daa02740368edb001a3834008841108ba0ecc766830101de16fc2e286171dba17fc45c412785e202540328ed51d960034706805f08b60ecc0d18ed8824703fc0328ed51d9602740368edb001a383400892e1040e3f3c23b86611d9e3b4c01e84071311026e0328ed51d960274036800d1c1a004404d40ff80ca3b54765809d00da3b6c0068e0d002209f4151829d1d8a3b1c04dc09b0e12486411489911d923b7423d92e08137003470680ff0026004495e817b030e0622032cecb1db602742e68ec71db619d404e847300c63b74008806d25c23b2417a809b00ca0cb204dc22b001a3834008827d05460c7c1318ec51072486401d809b0e123b047d38763038d027676d800d1c1a3b44091809d00c619d476e825f1d8e0be41348065024e0cb4762827d0076089c126826302d2486476187091f4d019617e8ec906023b340068e0d002600440e7828900c909a61d483a52a1e3b4a12fc09d00c63b740918edb001a0044035829d05fe527496c92e11302026c04f8ec91d823b4c2ff894f06e23b341a6839d03623ba443e4257888e12b2126c46d0586521c1158ec506323b220b4c00d1c1a100c258857d1dad02760918ed100223b540b48ed3049a3b2404e92e125b23b1c0348ebf001a383496487ab0e26100407f82570e020bdc766839d112e40aa12bc1eb03ee071a126c2b302d23b4c768800d1c1a3b5420081231db600441268ec70b82171c96c8617293e3b72126c00d1c1a4b243d491f70512269a0b4ced50246004404f92d91d8e3b440b48edd060603bc011825708be0034706840101fe0bc4420423b85e60856932893a840f0bf41964169801a383417c8289001a383407f951082cf003431b41239da2048c0768edb001a38340b38671065a19d41478ec50cf609520b3ced1001a38340b48ed501fe10040b384791da64b243d5871300fa0e7c95a416788b63b440068e0d02d23b5407f84010df21e1c76e898f1d8e3b640b392aa84034bec7624169824603b49578eda82473b6c0068e0d04fa0a8c14e8ec51d8e00ec0918edd13221d9490c87ab0e123e9c76181e71daa11c476c8ed3107e41b40b48ebe83cf1004a824123801a383401d80130022018c76a8ed901fe0cec2009247066e048a0c4c1731d7d04eeaa78ec2824753ac01d920081e705ec0b840abaaa23b32043c2ef0f4900360068eda80cb1d8c760400d810e3b0c0798ebf00c207ac0c48ed501fe003413e82a7053e0a947658ec71d8a06143e183411fee1d8493291f7231e1d4c3bd816103ce0c74004848924f900360328edd1e46021c76180f31d7e06140798ebf260e021c76180f31d7e062476a80ff001a3b2c3e1845f03d625a4055899f1d5902ae0068ecb0f8603cc75f81891daa117c0438ec303d603fc4b4928e80cb062476a8463001a3b2c3e180ff010e3b0c0798ebf03d601840c28ed90ae2079c3aa874d0efa1fd486a809500120a1476492eb1d8e0cdc978400d810e3b0c09181891daa03fc0798ebf03d6018408880ab1dba118c8be808d030a3b140d9800d1da21734763834105f213c47fb400d83123b540798ebf07ca019444f800c8157062476a80871d86004416b813b1da202ac76941898312081c765418980c63b740798ebf010e3b0c08981851db211bc38f8ec503d6018403380110eda1f0c0c48201053e3b1c1a08ff70ac6499476695190f4908060898089003e45aa0c4c7c30eda018c76e80f31d7e021c76181851db211bc0f58ed1031213d402789691d9e0e941fa41e78eda08520c4c0631dba1c7c76281132436022413e829f001904ee23c83032a8503ce0438013002205cc0d38ed701e604ec7688ed503120ffc76c8585090104ee0798ed1002600440bc9007034e3b5c0bd80871d861c7c0318ec51dba3b640f7856f09de04ec765876d0516) (q (ReplayFast.packedGroup 6 0x439c16a90a0800b0b6c16890988007107c125400180060cdc0088ec7000200140038fc11d920c949784007801a002400080070009000e00680090002001400180079d96046c17780631db9000e0088ec7000241640038ecd00223b1c001800b1d7e003470680091d86060c00280f1002608dc39f8ec121f600d401d8ec5052a094a003c00502323b540088ec70006002c75f800d1c1a002476181830002033c06580f105f6001c76e80750e12154449440118002004c17b8ecd023a002c75f834100020bc4764800505d63b2c001800d1c1a0024761818301e243ec01e803b1d9e3b147e78eda8007003470681cb0002000c76682fb1f35000e00080cf001a38340088003133900260008005022a3b2c1778edd05d6125a000c09d0001000e002822f04fa1b1406a80d3001a38340098347092a0a4476781331d95000600280d501a60034706801300120004763800304fa00441a3834f05220a3c7658ec5045e01e40998ece802309f40058ebf000a03c40068e0d23ce3b141468ecb1db6046408a85cd1daa3b0c76895230389000e0058ebf001a38340c3800300163afc0f88ec10012004c39f400380120004763801100163afc00280f1001a383402f9223000600ec9158ec5066e02aa008c01301260472000c00d1c1a002c75f81870012000403887088003059c00280f1001a383403a806500020042038c73100163afc00993210239019600580c68023059c00280f1001a383402f87a52446499441a400980163afc00280f1001a383402f8ecd03ee004476581151d86060c0048ec7068a0b6476d80651d8900260058ebf001a383400280111d960454761818300e23b3407890191d8a00ec03b91cf00ea00247f74077801a383480c8ec5007600140058ebf022a3b0c0c181191daa07dc078805f04fa4bc476482f324c201da008c071001a3834008828d050e026c762822f1d8d004600280f100163afc76681f7002201f47638345245901f6038800d1c1a01f401d8ec5015708bc00280d9116609ea03ec00b1d7e3b340fb800d1c1a017c00280f1247e00460388ecd00163afc00280d5001a38340098095012e00040048ec91da601f4762823111f63b3c04d80110e121cc40c380f68137001406c800d1c1a09f4143827b1d8d004600280f1001a38340098011019a01d4821813a80fb3b340068e0d00163afc0c3800d1c1a00240058ebf03ee0014078833f00f901c60388ecc80fb0584901948880e301c40498ec1002600440e7407180163afc0fb800d1c1a0cdc038923d1d9501e6117849480e30014078800d1c1a017c0058ebf03ee1e9491883370026004408a8ec307ee54d2032c0650f4a55649154065800a046476a800b1d7e03c40068e0d012a002476481611f9e463c767870f28d5002e00280f101aa034c0068e0d002600440bc817302f62c640058ed100ca3b2c03c8ec7069a0d4c1a58ecd00e23b14117849504263b3a038c17b001a01c4706407980ca3b2c175800d1c1a0a1c0058ed1002600440bc8173163205ec19b800501e2084c4da826706423b3c200921901923b6c82187092a6e3b0a032c00b1da2004c008817902e62c640bd8337000a03c40068e0d02323b5420080651d9a0d34763828900fa1c2490c8ffa80cb002c7688013002205e40b98b1902f60cdc0328ec7000a03c40068e0d05ee0b6476281151d8607b402f82131d9e3b6c7e7823b1d91019600281151d8607b40058ed1001a383408c8ed50802004c008817902e62c640bd80f100be084ca9d8ecf1da654f4a9892611dba55041f9400b802600440bc8173163205ec00280db001a383400580c32626019408d84932a0d0196009801102e605ec0bc800501e2036c06a800d1c1a046481d8ecb22d6468c176859b0d8a02ac763400b802600440b98005001a002c82181b88017004c0088173000a0034032800b1d950196006847d002600440b980050622087408d400b822a06e2002c00d1c1a004c008806501363b440028ed5001601e423d8ed91dba07bc0fc8ec31d7e03140618ed7081615b42e140c580163b640fc8ebf00260044a49407981363b440068e0d00f23b1c00580f31d7e07dc766801100da40d476480c50e1248641c140f380ca01e476382eb001a38341438013002205e419b80c525ca1c22062c0051daa026c768800d1c1a019403c8ec7050e03348bc400b800a3b54062809b1da201b403280791d8e0bac0068e0d050e1db400880f31d9203f4767803d080e03343918709012e002c90c8ed304c211dc81a833d1d9903f604d8ed10756026c7689195001a383402f80650eda01e476382eb01363b4423b8ed3050e3b642338777000a3b5423d8fcb1db903ce062806500f23b1c175800d03ea3832066c03d080e5412002c063019a3b4c76e809b1da211cc008806d000a03fc81a8ec90bfe01e4763822b018a0194175800d1c1a0a1c00989a70eba1d9492687b30f3a0b1431c8661095a10d420c8539038203f2002c0cd1da6025c04d8ed108e60314036806500f23b1c175800d1c1a0a1c3b6801113820594062806500f23b1c175800d1c1a0a1c3b6805f002600448f9922d000a0cdc1a2922301e63afa07fcecd03f63b62066c09b2a15031604d95091da10276a978edd013a3afc00680c4813b004c00880fe8137004c008809d019a026c07fc1731632) (ReplayFast.packedGroup 6 0xfaa114cc4f18f208a418b831918ee1a9c962912a86330c5c61880ab18ca30841909337144a1fb43f987cb06324e6c9ac8c40862f02ac17e8c64845302ac6278c6504520bf62828c20845302ac6278c6518f208a43f587f322b61ba4981862d181a0df418c8bf70cee3bec23e831718ed08a661080ab18ca31e42bb8575020611f462782fd0cc2242c48783230cee303455d820b06761ba4981837d07e61e0c114836a86772da463c90e91092212c992882b18da226c2f88c76864702ac5b48c6518f243a431693031092213c992919718da0b5c62042fd8156319463c90e90a120bf463b836516220c8c8eb8aba864702ac6328c790fd61fcc8ad831925a24c0a17ec0ab18ca14245b48c0d1576475c3f687eb264a456c63686e90e360bf2190c0ab18ca14248748c31266e1fb43f787f30fae0c6477d8bf7258a46f4342880a863b02ac2ba8c64863320c48a385eb18ed0c5e0558c65235a31e2114c51d113620c43f988451f860bec8d682290aee24d4a5941158c460452185cc75015644e4632424184ee0902182c6ab1c5d0c0e295917e85fb0df45fb42f786fa4912047c08f0d910bd60df93a685cf164472940ab85ea0b9c17b8c7909f602ac63b889b10561a9c87486fa81971aac06540ab85ce149462082f705fa0bd405542fd8606205a055c0ab18ea0bf4336906716220bfe1898b6885cf0b9c63b91d515760c14512858104360bfc620815102862fdc5128c4f02ee057c2818f5e85ff160410d857f05ee31e41738c7723aa2fdc1828a2505fe316c627817702be1584813850d18410b9e1828a2505ee0bf463c90e906160b9c05586af21ae1722185c0ab18ea2da431286a71e6e438c18983630c5a2c449aa8bf6860b313c17b8c790d6a087ca288581188213ec2958c770d9220a4181d0e905ea3c3217fcf3f28fe1d0217ec2fd043e422217ec2fd188211f42bf84fb05ee31e42928c77189e1ad487482f50b910bf623e857f144a313c27d86ab015631d417b90e9096e2aec0a184d30f9a2da417cc6250df50bde17b80ab18ea243448882f918ee149445a946925ae3084620862d189e0bf417f830318620e4c9eb43038c464e6c86c87ce85ff0be463b873b11690bf617c8c77116a11f439d42f9989e0bdc17c847d0b060bf451288a924950bf6358847d015631d436384fb0a4e06bc0d28c211882123436484b7186220a441387cb0fa644fc8d58c6d077a101c1fc844f08b213dc3ad87951b1a17a44aa42f985f222a45fb42f985ee233431686b3015631d427d86c9105e1c1417a866685ef243448890310b0215fc10f88a9144a2fdc17c800925ae0bda17cc8b505ef0d8c63b42f581560bc663a862516d1002623a800885db0f6c7d640ab8156471c63b40ab8156308427d852305da1602055c8cf18f243a435386e1113620ac1788c310156313a178c435258a1bea173c523184102ae55d8c7905ce02ac62092e71f66050c176c21f144902ae97392dd0942149c1cf867d0c5a3f0c409856106f6316c26085470e8249fc606837d125e2fdc055835485cf0bc410d858308fa30c41768abb0d4e43a417342ed85da31041de82f5186230841e2932b18d90bd607592dd25ce52fc29381fd1f9a10cc179c4c301924f3a176c2ed12e230c4178c21b25cd0bb662790e9096e086c97392c521150bae1de885c85cf21745b442d99f8631e216bc3d326550b561de932a85a7145c890407780ee44f2162c5e71df50b0e3129388857f40c4256857e853f186482741ef9b6e06fc5764137826e02120f6c1ef03da211214ec0470a910a6e057916305c90a66328824a852f1aa43558d0a852b18ac405428d9ade146c538427fa23a199a13ac2750a16297213ac2750a1e146c6834275948a140452341f589c207d20f9c1f31dc63b92134c3a31fd5053e02c84e1029d099e2b0946084c71b6c197882284c3162434491110c21097e01a869f1cbd095e2fe947c849b340c68783c51a8508ee8f186ea846f14142a7875e845713046eb42298a3a12142ae91ac8027164c01a807b10f608c40298012844f1b0432d86ee84274734103c8490f161f7434a8374840315140e941fb9d3a10e474d41f98152403a0fac059245e0f820f9c0a11dc63f9416d8ff4831b06348ca41f1805a00c49c8877107c1079e1e58c1683bf042405e41cb80aa1dca0e3c6db1015071631793be83471904825419b8d821bca0c4c4710855060e37d868f0b4d05f6302878f06e505a62d981c90b2a490a0b3ca8903bd05962f1862d1f850586a788c4a827727246e241399eda0a241408e76826700c416382cd06123e72093c42502f9048e28985c8823b01340454115891e199a083c6410de10406261943a81ff191439540fd87963c5a07bc3d509d103ce34586871c5d033e353881a819b188c9cf40cb828638ba064c02f003e0532063cc4302862af2062cc3b02862ad2055c09f00d60c346a94005800a3ccc78e82cf1e59027604e8f5d0322391a04ec181030e38c204dc54f1b45021e6d493c31b6d01f603e8fe1030e398a03ec195030a392a03cc69b0d460d6203bce9f080e3a9a03ac62b255901c631580af1d29019615c94c480c714049464035884a1852009c0b901b204348da82c88023113c8f58456801b1b6435593e6801738cc0c5819b1c710026187905a800f04040434005800a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50240b9401783f63862005c00b0d7a00e400587170042005c36786d10a4a054c4738025112e217a012c0170072002c38b80210a4a054c0358069004a15f4481873707c217d41cd83551ddd0396248809c81c70ff486540d59c9a06547f1400b8016005c0108725029a3c24394406d830e061473240678d0e1a448514023896e0c12005c00b00d6019c157872b1155002e036800b01ca035400b8021029a1cac03580670046225c42c815d0551035607180d50afa088a072c00b01ca087c01c40e580d2019c0d88e110071002e03480670042005c07283b7029a002c44040e581ca0ede388803881cb1cac07280d500d601a40338021002e05341db88ab1206002c15480b910b621b443391730a2e166a1dbc021002e05341db887080db1cac03680390e26246c1dbc067076e01ac03488ab0e720abc154873b09d20d1446d473b80465242389c06d0072008400b871302991ce61b1885e80db51d403480670e7201b429681b480db1ce4395806d00d601a403385370016216443382af055224f403b473980d2019c39c873b10ce14cc005473b8e721cac036806b00d2019c39f80770016203c39d88588e7f1ce4299473b927a0aa239cc06900ce087c0d8473780da019c4588fb11f560ff4718472b92360d94394c85f0e4b00e410f806900ce1c4470881b08e474e5c08a4721851e0a24847471b9d16411238bc52b0e211c4e293871180d2019c10f81b68e1b14e421547098db21bea380c2851cd51bf671d83fd1fb51be60c28e5a8def0cfc19e8ff28ba3174486246eb8b32194490246e38a023d1234ac3c510b919963328eb7135e4502342d04106823f1a33dc6db231519964e18f271d5519161e98e2a8c7b043c0d78f7509d518ee31187d48a7f165c11785b4882b14fc20a81dd03ae3bd22ecd3710bb2315a16fc77505bd18e689b914507f2453231bc30d04f507e626484c7006502a605481f91dd610f480d460d851e3e9a004c6f30b0200242bf460b8d7e029a304c4a70cf917f636a86db19f1178685b825d06ad17762808a60845b100411645d998d6158462545d7a66236fa2eac5530a9e347a2e9c5170a262e4a2e8c3412015172e033804b29b9170e58b85bf848e2dba2cdc0011f3e0b447d1458598aa140462340c7818e289a2b9c5730b0a28f42808a328b0b140c28d8cac8ae728c464f850f194515be08c84b08adb4d94695850914a115a61e5929f01f9159e9b28a6f1a3a147c6c9456388aa3d5c227455d8aba355c3158bd68abb18a43138ba88ab717b433c4555884a092a2a8c18d0bc5150ea68869f1ca514ee31683e489ef1b6436d8c0689e71aa431081c6846b1aa411a44f1897206fc36d800d1c5e15bc0b344ef8bda443a24cc49111e9125e247866c8927144c87943218c4e0c82109c5530425122628b8be8890b18640554481805e007c0aa446f85664392236c655049511ae0df84b908d32024a3c4213837e084a233d1a91fe103160628a1e88cb28a455f8143188911867d7881c88bb3c343f686ab0786122c2888dfd0af607743c6445b8906260c9fa84588897128433f44479982186c6624439a3f2310a210c6090a89106e102872688330df440844178d6212fc2a786c9279213da201d0490d7233321fbc61b07090fd6209935687e727246dc43f18292052c01943ef82d63f221f5c6272629002608b800887cf13fc8cb43e58d6a4c0a1efc5e510a50ee621094fe85bf187c16f43b7843e52021dac11126090ece0d69240818707fc061409981324b6a1d4c59929990e9e199940a874b186c98f43898dae45a21c3c6d527950e16353912a87070e449d8437584ea2e421b8c3ab076a13a21b5cd131a4a156469043538eb6407422a434f8d4e317a1a3c05723a5085e0a6815100b23cfa0fbc2170741018603081f724f9015602a83ad08960f7a1a2c69b206501de03b8e9f08060ffc1fd8e9c80ef01dc1a28409080a3a921a2d12508163a6203bc077224d0c8635386fb0b921fec34488a4862f429c091430b8952380a16cc5591e0908a60c08fe08157313c16c8c790d6a02ac632855904510b6687782d885e30f4c8f242d9989e02ac63282f1062e31dc1908345144a142445a88a906f644ec5fb8c0d02be0b643c5880b28f237ac0dd8fcd0a5d0b6618b8c7725ae18b40558c6505b231d440b830a868b0c5c63b86bb0156319416c8c75099a31043558c210687124419dd39721c50c8655d8c0d015631946278c5b0a9e0bc418b8c77237206fc3ee800d0fda31042668a2526e6475a18bcc4f0156319428386b121de1724178c2d905e10c2e8d3866685b3313c610832118da0c2c63b85f1119e31e416c8bf70d6e0cec31680ab18ca2aec18b85592606213c3f9919723ae31049ac8a24861730840558c650a3a233c63c82d917ee3034627837d0ab20c2a16cc8cf18f20c84636871b18ee02ac6328c21189e156428e833b0c5a233c16c433b864231b419d891326564a642f285910d8a016c95085da86770c84636932b2532179433c867720320c8e80e85dc86430c8418b8c4e864343bc5b48629238e31dc9ee8c4e85ef156417b431d8c8e412a185c84518f10bfe2a98f0485fb1724364868f11a108a662780ab18ca0bf4114830b18ee308463a80ab18ca124483391c51622179c86b831d0fe21c1417f866c861708a418543198c46) (ReplayFast.packedGroup 6 0x50e41e986450b66165c1f8449d894a127407743958d860e54379485b894e19fa42cccdf0a1e2902429c9e914b202bc50747e98db61fa22ebc5d71b4d12ae255928502320e82427c5272511212e788947b1f99211e5118365161d210e26086a4908309dca6d483f809613a241cc5690ee520d69e98d7282db05b41aa48338a16148c4fa482d88aa139427183cd07e11156261856907e20f5427541cb889e072c22a48239a2e1404685481ba5e602aa408d4c709c9203e2918d1e851b0a34280850f14c9203620887408fd713043f5412b8256074a38ec71d27c5202636a9286853718ac14d47f5896e032a3f8c3250741197619994408cb7197432d80ee8fd74c9c94a47e98dae33b22a0c16b0065098e1c680ee822b18bc08a420786fa512c2a981bf040d084e61281c30d4e2fa43f48c2717fe307c60e8aaf06fa084c60d854121da098c60b454182a61f142a0883684c71a9c0a982628fd32fa41b187e909f64b4c50b47e986c6307c3f49451142d1fa6353815317fe305c131c26318311f9e10f8e448e5f12e439747e586d6154c2b08d148fab13ec2c047c586fa1e243e294788f8f154c92247c583763f323e1cca7070911860df84608f6f0ae40e247b5a5e250aa3d9c2b304c11ec60e18c2688ef194c32a80ee860f194c4be84770495041e15c83068163041c1c883930c820cac05847a9847a0b323cdc6a921a50cae19591c88a8318a45ad41c3919e070a1c4c7a107410c1e20984bf037e470c2a041c39846070c18384cd142e070c18384cd07122abc60f84d5183230749b9820d0f3622d426092d70f523f323ccc1bf26810e260e18799060d0dce192831f01dd0c1e6118c2503861ec460f830702a61aa44108705106e1e2455787b30d66172447584fb17fe2d6c1b9837b275618b4a7b8389062202ac0fb83a10cb2195c10e80ee86e70cbca3c83731ed206ec0df82b30156306c260825f29091ece4548be88f63308c60f9483184a054c354880b1052285ca338c188f57141c68b4217a982085a3d4c41b0b7910f607b8032886f07fc0bb40a9848e307a00bc0a9030e005c4c58437087a386a3d2c35f17d11e861c780410ea11e7e6128a170a1e30623cec50f19f91e6e60e81531836153c7a847998a4a4602004c6bb00124b5a1adc72b06b51e5e208824a8e870ab43a182aa8f1f0ab4155804f0e85177e2ef9351031b0cd40c641018d3e04022a8c69f0d4615423c3c6730de91df611080ee83f3042c05e400b801607e2004c00b00110d1e005834687e3002c1f843ef80160fba0f8c00b03e11dee0058fc481ff002c07f4777801648da24ac00b0929034600580d08163002c0584773801650323a7c00b0e9d1dc600589768edf002ca56476d801651ca3a9c00b14f11d4600594528e7f002ca2b464f8016193a39bc00b1e611cd600593d68e57002c9fe471380161dc22d2c00b213503be00580ee8067002c01945698016455a2b3c143142d0c1e3148621173108fe2a393e90a91049e3208425024e22ec11f8699060e041a0e1c8cf03850e96801933b01790a5e3148f1e83871cdc0e183a5052e342c5c787651a1a419c9dc8247164d0a5e611873703860e942b38bff0d760a5c0a99483230213ec60f86fb0f9a15a45ad8c19096e1cd4055872b209515a638a8569077a3d1460c4569884a4d7c8da4567a1ea1d4a1d2c3a51a1e159c6848cfb2746342c31081c3052e15a21d2c7130386159c35d86d109f630541d28d1b0ea234521d2c4b7074a16943a894cf1a511c4e0e18567052e34bc67f8d270e26123c6978569a5ae18b40a990e28acf070c39b8c170d76159c27d88a922b21cfc60a86bb22b21c4c3b68a471596050c2b4858b299e34623b6c3cb0d761bcc1c9928d0f9e1ef414e800b0d761bcc87a841126f610fca2b90888e7f292c645835f20ce2cb22d2c3a50e7d098e35884b70b921b2441487cb04c616947a24765884a0a623b1c1530b91159e2b382bf0d36437a3b0c92f0ebb002c360822729591d4e00586bb116a24bc1c994ad26f60a723a8c3cb0c423c6440b93b302291cde46787368e9b18a430d8b968e771664a234737982e308c0e1829717fe1d444548c1b29061aec8ac873709721d4c3a6875d0e751d3625c874c8e6b2fa419787348e6f12e40a98d171a4e153c39b47519836070c3a88bfe8e6b054c5ad873501551d468c084fb142e22a45f48aaf27421d423aecacb159a153c035875588220a623a9c74d15851d460df8ef31be251e239dc32f02a61cec551873515a11d360a9873b05ea32242a78c868e7706fc41b87890e750b7e16f895e8e7f533c69a473ba74251e20e1c1c3182d1ce63fd86930b511cde17a8ace8387070c61247358b1618841c48f6922de18b43f241c38386308c45481530c422fa435985c90a023062397c2630b4a3c3a395c62d0711070e6988d2f2906070c3588d168e531cd49f041c382a6070c2e447258bd63bea16fc2df10011c5e3158b948387140468b41c18382070c90944cb805a132a389c6230c4e34ba388c3d9126213a205fc0bf037a014427445f5817e06f4029807a8b37109439785488adb34449ed8d3088ff002c23f4567801643d400486ee876f15b42b341fb8ca223320aec4251bae152426481ce82a71b6c5ff406b8db245c2034c3cd09c500e6364904d0c75009608c92d88043)) (q (ReplayFast.packedGroup 6 0x19c2e443fb8c720fec89983ff22510a5e14b871719fd0fee20283fb22812a8e31086271abd2a2e5458aa31afd2b0e18290f31e512aee214800b0a892ad630a83090c1d2a8e1e183c71aad2a2e1e283c71a892a266718d9f1785290e8a88a4280cf1b5483d80671b012a160ad818703e52a06354927894fb17b487294bd0c7e427253dc5c70c21261e36c86db19c913f64c38999138e13f44d64a7988521512211c4230c2929de6be90f31b5d29be36d8cf09423284431286230c422e8a508ca1117aa18ac6aa4a118c4e18a45d349c994da28421f9c6250c52372209dc9c902760fcc2a78da494db18943148a8094cb124464c4a61878a0f1c69e43b794a20eda52ec2b10b9a0aa252dc9fd0add295e359812293ff27fc14782892119292643c8289057527fe73982811d0127f607680db0659048609091fe85070a0c43c43fd93fe39320b1c16310f20ff477e800113fa07647b549fd9ef60ff47be440b9492102c20484051d6d102e751840b226525764ae89fc94ab0f1c4124a49a26e45342038eba948734dc682848f1a551ed631f94bd0f6a4392501c63f0e7528065278a43091e2922141c41505060aea4ffd025080e404a4a9c95314f6123452b49f9a5e2171c38346f994de29dc2b08a84876f388c37c81851c3a390a04dc09b076d27ce2718e170ad1259606980df065925764fc89f313fe27dc44e8a028fcb29543f24833906628024a9c48b0922296a04dd3650135185e3ad934f0c2d1cde03d87370e05251e75e828921c1231e1408e848b8b1d6c2e28dee86130c24163489980b20f82327c2210c9d17564b28953128e231c44c8e8912b9035606a828505123a3a06ace83052242ea036c06d01a9038e07185d481d30364074822288e711cc2b7417f852205fa52cc291051e0a2484347e59cde39cc1fc8e6c8bab296474040a59c7a39447378e711c2639a40528e7489e31aac278436b8fca0dac2ea8d2c94b339ec1fc8e7c94ab0a24071c0e3080e100486340e381c6433a0c5ceb30316391a528c18714a2390237cc6f91c81294620383fd202d292e0c881871eb1279624889e4940328042868b42818304640604a479b4236d42b08dd4948b18bc13f409b8136147c2828a6e813729f42868d92810f026c04342a5854a49b2379d13b0de529061e1939b08264da239cc0730e7123261e3929f119128965378d93041a2b724fac2b91769279e2458d5e810f36446e18561010d026e9e1809b010d27969d6866c939f12341e187a291c30f1c9db913e8e73123447040cb8c421aac12382f90e72032a4e6c6ab10421ff41e385a70d26422a4add39701cd23861e18143081e238426c486992b621cc2858868938738941e992a52486014c05c80db021a10cc8db49c18a46142c53549bf805e073a394c7f9100a1ca446240f381e617224dcc6b10a0e17224dbc3bd00e91d3e70b8e251ca605240a5874e936b17a42d944e78372139c0da81ff26cd060e414882b0ff2060a397c7cb0e5d26be4d785170a1630e24d7cc190a02305a48dc61f0c322daa458c91b1872141c61e48239162208a306c6c10c1a1a9222ace1707a653449c68454934f221c48249a586fa44c2166c2b9059a3cb24cfca550a16290a4cec9e70a1627924c9c2b3298925564aa85ba9323122c619498f815e123422245678ace2aba468c6d70c3e202a201c6b10805105e283841683e300a40f8469d8a0e46ba306c69d11a100ee01d860c9317070c69946c38b2a1b0a396c4c3279d1a0636b872c862f144c18b41838d52060a0b3c6db02cd08de36c823681e71a0407940a5812e0292480c61912012626353934483e300740f84981a86a3f9a2e9c5d3173525f630d92b6888f111c3108619197d25de2f488ca877f0efc2c685a68ba7500c2e9851d175d25c62f485b692db1a6c2a849698a2e142c64f49618e8210b4075895782ae3f32468c6a311a2151a425c0eb1095253e35283b109be517249ec7350b051bbe36d86d70dde379c56480af19a124ee1b08bf8895f12bc48149358db61b5c64144c582ea459c26284e485eb12fc2b082f48bbb17746b5851b14d923d647a85130a4228c2494d1871cc1246e2899386921f087c0dc48ef8c3223ba486c20d0af5242e35886b31951240e23a865e85773d9c77b82bb205923ee36d86d7163d20d6965883491eb28d428d8ca091cf239c5bd861b16f9239e30f8629197d108634c842091b7236c5c6861d172d236e30f862b1a0107be0f78cf691a3106c37948cb8b2250f245fd3cd17f122f657f836313d922e6193867f27fe4ed4489847501b20e5c25547e78a4e1f9a45bc151000119de34884d086470c8c33b48b396ca2d8c5ac8207153922c628585171acd22ae363821284e3036413893de90bf16bc42f46ef8db61b5c5c344218d3e108437748a5875616ca32bc7070e06195c21543ab8b223bb41d5935091030f44440489f898a221a433c2731dda1644433943a912f219c443488f8daa1b5c6e8488784a2093c01948718ad221c20cfc19f0689220e07480d7065905be0b78020895f036407684ae910316441ec883890fb51249a9487187e25152137c26f01dd21b67a6906103b242122edc6db19b905b61c6816c84f31b1432582790bb5219e1d585b290bf136c35247138a7e094a361c3cf0b6519162dd83cf0e25127624e867e8b2f) (q (ReplayFast.packedGroup 6 0x43a494c8ba5020a0e1418886a70b921ac438e8d4929c2347a0ffc1ff06a90c6e2c88241910203b408d410585c622a417192990d8e06e44aa80d5048204141ec83d125320b8c06a859121d22e94362894106361cac42185e103a2046c1f880330ad24bf218dc3850b921ac44d8428398b63c42082c2e303724a645d2810484830b8c45482e30372035494c8ba50d8e43a412083bd12a909063538385107a17243e8868b09a2311a0dcc5e9295d046e198824081db1b147df82cb22da1ea4076855081ff0aa4a3881b081ab03fc61882e30e161b1c03d80d5120a17942c983d129f60f643958b93107221fc328862d0ee6136c13b811b005a1b144a785f503a64fec1bd839b10263984560411b85c653ec03d80d507b20f4439584c10dfd035648286c701fe43b406a4105870a489206ac07b23524e4407f85930e160b8c36384670bea179436284a912f60354a13832d0732508c06b87070b8e4fec620835681ab14b4385807b0bf606e44c1811b01d20b1c3838f1b0b8e442406a8fa31f6e3e4c7cf81050635046ea7d89230742046c8c484770e0d06e62c986c529f625040dc821d08ee183c647873b084e46520dcc07b074206e48c4804f0e6d03fe03d870b05c60a0c48280fe8a472674291850f15950dd64cf85230f390afe53f944c85071b1c14184fb00f653ec233897b1576013c487837485072414141807b0e160b8c07fc59307b253ec1e880ff0d8a1dcc50584db0ca60afa07fc5f50b2653ec07f8c0d28623c1c3218c8104361df207fc0ff0cea3c1a07fc6431902086c451822101fe19f2640c92307420e2c07784a7109e260c08d4283920a0b8c45482e30d8e4a642fa807b29f61c2c23391a912f61b1455d804f17261cec31685c705062f560608f0685072f541bd839b071a204c0e78b1705062b025eac3a106aa087c10d817292f7164c9c88bd50ca619544bd82c70c292dc65b28c6b00ca3022306cb710c19308636c86db19010e0e1c182ca92a70cbc1bb48ef85661c1a3ddc9531a99122665a8b6b0c5630ca171cc2111de2fb494c87bb11de241449d8489192e3232170c2e105c523be610890506c22c1c94c87bb127623bc87783610d6652942e44c978c32188c64b4ce5997211123ddc9050f7624ee49d8b128f772414610807b0f762fac3118bed17d207ec28b838517f91eee3598361160e0ef43dd8b031052487a5b8c6250c462dc24c7c1c718051eee3dd8b051626188c4c74cdfa3222c32656c6db16393086656890518423376a178361194d3086656890518422bbc641c36116ad30864828c2119ba0d841c28bfd17ce1b6c641929917f1337657f86b30b92335e36d8b00984330843158cd186c22faa662c6a71803071c6004cc196b614745b24cb9891a4dfc60e4cb58c4618945ae4cad920a3286650836106ca51445094ca1a8a222f23c3c7870b05193e10d864e9933088407f4c8da1de322e9bb85c896471b6c591498f960a2bbc581898f150d295e0558c4318ce2fe436b8a56991313ec643c581043e09d2641c6a70b92202c35686b317d61c8c5f94c799a82110a63bccb90a3a323263acc670a3a308a636d3291859319662b851d1835316e0648960989f0e6c37a4c418e4e151a11ec23d291e508c1d04c31a7a214749be4abba7222aec1ee4c21960a18ac57741b5837206d40ff81788cef19dc4054b9f882218b46f748db91b6145c5cf4c0d8cde45d46f74c078a2e3c3a5fbc6270c522bc2170c28b05c12f6e2848bda966b2bdc3158b3494071d6c5014bd58e0e37bc16380ed12f52f3e6d28add19c6081c6564bbf84ee1d5a5d7ce731cea15c472b485f90be3c42047c6b1011d22962c888a4974f1904360899a97470cbca734723902e1c8a5cdccc1196a1c8c64a4b97872251925bfd2f1291518365bf862b1931108626084210c192e4e2e285f8941f18943108af6941b2d244dc8b409417283c6f749c39e02270a290ca0d0a42141c5054a0d941a143c5dd4b91884a22325c7c0eb039d2e3618982de96872d0c5d4862317c12c961c1917287532c941d44b11959e2c425c4c52f23a92e1e6e3861b223107360e693ee970b0f5c2dc44998a3e1262573c98b02c62b9a545c62d219915b6545856c8cb31854307865922e52df677e94a900012dee36d86d719e52da68b6825d0de12d0e31586251abd280631694f692a73c3c6a143bb92a62802028d24300a247ac05c844f01b60eea1d8c3b11d412686285851d13412bb630d8629227e2efa23fcee715d904ce23f8133006503f636a86db0d22335c07e8cdc965f1ab42e44b2b8d122a02593c4770c212c9685b94e2963f18a45bf4b19963218843148b8896332e143128cee962336ec3128bcc941f1d6c39d49c9941e272257cc62b0b91097e15981bb04bd2bb66ac862b17b12b4636a86d91b71135e0578de081fb0f2c26b80fc8feb140c3fa484b878a4d8a1f9c3f317c218845eb43299096151205ed2d5065202f242dd25322fa216a567c6290c422f3a536c1cd0a8d29ae0118a6a941f29b43108a0e959b50647e64ac98d0e0bf2554c59908da45cc30a47a788b2115c3d381130eed27d631086291551212e9a1884b21611c5e7eb834120d51bf637e8fd88c734f046e1459f9b0a27d466d44cf8bde4692211c8211bfa422c3fe84ce880b167c099c13308450ffe36a927480cf) (ReplayFast.packedGroup 6 0x18e60c18321000a0c7433980d50d4e2adca748b65277211be038846f01550f2e0c18b0501aa00140c1832111461c8c1e586390d4e2c5c589904b091e18b432888fb21c50f2e35394e916662d345498f39277213ec5a583cb29aa2d421e5c6d523160ef41e58b3b1e7e2c745a382f5167d1c8e0c18321063a2c5c0028183114618e6a1783848643060c00280d5064224ec46d862719be18e41b094a3190641e440b879c8c73335c49d863927e21b0466f86270d4e202c3914321919e060c9f886af11b6189c00283208c73189c23f45c3870a170c716447f99ba0e12190ccdd070a503c2e4418380c622a431c80630d8203540c1800508fe1a9c50883212236205c19086b317351eae36d8ce88c73060c031800501aa070c28e8c62864328442e486db1815060e03180d5000a060c23f8a110d4e0c845b28c67185a2adc28080af107a1efc4a743218a3a070a0c1c0d500c611fc0c186870d620c8461541839422060a2adc6270c710c8619081c28a031b6c604447f864e191c2ad41838d9220a40c181c3078a3312031c00500c6140406a847f01aa36fc67886db1372366a280c0d500c61eac0028d4f0a0228444c48cfe8a03001406a80630f56353c4b88501070925c606a851d19fd1eae00280d500c625c44c0851d0f5526069978d2692e3001406a8063070a226c3158831179a1fcc5ca93370ab22ef24a7cc2d278e3392325c19903260792031c063000a30c231cc321078a2b22280ca7d17a5018e0318c37281e0c84613406391460e12002c0051152018a1f5c6a70d9220a44c783eb1801018e4a7945101aa018c6398b67189a30bc61f86d50d5e140457c40638c72228c4d78385162e31545b78c37188e309c0318e8b27b118e600288a9129e514406a8971142218e44d786a7228e0e143258c7c92ff0f1c38e494f800a22a44a7497b85ea29d24a7c97b01aa28444a7897f145630dc62a86b10a1e519c2e48183078a054a4bfc0d512f628444bf8a1d070a142c50b497f81aa25ec50886d50d4e20f41c287490a1e06640c98c2b15664c2c5b0497b800a22a400280d512e2489442388a30d8e1b1440780ab046a0e141ba83c50f3d25c610c800492c327041c2494f94463134639850f0709250e617862b16cd18e661f8c2f0c72307a210c5cb009e3c4210cc3270bda52ba002c42128a2086406a8005261922f628b88aa800b0354002821912761884a7688bd11b7334458244218e7a086610c945108411d4e36a885c8843035498c80d5000a0864169c8bf0c421d4c210937709ee0b4c2e44753917e188492786d5070a0b4e1698695a70a22aa194c3c51155086600280d51422086461f88bd185d086600280d50ea628441948219135e3232194c329000a03545088c47117a30da194c329000a035450886a70daa22ac9718c2915622d7c24686948653001406a8a11188622f461942198d82089c328832907261e8410c808314ba1cea45ec63911551d4e00288bf01aa4c64353864b04ea4ddc36440fd8d1e03f2339c6d5281d192e41486210306263c1e58c00872f0d8c2878bee85a71a9c1b1819903262ab45ab92b117d50a5e1b1851b17d90866192831f008203ba002c0d505a6192c32380050e7a0864339884f052d086639e821f0d8e0e841098397117a149c10c400585a618fc06a83270bda0ac4155926b1f7e00143a9837b0c7e2f4c323862d0d8e236c109945121e22eb41c28bb717b24cd45ef48dba49e282440947538bda0c9c02083a10cfe086c3a942d381aa193c46788da852f0a5c39e821f0d8e0b4c10948db8e7a087c363821328a222f614b82d385a62c5c39fc7d50709193e193855a8c9b0c9c020864f0c9a0e8214bc2970e6e0b4e1b08beb17da2ff41698bf48e7b22f41b291168c13182437a464d8c9a01043d0873f0e791826304867d093e1e823ccc5090f31130e2608a78850f0f4c4f9422d850e08b208dc59d023501a626180688cdf19bc4ec41c18126070246ac6db08c10bde35a82f688bf0e3c90740b191aa02c2116c45f045918f68c9863c85b31ad416c4217842e3c82451c6270c522d720fec1fd1f9922064df92968c0b2014302487f86260a6a194c65127550a0e2608c5b06520a0a434c1c719a504565708ae5022a2b8a420d00303be160a407ca0329791ea654e8bdb16c11e76189849683cf079c9918c2883cf4f640f3477d8a3a4cda39bcbf716690cd619a89428e3b145c9ce468b8d8a1644a7d807b11020cc44204677a1d6130479f94051101190e87584c10ee518e628b83c307b117766c48f451b451546864897e89b73cfc78883f10a69136626c850f0a16294a26cc80f14e10f6635383d910521b2434390a687b31f2c33b40c589b23c3c06240cf8db6033a171cb5f1e8a2d820f7c1ef0c71035617188a901a90eb63a08f211e7e0eb44b0431b87a2138a06ac1051862035417184db020a13ec94c80c10afd035617181b901a90a3610d892281ab0f6408282e301aa0a3443486c725320c6c4aa43d985c606e417180d5020a13ec146894128a21b1c4c0929912aa0f641e88fcd0aa117562608c41108515462c880ed023620e44d085d4851b035408288db0d8e43a48769299020a13ec06a86a725a6293414685dd0c5e4a6c87144db8d8a17a413983ab12e1041608288a905c5109e20a8f0b10f24d8415d410581aa)))) (q (q (ReplayFast.packedGroup 6 0x50610e87f081e738b4623892512422dbc1b38ac118260f6412482450f021b6c1e08015028203ca2a0cc31070a15022bbc27302d9150645484928a27168c6238c55162e1ec41e386b10b7e2cda1bfc89b10621fcc413915b0d5e1ba42ac83e506fe12cc2ba91db12f114062d18c47139a1ec2249cc6b18aa304c23fc6db1371111e35891d8838b07143a6443d8d8a1cac1ab835904ee150221cc04909da044c22c42ad8f1e0ab441f8742833f138c0cf84ea883f289c1b28b1284b300a400c825887ef09cc36283a113be4fcc84843eba506451a1f1c87d23e2114a194c4c1077250141f8843c85fb510c20e80ee85a736246b58d770ab21ba48868576852f00b4198826b0ead09b613690b4838b2bb45d840b18b4622aa02ac1c500aa02c461883630b46514434a40b1935e01560e286b305a60a5c02a864d0d9220a4304822b21de172202ac1c50d66168c02a90ef1036172202ac2d300aa010405886410d320cac307841f0ea24a4a02ac1c50d660154a0783290b910a5e0e282970156186c8779374852f071435982970d9220a4169864d0c120bf421283bd236a260443d4297838a0a5c35982d3024e13dc2e486b30d5218a43648b5f16b22d8c3978828865318a45b7429780aa304c36d8c470b462dbc4558629139907160e28ca7052e0fdc194829707ee0f8c1f543f785a6168c4cf88e70d8202c21f5c93519150f8e3b282d286533084645429780aa2ff20e2c05505a601043b08bfc80ab0ca402a81c5052e0e1436a86a90b4622ac632851d156e11846044329852e071402a862911650a5e0e287c30c522d5a0e2c1c509f60b4c14b80550d524b74194836307d50ca614b81c528a20e5c50941c587ee0ca414b82d3015607141f1893b0fce1cf21f1c32907ee02ac0e2861b113620a402a86a907c6263a0e2c9a503890fde194836306c2226c41482d3052e015436a804107ee1aa417483eb8c9a514423f4329852e328419485a307c6111c1c2432985a60a5c35786d507d61cf410f85271c8a0ca21f5c2d300821abc36a82e90653267c2e4429786520a5c1f594ed0a26337a1f5c05506520a5c44d88290daa0fac1b083f7a64a2bba1f5c8310fe620a43ee87cb0daa4c942494329852e0b4c2d1873d29da26fc49d88ab0c42145c8c1889a852f0fac45883eb06520b4c2d18297015610e41c388bd16bd0a5e14b84fb09424a2445e8a1a87d70ca41fb80aa87c70b4c44d882909424ba4316872901550ca602a83290d8e168c45583e321da226a1f1c8290f961b5499283ea8653010402a82d30d520ba4194829707c6193423f821f0e7d11fe50a89e311aa287a1f1c3290b4625a2194c6af0daa19342e442e9864e128433e857f0c5a0ca427d936f1025071644d882f0e0a20a440286210d5e43fc317829f038a199c14582e880ab11fc16985a313420f8c3268501015627042608545070a13ec79f927718ea0154a7e49c1815619343548a570c5e0e1ca728b588a030b4c212874105a6109423f864d0d5e1b5435483852706048c601850129c90f8e23f85a313b227044f984fb0e823cfc4558c7708220ef428e83e3196d27ce23f899f0709270623f899f1381276623f899f05a610943a089c18d8e29cc1c249a188fe19344d080ab138213042a28411070a13ec8068f3f077a0f8a4e0c9af0709268623f864d13420b4a4b4c96911552686212838509f61d04643499f8c422c7a23fc2d313421cf44cf86a9137e11fc1b0915d15de1534055447f8b46239c23f49bf894226c610f85829343168c455899f0d5226844d880ab10361abc37086d50dbe17243c9851d16e126c64cf89a10b4622ac2d188e70d5e1b542e4851d17e5268619382d3089717b4225499f85a6267621294bc931f41fc62e43eb96be0fac5b142e396b62d7c1e382e28c9b188432649819bae47ac34f801d156919363148b6a8c131aa427b880a8ab7443425945018c5a092a249ca9f16f22dcc5bb851309263c4c0eb8f2e85a7168c16943eb878e301a194c21b19310b4e169832917d61acc002824307d60b4c19488db14fa284428081fb186d1406616898918290fae0558c6d21fd0ca645182d317d60d8c50c8beb0d6651444d783ea85a70ca4169800504861ec41e286270ab614048c542d3800a0954304864d28a20b4a326c0050486189c6448e2c8c130c9c4c0864d0c11260631380050486304c36d92290f6125c6988909686531b54313800504860ca48c5494f8a4e160247dc2430f3b4ee4055473788220acc30a47238daa29ba31cc08301dd11be316948a879716643b94321a1ca4bc45d34183919e30da002c32101aa060c002846f0796302c06a8c2f18de284436d87228797001406a83cb064211bc6178ab916ce02bc31586a718161b6c36f877505c20ae405581a318e630c41c2446f8306035419083cb000a1cdc50686d511522d521e5c18301aa4c34190c0050d4e0c8445183cb08de18e440588170f3a30cc63683851c5a30dc1458a0120951e760c180050642228c1e5846f0c721e742ad872318451e7600281830642228c1e5846f0c72319c391c0d50d8e1a9c2fc84a919723cdc14590aa8c731b5436d86d701565354609455b8a3a156a237c18311460014190831d0b8631b41908183000a0f2c18e8673114618e435386fb0ff6170c28e86a719822abc12394df08dd) (ReplayFast.packedGroup 6 0x13662128dd70a921a6c351927f0b360d62176c56d05d90fde003839f07360fda239c083000e03cc5c485311ea6054423288a902763ee2041d067010508a6239818f045111ce7b081851f09117e010841b9dd20dce2498a2a86d73e540c88e7482b70dac5338a51002e056c5d58bb917410db6254836b010e0dcc533403b89520edc03e836d07761e1484190a91d6a1c3c01d43b786d60edc53343e187c21752094c6d50db633aa041c0830203168c19386c50bda08641328101009a4a52041c00701e6106c362829704e614d403480830ad200cc09484e4883722a42298fcd028a106a229c13b09520fbc04d85352295108e9fb9380883709cc976841b13bd0f8634f83e128ed0f8e13989df27f60f8693f854686e702742488a4b091a056c5d043678a4a4752171c3a112460d9a11bc25b12e200b40a68f10846b1afc34f86a329b504ce36a835282530ccc09482e28107006c40886a30ead001e00380f3010651bc48f4083800e00a407985a320ce02044e889ad13b6271c07080d30056006435485a312de12c42488237137643ac4cc83e10a5a0f1c0994007800e020c07985a3006209cc0b6821f046a0dcc24d858286e7087c1b983cd86ce3be21e5c99b125e11da11ac6c504e6168c454946f0bfa15b41e583cd046a194c4cd43cd82da0dcc77c82a9071618e21e5c5a30ada0fcc94840f7896e13fc98e4081864e0864132808104b5001e07b800686a718844e643298daa176a174c49105b109ae31084910aea207c33341418daa50ca003c08301e605ec13e833706da1e0c3bf87310d52168c83390ed07e6001c0a085fd106e1bec8ad87d30f9a09ac89f8c5284d734ac68e8d390dd23e3c25b85590d6a251427c414184e605b4825838f0282196a003c5a307e643b43548d871a2235e44ca899719b6124436d8adb23c213cc8718f3704161fb48ed800684cb17b4499422588224d5a0cfc75b06a6115a0ccc4230d1e1a447bc85aa83271a3c34881530e364c5a099c49127d503fe24588248107514407b8083026603fc0cc838f032506660a4814b0ef6064c1c582730d8a08940cc8265035a067a132c27311f60aa20cccfe9033108961de823483330f8c2f1875b08e6114a0c9c27313be4fec0d083cd09c503fe454808301e605240a586c504e61dec0b685d501fd04ce0418149029603cc1328199080a04cc39581928333182c2d183f30d5205240a5860b079a0ca42fe8405002204ec41b872b079610448ad87db24f612d429e837b1b7226f46d5419384d6117a07fc60b09520fbc1124083810603de2d18031864e1b1413982190bda1974157808104b61dec018943a810703cc04180ff0c1622a46e985a3170e1aa436282730cba0ca409d88210ffa03dc12185ad077a0ba207bc6c504e6197439680f701021cac01985e1023503de6e986a90df61f5c36282730cba1cb41549429023620b401984fb01ee12d49fd819306f61a3454486b518fd03fe45480f30c160fbc25486c504e6089432e816d039e3f32041ca7d1152182c07985a307e6182c362827309be05b44cd89870276194c23b8373043a020c3f880ff03321362132c60b29aa12a407983ef09be08960bd827d066e0db43bf921904e604ec86d94b92422099489190f9044a462226fc6c504e616640b685d487df290c6e089e71a6d0f360a583cd09be1cac1f782e2846b08d405544d984860ba63548f1115a21bec3eb84e909d612d427d8b2b0325066635488210ffa0dec1de85a70d12491463f41938d46458493d815906f613e49228da481e722a407988c30c521aa406e809f053a2524493889311ca23fc17a88f882cf2524439887710ca0bd442b41579292141c4a589b311420bd44e540f381e6059c314844702ce18a40ab85a311522dbc32688a305d2206a0b3c1670a2603cc13a41678a2613ec07986a9042e13640cc81930a1e2acc62481671809136607988a90a2613ec10b86a909261362289c8a904930e1462a82491825124e36a8a15143a278c17a8a1e82af03cc2d181570c5214842498b6f0c9a068c40d449381e6055c3148b65140a226c41887f30f5111fe1c28c6a82af22a40ab4447940a0d94577415782ae03cc9b242e384e64bb20abc385092503ce2d18157043e03cc12a8005088e18a432687e705c62dbc1c787870ee10b8e5d6889b10521f2c171444782ae51444d780f302ae514445483850a2503ce07981570c9a26fc45143c1843e3be44a08367871624f2079c157043e1f54454838501e50c7621291b510f62ad400e91ea81e7055ca28827d02f60cdc07942498d62535a0abc3670c5233041b3864d0c5205ec0ab831d16de226c12488290fba2d8c5b08b6523722d620abc15706ce19342d18255000a267440d436798620d9a1bfcafb15ea111c579436782ae22a42e141c598ce303c23f8c5082af1b1c2a0862902ae174c0ab85410c5205ec0e288a906fe0d9a0e2c1570a8218a44548367113620a43e5864d064e2504451815d03890d9e5db8bc512fe2e720abc5410c5233042a0817b02ae22a41b3837f913620a43ee862904920dfc19383c1178e2eec5c1856128c50f063578bb90ab621121bfc6290c42168c5678b19178246e45e443678c52188430d8bdf14fa2f8a0abc5410b4613042bb8547039e055c788941f1bae206a124caa71542222c552888906fd)) (q (ReplayFast.packedGroup 6 0x662094c62911c1043662588e1187903265b582471625021636a8b22807722a4003803b019204dc8ea86bf014e13ec77d91c70c9a0214094864d021a166409f8d2d1b2a23846bd413f821a19348c5813f139a307209fc3bd0d522b6466c8d651a120bd4530831d1ae10216354808502a60ca41e38198810b140435493b9150241e48c58689109202141bd87c7219a1ba43168c19139a0f1469d8d630aaa35a2042d18b077a41e440b8a810b12168c12a83a1062227f42b78883027e056c22784590eb6042c04c808482b7093424b8c14827f0c4483c8817150216249dc89cd027e509c8858d82827f220c4fe831123160ef4354832d2a86042c5d78459080e3cdc1264137a3aa1afc05384fb1152471c05bc0b70b7e091c36a8b5b16be19344e640b782022c5c36a80b68193471c064803a821b168c86b93b923164d1c6ba41018c4218a457d40c9a3aa168c77d8007035e069412a86bf014e13ec1cd839f06aa0d6403c85c70b9a04dc825873b0a8e040406485d9023504062d190d721d202da064c5a329d216fc1238b6b16be02ac0648b5a81cf15645b040db86d2395c0c38fd2819318bc073403ba38e00ea042c6710bc500ee01d8007010a220c2d1810121ae475427d816f21d2036c3ce403b800e021409f91d5020214bc003888313fa168c86b8efb23aa275c12a84fb0d7e15bc0b7810902b60744086803b07160cb408581df019207d492d9195076e01f201dc6bf1df6168c8ea816f021215bc4eb80f30d520cdc21185cd0b820264010845f06ba07d401d416f9df6412c1c785c70845056e003810902b504fe96f91c7110502168e38084821b299c4f089ef13ee06fc81e4085810a2e2205bcb07139a2c0a042c5a30202435c04283a1071e43a4491800704aa475427d8efb0d7e042405b80db021a09e41dd85c70b9a1704a38897509ba3cd4533811ba13e0a4473a410d88b649b404593f5003605cc08685d904510436533837081b7168ca748f5b045a08340b740b7810a248c08086bf1df60e841c785a3000e475408481d104aa097408d90d7071613ec354815b047a470408680b701b6489c05c8df7083502de05b80ee821b02fca6c869f08bd02de08680072382168c12a82f3016e46542198839089e17040fa813f03ae063c0c88e56847b168c12a823d08b649b420a8a99152e2a4c54d8a91113a2a3a11ec5a304aa077c06481f524b6490c254843112ba005c5428af083bf168c12a836b03ad056e2d194e91eb608b410682c682130f842e085d4810b471c04240a59f160a447134085a3aa14bc042839b03fd021635f81010b463bec00385c10b8e412c0fe90e90b9a46648fa90d701d20b2c8ea8fa10412095427d801f021205bc041835d085e02140618357014a07d4148815b213d05be35485a329d216fc123928716c104268cc91f50d7e3bec00385c10b8e412c0fe801f0b9a03a416591d51f42082411e816f0185007e94e81df0212007c2198562847b0d742d190d709f61aa44ae823d085e0d5c0fa801683fb07f42ea42c78b4653a458582c70a9e154c5a243bb9cae0a44832438d85160a3c7144101a38e04021b9c7211ce90dae20a836b15262a6c2a98a90866349b44c184e883af168c12a8a67045a27848348f9503ae40f20ffc1ff084509e613c833086e30eec854436da0c60a2472b4369830a065471e433194b21c04733427985160a041478e78847b2ccc59c8809166108b69de8a0482035354080800711064b7c35f822d216e08d411e422d800e220c1cc85991df629ec211413f9f16389c7c68f91045a3e22080d1d50b32020c35f810106622efa080d1d50a5e166404180071df61afc080838d231200842ea813f046a09e21abc5a3142209541b682c721520dac1dd42c799ce1aa42d1892d29d10aa6064837084f3462429785990736184430a862d0ca611dc2d2801f085602dc22d83d508b211f467386a904f201f4043862121c509e635485a313920dca09fc59914f504062cc83a101d2030c1638a7b06a9020e016801b005e20e4297400781e6001c833891e800f001c04192cd01e604fc0808464827f020c00380f314fa02ac9668a29184a04046228519119103b60df8c5e8107419c45480f30d52168c1f980831ba620dc40180ec8107419c07985a307e6001c04188a904fa1aa419b82a9027a11942fe883d0df6202c36282730b321f643fd881729b61a8c27483bd04f21e6c022858d0b1e247448c8a2906d22afc3c0813f00290aa683380f311520aa42fe80f3188a001c52f847285db28a455f87f518a50aa683380f30b460fcc00388a90d521b141398599052e17f463f8abf1822314c17a8c5f09860f8c3f586430732108415442798d8a09cc2cc94db0d460e9c14b85a307e622a42d685a9077a1a2434984e909c603241a384fb0b960aa418883252846185c2f1862d08ee0e344ef83e302b23c1c23e866b1b42291c27c40ed815631ec63f8c110f6e2db2041c083000e03cc07692cd08ca0c9c0a885a30d8a09cc2f6821904ca013412d83310b3a0d5c13c838d093a0bb2076c3f70106001c0798b890a6e2dec23281511ea611cc2cf80ed1f3d0bb67a9853705d911ce2d183f31bfa0f1c61243f794fa03cc0038083171214c423281511ea60fdc7c184df144a37a42398aa30045137e5318d79041a2b6a239c00708e6) (q (ReplayFast.packedGroup 6 0x14d413e813b08a6452c1e9806914b64fd48b5817f1d71037629a827d04aa2f5ca5380dc820b130436285910202394c0824085810a007c0d08b4f15ea189459f86b10a1632b42e441a1810a06940d041b98e0e02aa0d2c661034a04564548114834b001c5888d8f0d62142c3d585c88343021400f86611152001c08a8dbc82034c9c9a44085915206840808661010a18945b78af30ab20dfa042c101034226245a2808513710686080801f162905ae1e9938d0772136a09fc6c50bd2219a080c8a90cc2040408ac6c50bd216449aa8273190a11ec08a831f0cbe0eac0e4411584e6164436285e9074e321444b81b8821301a42a1889f29a10406454801f000e48cc24881010a0a1c8c08486250ebe15644dc8dcc82132f645eb8559235904065de8d9b1b3203f63128988815318941c240a18b2622ea04cc625212a4ea2041c6ab188501f6361870b1bae1324443405d8aa61d7a00fc6bf000e0cdc77d91d5058a419c8e38255003e05ec05380c7016e0174825838f0386535409f865b0b8e1fa4078821d0cba0d541d081cf0342069c085842715c20d0c572404390161b7c84587750085017600382c518c6007c03e800723aa0b1483391c70d7e029c58780b71df6017493581a701060e8441d83548107001c391837b0716020c86b8a110b32030c20287a7068a013c3b940839016212404186e91b2e2ef49c58d168107372c4c5938b17b1017600f807d000e0b1483391c70d7e029c58780b7018e095477d80830732296c04c80c321ae017204cc00727f64bfc62080fc80bb475435f801f000e0b1439191c7014e02dc37d87cd1016205c833825509f62c3c03e808314b627f41cc8311018e026402e813d0342120444c807906b2116462080a1092e29da02ecefb23aa1afc00f80c30b9a170413b80a7000e0b1439191c7016e202c40b807d09f6419c5878255036205ac0a2834b0d4a12d4054800b00ba0ef48458c3e81530ec41ae8ae70152045456a4083a3aa1afc00382c50e46029c8e3906709f63bec1d0827906f603cc2e085cd0b8e030c0d8897521ae04f425a880b060a21246b386e91b0101f68ea86bf000e0b1439191c7014e02dc83380c704aa13ec77d8209034a3e841cd839f06aa01e41ac80c31882435c080807d1691007e00f838f116901f659691e116a5007e8ea852f238e0b14003906704aa2c3c00f823503460cc413c401f858a471c00391d520ce2c3c00f8efb0d7e1704041807d24da20ec4c18f1128e217641148a2280fb001c12a81df110604240b985d900fa288a0efc923021204062ec810083470e6444184228187166485b8a7a803f47548e382c5000e419c12a8efb0d7e3e848cc839b073e47d40ff90b70b8217342e3808303fa1cec06185d9003e04045118a8515ed059e02681a706b5046e20a8281057503f608d89ff01fa15c42eb411b86da0a041478e5881c70a04071410182360a3c1458e908153058c20a80a9172903f61b98721118d03ce1a681a704f102961c680a481930f3c1eb872a816f1aac61f40a195aa333c69f84f11a9500ee1429114800f22a4079803b000e2c545b682470c52309463f86d5016e0284a289055188901ae25f806a818f220c4a040b7818e00ec00380f3162a22a45b68c7f048e1b545b6862918d21aa455f93b9107a2a0405587e30b121a4ca5e90e50c7e1044159869700e202da021c8170ece0c4c161866d05ca010c6ec8719042a0a4a050c03b01e62afc07e8b6d0c52001c58a80c7019202aca03858b29be1fdc40088030eea181c1708411014202bc8808c3481fb031c079803b000e2c545b682470f3a00ec0798c110db62afc5b68c691452068c63f93250fda2f6c62940c9818e1b1440740c781e600ec63d8007162a18843548b6d048e0c4c0638c7f0daa0e1c05585990191031e825862d018e304206ec5f9013642b2064c6210d5241e48b288170499031e0e39046816f30d445d8c5e8077471c01d809f0b46031c00c91d501a63bec00388af011213ec12c896504f2171c825824b016e4ee448840c78c16471c06e86bf0da2149407e816f0192037435f86d102de00ec29288f309f608f406340dda3aa14bc77d85eb007643ac45480d30b46001c00c92170d52274407080d301ba037c46c8027003205341118ee902ce221207ec03b000e22ba01dc6bf0d9e17ac01d40cb81ee02aa01dc03b0d7e1b440b7946f0202077c29280c983ce001c2d180c913ea3d6c55988e1155d03260f380070522193406580c91846238462840cb828613ec06584d9015623241338b5b171a2ffa065c14301fa0d4c0658b5a8523168c4e4822d143a238450b41e79886188419494590d522d7c62383871042462c05587fd09b2079a080c7250076001c35f86d10a4a13eca37816f160e040433989cd151a27c43fa8b2884cf091c5ad41df8d7e1b3c2f581df0075031e14880c709a61f243ed8c5d18a231f4607826715790a4625c84b7189108f6673946f0c421afc36884fb0479093615994130cd1077e35f86d1000e149427d946f02de077c06480c70c9a310c6c584d30f9e1ff42d683c71845077e67386a90c42077c11ec6a9139a20f43e885671585077e6738c3b188e2ac460182f5187105bea37839502dd075e76f84f882b70f1c44a815a8333422c349879a82b71eb49dd840e827f533c86b41378d52) (ReplayFast.packedGroup 6 0x18c033800700b6211a033c0630042019c223841f0c4a489435786d50b92189436a86a70dbe1d2c00282430d8e0dd429180af10fe192c4198a1680cf007c003802100c6211c223841f0c4a489409d82bf0709018e00f802100f20c9c14680b300c6019c2f992ef10b6129c03f406780c64b54121800718e61c8c357894300ce001c4a186af014a1722059c01f00f20c9c2254067816630fc0a8892b0002019c28d885281674c9c11b40a58d4e001c62688590a1e25ec4f44079822a00840038c6f000e2d9c6398c1f000e18944b04043884a5002011c62b27360f0c63c40219152007c011802100f2016c0528043018226c2021c02100b602cc0528b430046007c03c810528a2031c2c886c501e625542d9824323be0e8c13481cf00861c7c81781672511010e896821f0bfa05ec19b890f036213eca388101096a2c545248aab15d6010c56d40f39df2087c1de91a908ce4e440ae81b101e60d2424a415d9eea044c2c140f39df2087c2fe890f036213ec08080f3096a422c59e40a5803e008c010807900b6031c2c886c5016602944fe80e712aa477c945919508b2034401285e281cf0f3c1eb839908790296063821f079901e6010805b003e008401180b301ce04ec5ea801f004602cc073802100ba31fc62986b502ca11f4146813b10821644362807902ba0e848ef83a3023a03741c5916b03a605cc0b181891552240c2f192a31dd2029454186f92021059600f80b301ce160c00f8021004602cc03cc28d0b221b140ae83a302e6058c03c84e90e22053203cc39b00f1058e2d8876d045e0eaa0aec5910d1609044aa413b8d8a0b9c1e982f301ba04ec44189fd2516465422c924301a21cea09dc6c5051a0b8c3ca8459033e490c39a86550e75032610f828d1df20e2c0644105a5aa06f44aa41038172006c029864482030d4477c40e780ba31fc36a82ed18890326077849f0b0502ce1628020814b27ac0b18a4e8043008c0038c71003e001ca3791d506ce471c0b784fb0e4600845088c3f125602cc5358c6f183e30bc39c8ab88043007c003946f06ce30fc12a892b02a2001ca3791c702de1c8c05991d509f63bec36280c9014a220c4eb81a30186170486b80211dd229aa052c45b014903267d0857d1e0e0292059cb53168227ec54a8a0f0fe901fe24f826e8047008c02d807f0045021e057800124d607e403bd2d50561008e08a801f004651bc0734023822a021c03b88a9000e307c5118c4d18e630fc28686d51256008a043d06707e501de00f800706ce31c202ec10118f5007e02e8c1d003e001c02d8c1e803f22a400f805d1832054c4dc807718fa18945b7407782a626e428386b100ee4d342ac91ad0cc62e6203bc1530a0e15644dc88451f8612cc8d686250c560bec0f6810308c6259c4b592c6803f007c612805d80ba01dc633800700b6318a03ed155038901de454807700b61b14003807d00ee14743538723101e206c1f5407f84e617b43628327043200c413293df052e01fc12d407780fa1474353805d003e001c9f186c91052209c418915b0fe605ac20f80c718de1644082852d010e02cc0ae80d5091201dc435940080ef12a42e285b100ee45f416993ed10d102ce44780c8810f14749f186c910621fcc413915b10521f2c043877d1c0e453c2598575041203242e2914301660fe43dd40c98a3a4f8c36488310b9204ec6ad40b3a29e1644362914307f210042ee91351d7247340b280c901660deca388358820b001c02e807d02d631bc28e93e30d9220c43f98105010e1df4619808727c61b2441887f3104e456c41487dd05ce0f4c0f784b30aea4734104847d06f6116494583a082d70174362827302d617a4452416b800e31ba09dc13b17660f9c5e0413b8c3e360c6ad83e71b3901f603e801f00ba37040038dbd00b71b1499585e50276016a03ec07d00ba007c63d800718e209f402dc6c52656179494c83ab00b640fa073c00718e101f602e801f000e039c6388b1518f622a42f98abf16da31fc36a8c530ab205ac8968c45034a0f9c61a883d00fa187c055416b98a614149968b6d287205ac26d8c35077a18ac24593371d621e8a0e1c62b08b90696282862b0343122c0a0417f8b2619ba09dc2730755039e02e801f162a31ec454800718e22afc62f8c7f1226304431681bf0dca314a067c5930bd250f2042c327253217cc489859325de093ca1e866e80bb021402e80e716ca0c4c5b28625186211fc825862d019e3022073c8a900ba021428e84910d4e039c31283130cda206441586c90d0e4e2a073c51d09222dbc07391ac81371d3c06a405d803e31a404d8085003e01744548007092204ec13e866102fe18945a18dcf17ca2ed4212870308da45cc4aa83bd104a2f0a0bfd12d02fe12445f285d302822f0a0bfc5fd27150176454801f010a026c02e81018c4a2db202ecad1092244b49c58ad1225a2f942e9805d1795026e00f809b18d10376260810081371984042827d003e026c06e80c70982001c248813b1f9a1bfc19981ce827709f433085f904aa48cc1f98bd7294e0c4c6fa8f3681bb001c63885350ced026e00f80850cc209f404d80c711522b4409d81d101ba0d3c6f98c11037e2afa06ec49101ba14145e18625271503762ba875f0fda18943ee8aab17862f2c8dc8b8a813712440428661003e001c06e88a90136))))) (q (q (q (ReplayFast.packedGroup 6 0x95c12091c518a6057c1af8b15047a001c61a80af18220cbc0148079063e07e412c825a80f3471412b8241047a0d7c58a8c5302be30441978077005231ec61a80af000e3094246825b04e201e212dcc25186a31c41e28ef11e76507c0ba425998f630d403c848d184901de05d807680f3304436d8c35015e314c12c870b03922aa48b99439077a01e442e842b00be377a12ccc11015e02aca0382cb020e3b945668c5e8053304461a80af18a6001c19384ef0156501c0838c5f0982017c14180bf1dca42dc0144257848209368e28249800e2fea123c411136d09068e2823d000e0d8c120857302a208d42998fba84830d8c0038055238a08f439e839726ee2fd448288cb16ae2fac96a862b015e379c2e4423d847a0d8c55f423d800e2ab211bd2f90b0508d60a18bec84672fbc5fe856117e108a6003873d1451088e7f682db2009008601081fb04450086607807b18ba2af40df800717f21acc05582230042310c36c891716d6246c5d181230f22319c3f193950ec230ca111c07b18ba31f4607800717f20df455e81bf278a314203dcb6b045202ac60782b9157a08a405586d7044601ec06a824318661a9c0388b6a845301ec11180d5111a10445b58c330042310c55e8c510046308a111c07b0446308c62885930042310c18e83bd0e39088e0108c4323f2303c0038bf9065e1acc055822318fa226c1c2837d1052095c409422381561b5c0108c43122e246c091876118cd008603d802100fb001c49d402198462af40108c3316d602bc00292d500fa319c24584a9043317a47a5407d80f6008448b80d5000e086449d824f04a20092010c02100f7034c637402187a60084633807d002631740688c50804331441e9891700fa01ec10c80212992052c953900d29c631f4111914680fb08a403e83d31e7e149c10c422980fa08644e183d30a4e052c0348011a48602e4931801081a31ac434e80d108fa10448db4223904e456c41487dd002631742b084bf11a62e7c29e4219800e22fa10ac6c9000e1acc5094213944e07f68e3800714521cf402a8a23122618b432381fd145508462f881ff8d9e1b4c34c943d0a5d07f6003873d00aa0c9c51192ef142e11f42508a210a3a05c450e41978c42233c51340fb9436414c5118a1d20ce285c11688e080bf50649d78546807b017c20480fb23da00f40cb412f82a2053409784e283df14fc31b41ed97221c2a0f3c00700aa4c320efc313048e0b7a0e9c6b706fa1b9c424878b298a097c40e41c58d86221c32241a38a2e30620cfc49126ad041635b8104831b1ad4317934a83131864808416f82de05b201bc037007e38da0b9c007263105c62ac873307c905be584835f143905b60038bee82d70d8462940b78d5202da0b3c01d292d059637b85d082c72c54a538b6c82bb17a44354157800e084a0aac4110c5a054e6f780aa80cf001c0aa8c2511562fa41b18a1706c22c0c61186a711d6054c48285910bd209441278b5b0c4a019c60e8025182e1bec3e685b3077a1b8c60c406782aa30940038c2300ce2d6c3128be90d661d8a033c56b02aa30940038be906c22c0c4558b5b0bd2164435388eb02a613ec87681090b66305403382eb155d05560038c2317d21af4833917f237e2c0c27d8c1f0f621e9431086b7142e029c8ac8c19182e307425b855902ae055440c88150fae456c27c833f0dd1055e8338b0306262d6a0aac6690c5a18bc09fc0f3015504ee31293a8822b14a48bf410580ca0df488140f3a9164bc44cd409f813e10a41f88f1081cf001c5f44081810223d465185151975038e56280af16f10386046808b01ae006c0b840df8bd61ed2069c00700a903462839268819b17943da40ad878a18ec05685ac819312dc27f80cc818f028466340b3831a4652052c17b089a13a427593af0afa3ba2040c8f5147901fe2658232805719444cd40298be64a64193885b055d007e71280d4803300b400d825a800f007c059800700fe08440148019071e259477c4019803e009c00c80b3000e01fc108802901020554a7d80e101be197c059821f0b221b1400f80e101be034c0158019011246540d885e3065a51c2040c21101c2034c70b84ad109d00a6454807f058a007c01484fd29f6247c49390b3014a0e12014c01f00fe53ec4c68e1721d60294454891f0d4e23e435881570b91001e09f801f20ce00a4003894d010248cc4e989d112c6071c41489a301831ac493940b3803e01fc16280b3003e01fc13986c50bd2385477640b3915e247c1b28860814b43242a8861d13a901fe00f80071211014e029924280f3194c3834067a6fe308a031c0e30fc9016e36a89b9269a141c33191ac806338242e440258a4e21c42b4831a8043149c084401f80ce016c454801f00c60084a2889af004a12241244025803e00c4031806700421b1c1e08591018e27f4073895523be0e8c9459057039e116422b84a301a20094593896d0ac9019e018801f00c6008403388a904aa001400387e710461a9c6398723113620a440586c5101e206a033c007004231bc031801f28a2208c4548b670c4a1c8c0334031803e018c0188079064e4bbc25380c880f30454018c0630062001c010801f00c622a4a288723104601e4508806680f3001c010801f00c6514441188a90e461b14139816d0796435c033c38527aa1722031c8a90042) (ReplayFast.packedGroup 6 0x3cf208bc0071e7903bea0e85b4809f03e42c0404d821e03e408b85e5009a16d42dd86a10d32013c4a781a8809b179408b810f01f202b48be902f009a19e433f849f094e02247cb80bb0b0213eca1b8527024603bc0558c2518be30d45b68c45028e314a077c0070c5a0e84020837b0ea20c3c40980ef040a0aec0a783390156060c62a8c1318c2041c5b7414f993a2e046648caf192232cc65281478826008a091c00701f2160427d867f094e127c33c862d02460e84020837b0ea2204c560412388fa043c0568bdd15d22b7c56d8ad715a6290456e411781f2045c2f993f50b05045e07c885b046e16ea087d2e701f3043c2f9821f01f200aa087c21f000903e62f880f90afa1b4a07cc57f0be214ac00240bd8b2a16e2015c02b045102b6a1280f8805308c401440a5a9462bfa04ec22d144500a6164935d220900060bd8001005100ae0bd8028800305ec612809d18e2001c5fd802b18fe1adc608837d000217cc19392ef1226021c11e847d0c5a147c4868f6f0dcd00060038bfb005631fc608837d065e00040bd8c25013a31c45b686b718f60294043851f09220bfc4bb8c5f225a07b422880aa814b02742f48c708003027463885e902f6309461a802b18fe001c5fd86b716da02746388c1106fa000463d848d010e147c16c8c52800318ac0bd85f3064e4bbc000808727fe08f405e810f022e083426b409d813a31ec53e80a4813b00ac63f8b6d0daa027461a86290d5208f461280af109502760038bfb005631fc5b68c110cc2029431486a90daa08f405684610c5a0272056cc11000e2db40158c7f17f61adc1be8c7b0dce21243c594c5056a0adc40e884d0e0a1fe431480a5123209fc3348315059e309405685ad090e0efc61a83c903a6070462f410f8daa2a2c33c40a5800e2fec0158c7f18220df41978b6d0c5202aca0a858b02fa18b4317864f18f500ae052891f0056040e110821b00bf2e5c11380ee8057001c5fd802b282a05ec02f8b6d0d822da462986f302be3f540ca818f1c7e3d5415282a724d607ca052cc69020631c45b686292466017c2f68c1118f60294612402b80be1b04061802a820717a402f40a5893208f202fc17b00bd02762aa8c5e80bf002c1b18c11013a002c1b18087000e314c0af823d041a1e647f1805f18bd02760058363000e021c0028c53086e057c28485352051021e0058005238a28841b18c68801700140058081800e2fca005d1c50015016600387a51635002e00582490063001c02a9318802f32742478cca80174714018800b000a001c014801712260c9c33f93ff08ea12ac46791e8802f002c01880a5000a001c25480670a3e020400b8103013a043c7db808700b24b3c0ca80d724363aca087c191031e3acc0a39080820700140e48103021e120c29a840a821f02748978f470876452204ec0050a69005e00284a90016005c04e8e0e82074a0429a83fa813b013c90d810f013a053c0818fdf03023e02081c185031e3d7204ed021030a420200bc0050952002c052809d027a005c0a78e49010d005e03380050952002c0e486652502536400b40a5800e2faa043c00721023edc90491932042061c0c5408189162992018c00503fe0014018800b00ce147c003823d1196054411a85371f7500c60058005000e084411e88cb02a2020411a852f1f75002e0038a33000e001451a91c5147a141c358800b0a6a00c203cc4910311002e003800b09aa28cc03c8a3e8017002c0038a3d010e015451c8a370b2650f4517862b140d01e636e800b000e001451a8079146e021c51c8593287a28bc51681a5140d021e003861f140d01e60038629140d002e0028007001628dc03c82290a6e28f45188a35145a144404383270cfe281c51e88631c12444c052862b05ba28bc7a784a50205029616a8316810f28c451a8a2d0a221aac51d8e09140e189409183850d5a0d0c51f4079800a4e92005c005274a001c02a8a3c800b4714002800114510016003805502e61b1c00082290d4e278c4308a13000a07f40e28a27265a28143128a150db601e40058a1f037e20dc3c48ba3075202aa005c01b000e002c20e8a6d125e1e840bb82fd02ca0c3437a4079800e284c50a832f0db628140fe8a270c4a1a9c515837d08c2287c0f68f690155001600089e3000e01540b9800525aa285450c86c704522814057824f0486001c50986db00f2493c04382cd0155021e5028a190d4e164c0e482470cb101e619786db0c561a9c1be94e500e23da431682b3037101b623288b68053001c39e941b000e1cf458a4001848247145b6825704824714629815f06be2c5411e80070002311423281510a0642f40148087186900a6629891f125e1d7463f856118be017c2998f5e8003095c12091c518a6057c1af8b15047a00a4465806d014a0004003827100f2401411182d122e63ffa052d26b055e09b4158406da38a095c1208c5303b6057c1af8b15000e0c940368fe924d602e4052801b07aa30940ba83fc83b714343cf406da38a095c12088cb18a6057c003800100da1314814406da38a095c120835f162a0c94629815f047a001c612807900da3d8c0c8818f03b639347f18fd105420ed410d9435055901b60fa83b307fa15f40364079a83210dc8b390391ee607647c3400184ae09048e28c5302be001c778925922ce387c0c880008053)) (q (ReplayFast.packedGroup 6 0x87c4b9890f1f6a031a079cfb51251031e0248e6081770aa48ca40818d522c3a03cc9af1862514403c406980d2068c61c80698a160204618401180d2270c1e9814b1e7e004203cd36504ea13ec0188181000a16c403c406185e6014202dc5c9000e43c201ec6db01f1003e31283428007156435a86d50ad6198400184350c46123c02d80c70c6618d40798319248a20dc41e82f70af214241c087890f7e083c2d084a9007a02bc0ec905f028a408c030922b2552003c09282c106ed00f621a84451e9200f405d8eb481e7000c21a848f0ad61564330830a818f156435a91b280b7198437085fb0c5e0ffc70584af1c05000e02d86a90c42156435a83ff0c5e000c055405b8006031c60f84910a0a032c16c837d000e32fa001c05b0312156435a859900061af408786a90c4203cc1ff410f80b61af40c480030b32031c60f84910a0a05c4079c62d1f3a4654267800701e5016e0c480c70ad6016c21285551bae18b434d86a30982072c876847d02e1016e02d8559030a1fb4424841903161aa4310810f030e348a0c5c0071985061602d86d50fba06148dc8db0818f062402d86610ab2062c1be800700ce124428280cb02e215d431687ed0fba46e48df80c71961062e330818b05b21244033418b8cc2063a0c4c1890315063e28280668317198403385590daa124428282d90aea0df43f68185000e32520a0c505028106268df805b0cc215ac68283ef0a0a0b641be80071935016e2ac805a830f12442828574804f00b4013882d2601061635492c08307471c03341818a8603520bec5c703dd03860d380e081ff0f0c07f4173800e4fc20a7c62b0885051e00387a4826717cc73f41099c2e0422091ce170b2d04660108c7a8007194c001410f8db20bd2086c62b0f45040630c8a4481f714ac2c040df8bce16da040c04d00cd01d674b8289218901c60388c6920ce1af403a8b65000e2fcc06f8c670c4a46fc63194e9183a020451080a7021902061af8b0c80eb01c46348b6500ea319c0408b0d015630240ef91bf18c50206038906718d101d603891c718d101c603a8007010203ec03881c90bd2337a07dc1fb01032d9436386a7156e02ac604861f0dae1bec36f882b0f2602040df8c57000e2fcc35986c919be0d8c27d8a2121da11541d640819746020203ac0d318c501c65b28c6b0d8e0404055861f00e20f4c876838480e303541218c2d16ca0404055861f077a31ac35786d50d8e1a9c55b807500e2172420985ff0c02315c07d90ec82030ef45b28c6b0daa1a9c2c98ab7021e30b406a82430201043e5b28c6b0d8e0f4c876810f000e29f466f410f8152319a081c00719bd0406038873700e903ee41b8803101a180a07cc625107903ae435888c808f43d4081858301d603e406b892f03f6011c11f40f981f203ac1c440f98b0643d408c875c81d703ac07c858308e20a7207cc0eb053a11e462740cb8c5e05c2060ce5301a901e608084ea801303040048a2300f203141788a28818b030450a86db0426281431286a701f24a0c10a407980f2286c9f28a1680f301e482985911436530c5148215105220ac3e580fb018a0ef406585b281f701e406082130eca43bc07d40c18182288c004c00900f103060608a27119e01e2060c079018228a426a80c10bce28a2065c5e9005502d6363802a80f301e4015809d816a289c04e80cb2336288204ec09d237e288a04ec10f013a02aa087c0b5144e18845158a1d0d6a048c317858b202224044068a68813b027405a8a270c4228ac50e86b5019628849849373236618b42aa824b044a287a065c6bd028d027650b80b5144e188435481231456032c1b38a1514260df404e849280f302d45138a2b142e043c0998a2109221af42f78a1d261246fc35a8a230c42032c03c91b3015618b42cc8307099e3e748ca4133821e04cc0914147a0e6048a099c6bd0bde1b32087c123016a289c514810f144625dc060412f8c46273a091d4c3145602d451386d5143a1ad40918a2904ea1b2441580fa824728ac05a8a27142e46fc5118a1b27ca04ca07dc2f9140902d60fe8a19145610d405a8a2301f6285c21a80b514461a9c36380d50246090c05589e3086a02d451186d5140a01c409788ee824728a450b81230d4e226c41488d1140904be51481230d4e18fc055889b105207f4a808a188247043c28e8a23009a288207dd1bf1451032e5108a190c4e1aa42458a1d26e6050205ac5a314462864313810f14521aa43b484fb016a286c2928a1d1442068450b40b59446043c51485eb143a285c8338efb0f6a032a04ec4c1001228ac310810f1452168c29288071e7e28741de86b5013a1b9c13f884908fa1fe42c388c5016a02ac2a58e5f127102760878a290a4a168c316862f0156155449c824a8013043c5148a170b4621840cb906701f627b4091809d1432281418980091442124433688170ff2537c05587650c11002629280088247289c10985f71432027604e8a23142e0f14313867b1429043e2d180308203015c09740c19432287431186a7142e030441481c7142903e69c28a16808f2204023404d8bca03e4026810f0202151207cd1fb01f1040626083ae81f3043c07c80ad252e160a026c5e50099013e71a84f51c410136002810f009e149c1d7804d01f216442da85b301de46a41ee8feb0362477c1938ef90202) (q (ReplayFast.packedGroup 6 0x75443640dba2fe2afc0039009036e080c0769060809f066c1bd8c1101da51e201dc27d001a45fc02c800d25a600348bf808d04fa001c04a803b01be105c34e80bb07f21c745f6403b801a45fc124400d811a0034294852b009e00ec0388007238e019c06d8ca91956024464f40db8a9e2fb45fc8ee117e900ee00691c7001a14ac038804f0a5200ec36584fb011a09f40038067011e153c06d8c43187e1244310826b0aea279431687ed05161fe44af813e81b70034294804f0a5601c4033808f0d7202342a784bf09f6036c637931712fa1f24055915b0fa613e419f81fb26d9036e35c854f097e124477085750fde1f5c27c833f181611ac55c408f98a231340488c38809f46fc006c4fb011a1b6413e800701be036c293821f00b212fc006836103ce4ddc46f8bed009a01f485180c90e3a04f446d83bd12aa10e40d88159011e1d84119400d811a09f406d80590a4e037c27d8249188a03a4026800d009a247c0cd82270ea224bc0fd8c35174a0f0c027400d98fe158400640e998e2058c0948b6c81cb1ae40388c7f1e0a15d419f81d681b709f404680df00e2016429680bb0492153c25f8abf01a3034406d8c7e81a3092404680a7814e066a05cc249011a153c25f8c35091602e40cd8c7f02e21de431684110826054a05dc00703ce1a7406880ba81bf001c5f483611849036e1038c10807709f401d81e7238a30940b18c7116da18a406d827d03ce31a40b18255011a01642a790ae81b7149c62288e100b1025e18994a081271abc1ef8172807713ec04686d904fa001c8e28059097e024c01d809726ee2fa406d8527043e01345f6811921461c7409e80c9011e0ef446d815929f205a206dc059000e14b408181230d3a02ee24588da812f093401dc093011a09f48e28059097e13ec0038361184a025c2968c69024630d424580b9033631fc01d81710ef24bc43168413037102e60468361014f0dec608846901da2afa04bd1c506c2024c293804d188a00361b0808d157e03b402e800c812709f48e28059011a001c2b0854f0126025c1b0807118fe149c0534097811a09f402c854f0ac2001c04a8527012e3334053c19b014b479ca5b81f10b6d025e13e8059011a158400381730336479c4ac4095800e0252049d1c5012502560818cba812709f402c808d0ac20254003809304650256003836118fe024e11386c10b22177a01dd0e1050200ec857408d81260d84046808b18bd0236049835f0012024c1b08c5f183645fc04685290a56176461d80711dc2471c62e4093800e2fc2048c4910a22056a01dc94721c245f401d408d8dc2471c043408ba37e3162043c08718ba008c63086bb183630ec4ad915900e1021e0008c61099a0022040d4ef0de901de8ef80f880d301a42e440738d622bbc27b86250faa1722031c88303ed01660b6816b1611013e6d9931b211500f601e87bf0ed500d62cc8034803b30d455f80af16d9003e0078007003a1b1c3538093012a046446e88e30db60cbc46086250c250076003800f012e024404a8055003a0c9c02789370be604cc489932d06123cb487b844900ed013e0078055009e1acc48388e9009a01c428e86c8803b003c00e83611159013e41480070f16024c04a88dd12a6238a018c6a9223d008e0008008801f003c48e917f0a4a14ac011800110dd008e8bf852b0046000442a402380461d1c3e68009114e23da011c0930122078c0a18008801f003c038891d004645fc27d809711ee23a48e3819f1229008e011800110e9008e47e917f0a52008c3ef87cd11ee23a447884bf262e46fc48340238126025c2af91531309003e007891d11c6008c038892511ee000c4484023a38e27744e289510046001c49f402381260254197837d06f21e4c42886e91351003e038891d1182224435d80970062029c47b86cf11e223a447186ab00461b6c476800f122a049c2f880ab01ee241a018c8910126024404a8009041a07843a2878911c60ddc197801d800e2372005c38b04c5000600e800b06c6419c000401d803a2a1c577803100160d8c8e38000806300745818b13006218940058363000200748df808109322c02018c00b06c6000400e807100622c248bf852516062c1c8e391bf16262c3c31083c7009e1f3c3fe90450d1e1fd4543404f801600c400e8363000201c48bf8525160e2c244538a868063002c1b1800102f617bc043400b82f6002c00e800715fe05ec83385e90062000200ec00702f609f41af804f23823ea4045811d011a49b400e801b01b2035c13d81cf02362ab2027c27d06be05ec0038aad00c6013c7749419028e01cc43c817502ee006c06b80b8809f0d7c02c806302f60d7c005802b22fe001c039804f23320292027caad09f605ec292843717de2fb409288a7009e1f3c3d7840d078e179c5fa40a582f60d7c005802b000e10dc2f5807106be001c8fa80e517f1018e0bd835f001600ac8bf800702ce054427080a50a4a03a48cc8147285a09ec05d827900c619d452d40a582f6001c8b3926d09c2059ca1680db014a057c58140a5800e0d7c06f80a482bf05ec003916724da14940b784e115fe057c0388a87160208343cc86fd16161d6c3a041018d6e0402076c0ed1821061e2428118830b246c0554181a092100c6d24125942608d45564027804e507a087c50505d103e62168544818f) (ReplayFast.packedGroup 6 0x1ca5b86c104721674421804700e200ec05590ef030a00bc8df80b7011e0d0c62180f718dd00be0c290ef0096046200dc03b004e0d841af827d006e006c1bd8009005e045408c803f18220cbc02484c128a201c403385f909221b042c881fb16da523c06e80ab282a394c7b484a91c0100fe013835f0012003401d802706be0024017811506c2017401d802706be0024017811506c2304463f801b000e47a43e2881524ba514403886d5023220dc03384b1092237ec142866c805f00bc01f80ab004e0d7c004821f00360dec01d8361000e003402380fb18fe060408c8f410c5e21345b68705027500fe013835f001200bc10f801b00760d8413e8067001a011c07d8c7f00b2311436a859b0232032461a402f807e09f401780370076001c031806597261baa031d17f0d961c5405986ea807f01c401b803b015600fc08c8c4318a212dc033897d0bce31ba01fc03b00ce01c401d8185005e43bc01b86c1007e179c025d12d068500fe01d8185005e43bc03880b7068500be038802700360dec01d802f21d202ac0c2803f00ce018c63e91bf0095018e0c280ab00e2018c62881610201018e374810f1092020c405403f80360dec01d802706c209f402c811918fe2db42ac862f062608ea017c049005e006c01d8007084a47a492e84b10ac500be038801b06f600ec017917f09f600fc0318c7d05b23142031c071005e00fc01d80670912018c6238c5516de30dc189808d29a5018e01d917f00ce13ec038801b06f600dc16c85e7011d00be038803b004e0d8408c802f00bd0126013835f001a002201fc03b00ce4dfc4c8402d812201c200dc00700ca09f40cd802706c2060402c801b005a00fa017c48f186900b6032802706c209f40cd8c7f0daa00ec1af80090092087c55f83a106222db402e80631822073c197837d0e2e1a140ec9451188a44b425b8f0d1ed241dc8b788490f6602aa00dc065004e0d8413e819b18fe1b5448f803b02320164003818106be0024016801b005e01bc10f8871074231148968b6d00ba508c60884b70132202c197837d22de18bc4248261015501be032803f804e0d8413e819b18fe00ec08c8059007e01c2032d17f004e0d7c004852b00e200ec024819b00de31f40328c5080df009c1af8009033600ec8bf852b00e204540338049237e023c02580658ab2028a025cc730122311a024c02706be0024024827d0076001c0318178809304c409a802706be00242a3800c807f30440018abe806f00ec013803f050a0a0419e8049006e01d48be90fc806f00ec01f8281004e0cf4024827d074600dc01f8285004e0d0408b9004806f00ec01f802706820a2413e80070602220c4fe8965073a0cb4aa180f10216393470f83ed007e0a24732802706be38dc01b81dd009639540f48120809700fc144802706820514726404984fa42fc09c90a50602477201fc03b007e01bc749827d1eda009c0248165000e220c1d18178809300fc03783991d2500fe743802706be09f4003800900923c94025917f01c206bc0d68ff320de3e640f5811f01ea077401f91fe8097009c1af80091d0e001c032804b01b2035c10e811119c1012e13e8e8700923c94013836109da022403d804b20de3e640ee8abe80cb00ec08c802706be002400680671d0e066c1c98047072201c424890dd02261ddc14e405f84fa0164013836118fe01c42ac8c4521da12dc072403ba38e09f401d8255000e01940cd80410726009c1b081630c8e017c190832b282a097400e83a51e2901960138361238e309401d8c7106be00240068b6d00ca18fca5e8555082230d41e293d90ffe1efc0a78abe80cb009c1b08b6d04fa00ec0b18c7f18e202ac4af87f70f120194608407b827242fc013827d000e0e7493881648077009c1af80090bca471c013836100760f7c63f403b804e0d845b6800d009a2afc6128071007631140918c35003a3044245862b0f8a1ee440684408077013403886d5004e0d845b6827d038630d402180ab0aae3042015c6d510ba4afc14d402781ce009c04986e1000200ac181809c8057024c36a802704fa001c0158bfb0076079ca28804d17da01ec5ab85170c4a226c78688288127001c5fe802704fa011c049803b0169024e000800717f6516c00440278126009c00391c717f1024e13e80070056092404986af0076025466e86c91052001c13e824903ce1b543538b5711a20a5405588db014205b4316934c812709f412486a70056009c003803b03ce01ec66e817301261b245f3882910561b6c37d86a7000e2d5c31588d111b6049c055402784fa001c0138095092209243538be70db6025c5ab408da8be205a013d1bf04fa001c00081e717f6009c027c1150011009e038800717da02445fa400d811a09f4006917f00760d8402c84bf157e009c038854f01a1009e13e800d22fe016401d80df06c2009c62284ff011a2afc00380c7027a43cc3e487db0f12013c63f856101da0af2013d451011a00348bf803b06c209f402c86b9097e037c038854f0a0a036c1048027033a029c63f9027067e3dfa053c08d06c2029a013c0e9001a45fc01d80df04fa0164038850506c2001c27381b5005a006c0138287017103a613e800d00760d84046917f00b201c42a780df0a0a18f406dd17f157e001c06d804901d203cc0d940e98092052c0a4808901ae)))) (q (q (ReplayFast.packedGroup 6 0x1b24413915b10521f7400b801b005e02a45b04017a9f6375c26484c7134d004e01a80330056008400b86b300e2147424886c9105220bc41587cb0e0a00e4067801923b201042a985590036004c6eb83bd096a134461c404196de1a9c31286670c5a1554384801a8073005c359802b00e21474364882f0e0a008424880350b2600cc24486670c5a37bc0ae8035002e1acc01580710a3a1b2441787050042124401980d50912199c3168def049e12a400080c50d9220ac35385c90e12381400d85b1013d005e0108033006a00ac00b84fb0a3a00540848c930952038c24685f50431005e00b8035003200842c98033005600e46528b810c4a0f641de89b48073226c41883850c4a2dcc5bc83e716e9005e01a803312ee00d4254860d070a183400c8b81197a327400b85f5158e02bc6f2805a80670104029801902e61abc011800d005600e4364882f104e1c148ad80ab00662c4c30c93931e820a7c248837b06223be4081403380a61b1c00c81730d5e1b24413915b006a013408185912532179499591df074603bc019822f00b214ec19140398072014e363802b0a16016201cc6c7003205cc357802300561b2441487dd00a6015402c80390456006c05d9451020500e63638059006a00e4066807c8073236c01a8023013600640b986af005600e431687071bde01941188411285616c404f9257003501560068b0680a71b1c00c81730d5e1b24418802b00a6040c1f3805880a71b1c00c81730d5e1b2441487cb006a008c015804d043e01649cd88db00a6004c1de8f02806b019c01a805517ea1acc01580690d92209c414801918e61b543538f0d20fe30fc00d87c51815019e02a802b00ce01a62858c4c80cf01540f38b67003231cc3538a7d0156226c468882880cb05f45bf40638c5e02aa030c3c500550146246802a8037001c028801b18bd017e097802a8037017c5b186250036006463086af0daa01441a7880b105200ac36485171875006e00c8c6100be006c015807101fa2d8a00dcbf106c6006a02fc05117e2317462f805500be316201bc5f3006d017e624804d00e2006463085070ab2017c3f9857508fa04cc9cc405f803220c48a34051a2fe014402bc52b004501460158023022a014461d8c49238e3174248808b14aa021a028c00d20ce2d1a025c0d318f501261e3802a807f33e467a862f19e500ee0f381628057060c01d8c1f005630940338007001a0064581891317d2309c5ad80ab0c5a04145ff402b8056055a01dcc25000e02c2015c00716b600ac01f806680573094033802b17d200dc1b08b02806f164c2da824f1d5e05fc099402b919e164c35380c1048600fc2d9943d077a309c557802b1829007e1288036802b145c00a401983f601240318019000e00ec4678595003e16bc02580511385007e00f804a8077018c02481fb0076233c360804b0182270c084824f025a13749fc403b919e0064024806303f600ec00f805e80a71b1c006807d00e6016200fc0c10e9e007c1e98060807707ec02480630d820e8c02989c300ae053401d801189ba0042029d1df03f6012403186c1003201fc12983d700a5018e0038063119e00649bc8079174a322a031c0190092035459286c10b26196432b800706690126003801900aa23343288dad0c8e435c31680630156302c35382b90d021a24024406380aa2d9a027c2270d82128c3b7401983f6233c00c88cc809301e42e44019808e012445480550fd2435c031854703360e4c0278019039d018e260883512161722027c3930092151c39383990b7a173c15581e68093012402386c70a5a013c1ef804900bf001c025d0ef0095013e467804f0d8e001c2f489f900c9013e02380491162012402785930e161964212870b0b2621ac32c404f8092001c70488cf0097012c363818680974ddc03440498096085c024804b8136012c2d88f111e7e06ac027839312ad013e2d88f11119e13040238081074215bc7f482a320ae505ca7180768097011c46781230952026c260804f075a017c0258f11035a1514940866500cd017e26083a300ee2e3c7e6404f81360724261804f013643ac127804b07e23c82027d32709824d2495387070dda066a025c09b07a2233c8758887039a07ec27083d3037a16c427d8ba51f9a1bbc3938b2f10bd012636380470a6900fe2f9800d160500ee02b9348806f2e1406a40358c9a2d9c3128020805f1584469818d02aa4cfa00ac51d1879003e0078014805b003c8f740279aba2ea415c8cd4801b009c1b0802f001a31fc01d8119005a01c455f8c11000605aa006c00d004e0d7c027402d801a009c1af801ba8a20022006c02706be0024006803b00ce00bc13e800700364bc4016811918fa310c8bf91bf0a563144637807101fe12dc4be8c33006a02aa016c03b00ce009c1af8009005e0d8401b8c7f188e45fc8df852b005a31ca01bc03b00ce009c1af8009001a09f4003801b25e20d8436a8037043e03ec622912d00b2032461a8035015618bc04c8b6c806f00ec033827d000e006c9788071092200fc01b917f238a13ec04785c70b82032c30880aa806f009c1b08036807f00ec0338071092200bc8df805e805f0124017803b00ce011c038801b04fa001c0cd86c1296e08e42ce8843004e0d8426a80a5023200de622809118e100be00d803b00ce030c13e819b0036) (ReplayFast.packedGroup 6 0x15c02d80708017011c002800b05ae02a43149233003602aca5e8411010a018c010806a8037001400582d700764ee40544017804a0202005c0550bda0c9c0059233015200cc95d801700c2026200bc06700fa006403d400b800e005c2f29299000e00d4014932b037a1644077871307460eac191869b0c924d6c00d8021003a002a01aca7d019900ce04d80ad012d009e03790e2804b015c038807505ee01da007c0850179002e0558f2b004e3d0a002c00b0cc200140468012800b01dc023800b0cc200cc02b86d5225a001400380750d6e0df441b89ab0f12264c237400b801604640078a7d015a0952007c119015601dc4678057008e44b4003854d00e9002e0068073001643b4007400b806e04640008009064e3be41bd912d0015003e08c8001253202a402488cf013a00140128047026e422c0228245097612f4048800f0f020172012c0051bf9007e88380490331004e01280130ad601dc36d803500fe01cc25b801e806b01dc012912d0db6233c045807d0112014c86087bf00be00d2012c0250101006e100801a804b01dc009856b0db602c4467811900fe00e4051802f009e43040128047003a1d240f1803d0376104400d404f919e004c2b580a1009d028e467801300fe028c08c404f803a02fc02740a38056123c1fa93570eaa02aa009c0a3015601dc00380710026011c03f807501020cbc0838038814701c400380130d82028a012c83d0f7e04f401784e9077a028421f8411004902c6467809e814f01c402181188133015c02387530071000e4678002812b0b9c4bb83a2809f12a46f140238046013c427408d808e024c3b08002803f01cc00290ed003e422a013c413004d00c68ef803080df01a4021806e810700cc023406d80da419c0288083225a066c1bd800a8107015c03b8051225a001c03a837d001501b6011830300a9018e053808280b700ac0b8404d822a008a010c09500b6153c031400b801602c40268021011a020402b800500d90236049804e80db1ad492a80b313550086058800b0072007480180210026008c10f819b072601dc0468e8c804302c4801801d00fe002c23e80b50072001402b86df0f1a1d2c0f081bb013201b405c80208133514405d404d88fa011c01c804d094202a403f801d2006018408687c10e9607940f0813d0376030404c83db043e2df2060c1bb004206fc03b40b18b06087c0114033806602c205cd25501010146a288022801708242c18051009a02a4005801d00fe02d4002847d00c21e32028c00b003a01fc05c8057016a011c01c8005023220843de805110ba1d6420880bb0102495405ec02f004902ee03f801f00e5002e05c8209016a00e40028093125e4b9c2c1847d0936208441b870522b602ec03a800b26d60464002866c8177015c00286b70dce02cc46a80768173008c45480750026082401c809328a2066c0398391072601dc0df94790f221f8c49e807f0972457c0fd80aa816b1b5436c801300ad02ce3168033010a092a051c22705320cd4386402b8a0a00aa046c53903a1006e2a5801a810b109400d405d801a0232021c4910055001602e80470c5202a42f280470c5601fc31480a90146021446780570072010c00240a3814602aa002c01b000a046403b80470c5202a402680b300e1028e30f8046800b198402e400380e200140fd8057023200e403b80030101001602e80770db602ac051862d00661b0482586f100ea0dec19794210f1220dc360805d023248cc896859112ee02d400240a3814602ac02e811900ee1b6c038802b0922438c33386830c0a205a058c0ab00ee015c08280b0816b037472940b3840e02c60038074815f00746f14055801a00da020c0410572015200cc14100550016002801881530014638403f800a00fa053c005179d009e0028026803b001400e40a5800a0602036c00500d9028e002941480bb001402e40a1800a0fba04fc0051685027600285fc813700142ae4099800a119204bc00517b9025600293388127001448f4091800a2462047c00511ad0236002836e811700146b64089800a3682043c00519c5020e0028d9281030014629407f800a30d203ec0051a8d01ee0028d5080f300145554077800a304203ac00517f501ce0028c4480df00145f04069800a2f42033c0051ac101960028cf880c700146d2405b800a371202cc00519e9015e0028c7e80ab00145904053800a2f0a023c00516d901060028afc8073001455f4037800a2c5201ac00515b900ce0028c7f00c60462018c3cf017900be260801a800b001c00240258a8a006a010cfcd0035007e1e1802a80332afc6088b6d280e43bc055801b070603b45d187e10f26104c01886df186a31c48968ded0256270a00ac0572301004e023801a800b00d40158033000a013400984fb002a042400c4013806600d400285f30046004c0918019919e005e02685f31171004e0198035000a004c01b80aa802701342f98eaf026618b423e801900e243c419386d70d9220c43f9857b04120e841bd85c91026187c5b74005800a01e400980190156005c363811916ae2dbc4d28b58802f187c02d4013803243a2002c035006653ec2c98013002e035400285e90b2603aa002c24f003e00942f48004802f00cc01a89770032005c2c28bfd0d8e1acc08c8c1316de1b6c9c74017806a00cc4d780210d5e)) (q (ReplayFast.packedGroup 3 0x1340014005a37e000e00280070026002c00186c10b2225dc04a82e7138600c470b8931068e0044a4a4003801a09f40549233000e004c00288cf0096024c0118003000e014c034802b119e01bc047800b01561b5c0c380791dfe009c79b820f041618c4177802c801b001c360800b16d202ac4678255007617e484c800d0081002e0fd8007800a0144003800f00c6015c00b800f0042001c052800b00e201d4053802b1ec9005e007800b00b230240438065008600ac02d93570c5a1e5c01f400f8016001400b800f0105005e002802f000e002c04f84a9014202fc05780168017001c00585ed1d5e39fc23e862d0102) (q (ReplayFast.packedGroup 2 0x5403886bb119e31bc5b38c0b0c4a010c0074001800200268e380028003000c354800100120c0c038800b0c4200348e28003000e30e4021917f0d9600646238c03001f1b6c19d400d8c4201240c9801e8017000c003917f09f6314462184b7009213443e787fd001617bc58983e916d5002e8e28002800f) (ReplayFast.packedGroup 1 0x2001c0048005016e31bc005800320ce00048df8007016e2d9c6398b0f0c4a1b541898f3700da010c038400b8006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34744 : (runProg 6 (evenMask 217) (s34744,get4 s34744 0) p34744).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 10] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h46 h52 h64 h94 h96 h100 h107 h111 h115
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s34744 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3783,Z7242,(R u1 Z4 1)⟩,⟨(R u71 Z739 71),Z4766,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1825,(R (R (R Z5329 u26 26) u90 90) u93 93),Z1825,Z1825⟩,⟨Z2738,Z6473,Z2738,Z2738⟩⟩,⟨⟨Z181,Z4042,Z7479,Z181⟩,⟨(R u28 Z972 28),Z4891,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2032,(R Z5423 u93 93),Z2032,Z2032⟩,⟨(R u57 Z2933 57),Z6813,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4286 u26 26) u90 90),Z7706,(R u7 Z342 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5074 u26 26) u90 90) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2245,(R Z5659 u100 100),Z2245,Z2245⟩,⟨Z3326,Z6926,Z3326,Z3326⟩⟩,⟨⟨(R u28 Z549 28),Z4548,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1569,(R Z5221 u86 86),Z1569,Z1569⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),Z5778,(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,⟨Z3582,Z7077,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3833,Z7283,(R u65 Z25 65)⟩,⟨(R u96 Z804 96),(R (R Z4792 u26 26) u90 90),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1902,(R (R (R Z5359 u26 26) u90 90) u100 100),Z1902,Z1902⟩,⟨(R u62 Z2783 62),Z6731,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z247,(R Z4096 u78 78),(R Z7520 u52 52),Z247⟩,⟨Z1008,(R (R (R Z4923 u78 78) u86 86) u93 93),Z1008,Z1008⟩,⟨Z2070,Z5466,Z2070,Z2070⟩,⟨(R u121 Z2962 121),(R Z6860 u111 111),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4309 u26 26) u90 90),(R Z7785 u52 52),(R u1 Z392 1)⟩,⟨Z1215,(R Z5113 u93 93),Z1215,Z1215⟩,⟨Z2261,(R Z5680 u100 100),Z2261,Z2261⟩,⟨Z3384,Z6965,Z3384,Z3384⟩⟩,⟨⟨Z576,(R Z4596 u107 107),Z576,Z576⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z5261 u86 86),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R u121 Z2551 121),(R Z5814 u107 107),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3642,Z7122,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,Z7323,(R u1 Z41 1)⟩,⟨Z859,(R Z4820 u93 93),Z859,Z859⟩,⟨(R Z1948 u46 46),(R (R Z5378 u26 26) u90 90),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2853,Z6756,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4191 u26 26) u86 86) u90 90),Z7599,(R u7 Z302 7)⟩,⟨Z1046,(R (R (R Z4951 u26 26) u78 78) u90 90),Z1046,Z1046⟩,⟨(R u121 Z2115 121),Z5496,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u115 Z3055 115) 121),Z6885,(R u121 (R u115 Z3055 115) 121),(R u121 (R u115 Z3055 115) 121)⟩⟩,⟨⟨Z447,Z4362,(R Z7825 u52 52),Z447⟩,⟨(R u28 Z1349 28),(R Z5159 u107 107),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2320 u46 46),Z5713,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3446,Z7023,Z3446,Z3446⟩⟩,⟨⟨Z615,Z4650,Z615,Z615⟩,⟨Z1720,(R (R Z5282 u86 86) u107 107),Z1720,Z1720⟩,⟨(R u115 Z2643 115),Z5850,(R u115 Z2643 115),(R u115 Z2643 115)⟩,⟨Z3679,Z7175,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3988 u26 26) u90 90),(R Z7392 u111 111),(R u7 (R u1 Z99 1) 7)⟩,⟨Z938,Z4865,Z938,Z938⟩,⟨(R u7 Z1986 7),(R (R Z5396 u26 26) u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2878,Z6788,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4258 u26 26) u90 90) u93 93),(R (R Z7630 u52 52) u111 111),(R u71 Z326 71)⟩,⟨(R Z1100 u30 30),(R Z5036 u78 78),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2177,(R (R Z5556 u93 93) u107 107),Z2177,Z2177⟩,⟨Z3211,Z6902,Z3211,Z3211⟩⟩,⟨⟨Z514,(R Z4488 u100 100),Z514,Z514⟩,⟨(R u28 Z1403 28),(R (R (R (R Z5199 u26 26) u86 86) u90 90) u107 107),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2413,Z5752,Z2413,Z2413⟩,⟨Z3503,(R Z7050 u111 111),Z3503,Z3503⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4733 u78 78),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1762 u100 100),(R Z5310 u86 86),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u115 Z2664 115),Z6041,(R u115 Z2664 115),(R u115 Z2664 115)⟩,⟨Z3738,(R Z7199 u111 111),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3806,(R Z7262 u111 111),(R u1 Z12 1)⟩,⟨Z758,(R (R Z4772 u86 86) u100 100),Z758,Z758⟩,⟨Z1833,(R (R (R Z5333 u26 26) u90 90) u93 93),Z1833,Z1833⟩,⟨Z2757,(R Z6695 u52 52),Z2757,Z2757⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z4053 u78 78) u86 86),Z7494,(R Z190 u100 100)⟩,⟨(R u28 Z978 28),(R Z4906 u78 78),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2038,(R Z5447 u100 100),Z2038,Z2038⟩,⟨(R u57 Z2939 57),Z6818,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4292 u26 26) u90 90),Z7718,(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5079 u26 26) u90 90) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2249,(R Z5665 u100 100),Z2249,Z2249⟩,⟨Z3351,Z6933,Z3351,Z3351⟩⟩,⟨⟨Z555,Z4560,Z555,Z555⟩,⟨Z1579,(R (R Z5232 u86 86) u93 93),Z1579,Z1579⟩,⟨Z2507,Z5787,Z2507,Z2507⟩,⟨Z3589,Z7082,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3859,(R Z7288 u52 52),(R u65 Z29 65)⟩,⟨(R u1 Z817 1),(R (R Z4797 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1914,(R (R Z5363 u26 26) u90 90),Z1914,Z1914⟩,⟨(R u62 Z2790 62),Z6737,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z264,(R Z4120 u78 78),(R Z7558 u111 111),Z264⟩,⟨(R Z1017 u92 92),(R (R Z4934 u78 78) u86 86),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z2077 u100 100),(R Z5475 u107 107),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6866 u111 111),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4322 u100 100),(R Z7801 u52 52),(R u65 Z415 65)⟩,⟨Z1227,(R (R Z5129 u100 100) u107 107),Z1227,Z1227⟩,⟨Z2284,(R Z5689 u100 100),Z2284,Z2284⟩,⟨Z3390,Z6978,Z3390,Z3390⟩⟩,⟨⟨Z583,(R Z4611 u107 107),Z583,Z583⟩,⟨(R u1 Z1672 1),(R Z5266 u86 86),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2582 u52 52),Z5820,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3649,Z7146,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,Z7337,(R u65 Z62 65)⟩,⟨Z883,(R Z4842 u100 100),Z883,Z883⟩,⟨Z1954,(R (R (R Z5382 u26 26) u90 90) u107 107),Z1954,Z1954⟩,⟨(R u115 Z2857 115),Z6760,(R u115 Z2857 115),(R u115 Z2857 115)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4216 u86 86),Z7606,(R u7 Z308 7)⟩,⟨(R Z1072 u86 86),(R (R Z4975 u78 78) u93 93),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u121 Z2128 121),Z5505,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6889,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z470,(R Z4392 u93 93),Z7833,Z470⟩,⟨Z1379,Z5172,Z1379,Z1379⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),(R Z5724 u107 107),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3456,(R Z7028 u111 111),Z3456,Z3456⟩⟩,⟨⟨Z623,Z4670,Z623,Z623⟩,⟨Z1728,(R Z5289 u86 86),Z1728,Z1728⟩,⟨(R u115 Z2647 115),Z5860,(R u115 Z2647 115),(R u115 Z2647 115)⟩,⟨Z3707,Z7180,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4004 u100 100),(R Z7408 u111 111),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z943 u51 51),(R Z4869 u107 107),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R u7 Z1993 7),(R (R Z5401 u26 26) u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2900 u52 52) u64 64),Z6794,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4267 u26 26) u90 90) u100 100),Z7654,(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R Z5052 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5566 u93 93),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R Z3234 u64 64),Z6909,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z519,(R Z4502 u100 100),Z519,Z519⟩,⟨(R (R u28 (R Z1416 u26 26) 28) u32 32),(R (R (R Z5204 u26 26) u86 86) u90 90),(R (R u28 (R Z1416 u26 26) 28) u32 32),(R (R u28 (R Z1416 u26 26) 28) u32 32)⟩,⟨Z2427,(R Z5757 u107 107),Z2427,Z2427⟩,⟨Z3517,Z7059,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z707 7),(R Z4745 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1767,(R (R (R Z5315 u26 26) u90 90) u100 100),Z1767,Z1767⟩,⟨(R u115 Z2696 115),Z6155,(R u115 Z2696 115),(R u115 Z2696 115)⟩,⟨Z3756,Z7209,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3824,Z7267,(R u1 Z16 1)⟩,⟨(R Z779 u32 32),(R Z4781 u86 86),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1871,(R (R (R Z5338 u26 26) u90 90) u93 93),Z1871,Z1871⟩,⟨(R (R Z2767 u118 118) u125 125),Z6716,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4059 u26 26) u78 78) u90 90),(R Z7499 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z987 28),(R Z4913 u78 78),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2047,(R Z5453 u100 100),Z2047,Z2047⟩,⟨(R u57 Z2943 57),(R Z6836 u111 111),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4300 u26 26) u90 90),Z7722,(R u71 Z366 71)⟩,⟨Z1182,(R (R Z5084 u26 26) u90 90),Z1182,Z1182⟩,⟨Z2253,(R Z5670 u100 100),Z2253,Z2253⟩,⟨Z3357,Z6940,Z3357,Z3357⟩⟩,⟨⟨(R u28 Z560 28),Z4576,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u96 Z1588 96),(R (R (R Z5249 u86 86) u100 100) u107 107),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u121 (R u115 Z2535 115) 121),(R Z5799 u107 107),(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩,⟨Z3595,Z7090,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3863,Z7299,(R u65 Z33 65)⟩,⟨(R u65 Z843 65),Z4803,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1922,(R (R Z5369 u26 26) u90 90),Z1922,Z1922⟩,⟨Z2828,Z6743,Z2828,Z2828⟩⟩,⟨⟨Z268,(R Z4142 u100 100),Z7569,Z268⟩,⟨(R Z1022 u92 92),(R (R (R Z4942 u26 26) u78 78) u90 90),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R Z2081 u100 100),Z5486,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3021 57),(R Z6871 u111 111),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4340,(R Z7809 u111 111),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),(R Z5139 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2291 u107 107),(R Z5696 u100 100),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3422,Z6988,Z3422,Z3422⟩⟩,⟨⟨(R Z593 u92 92),(R Z4620 u107 107),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u65 Z1695 65),(R Z5273 u86 86),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2602,Z5826,Z2602,Z2602⟩,⟨Z3661,Z7153,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,Z7371,(R u65 Z66 65)⟩,⟨Z906,(R Z4847 u100 100),Z906,Z906⟩,⟨(R Z1972 u110 110),(R (R (R Z5387 u26 26) u90 90) u107 107),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u115 Z2862 115),Z6765,(R u115 Z2862 115),(R u115 Z2862 115)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4240 u86 86),Z7618,(R u7 Z317 7)⟩,⟨Z1079,(R (R Z4998 u78 78) u100 100),Z1079,Z1079⟩,⟨(R Z2157 u46 46),(R Z5538 u93 93),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6894,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4411 u93 93),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1386,Z5177,Z1386,Z1386⟩,⟨Z2403,Z5736,Z2403,Z2403⟩,⟨Z3471,Z7037,Z3471,Z3471⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4684,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1746,(R Z5296 u86 86),Z1746,Z1746⟩,⟨(R u115 Z2655 115),Z5870,(R u115 Z2655 115),(R u115 Z2655 115)⟩,⟨Z3713,(R Z7186 u52 52),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z160,(R Z4014 u107 107),Z7428,Z160⟩,⟨(R u115 Z950 115),(R Z4875 u107 107),(R u115 Z950 115),(R u115 Z950 115)⟩,⟨(R u71 Z2007 71),(R (R Z5406 u26 26) u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2911,Z6800,Z2911,Z2911⟩⟩,⟨⟨Z334,(R (R Z4275 u26 26) u90 90),Z7673,Z334⟩,⟨(R u7 Z1141 7),(R Z5062 u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2196,(R Z5576 u93 93),Z2196,Z2196⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6915 u52 52),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z540,(R Z4510 u100 100),Z540,Z540⟩,⟨Z1461,(R Z5211 u86 86),Z1461,Z1461⟩,⟨Z2463,Z5761,Z2463,Z2463⟩,⟨Z3524,Z7064,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z716 7),(R Z4756 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1788 u51 51),(R (R Z5319 u26 26) u90 90),(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨Z2703,Z6271,Z2703,Z2703⟩,⟨Z3761,(R Z7224 u111 111),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,(R Z7275 u111 111),(R u65 Z20 65)⟩,⟨Z791,(R (R Z4788 u26 26) u90 90),Z791,Z791⟩,⟨Z1895,(R (R (R (R Z5354 u26 26) u90 90) u100 100) u107 107),Z1895,Z1895⟩,⟨(R u62 Z2774 62),Z6723,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4076 u78 78) u100 100),(R Z7510 u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1000,(R Z4918 u78 78),Z1000,Z1000⟩,⟨Z2055,Z5461,Z2055,Z2055⟩,⟨(R u121 Z2955 121),Z6856,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4305 u26 26) u90 90),Z7776,(R u71 Z370 71)⟩,⟨(R Z1204 u32 32),(R Z5088 u93 93),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2257,(R (R Z5676 u100 100) u107 107),Z2257,Z2257⟩,⟨Z3375,Z6953,Z3375,Z3375⟩⟩,⟨⟨(R u28 Z565 28),Z4584,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R Z5255 u86 86) u100 100),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u121 (R u115 Z2544 115) 121),(R Z5805 u107 107),(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,⟨Z3610,(R Z7105 u52 52),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R Z7305 u52 52),(R u1 Z37 1)⟩,⟨(R u65 Z851 65),Z4809,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1928,(R (R (R Z5373 u26 26) u90 90) u107 107),Z1928,Z1928⟩,⟨(R Z2848 u51 51),Z6748,(R Z2848 u51 51),(R Z2848 u51 51)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4176,Z7582,(R (R Z294 u78 78) u86 86)⟩,⟨Z1032,(R (R (R Z4946 u26 26) u78 78) u90 90),Z1032,Z1032⟩,⟨(R u57 Z2089 57),Z5491,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),(R Z6878 u111 111),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4348,Z7818,(R u65 Z431 65)⟩,⟨(R u28 Z1343 28),Z5147,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2295,(R Z5707 u100 100),Z2295,Z2295⟩,⟨Z3430,Z7011,Z3430,Z3430⟩⟩,⟨⟨(R Z598 u92 92),Z4640,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u65 Z1703 65),(R (R Z5277 u86 86) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z5837,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3671,(R Z7167 u111 111),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3978,Z7384,(R u65 Z70 65)⟩,⟨(R Z914 u90 90),Z4853,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5391 u26 26) u90 90),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2866,Z6780,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z321 71),(R Z4248 u86 86),Z7622,(R u71 Z321 71)⟩,⟨Z1086,(R Z5014 u78 78),Z1086,Z1086⟩,⟨(R Z2162 u46 46),(R Z5544 u93 93),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6898 u111 111),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z493,(R (R Z4478 u100 100) u107 107),Z493,Z493⟩,⟨(R Z1390 u92 92),(R (R (R (R Z5194 u26 26) u86 86) u90 90) u93 93),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2407,Z5742,Z2407,Z2407⟩,⟨Z3491,Z7046,Z3491,Z3491⟩⟩,⟨⟨Z654,Z4720,Z654,Z654⟩,⟨Z1758,(R Z5302 u86 86),Z1758,Z1758⟩,⟨(R u115 Z2660 115),Z6007,(R u115 Z2660 115),(R u115 Z2660 115)⟩,⟨Z3722,Z7194,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z164,Z4022,Z7468,Z164⟩,⟨(R u115 Z961 115),Z4882,(R u115 Z961 115),(R u115 Z961 115)⟩,⟨(R u71 Z2019 71),(R (R Z5414 u26 26) u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2926 u118 118) u128 128),Z6807,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4280 u26 26) u90 90) u107 107),(R Z7679 u111 111),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),(R Z5069 u86 86),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2212,(R Z5586 u93 93),Z2212,Z2212⟩,⟨Z3318,Z6920,Z3318,Z3318⟩⟩,⟨⟨(R Z545 u107 107),Z4528,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1473,(R Z5215 u86 86),Z1473,Z1473⟩,⟨(R (R Z2478 u46 46) u64 64),Z5772,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3546,Z7073,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z723 7),Z4761,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1819,(R (R Z5324 u26 26) u90 90),Z1819,Z1819⟩,⟨(R Z2718 u100 100),Z6427,(R Z2718 u100 100),(R Z2718 u100 100)⟩,⟨Z3776,Z7232,Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3801,(R Z7245 u111 111),(R u1 Z5 1)⟩,⟨(R u71 Z742 71),Z4767,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1827,(R (R (R Z5330 u26 26) u90 90) u93 93),Z1827,Z1827⟩,⟨Z2740,(R Z6677 u111 111),Z2740,Z2740⟩⟩,⟨⟨Z184,Z4046,(R Z7480 u111 111),Z184⟩,⟨Z973,Z4899,Z973,Z973⟩,⟨Z2033,(R Z5427 u93 93),Z2033,Z2033⟩,⟨(R u57 Z2935 57),Z6814,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4288 u26 26) u90 90),Z7708,(R u7 Z343 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5076 u26 26) u90 90) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2246,(R Z5660 u100 100),Z2246,Z2246⟩,⟨Z3328,Z6928,Z3328,Z3328⟩⟩,⟨⟨Z551,Z4552,Z551,Z551⟩,⟨(R Z1574 u32 32),(R (R Z5228 u86 86) u93 93),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),Z5783,(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,⟨Z3583,Z7078,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3835,(R Z7284 u111 111),(R u65 Z26 65)⟩,⟨(R Z806 u78 78),(R (R Z4793 u26 26) u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1903,(R (R (R Z5360 u26 26) u90 90) u100 100),Z1903,Z1903⟩,⟨(R u62 Z2786 62),Z6732,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z261,(R Z4100 u78 78),Z7533,Z261⟩,⟨Z1009,(R (R (R Z4925 u78 78) u86 86) u100 100),Z1009,Z1009⟩,⟨Z2071,Z5471,Z2071,Z2071⟩,⟨(R u121 Z2963 121),(R Z6861 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4310 u26 26) u90 90),(R Z7788 u111 111),(R u1 Z398 1)⟩,⟨(R u96 Z1217 96),(R Z5114 u93 93),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2262,(R Z5685 u100 100),Z2262,Z2262⟩,⟨Z3385,(R Z6968 u111 111),Z3385,Z3385⟩⟩,⟨⟨Z577,(R Z4600 u107 107),Z577,Z577⟩,⟨Z1659,(R Z5262 u86 86),Z1659,Z1659⟩,⟨Z2560,(R Z5815 u107 107),Z2560,Z2560⟩,⟨Z3644,Z7124,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,Z7326,(R u1 Z42 1)⟩,⟨Z864,(R Z4838 u100 100),Z864,Z864⟩,⟨(R Z1949 u46 46),(R (R Z5379 u26 26) u90 90),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2854,Z6757,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4192 u26 26) u86 86) u90 90),(R Z7602 u111 111),(R u7 Z304 7)⟩,⟨Z1047,(R (R Z4954 u78 78) u100 100),Z1047,Z1047⟩,⟨(R u121 Z2117 121),Z5497,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3057 121),Z6886,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z453,Z4364,(R Z7827 u111 111),Z453⟩,⟨(R u28 Z1351 28),(R Z5163 u107 107),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2339,Z5714,Z2339,Z2339⟩,⟨Z3447,(R Z7024 u111 111),Z3447,Z3447⟩⟩,⟨⟨Z618,Z4662,Z618,Z618⟩,⟨Z1723,(R (R Z5283 u86 86) u107 107),Z1723,Z1723⟩,⟨(R u115 Z2644 115),Z5851,(R u115 Z2644 115),(R u115 Z2644 115)⟩,⟨Z3689,Z7176,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3992,Z7398,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z940 u51 51),Z4866,(R Z940 u51 51),(R Z940 u51 51)⟩,⟨(R u7 Z1987 7),(R (R Z5397 u26 26) u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2881,(R Z6790 u111 111),Z2881,Z2881⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4259 u26 26) u90 90) u93 93),Z7637,(R u71 Z327 71)⟩,⟨(R Z1101 u30 30),(R Z5043 u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z5557 u93 93) u107 107),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3231,Z6903,Z3231,Z3231⟩⟩,⟨⟨Z515,(R Z4492 u100 100),Z515,Z515⟩,⟨(R u28 Z1404 28),(R (R (R Z5200 u26 26) u86 86) u90 90),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2415,(R Z5753 u107 107),Z2415,Z2415⟩,⟨Z3505,(R Z7051 u52 52),Z3505,Z3505⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4735 u26 26) u78 78) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1764 u100 100),(R Z5311 u86 86),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u115 Z2665 115),Z6081,(R u115 Z2665 115),(R u115 Z2665 115)⟩,⟨Z3739,(R Z7200 u52 52),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3818,(R Z7263 u52 52),(R u1 Z13 1)⟩,⟨Z762,(R (R Z4775 u86 86) u107 107),Z762,Z762⟩,⟨Z1836,(R (R (R Z5334 u26 26) u90 90) u93 93),Z1836,Z1836⟩,⟨Z2761,(R Z6705 u111 111),Z2761,Z2761⟩⟩,⟨⟨(R Z191 u100 100),(R (R Z4055 u78 78) u86 86),Z7495,(R Z191 u100 100)⟩,⟨(R u28 Z981 28),(R (R Z4907 u78 78) u93 93),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2041,(R Z5448 u100 100),Z2041,Z2041⟩,⟨(R u57 Z2940 57),Z6823,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4297 u26 26) u90 90),Z7719,(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),(R (R Z5080 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2250,(R Z5666 u100 100),Z2250,Z2250⟩,⟨Z3352,Z6937,Z3352,Z3352⟩⟩,⟨⟨(R u28 Z556 28),Z4562,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u96 Z1584 96),(R (R Z5233 u86 86) u93 93),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u57 Z2512 57),(R Z5793 u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3591,Z7084,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,Z7293,(R u65 Z30 65)⟩,⟨(R u1 Z823 1),(R (R Z4798 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1919,(R (R (R Z5364 u26 26) u90 90) u107 107),Z1919,Z1919⟩,⟨(R u62 Z2792 62),Z6740,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z265,(R (R Z4126 u26 26) u90 90),(R Z7559 u52 52),Z265⟩,⟨(R Z1018 u92 92),(R (R Z4935 u78 78) u86 86),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R Z2078 u100 100),(R Z5478 u107 107),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6867 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4328,Z7803,(R u65 Z418 65)⟩,⟨(R u96 Z1228 96),(R Z5131 u100 100),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2287,(R Z5691 u100 100),Z2287,Z2287⟩,⟨Z3412,(R Z6979 u111 111),Z3412,Z3412⟩⟩,⟨⟨Z585,(R Z4614 u107 107),Z585,Z585⟩,⟨(R u65 Z1689 65),(R Z5267 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,Z5821,Z2585,Z2585⟩,⟨Z3651,Z7147,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,(R Z7340 u111 111),(R u65 Z63 65)⟩,⟨(R Z885 u26 26),(R Z4843 u100 100),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1957,(R (R (R Z5383 u26 26) u90 90) u107 107),Z1957,Z1957⟩,⟨(R u115 Z2858 115),(R Z6761 u111 111),(R u115 Z2858 115),(R u115 Z2858 115)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4220 u86 86) u107 107),Z7607,(R u7 Z314 7)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R (R Z4993 u78 78) u100 100) u107 107),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R Z2131 u107 107),Z5507,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3105,Z6890,Z3105,Z3105⟩⟩,⟨⟨Z481,(R Z4396 u93 93),(R Z7843 u111 111),Z481⟩,⟨Z1381,Z5174,Z1381,Z1381⟩,⟨(R (R Z2346 u110 110) u125 125),Z5726,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3458,(R Z7029 u52 52),Z3458,Z3458⟩⟩,⟨⟨Z625,Z4672,Z625,Z625⟩,⟨Z1729,(R Z5290 u86 86),Z1729,Z1729⟩,⟨(R u115 Z2648 115),Z5861,(R u115 Z2648 115),(R u115 Z2648 115)⟩,⟨Z3708,Z7182,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4008,Z7414,(R u71 (R u65 Z126 65) 71)⟩,⟨Z945,(R Z4870 u107 107),Z945,Z945⟩,⟨(R u7 Z1995 7),(R (R Z5402 u26 26) u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2903 u52 52) u64 64),Z6795,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4268 u26 26) u90 90) u100 100),Z7661,(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),(R Z5054 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5571 u93 93),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R Z3235 u64 64),Z6911,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z522,(R Z4503 u100 100),Z522,Z522⟩,⟨(R (R u28 (R Z1417 u26 26) 28) u32 32),(R (R (R Z5205 u26 26) u86 86) u90 90),(R (R u28 (R Z1417 u26 26) 28) u32 32),(R (R u28 (R Z1417 u26 26) 28) u32 32)⟩,⟨Z2454,(R Z5758 u107 107),Z2454,Z2454⟩,⟨Z3519,Z7060,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z710 7),(R Z4748 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1770,(R (R Z5316 u26 26) u90 90),Z1770,Z1770⟩,⟨(R u115 Z2697 115),Z6217,(R u115 Z2697 115),(R u115 Z2697 115)⟩,⟨Z3758,(R Z7212 u111 111),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3825,(R Z7270 u52 52),(R u1 Z17 1)⟩,⟨Z780,(R (R Z4784 u26 26) u90 90),Z780,Z780⟩,⟨Z1879,(R (R (R Z5339 u26 26) u90 90) u93 93),Z1879,Z1879⟩,⟨(R (R Z2769 u118 118) u125 125),Z6717,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4060 u26 26) u78 78) u90 90),Z7504,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z993 u52 52),(R Z4914 u78 78),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z2052,Z5457,Z2052,Z2052⟩,⟨(R u57 Z2945 57),(R Z6837 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4302 u26 26) u90 90),(R Z7728 u52 52),(R u71 Z367 71)⟩,⟨Z1195,(R (R Z5085 u26 26) u90 90),Z1195,Z1195⟩,⟨Z2254,(R (R Z5672 u100 100) u107 107),Z2254,Z2254⟩,⟨Z3359,Z6942,Z3359,Z3359⟩⟩,⟨⟨(R u28 Z562 28),Z4578,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u96 Z1589 96),(R (R Z5251 u86 86) u100 100),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u121 Z2538 121),(R Z5800 u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3596,Z7091,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,Z7300,(R u65 Z34 65)⟩,⟨(R u65 Z845 65),(R Z4804 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1923,(R (R Z5370 u26 26) u90 90),Z1923,Z1923⟩,⟨Z2833,Z6744,Z2833,Z2833⟩⟩,⟨⟨Z269,(R Z4144 u100 100),Z7572,Z269⟩,⟨Z1023,(R (R (R (R Z4943 u26 26) u78 78) u90 90) u107 107),Z1023,Z1023⟩,⟨(R Z2082 u100 100),Z5487,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z3022 57),Z6874,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4342,(R Z7810 u52 52),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),Z5141,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z5697 u100 100),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3425,(R Z6990 u52 52),Z3425,Z3425⟩⟩,⟨⟨(R Z595 u92 92),Z4624,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u65 Z1698 65),(R Z5274 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2607 u118 118) u122 122),Z5833,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3663,(R Z7155 u111 111),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3942,Z7372,(R u65 Z67 65)⟩,⟨(R (R Z911 u86 86) u90 90),(R Z4848 u100 100),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R Z1973 u118 118),(R (R (R Z5388 u26 26) u90 90) u107 107),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u115 Z2863 115),Z6773,(R u115 Z2863 115),(R u115 Z2863 115)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4242 u86 86),Z7619,(R u71 Z318 71)⟩,⟨Z1080,(R (R Z5000 u78 78) u100 100),Z1080,Z1080⟩,⟨(R Z2159 u46 46),(R Z5539 u93 93),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z6895,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4472 u100 100),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1387,Z5180,Z1387,Z1387⟩,⟨Z2404,Z5739,Z2404,Z2404⟩,⟨Z3472,Z7038,Z3472,Z3472⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4688,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1755,(R Z5299 u86 86),Z1755,Z1755⟩,⟨(R u115 Z2657 115),Z5871,(R u115 Z2657 115),(R u115 Z2657 115)⟩,⟨Z3716,Z7188,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z161,(R Z4016 u107 107),Z7438,Z161⟩,⟨(R u115 Z952 115),Z4876,(R u115 Z952 115),(R u115 Z952 115)⟩,⟨(R u71 Z2010 71),(R (R Z5407 u26 26) u90 90),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2914,Z6801,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4276 u26 26) u90 90),Z7674,(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),(R (R Z5064 u86 86) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2198,(R Z5582 u93 93),Z2198,Z2198⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z6917,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R Z541 u107 107),Z4516,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1469 u30 30),(R Z5212 u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2472,Z5768,Z2472,Z2472⟩,⟨Z3531,(R Z7066 u52 52),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z719 7),Z4757,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1790 u51 51),(R (R Z5320 u26 26) u90 90),(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨Z2705,(R Z6281 u111 111),Z2705,Z2705⟩,⟨Z3762,(R Z7225 u52 52),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,Z7278,(R u65 Z21 65)⟩,⟨(R u96 Z794 96),(R (R Z4789 u26 26) u90 90),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1897,(R (R (R Z5355 u26 26) u90 90) u100 100),Z1897,Z1897⟩,⟨(R u62 Z2777 62),Z6725,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4084 u78 78),Z7516,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1002,(R Z4920 u78 78),Z1002,Z1002⟩,⟨Z2058,Z5462,Z2058,Z2058⟩,⟨(R u121 Z2956 121),Z6857,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z386,(R (R Z4306 u26 26) u90 90),Z7782,Z386⟩,⟨Z1205,(R Z5090 u100 100),Z1205,Z1205⟩,⟨Z2258,(R (R Z5677 u100 100) u107 107),Z2258,Z2258⟩,⟨Z3376,Z6955,Z3376,Z3376⟩⟩,⟨⟨(R u28 Z566 28),(R Z4590 u107 107),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R Z5256 u86 86) u100 100),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u121 (R u115 Z2547 115) 121),(R Z5806 u107 107),(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,⟨Z3611,Z7106,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,Z7314,(R u1 Z38 1)⟩,⟨(R u65 Z853 65),Z4810,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1931,(R (R Z5374 u26 26) u90 90),Z1931,Z1931⟩,⟨(R Z2850 u51 51),Z6749,(R Z2850 u51 51),(R Z2850 u51 51)⟩⟩,⟨⟨(R Z295 u78 78),Z4178,Z7584,(R Z295 u78 78)⟩,⟨Z1038,(R (R (R Z4948 u26 26) u78 78) u90 90),Z1038,Z1038⟩,⟨(R u57 Z2091 57),Z5492,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3045 121),(R Z6879 u52 52),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z436,Z4356,Z7819,Z436⟩,⟨(R u28 Z1344 28),Z5150,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2310,(R Z5708 u107 107),Z2310,Z2310⟩,⟨Z3441,(R Z7014 u52 52),Z3441,Z3441⟩⟩,⟨⟨Z599,Z4644,Z599,Z599⟩,⟨(R u65 Z1704 65),(R (R Z5278 u86 86) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2612 u118 118) u122 122),Z5840,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3672,(R Z7168 u52 52),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3982 u86 86),(R Z7385 u111 111),(R u65 Z71 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z4856,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1977,(R (R Z5393 u26 26) u90 90),Z1977,Z1977⟩,⟨(R u115 Z2868 115),Z6785,(R u115 Z2868 115),(R u115 Z2868 115)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4254 u26 26) u90 90),(R Z7624 u111 111),(R u71 Z322 71)⟩,⟨Z1088,(R Z5019 u78 78),Z1088,Z1088⟩,⟨Z2164,(R Z5549 u93 93),Z2164,Z2164⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6899 u52 52),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z496,(R (R Z4480 u100 100) u107 107),Z496,Z496⟩,⟨(R Z1391 u92 92),(R (R (R (R Z5196 u26 26) u86 86) u90 90) u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2408,Z5747,Z2408,Z2408⟩,⟨Z3498,Z7047,Z3498,Z3498⟩⟩,⟨⟨Z657,Z4724,Z657,Z657⟩,⟨(R Z1759 u100 100),(R Z5307 u86 86),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u115 Z2661 115),Z6029,(R u115 Z2661 115),(R u115 Z2661 115)⟩,⟨Z3733,Z7195,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z165,Z4024,Z7474,Z165⟩,⟨Z964,Z4886,Z964,Z964⟩,⟨(R u71 Z2022 71),(R (R Z5415 u26 26) u90 90),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2927 u118 118),Z6810,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4282 u26 26) u90 90),Z7699,(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),(R Z5070 u86 86),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2242,(R Z5653 u100 100),Z2242,Z2242⟩,⟨Z3319,Z6923,Z3319,Z3319⟩⟩,⟨⟨Z546,Z4532,Z546,Z546⟩,⟨Z1553,(R Z5216 u86 86),Z1553,Z1553⟩,⟨(R (R Z2480 u46 46) u64 64),Z5773,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3547,Z7074,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z725 7),Z4762,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1820,(R (R Z5325 u26 26) u90 90),Z1820,Z1820⟩,⟨Z2719,Z6429,Z2719,Z2719⟩,⟨Z3778,Z7234,Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3803,(R Z7246 u52 52),(R u1 Z6 1)⟩,⟨(R u71 Z745 71),(R (R (R Z4768 u26 26) u86 86) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1829,(R (R (R (R Z5331 u26 26) u90 90) u93 93) u107 107),Z1829,Z1829⟩,⟨Z2741,(R Z6683 u52 52),Z2741,Z2741⟩⟩,⟨⟨Z188,Z4048,(R Z7483 u111 111),Z188⟩,⟨(R u28 Z975 28),Z4903,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2035,(R Z5444 u100 100),Z2035,Z2035⟩,⟨(R u57 Z2936 57),(R Z6815 u111 111),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4290 u26 26) u90 90),Z7712,(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),(R (R Z5077 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2247,(R Z5661 u100 100),Z2247,Z2247⟩,⟨Z3335,(R Z6929 u111 111),Z3335,Z3335⟩⟩,⟨⟨(R u28 Z552 28),(R Z4555 u107 107),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1577 u32 32),(R (R Z5229 u86 86) u93 93),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R (R Z2505 u111 111) u128 128),Z5784,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3585,(R Z7079 u111 111),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3854,(R Z7285 u52 52),(R u65 Z27 65)⟩,⟨Z811,(R (R Z4795 u26 26) u90 90),Z811,Z811⟩,⟨Z1905,(R (R (R Z5361 u26 26) u90 90) u100 100),Z1905,Z1905⟩,⟨(R u62 Z2787 62),Z6733,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z262,(R Z4108 u78 78),(R Z7537 u52 52),Z262⟩,⟨Z1012,(R (R (R Z4928 u78 78) u86 86) u107 107),Z1012,Z1012⟩,⟨Z2072,Z5472,Z2072,Z2072⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6864,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4311 u26 26) u90 90),Z7798,(R u1 Z401 1)⟩,⟨(R u96 Z1225 96),(R Z5127 u100 100),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z2280,(R Z5686 u100 100),Z2280,Z2280⟩,⟨Z3386,(R Z6969 u52 52),Z3386,Z3386⟩⟩,⟨⟨Z579,(R Z4608 u107 107),Z579,Z579⟩,⟨(R u1 Z1663 1),(R Z5264 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2566,(R Z5816 u107 107),Z2566,Z2566⟩,⟨Z3645,Z7139,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R Z7329 u111 111),(R u1 Z43 1)⟩,⟨Z871,(R Z4839 u100 100),Z871,Z871⟩,⟨(R Z1950 u46 46),(R (R Z5380 u26 26) u90 90),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2855,Z6758,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z305 7),(R Z4196 u86 86),(R Z7603 u52 52),(R u7 Z305 7)⟩,⟨Z1049,(R Z4959 u78 78),Z1049,Z1049⟩,⟨(R u121 Z2119 121),Z5503,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u115 Z3059 115) 121),Z6887,(R u121 (R u115 Z3059 115) 121),(R u121 (R u115 Z3059 115) 121)⟩⟩,⟨⟨(R Z461 u26 26),Z4368,(R Z7828 u52 52),(R Z461 u26 26)⟩,⟨Z1358,(R Z5164 u107 107),Z1358,Z1358⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z5715,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3451,(R Z7025 u52 52),Z3451,Z3451⟩⟩,⟨⟨Z620,Z4663,Z620,Z620⟩,⟨Z1724,(R (R Z5284 u86 86) u107 107),Z1724,Z1724⟩,⟨(R u115 Z2645 115),Z5852,(R u115 Z2645 115),(R u115 Z2645 115)⟩,⟨Z3691,Z7177,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3996 u93 93),Z7400,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z941 u51 51),Z4867,(R Z941 u51 51),(R Z941 u51 51)⟩,⟨(R u7 Z1990 7),(R (R Z5399 u26 26) u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2888,(R Z6791 u52 52),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4260 u26 26) u90 90) u93 93),Z7639,(R u71 Z328 71)⟩,⟨(R Z1102 u30 30),(R Z5044 u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5564 u93 93),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R Z3232 u64 64),Z6905,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z517,(R Z4500 u100 100),Z517,Z517⟩,⟨(R u28 Z1414 28),(R (R (R Z5201 u26 26) u86 86) u90 90),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2425,(R Z5754 u107 107),Z2425,Z2425⟩,⟨Z3506,Z7054,Z3506,Z3506⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4739 u78 78) u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1765,(R Z5312 u86 86),Z1765,Z1765⟩,⟨(R u115 Z2693 115),Z6083,(R u115 Z2693 115),(R u115 Z2693 115)⟩,⟨Z3741,Z7203,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3822,Z7265,(R u1 Z14 1)⟩,⟨Z771,(R Z4777 u86 86),Z771,Z771⟩,⟨(R Z1842 u52 52),(R (R (R Z5336 u26 26) u90 90) u93 93),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2764,Z6713,Z2764,Z2764⟩⟩,⟨⟨(R Z192 u100 100),(R (R Z4056 u78 78) u86 86),Z7496,(R Z192 u100 100)⟩,⟨Z982,(R (R Z4909 u78 78) u100 100),Z982,Z982⟩,⟨Z2042,(R Z5451 u100 100),Z2042,Z2042⟩,⟨(R u57 Z2941 57),Z6833,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4298 u26 26) u90 90),(R Z7720 u111 111),(R u71 Z364 71)⟩,⟨(R u71 Z1174 71),(R (R Z5081 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2251,(R Z5668 u100 100),Z2251,Z2251⟩,⟨Z3353,Z6938,Z3353,Z3353⟩⟩,⟨⟨Z557,Z4564,Z557,Z557⟩,⟨(R u96 Z1585 96),(R (R Z5247 u86 86) u100 100),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u57 Z2515 57),(R Z5794 u107 107),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3593,Z7088,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,Z7294,(R u65 Z31 65)⟩,⟨(R u1 Z830 1),(R Z4801 u100 100),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1920,(R (R Z5366 u26 26) u90 90),Z1920,Z1920⟩,⟨Z2825,Z6741,Z2825,Z2825⟩⟩,⟨⟨Z266,(R (R Z4127 u26 26) u90 90),(R Z7562 u52 52),Z266⟩,⟨(R Z1020 u92 92),(R (R (R Z4937 u26 26) u78 78) u90 90),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R Z2079 u100 100),(R Z5479 u107 107),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3018,Z6869,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z421 65),Z4332,Z7804,(R u65 Z421 65)⟩,⟨(R Z1231 u86 86),(R Z5132 u100 100),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5692 u100 100),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3413,(R Z6980 u52 52),Z3413,Z3413⟩⟩,⟨⟨Z587,(R Z4616 u107 107),Z587,Z587⟩,⟨(R u65 Z1692 65),(R (R Z5268 u86 86) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2586 u52 52),Z5824,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3653,Z7148,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3884,Z7347,(R u65 Z64 65)⟩,⟨(R Z888 u26 26),(R Z4845 u100 100),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1963,(R (R (R Z5384 u26 26) u90 90) u107 107),Z1963,Z1963⟩,⟨Z2859,(R Z6762 u52 52),Z2859,Z2859⟩⟩,⟨⟨(R u7 Z315 7),(R Z4224 u86 86),Z7612,(R u7 Z315 7)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z4995 u78 78) u100 100),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2136,Z5508,Z2136,Z2136⟩,⟨(R (R Z3118 u122 122) u128 128),Z6892,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4400 u93 93),(R Z7844 u52 52),(R (R Z487 u78 78) u90 90)⟩,⟨Z1384,Z5175,Z1384,Z1384⟩,⟨(R (R Z2347 u111 111) u125 125),Z5729,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3469,(R Z7031 u111 111),Z3469,Z3469⟩⟩,⟨⟨Z638,Z4680,Z638,Z638⟩,⟨Z1743,(R Z5292 u86 86),Z1743,Z1743⟩,⟨(R u115 Z2649 115),Z5862,(R u115 Z2649 115),(R u115 Z2649 115)⟩,⟨Z3710,Z7183,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4010,Z7417,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u115 Z947 115),(R Z4873 u107 107),(R u115 Z947 115),(R u115 Z947 115)⟩,⟨(R u7 Z1996 7),(R (R Z5404 u26 26) u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2904 u52 52) u64 64),Z6798,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4271 u26 26) u90 90),Z7662,(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R Z5055 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2193,(R Z5573 u93 93),Z2193,Z2193⟩,⟨Z3255,Z6912,Z3255,Z3255⟩⟩,⟨⟨Z525,(R Z4504 u100 100),Z525,Z525⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R (R Z5206 u26 26) u86 86) u90 90),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2459,(R Z5759 u107 107),Z2459,Z2459⟩,⟨Z3521,Z7061,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4752 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1776,(R (R Z5317 u26 26) u90 90),Z1776,Z1776⟩,⟨(R u115 Z2699 115),Z6245,(R u115 Z2699 115),(R u115 Z2699 115)⟩,⟨Z3759,(R Z7213 u52 52),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,Z7272,(R u1 Z18 1)⟩,⟨(R Z783 u32 32),(R (R (R Z4785 u26 26) u90 90) u93 93),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1893,(R (R (R Z5352 u26 26) u90 90) u100 100),Z1893,Z1893⟩,⟨(R (R Z2770 u118 118) u125 125),Z6719,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4064 u78 78),Z7506,(R u7 (R u1 Z206 1) 7)⟩,⟨Z997,(R Z4915 u78 78),Z997,Z997⟩,⟨Z2053,Z5458,Z2053,Z2053⟩,⟨(R u57 Z2947 57),Z6850,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4303 u26 26) u90 90),(R (R Z7730 u52 52) u111 111),(R u71 Z368 71)⟩,⟨Z1198,(R (R Z5086 u26 26) u90 90),Z1198,Z1198⟩,⟨Z2255,(R (R Z5673 u100 100) u107 107),Z2255,Z2255⟩,⟨Z3372,Z6947,Z3372,Z3372⟩⟩,⟨⟨(R u28 Z563 28),Z4581,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1598,(R (R Z5252 u86 86) u100 100),Z1598,Z1598⟩,⟨(R u121 Z2541 121),(R Z5801 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3608,(R Z7092 u111 111),Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z35,Z3868,Z7301,Z35⟩,⟨(R u65 Z847 65),Z4806,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1924,(R (R Z5371 u26 26) u90 90),Z1924,Z1924⟩,⟨Z2834,(R Z6745 u111 111),Z2834,Z2834⟩⟩,⟨⟨Z270,Z4148,(R Z7575 u111 111),Z270⟩,⟨Z1025,(R (R (R Z4944 u26 26) u78 78) u90 90),Z1025,Z1025⟩,⟨Z2083,Z5488,Z2083,Z2083⟩,⟨(R u57 Z3030 57),(R Z6875 u111 111),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4344,(R Z7812 u111 111),(R u65 Z428 65)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5142,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z5702 u100 100),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3427,Z7003,Z3427,Z3427⟩⟩,⟨⟨(R Z596 u92 92),Z4628,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u65 Z1700 65),(R Z5275 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2608 u118 118) u122 122),Z5835,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3666,Z7158,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3975 u78 78),Z7377,(R u65 Z68 65)⟩,⟨(R (R Z912 u86 86) u90 90),(R Z4850 u107 107),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R (R Z5389 u26 26) u90 90) u107 107),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u115 Z2864 115),(R Z6777 u52 52),(R u115 Z2864 115),(R u115 Z2864 115)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4244 u86 86),(R Z7620 u111 111),(R u71 Z319 71)⟩,⟨Z1082,(R Z5006 u78 78),Z1082,Z1082⟩,⟨Z2160,(R Z5540 u93 93),Z2160,Z2160⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6896,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4474 u100 100),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1388 u92 92),Z5182,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2405,Z5740,Z2405,Z2405⟩,⟨Z3473,Z7041,Z3473,Z3473⟩⟩,⟨⟨(R Z651 u93 93),Z4712,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1756,(R Z5300 u86 86),Z1756,Z1756⟩,⟨(R u115 Z2658 115),Z5872,(R u115 Z2658 115),(R u115 Z2658 115)⟩,⟨Z3718,Z7190,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z162,Z4019,Z7455,Z162⟩,⟨(R u115 Z956 115),Z4877,(R u115 Z956 115),(R u115 Z956 115)⟩,⟨(R u71 Z2013 71),(R (R Z5412 u26 26) u90 90),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2923,(R Z6803 u111 111),Z2923,Z2923⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4278 u26 26) u90 90) u107 107),(R Z7675 u111 111),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),(R Z5066 u86 86),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2207,(R Z5584 u93 93),Z2207,Z2207⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z6918,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R Z543 u107 107),(R Z4520 u107 107),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R Z1470 u30 30),(R (R Z5213 u86 86) u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5770,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3534,Z7068,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z720 7),(R Z4759 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1791 u51 51),(R (R Z5321 u26 26) u90 90),(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨Z2707,(R Z6395 u52 52),Z2707,Z2707⟩,⟨Z3763,Z7227,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,Z7279,(R u65 Z22 65)⟩,⟨(R u96 Z801 96),(R (R (R Z4790 u26 26) u90 90) u107 107),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1899,(R (R (R Z5356 u26 26) u90 90) u100 100),Z1899,Z1899⟩,⟨(R u62 Z2780 62),Z6726,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4088 u78 78) u107 107),Z7518,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1003,(R (R (R (R Z4921 u26 26) u78 78) u86 86) u90 90),Z1003,Z1003⟩,⟨Z2059,Z5463,Z2059,Z2059⟩,⟨(R u121 Z2957 121),Z6858,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z387,(R (R Z4307 u26 26) u90 90),Z7783,Z387⟩,⟨(R Z1207 u32 32),(R Z5108 u93 93),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2259,(R (R Z5678 u100 100) u107 107),Z2259,Z2259⟩,⟨Z3378,(R Z6957 u52 52),Z3378,Z3378⟩⟩,⟨⟨Z573,(R Z4592 u107 107),Z573,Z573⟩,⟨(R u96 Z1640 96),(R (R Z5257 u86 86) u100 100),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u121 (R u115 Z2548 115) 121),(R Z5811 u107 107),(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,⟨Z3613,Z7112,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R Z7317 u111 111),(R u1 Z39 1)⟩,⟨(R u65 Z854 65),Z4811,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1937,(R (R Z5375 u26 26) u90 90),Z1937,Z1937⟩,⟨(R Z2851 u51 51),Z6750,(R Z2851 u51 51),(R Z2851 u51 51)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4179,(R Z7585 u111 111),(R (R Z297 u78 78) u86 86)⟩,⟨Z1041,(R (R (R Z4949 u26 26) u78 78) u90 90),Z1041,Z1041⟩,⟨(R u57 Z2093 57),Z5493,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 (R u115 Z3046 115) 121),(R (R Z6881 u52 52) u111 111),(R u121 (R u115 Z3046 115) 121),(R u121 (R u115 Z3046 115) 121)⟩⟩,⟨⟨Z440,Z4358,Z7823,Z440⟩,⟨(R u28 Z1346 28),Z5155,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2316 u46 46),Z5710,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3443,Z7016,Z3443,Z3443⟩⟩,⟨⟨Z605,Z4646,Z605,Z605⟩,⟨Z1712,(R (R Z5279 u86 86) u107 107),Z1712,Z1712⟩,⟨(R u115 Z2640 115),Z5841,(R u115 Z2640 115),(R u115 Z2640 115)⟩,⟨Z3675,Z7173,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z87,(R Z3984 u86 86),(R Z7386 u52 52),Z87⟩,⟨(R (R Z916 u86 86) u90 90),(R Z4859 u107 107),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u7 Z1981 7),(R (R Z5394 u26 26) u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u115 Z2869 115),Z6786,(R u115 Z2869 115),(R u115 Z2869 115)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4255 u26 26) u90 90),(R Z7625 u52 52),(R u71 Z324 71)⟩,⟨Z1092,(R (R Z5027 u78 78) u107 107),Z1092,Z1092⟩,⟨Z2166,(R Z5550 u93 93),Z2166,Z2166⟩,⟨(R u62 Z3188 62),Z6900,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z499,(R Z4484 u100 100),Z499,Z499⟩,⟨(R Z1392 u92 92),(R (R (R Z5197 u26 26) u86 86) u90 90),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2409,Z5748,Z2409,Z2409⟩,⟨Z3500,Z7048,Z3500,Z3500⟩⟩,⟨⟨Z663,Z4727,Z663,Z663⟩,⟨(R Z1760 u100 100),(R Z5308 u86 86),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u115 Z2662 115),Z6031,(R u115 Z2662 115),(R u115 Z2662 115)⟩,⟨Z3735,Z7196,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z166,Z4036,Z7475,Z166⟩,⟨Z970,Z4887,Z970,Z970⟩,⟨Z2030,(R (R Z5416 u26 26) u90 90),Z2030,Z2030⟩,⟨(R (R Z2928 u118 118) u128 128),Z6811,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4283 u26 26) u90 90),(R Z7703 u52 52),(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),(R Z5071 u86 86),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2243,(R (R Z5654 u100 100) u107 107),Z2243,Z2243⟩,⟨Z3322,Z6924,Z3322,Z3322⟩⟩,⟨⟨Z547,Z4540,Z547,Z547⟩,⟨Z1566,(R Z5218 u86 86),Z1566,Z1566⟩,⟨Z2498,Z5776,Z2498,Z2498⟩,⟨Z3550,Z7075,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z733 71),Z4764,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1822,(R (R Z5326 u26 26) u90 90),Z1822,Z1822⟩,⟨Z2723,Z6469,Z2723,Z2723⟩,⟨Z3780,(R Z7235 u111 111),Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3805,Z7259,(R u1 Z7 1)⟩,⟨(R u71 Z748 71),(R Z4769 u86 86),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1831,(R (R (R Z5332 u26 26) u90 90) u93 93),Z1831,Z1831⟩,⟨Z2744,(R Z6691 u111 111),Z2744,Z2744⟩⟩,⟨⟨(R Z189 u100 100),(R Z4052 u78 78),Z7490,(R Z189 u100 100)⟩,⟨Z976,(R (R (R Z4905 u26 26) u78 78) u90 90),Z976,Z976⟩,⟨Z2036,(R (R Z5445 u100 100) u107 107),Z2036,Z2036⟩,⟨(R u57 Z2938 57),(R Z6816 u52 52),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4291 u26 26) u90 90),Z7714,(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),(R (R Z5078 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2248,(R (R Z5663 u100 100) u107 107),Z2248,Z2248⟩,⟨Z3337,Z6932,Z3337,Z3337⟩⟩,⟨⟨(R u28 Z554 28),(R Z4556 u107 107),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1578 u32 32),(R (R Z5231 u86 86) u93 93),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R Z2506 u110 110) u128 128),Z5786,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3586,(R Z7080 u52 52),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3858,(R Z7287 u111 111),(R u65 Z28 65)⟩,⟨(R u1 Z814 1),(R (R Z4796 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1911,(R (R (R Z5362 u26 26) u90 90) u100 100),Z1911,Z1911⟩,⟨(R u62 Z2789 62),Z6734,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z263,(R Z4116 u78 78),Z7552,Z263⟩,⟨Z1015,(R (R Z4930 u78 78) u86 86),Z1015,Z1015⟩,⟨Z2076,(R Z5474 u107 107),Z2076,Z2076⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6865,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4312 u26 26) u90 90),Z7799,(R u1 Z405 1)⟩,⟨(R u96 Z1226 96),(R Z5128 u100 100),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2281,(R Z5687 u100 100),Z2281,Z2281⟩,⟨Z3388,Z6976,Z3388,Z3388⟩⟩,⟨⟨Z581,(R Z4610 u107 107),Z581,Z581⟩,⟨(R u1 Z1666 1),(R Z5265 u86 86),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2581 u52 52),Z5817,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3647,Z7145,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,Z7334,(R u1 Z44 1)⟩,⟨Z877,(R (R Z4840 u100 100) u107 107),Z877,Z877⟩,⟨Z1951,(R (R Z5381 u26 26) u90 90),Z1951,Z1951⟩,⟨(R u115 Z2856 115),Z6759,(R u115 Z2856 115),(R u115 Z2856 115)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4208 u86 86) u100 100),Z7605,(R u7 Z306 7)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z4965 u78 78),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u121 Z2126 121),Z5504,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3071,Z6888,Z3071,Z3071⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4376 u93 93) u100 100),(R (R Z7830 u52 52) u111 111),(R Z464 u26 26)⟩,⟨Z1378,Z5165,Z1378,Z1378⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),(R Z5723 u107 107),(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3454,Z7027,Z3454,Z3454⟩⟩,⟨⟨Z621,Z4668,Z621,Z621⟩,⟨Z1726,(R Z5285 u86 86),Z1726,Z1726⟩,⟨(R u115 Z2646 115),Z5858,(R u115 Z2646 115),(R u115 Z2646 115)⟩,⟨Z3696,Z7179,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4002 u100 100),Z7405,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z942 u51 51),(R Z4868 u107 107),(R Z942 u51 51),(R Z942 u51 51)⟩,⟨(R u7 Z1992 7),(R (R Z5400 u26 26) u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2899 u52 52) u64 64),Z6793,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4266 u26 26) u90 90) u100 100),(R Z7641 u52 52),(R u71 Z329 71)⟩,⟨Z1129,(R Z5046 u78 78),Z1129,Z1129⟩,⟨(R Z2186 u122 122),(R Z5565 u93 93),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z3233 u64 64),Z6906,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z518,(R Z4501 u100 100),Z518,Z518⟩,⟨(R (R u28 (R Z1415 u26 26) 28) u32 32),(R (R (R Z5202 u26 26) u86 86) u90 90),(R (R u28 (R Z1415 u26 26) 28) u32 32),(R (R u28 (R Z1415 u26 26) 28) u32 32)⟩,⟨Z2426,(R Z5755 u107 107),Z2426,Z2426⟩,⟨Z3509,Z7055,Z3509,Z3509⟩⟩,⟨⟨Z705,(R (R Z4742 u78 78) u107 107),Z705,Z705⟩,⟨Z1766,(R (R (R Z5313 u26 26) u90 90) u93 93),Z1766,Z1766⟩,⟨(R u115 Z2694 115),(R Z6095 u52 52),(R u115 Z2694 115),(R u115 Z2694 115)⟩,⟨Z3754,Z7204,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,Z7266,(R u1 Z15 1)⟩,⟨Z773,(R Z4778 u86 86),Z773,Z773⟩,⟨(R Z1844 u52 52),(R (R (R Z5337 u26 26) u90 90) u93 93),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6715,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z194,(R (R (R Z4058 u26 26) u78 78) u90 90),(R Z7498 u111 111),Z194⟩,⟨(R u28 Z984 28),(R Z4910 u78 78),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2044,(R Z5452 u100 100),Z2044,Z2044⟩,⟨(R u57 Z2942 57),Z6835,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4299 u26 26) u90 90),(R Z7721 u52 52),(R u71 Z365 71)⟩,⟨(R u71 Z1175 71),(R (R Z5082 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2252,(R Z5669 u100 100),Z2252,Z2252⟩,⟨Z3355,Z6939,Z3355,Z3355⟩⟩,⟨⟨(R u28 Z558 28),Z4568,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u96 Z1586 96),(R (R Z5248 u86 86) u100 100),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u57 Z2516 57),(R Z5796 u107 107),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3594,Z7089,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3862,Z7298,(R u65 Z32 65)⟩,⟨(R u65 Z840 65),Z4802,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1921,(R (R Z5367 u26 26) u90 90),Z1921,Z1921⟩,⟨Z2827,Z6742,Z2827,Z2827⟩⟩,⟨⟨Z267,(R (R Z4128 u26 26) u90 90),(R (R Z7564 u52 52) u111 111),Z267⟩,⟨(R Z1021 u92 92),(R (R (R (R Z4940 u26 26) u78 78) u90 90) u100 100),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2080,(R Z5480 u107 107),Z2080,Z2080⟩,⟨(R u57 Z3019 57),Z6870,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4336 u107 107),Z7808,(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),(R Z5134 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2290 u100 100) u107 107),(R Z5695 u100 100),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3415,Z6986,Z3415,Z3415⟩⟩,⟨⟨Z590,(R Z4618 u107 107),Z590,Z590⟩,⟨(R u65 Z1694 65),(R Z5270 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2596,Z5825,Z2596,Z2596⟩,⟨Z3656,Z7152,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,Z7364,(R u65 Z65 65)⟩,⟨Z894,(R Z4846 u100 100),Z894,Z894⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R (R Z5386 u26 26) u90 90) u107 107),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2860,Z6764,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z316 7),(R Z4228 u86 86),Z7613,(R u7 Z316 7)⟩,⟨Z1077,(R (R Z4996 u78 78) u100 100),Z1077,Z1077⟩,⟨Z2145,(R Z5536 u93 93),Z2145,Z2145⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z6893,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4408 u93 93),(R (R Z7849 u52 52) u111 111),(R Z488 u78 78)⟩,⟨Z1385,Z5176,Z1385,Z1385⟩,⟨Z2402,Z5732,Z2402,Z2402⟩,⟨Z3470,(R Z7032 u52 52),Z3470,Z3470⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4682,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1744,(R Z5295 u86 86),Z1744,Z1744⟩,⟨(R u115 Z2652 115),Z5869,(R u115 Z2652 115),(R u115 Z2652 115)⟩,⟨Z3712,(R Z7185 u111 111),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z141,Z4011,(R Z7421 u52 52),Z141⟩,⟨Z948,(R Z4874 u107 107),Z948,Z948⟩,⟨(R u7 Z1997 7),(R (R Z5405 u26 26) u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2910,Z6799,Z2910,Z2910⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4274 u26 26) u90 90),Z7667,(R u71 Z333 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5057 u26 26) u86 86) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2194,(R Z5574 u93 93),Z2194,Z2194⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R Z6914 u111 111),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z531,(R Z4508 u100 100),Z531,Z531⟩,⟨(R (R u28 (R Z1420 u26 26) 28) u32 32),(R (R (R Z5207 u26 26) u86 86) u90 90),(R (R u28 (R Z1420 u26 26) 28) u32 32),(R (R u28 (R Z1420 u26 26) 28) u32 32)⟩,⟨Z2461,(R Z5760 u107 107),Z2461,Z2461⟩,⟨Z3522,Z7062,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z714 7),(R Z4754 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1787,(R (R (R Z5318 u26 26) u90 90) u107 107),Z1787,Z1787⟩,⟨(R u115 Z2701 115),Z6269,(R u115 Z2701 115),(R u115 Z2701 115)⟩,⟨Z3760,Z7221,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3827,Z7273,(R u65 Z19 65)⟩,⟨(R u96 Z790 96),(R (R (R Z4787 u26 26) u90 90) u100 100),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1894,(R (R (R Z5353 u26 26) u90 90) u100 100),Z1894,Z1894⟩,⟨(R Z2771 u125 125),Z6720,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4074 u78 78) u100 100),Z7508,(R u7 (R u1 Z207 1) 7)⟩,⟨Z999,(R Z4917 u78 78),Z999,Z999⟩,⟨Z2054,Z5460,Z2054,Z2054⟩,⟨(R u57 Z2948 57),(R Z6854 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4304 u26 26) u90 90),Z7770,(R u71 Z369 71)⟩,⟨(R Z1203 u32 32),(R (R Z5087 u26 26) u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2256,(R (R Z5674 u100 100) u107 107),Z2256,Z2256⟩,⟨Z3373,Z6951,Z3373,Z3373⟩⟩,⟨⟨Z564,Z4583,Z564,Z564⟩,⟨(R Z1605 u93 93),(R (R Z5254 u86 86) u100 100),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u121 Z2542 121),(R Z5804 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3609,Z7101,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,Z7303,(R u1 Z36 1)⟩,⟨(R u65 Z849 65),Z4807,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1925,(R (R Z5372 u26 26) u90 90),Z1925,Z1925⟩,⟨Z2839,(R Z6746 u52 52),Z2839,Z2839⟩⟩,⟨⟨Z286,Z4162,Z7581,Z286⟩,⟨Z1028,(R (R (R Z4945 u26 26) u78 78) u90 90),Z1028,Z1028⟩,⟨(R u57 Z2086 57),Z5490,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3031 57),(R Z6876 u52 52),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4347,(R Z7813 u52 52),(R u65 Z430 65)⟩,⟨Z1341,Z5144,Z1341,Z1341⟩,⟨(R Z2294 u100 100),(R Z5705 u100 100),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3428,Z7010,Z3428,Z3428⟩⟩,⟨⟨(R Z597 u92 92),Z4636,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u65 Z1701 65),(R Z5276 u86 86),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2610 u122 122),Z5836,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3670,Z7163,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3976 u78 78),Z7383,(R u65 Z69 65)⟩,⟨(R Z913 u86 86),Z4852,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5390 u26 26) u90 90),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2865,Z6779,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z320 71),(R Z4245 u86 86),(R Z7621 u52 52),(R u71 Z320 71)⟩,⟨Z1083,(R Z5010 u78 78),Z1083,Z1083⟩,⟨(R Z2161 u46 46),(R Z5541 u93 93),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6897,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4476 u100 100),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1389 u92 92),(R (R (R Z5193 u26 26) u86 86) u90 90),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2406,Z5741,Z2406,Z2406⟩,⟨Z3489,Z7045,Z3489,Z3489⟩⟩,⟨⟨Z653,Z4716,Z653,Z653⟩,⟨Z1757,(R Z5301 u86 86),Z1757,Z1757⟩,⟨(R u115 Z2659 115),Z6005,(R u115 Z2659 115),(R u115 Z2659 115)⟩,⟨Z3719,Z7193,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z163,Z4020,Z7462,Z163⟩,⟨(R u115 Z958 115),Z4881,(R u115 Z958 115),(R u115 Z958 115)⟩,⟨(R u71 Z2016 71),(R (R Z5413 u26 26) u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2925 u118 118) u128 128),(R Z6804 u52 52),(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4279 u26 26) u90 90) u107 107),(R Z7676 u52 52),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),(R Z5067 u86 86),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2210,(R Z5585 u93 93),Z2210,Z2210⟩,⟨(R (R Z3263 u111 111) u125 125),Z6919,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R Z544 u107 107),Z4524,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R Z1472 u30 30),(R Z5214 u86 86),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5771,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3545,Z7069,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z722 7),Z4760,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5323 u26 26) u90 90),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2710,Z6425,Z2710,Z2710⟩,⟨Z3775,Z7229,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3831,(R Z7281 u52 52),(R u65 Z23 65)⟩,⟨(R u96 Z803 96),(R (R Z4791 u26 26) u90 90),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1900,(R (R (R Z5357 u26 26) u90 90) u100 100),Z1900,Z1900⟩,⟨(R u62 Z2781 62),(R Z6729 u52 52),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4092 u78 78),(R Z7519 u111 111),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1006,(R (R Z4922 u78 78) u86 86),Z1006,Z1006⟩,⟨Z2064,(R Z5464 u107 107),Z2064,Z2064⟩,⟨(R u121 Z2961 121),Z6859,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4308 u26 26) u90 90),(R Z7784 u111 111),(R u1 Z389 1)⟩,⟨(R u96 Z1213 96),(R Z5111 u93 93),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2260,(R (R Z5679 u100 100) u107 107),Z2260,Z2260⟩,⟨Z3382,Z6963,Z3382,Z3382⟩⟩,⟨⟨Z574,(R Z4594 u107 107),Z574,Z574⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5258 u86 86),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u121 Z2550 121),(R Z5812 u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3620,Z7114,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3877,Z7320,(R u1 Z40 1)⟩,⟨(R u65 Z856 65),Z4812,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1945 u46 46),(R (R Z5376 u26 26) u90 90),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u115 Z2852 115),Z6752,(R u115 Z2852 115),(R u115 Z2852 115)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R (R Z4190 u26 26) u86 86) u90 90),(R Z7586 u52 52),(R (R Z298 u78 78) u86 86)⟩,⟨Z1044,(R (R (R Z4950 u26 26) u78 78) u90 90),Z1044,Z1044⟩,⟨(R u57 Z2095 57),Z5495,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3048 121),Z6884,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z441,Z4359,(R Z7824 u111 111),Z441⟩,⟨(R u28 Z1347 28),(R Z5158 u107 107),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2318 u46 46),Z5711,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3445,Z7022,Z3445,Z3445⟩⟩,⟨⟨Z609,Z4648,Z609,Z609⟩,⟨Z1715,(R (R Z5281 u86 86) u107 107),Z1715,Z1715⟩,⟨(R u115 Z2642 115),Z5842,(R u115 Z2642 115),(R u115 Z2642 115)⟩,⟨Z3677,Z7174,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3986 u26 26) u90 90),(R Z7389 u111 111),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,Z4864,Z917,Z917⟩,⟨(R u7 Z1984 7),(R (R Z5395 u26 26) u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2875,Z6787,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4256 u26 26) u90 90),(R Z7627 u111 111),(R u71 Z325 71)⟩,⟨(R Z1098 u30 30),(R Z5034 u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2171,(R (R Z5553 u93 93) u107 107),Z2171,Z2171⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6901,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z503,(R Z4486 u100 100),Z503,Z503⟩,⟨(R u28 Z1402 28),(R (R (R Z5198 u26 26) u86 86) u90 90),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2412,Z5750,Z2412,Z2412⟩,⟨Z3501,Z7049,Z3501,Z3501⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4730,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1761 u100 100),(R Z5309 u86 86),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u115 Z2663 115),Z6033,(R u115 Z2663 115),(R u115 Z2663 115)⟩,⟨Z3737,Z7197,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z179,Z4038,(R Z7476 u111 111),Z179⟩,⟨Z971,Z4888,Z971,Z971⟩,⟨Z2031,(R (R Z5417 u26 26) u90 90),Z2031,Z2031⟩,⟨(R (R Z2930 u118 118) u128 128),Z6812,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4284 u26 26) u90 90),Z7705,(R u7 Z341 7)⟩,⟨(R u71 Z1161 71),(R (R Z5073 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2244,(R Z5657 u100 100),Z2244,Z2244⟩,⟨Z3325,Z6925,Z3325,Z3325⟩⟩,⟨⟨Z548,Z4544,Z548,Z548⟩,⟨Z1568,(R Z5219 u86 86),Z1568,Z1568⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),Z5777,(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,⟨Z3581,Z7076,Z3581,Z3581⟩⟩,⟨⟨(R u71 Z736 71),Z4765,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1823,(R (R (R (R Z5328 u26 26) u90 90) u93 93) u100 100),Z1823,Z1823⟩,⟨Z2735,Z6471,Z2735,Z2735⟩,⟨Z3782,(R Z7236 u52 52),Z3782,Z3782⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34744 ok34744)
