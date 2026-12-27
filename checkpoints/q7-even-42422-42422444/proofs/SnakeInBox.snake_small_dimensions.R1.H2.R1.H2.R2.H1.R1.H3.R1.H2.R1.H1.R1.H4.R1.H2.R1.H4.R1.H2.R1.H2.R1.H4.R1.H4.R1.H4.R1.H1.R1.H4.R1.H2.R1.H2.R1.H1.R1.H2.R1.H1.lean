import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s31560 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211569) (lf 155653) (lf 155653)) (node (lf 35736342749213) (lf 8412535047308448284716) (lf 35736342749213) (lf 35736342749213)) (node (lf 855786745484361882) (lf 1103492972131467326) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12913148743045081579550) (lf 7231889378995314442276) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 112710479126669) (lf 3408231) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416589991) (lf 9150611980239078457396) (lf 12416589991) (lf 12416589991)) (node (lf 118211393151171) (lf 792708306576998408) (lf 118211393151171) (lf 118211393151171)) (node (lf 127008828350631) (lf 1071957873766629432) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 83418980732527781374738436) (lf 6442975243) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228259887) (lf 1035944469373550656) (lf 4228259887) (lf 4228259887)) (node (lf 112713499443340) (lf 8560009903114404757516) (lf 112713499443340) (lf 112713499443340)) (lf 811091)) (node (node (lf 88520954929289) (lf 9150620972045170425880) (lf 88520954929289) (lf 88520954929289)) (node (lf 1499191) (lf 1117021358502264928) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215052822) (lf 7305676347593705472022) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3187075))) (node (node (node (lf 1597603) (lf 3506491) (lf 1597603) (lf 1597603)) (node (lf 2885984291) (lf 8486457131592242069548) (lf 2885984291) (lf 2885984291)) (node (lf 12819292335) (lf 134706147213400) (lf 12819292335) (lf 12819292335)) (node (lf 6778806339) (lf 891802891542118436) (lf 6778806339) (lf 6778806339))) (node (node (lf 647215) (lf 3473779) (lf 647215) (lf 647215)) (node (lf 828759099600830600) (lf 8412634131997808754742) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5973270537) (lf 891787498916200456) (lf 5973270537) (lf 5973270537)) (node (lf 15638257893) (lf 1044943972181147718) (lf 15638257893) (lf 15638257893))) (node (node (lf 117110136283269) (lf 1117019160485757030) (lf 117110136283269) (lf 117110136283269)) (node (lf 16040452263) (lf 136347495694400) (lf 16040452263) (lf 16040452263)) (node (lf 14966972619) (lf 828739303156154380) (lf 14966972619) (lf 14966972619)) (lf 2007269)) (node (node (lf 102814874558611) (lf 8633886960198017777692) (lf 102814874558611) (lf 102814874558611)) (node (lf 135802505322663) (lf 1103492968507588616) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106603545) (lf 82469278318614) (lf 48934106603545) (lf 48934106603545)) (lf 3162383))) (node (node (node (lf 13221601413) (lf 3490125) (lf 13221601413) (lf 13221601413)) (node (lf 10773348927598900822020) (lf 819754094670823476) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13624713411) (lf 7305577260705321746440) (lf 13624713411) (lf 13624713411)) (node (lf 57731139264581) (lf 828755795830571050) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 5435957257) (lf 9060483083) (lf 5435957257) (lf 5435957257)) (node (lf 129205167038635) (lf 8486529194683838267446) (lf 129205167038635) (lf 129205167038635)) (node (lf 58829979623499) (lf 6789068428839538032652) (lf 58829979623499) (lf 58829979623499)) (lf 131407411962027)) (node (node (lf 118209782161559) (lf 7527082313574408159256) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282405043) (lf 9150639015030982262860) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 693635712381304852) (lf 14430150867) (lf 14430150867)) (lf 16577781975)) (node (node (lf 1279038238836817932) (lf 1026906483658850332) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 66524816023605) (lf 134700241453078) (lf 66524816023605) (lf 66524816023605)) (node (lf 52232909840411) (lf 891797394520850458) (lf 52232909840411) (lf 52232909840411)) (lf 3195163))) (node (node (node (lf 10268778629) (lf 3473755) (lf 10268778629) (lf 10268778629)) (node (lf 30239724199971) (lf 1116991671687970868) (lf 30239724199971) (lf 30239724199971)) (node (lf 125907840311491) (lf 7305631303900850290696) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616135) (lf 891809489148756016) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 10403094675) (lf 819754097288069172) (lf 10403094675) (lf 10403094675)) (node (lf 1351106279510409228) (lf 9150548933142830039098) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1053962173398221003) (lf 7453160222693544607756) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 1958119)) (node (node (lf 48929945346057) (lf 1026904284635594776) (lf 48929945346057) (lf 48929945346057)) (node (lf 1387137825643986964) (lf 9150566962934502342742) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531272257522401300) (lf 6789122477532624715798) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 2007229)) (node (node (lf 8117414157133615939732) (lf 1116978477548699676) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1414164371814629418) (lf 134701315194918) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 990912328639266970) (lf 8560118000500578123808) (lf 990912328639266970) (lf 990912328639266970)) (lf 3309861)))) (node (node (node (node (lf 286739) (lf 3391797) (lf 286739) (lf 286739)) (node (lf 53330676293661) (lf 918828887084367916) (lf 53330676293661) (lf 53330676293661)) (node (lf 12685058221) (lf 134703328395332) (lf 12685058221) (lf 12685058221)) (node (lf 122610177982670) (lf 7453277329477995986980) (lf 122610177982670) (lf 122610177982670))) (node (node (lf 112711552835717) (lf 3391851) (lf 112711552835717) (lf 112711552835717)) (node (lf 15637880999) (lf 837769590544482358) (lf 15637880999) (lf 15637880999)) (node (lf 1035941177349128326) (lf 828737103596027912) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805189808295) (lf 891820483728162884) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 117108257235091) (lf 136348502523968) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468971) (lf 117654187327552) (lf 7449468971) (lf 7449468971)) (node (lf 1695823) (lf 738667310608580620) (lf 1695823) (lf 1695823)) (lf 2023669)) (node (node (lf 101715631349909) (lf 774704902110019612) (lf 101715631349909) (lf 101715631349909)) (node (lf 34638307680295) (lf 1103458883646619656) (lf 34638307680295) (lf 34638307680295)) (node (lf 122609976533143) (lf 828744800714293270) (lf 122609976533143) (lf 122609976533143)) (lf 3318163))) (node (node (node (lf 2483101701) (lf 3350935) (lf 2483101701) (lf 2483101701)) (node (lf 12013838499) (lf 9150566939844758159404) (lf 12013838499) (lf 12013838499)) (node (lf 4362592313) (lf 6051162634893771505672) (lf 4362592313) (lf 4362592313)) (node (lf 7181459523) (lf 828753596807315494) (lf 7181459523) (lf 7181459523))) (node (node (lf 1695889) (lf 3375481) (lf 1695889) (lf 1695889)) (node (lf 1044936280432214152) (lf 8412670160794827784246) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 5436383241) (lf 74772696924168) (lf 5436383241) (lf 5436383241)) (node (lf 16712016101) (lf 8781695125257353756746) (lf 16712016101) (lf 16712016101))) (node (node (lf 7822230218758660702340) (lf 702645109048705048) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1369121227842879504) (lf 1053968763756265536) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16040845519) (lf 8560172032700990390284) (lf 16040845519) (lf 16040845519)) (lf 8121147495)) (node (node (lf 102265051635858) (lf 7822239228152575868956) (lf 102265051635858) (lf 102265051635858)) (node (lf 9076653869361651925142) (lf 1103509461182251016) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401625) (lf 7453205266386399789082) (lf 5973401625) (lf 5973401625)) (lf 3293455))) (node (node (node (lf 7231862348606289805445) (lf 3391829) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148121765) (lf 837768491032854580) (lf 12148121765) (lf 12148121765)) (node (lf 14161600707) (lf 6493929528659879837704) (lf 14161600707) (lf 14161600707)) (node (lf 13134550210374361710628) (lf 882798991359115306) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 9731940489) (lf 83569326358535) (lf 9731940489) (lf 9731940489)) (node (lf 837765199746654370) (lf 954865381221597242) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 99740291233317385855918090) (lf 7453151215494289850380) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 130857656139946)) (node (node (lf 7896026202252887867526) (lf 8412526029114077249560) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12550856883) (lf 9150566961834990714964) (lf 12550856883) (lf 12550856883)) (node (lf 14698602707) (lf 720657310145576980) (lf 14698602707) (lf 14698602707)) (lf 8121147449)) (node (node (lf 103914654638235) (lf 8633995046589074866204) (lf 103914654638235) (lf 103914654638235)) (node (lf 12416639157) (lf 134700912541728) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224209946) (lf 738678305724858400) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3326235))) (node (node (node (lf 221195) (lf 3277151) (lf 221195) (lf 221195)) (node (lf 88859811120685952352403462) (lf 7896161325630509187124) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907840311429) (lf 6493992579054663139336) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808365607) (lf 7305793459875714990136) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 12013723795) (lf 1116991672695062580) (lf 12013723795) (lf 12013723795)) (node (lf 95119232770189) (lf 9150611983537613340730) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921925) (lf 6789095450437302304780) (lf 44535388921925) (lf 44535388921925)) (lf 16040943847)) (node (node (lf 48930482233365) (lf 9150503878454858579992) (lf 48930482233365) (lf 48930482233365)) (node (lf 101716973740181) (lf 9150611998930776129622) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269653364884) (lf 8560009908611962896406) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16577847487)) (node (node (lf 2214846491) (lf 8634112140179386712092) (lf 2214846491) (lf 2214846491)) (node (lf 105016045559963) (lf 1103489672254357546) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832853149) (lf 7453367399271520305184) (lf 14832853149) (lf 14832853149)) (lf 3260711)))) (node (node (node (node (lf 1204357) (lf 3522869) (lf 1204357) (lf 1204357)) (node (lf 87046201075363972785569808) (lf 1026915279751872556) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1564735) (lf 134703462613062) (lf 1564735) (lf 1564735)) (node (lf 6510338081) (lf 828752497295687716) (lf 6510338081) (lf 6510338081))) (node (node (lf 918828891648401540) (lf 3539307) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 15637815461) (lf 954863182198341686) (lf 15637815461) (lf 15637815461)) (node (lf 5436399685) (lf 855758701897170952) (lf 5436399685) (lf 5436399685)) (node (lf 9076843046387410583718) (lf 1044942872669454404) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 99516339658901) (lf 1053958870097805396) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702699) (lf 1117010363385823296) (lf 11879702699) (lf 11879702699)) (node (lf 7449747535) (lf 765688908372852748) (lf 7449747535) (lf 7449747535)) (lf 2023651)) (node (node (lf 828746454143238280) (lf 774704904257503260) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 65424633159703) (lf 1103472077786349576) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917328870719638) (lf 7453367393773962166294) (lf 999917328870719638) (lf 999917328870719638)) (lf 3178761))) (node (node (node (lf 2483200005) (lf 3227975) (lf 2483200005) (lf 2483200005)) (node (lf 15235080355) (lf 9150611975841031946284) (lf 15235080355) (lf 15235080355)) (node (lf 4362543153) (lf 7305541231908302716936) (lf 4362543153) (lf 4362543153)) (node (lf 15369789603) (lf 7453376409769309945894) (lf 15369789603) (lf 15369789603))) (node (node (lf 113261375783046) (lf 3506553) (lf 113261375783046) (lf 113261375783046)) (node (lf 58827831877675) (lf 963870382258569270) (lf 58827831877675) (lf 58827831877675)) (node (lf 7047159889) (lf 1071931485487562760) (lf 7047159889) (lf 7047159889)) (lf 1925227)) (node (node (lf 47832447000599) (lf 6641602569237720039448) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879686289) (lf 9150539935839179931724) (lf 11879686289) (lf 11879686289)) (node (lf 6510223377) (lf 909804096448970764) (lf 6510223377) (lf 6510223377)) (lf 7986798647)) (node (node (lf 119859250946194) (lf 837755296893321244) (lf 119859250946194) (lf 119859250946194)) (node (lf 1515577) (lf 1103490769752735756) (lf 1515577) (lf 1515577)) (node (lf 53332287332377) (lf 8560054946807259938842) (lf 53332287332377) (lf 53332287332377)) (lf 3227925))) (node (node (node (lf 319495) (lf 3539285) (lf 319495) (lf 319495)) (node (lf 15369412773) (lf 918833285130879028) (lf 15369412773) (lf 15369412773)) (node (lf 8338874188302428700867) (lf 675614716265152520) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 125909316706469) (lf 909820589123387434) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 11879456905) (lf 1116976279532273688) (lf 11879456905) (lf 11879456905)) (node (lf 1053944579064422562) (lf 1035930175722225722) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 129206509478091) (lf 8559955859918876213260) (lf 129206509478091) (lf 129206509478091)) (lf 1648378493627318318)) (node (node (lf 18143619768341) (lf 837753097870065688) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550824083) (lf 1117009263874277460) (lf 12550824083) (lf 12550824083)) (node (lf 14698569875) (lf 7453367392674450538516) (lf 14698569875) (lf 14698569875)) (lf 66527500640313)) (node (node (lf 103914386186381) (lf 8486457122796149047324) (lf 103914386186381) (lf 103914386186381)) (node (lf 136901614297241) (lf 1103489671851704356) (lf 136901614297241) (lf 136901614297241)) (node (lf 121510733439179) (lf 7231916398394055458848) (lf 121510733439179) (lf 121510733439179)) (lf 3490077))) (node (node (node (lf 42334217805837) (lf 3514795) (lf 42334217805837) (lf 42334217805837)) (node (lf 15503581351) (lf 8412679166894570913844) (lf 15503581351) (lf 15503581351)) (node (lf 1026932878448541828) (lf 7305658325498614562824) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407277777123) (lf 891813886658396216) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 7748434236364146507923) (lf 1116992772206690358) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 846773498580123812) (lf 112156629106752) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1495239061920104516) (lf 8559982881516640485388) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1949928)) (node (node (lf 31338296188937) (lf 963853889584152600) (lf 31338296188937) (lf 31338296188937)) (node (lf 103916265447573) (lf 1117012562409160794) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 6789140491931134230550) (lf 1761367) (lf 1761367)) (lf 16510730430)) (node (node (lf 2080595991) (lf 7822230229749414133804) (lf 2080595991) (lf 2080595991)) (node (lf 105015911276715) (lf 1103492971191943216) (lf 105015911276715) (lf 105015911276715)) (node (lf 995415378645057692) (lf 891800693055733792) (lf 995415378645057692) (lf 995415378645057692)) (lf 3195179)))) (node (node (node (node (lf 1335431) (lf 3359035) (lf 1335431) (lf 1335431)) (node (lf 10805805200) (lf 918828888426643500) (lf 10805805200) (lf 10805805200)) (node (lf 11732417495893667069982) (lf 16442392656) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 12986944728738332016672) (lf 882795692287361060) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 385041) (lf 3482023) (lf 385041) (lf 385041)) (node (lf 12416589961) (lf 1026920777310011446) (lf 12416589961) (lf 12416589961)) (node (lf 5973352519) (lf 882780299661443080) (lf 5973352519) (lf 5973352519)) (node (lf 66527500755045) (lf 8781560015069509140550) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 117110136316053) (lf 1117010364392734806) (lf 117110136316053) (lf 117110136316053)) (node (lf 11745452199) (lf 1117012562409111616) (lf 11745452199) (lf 11745452199)) (node (lf 6375989319) (lf 7231952416195958210572) (lf 6375989319) (lf 6375989319)) (lf 1859763)) (node (node (lf 50031738724379) (lf 6715425576528734748700) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015777091735) (lf 1103483072902791176) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798001593970114710) (lf 891795194960723990) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293449))) (node (node (node (lf 11074084997) (lf 3342667) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 7527091336166825705524) (lf 1351717) (lf 1351717)) (node (lf 5033730115) (lf 5534689829625983565832) (lf 5033730115) (lf 5033730115)) (node (lf 15772442819) (lf 8781559997477323096102) (lf 15772442819) (lf 15772442819))) (node (node (lf 3288473613) (lf 3416479) (lf 3288473613) (lf 3288473613)) (node (lf 102816082665643) (lf 9150566945342316298294) (lf 102816082665643) (lf 102816082665643)) (node (lf 12101532535098593296452) (lf 6051198665889813790732) (lf 12101532535098593296452) (lf 12101532535098593296452)) (lf 1630363545428901930)) (node (node (lf 84023517546408279848181766) (lf 9150359763266782461976) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1466419) (lf 1117004865827766348) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 6789077440436839301140) (lf 6107603027) (lf 6107603027)) (lf 16712130743)) (node (node (lf 15944730714125) (lf 954848888547180572) (lf 15944730714125) (lf 15944730714125)) (node (lf 35737953558553) (lf 1103490770289606676) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120967257) (lf 7453340374375221149722) (lf 8120967257) (lf 8120967257)) (lf 3277079))) (node (node (node (lf 1368199) (lf 3490135) (lf 1368199) (lf 1368199)) (node (lf 125905692565637) (lf 98962489475124) (lf 125905692565637) (lf 125905692565637)) (node (lf 6778626117) (lf 7305604282303086018568) (lf 6778626117) (lf 6778626117)) (node (lf 1099004218327990436) (lf 855780692129726512) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1543675923) (lf 963856091224653852) (lf 1543675923) (lf 1543675923)) (node (lf 24741897609229) (lf 954865382027067450) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314800843) (lf 6272568601973985820684) (lf 129207314800843) (lf 129207314800843)) (lf 16040943847)) (node (node (lf 18143619768329) (lf 954846689523925016) (lf 18143619768329) (lf 18143619768329)) (node (lf 29140480991253) (lf 8634112170965712289876) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972254741) (lf 81369766690836) (lf 48933972254741) (lf 48933972254741)) (lf 136905708437688)) (node (node (lf 121506840682637) (lf 981870487116922908) (lf 121506840682637) (lf 121506840682637)) (node (lf 1116994424628740248) (lf 1103509463061299236) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 120410684874907) (lf 7231952427191074488352) (lf 120410684874907) (lf 120410684874907)) (lf 3244321))) (node (node (node (lf 81000834017453136196747268) (lf 3457381) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11879637157) (lf 1026919677798645812) (lf 11879637157) (lf 11879637157)) (node (lf 1630279) (lf 7305676339897124077576) (lf 1630279) (lf 1630279)) (node (lf 135805324288199) (lf 909828285704781880) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 46731190542357) (lf 116557292929088) (lf 46731190542357) (lf 46731190542357)) (node (lf 846773498580074636) (lf 963886874261880896) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 112713566560397) (lf 7231844329804901122060) (lf 112713566560397) (lf 112713566560397)) (lf 1900720)) (node (node (lf 84628054252200188107210772) (lf 1026904284635856920) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9002857885867424759956) (lf 1053967664244621408) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232641372183) (lf 738672808166719510) (lf 52232641372183) (lf 52232641372183)) (lf 991329)) (node (node (lf 6375596055) (lf 9150395803058917769260) (lf 6375596055) (lf 6375596055)) (node (lf 855787295844221098) (lf 1103490772705525816) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 52232909938767) (lf 1044923081460219936) (lf 52232909938767) (lf 52232909938767)) (lf 3440941))))) (node (node (node (node (node (lf 286725) (lf 3244337) (lf 286725) (lf 286725)) (node (lf 18143888220177) (lf 9150404810258172526636) (lf 18143888220177) (lf 18143888220177)) (node (lf 12685107381) (lf 134702925807678) (lf 12685107381) (lf 12685107381)) (node (lf 14967070935) (lf 7305676355290286866468) (lf 14967070935) (lf 14967070935))) (node (node (lf 112711552868493) (lf 3424615) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879637129) (lf 8634112153373526245428) (lf 11879637129) (lf 11879637129)) (node (lf 127008023044291) (lf 792708307113869320) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805726941383) (lf 891817185193279550) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 83418980840614172431630340) (lf 125353386082368) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7449485359) (lf 1053958868151468096) (lf 7449485359) (lf 7449485359)) (node (lf 120960038027404) (lf 7231862344203410636812) (lf 120960038027404) (lf 120960038027404)) (lf 811059)) (node (node (lf 101715631349911) (lf 9150638986443679940632) (lf 101715631349911) (lf 101715631349911)) (node (lf 34638441930791) (lf 9150621013826612281444) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609976631495) (lf 7305703369191469744150) (lf 122609976631495) (lf 122609976631495)) (lf 3195139))) (node (node (node (lf 873787397950718084) (lf 3522875) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2886000675) (lf 8634031084182186917932) (lf 2886000675) (lf 2886000675)) (node (lf 105015844192430) (lf 1103512766159634536) (lf 105015844192430) (lf 105015844192430)) (node (lf 6778806307) (lf 891802892078989348) (lf 6778806307) (lf 6778806307))) (node (node (lf 81605370723245044590002182) (lf 3506547) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1044936280432230564) (lf 9150503894947532996662) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 7047012361) (lf 8191246156226359771144) (lf 7047012361) (lf 7047012361)) (node (lf 15638257893) (lf 1071965570348023878) (lf 15638257893) (lf 15638257893))) (node (node (lf 6641530511650192507012) (lf 6346382606463792283672) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040583343) (lf 1035953265466703936) (lf 16040583343) (lf 16040583343)) (node (lf 16040714443) (lf 8560117989505461846028) (lf 16040714443) (lf 16040714443)) (lf 2007253)) (node (node (lf 120407060603027) (lf 9150395794262824747036) (lf 120407060603027) (lf 120407060603027)) (node (lf 135801968320663) (lf 134699301863432) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288983) (lf 1044917583902081046) (lf 6510288983) (lf 6510288983)) (lf 3211535))) (node (node (node (lf 11074183301) (lf 3260753) (lf 11074183301) (lf 11074183301)) (node (lf 11611185315) (lf 8412535051706494795828) (lf 11611185315) (lf 11611185315)) (node (lf 14161584323) (lf 666607517010395144) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 8560118005998136262698) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3288604689) (lf 83571943931928) (lf 3288604689) (lf 3288604689)) (node (lf 102816082649251) (lf 9150611981338590085174) (lf 102816082649251) (lf 102816082649251)) (node (lf 58829174300739) (lf 7010429357724455305228) (lf 58829174300739) (lf 58829174300739)) (lf 131407411765419)) (node (node (lf 118209782145171) (lf 7822230218754297856024) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550840499) (lf 963886874932985940) (lf 12550840499) (lf 12550840499)) (node (lf 14698586323) (lf 6789122476433113088020) (lf 14698586323) (lf 14698586323)) (lf 16577781943)) (node (node (lf 1279039888305586188) (lf 1035913683047809052) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 66524279119897) (lf 1103472079396962336) (lf 66524279119897) (lf 66524279119897)) (node (lf 50033349713947) (lf 8560181047596826542106) (lf 50033349713947) (lf 50033349713947)) (lf 3244315))) (node (node (node (lf 10268844169) (lf 3490139) (lf 10268844169) (lf 10268844169)) (node (lf 10846928735012479320070) (lf 918833286473154612) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125908377182403) (lf 720650712538939400) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029942616103) (lf 96762929479728) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 12013707411) (lf 98965106720820) (lf 12013707411) (lf 12013707411)) (node (lf 97318390292645) (lf 981886979791339578) (lf 97318390292645) (lf 97318390292645)) (node (lf 1053962173263995074) (lf 675616915288408076) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 16040911055)) (node (node (lf 48932092846103) (lf 1035911484024553496) (lf 48932092846103) (lf 48932092846103)) (node (lf 1387139475112755220) (lf 1035945568885276758) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 117112149942421) (lf 7231844335302459260950) (lf 117112149942421) (lf 117112149942421)) (lf 1810621)) (node (node (lf 8117414157133615939724) (lf 8486529180390187106332) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1414164371814629402) (lf 1103509463195516966) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 999919527894007962) (lf 7305766425083811184672) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162407)))) (node (node (node (node (lf 548899) (lf 3424565) (lf 548899) (lf 548899)) (node (lf 53330676293657) (lf 954857684640202796) (lf 53330676293657) (lf 53330676293657)) (node (lf 12685058205) (lf 134703328460868) (lf 12685058205) (lf 12685058205)) (node (lf 53332690018385) (lf 792723700276658212) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 112711552966797) (lf 3441003) (lf 112711552966797) (lf 112711552966797)) (node (lf 15637733513) (lf 837769592691966006) (lf 15637733513) (lf 15637733513)) (node (lf 1035945575395639430) (lf 828737104132898824) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266394310) (lf 891820484265033796) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 99516339626131) (lf 1117004866834595916) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243495) (lf 1026938369496236096) (lf 4228243495) (lf 4228243495)) (node (lf 5436465227) (lf 8560027917512914272268) (lf 5436465227) (lf 5436465227)) (lf 2007267)) (node (node (lf 6789122479188201341064) (lf 7527046286976412385308) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 30239992635415) (lf 1103463281693196296) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653068439) (lf 8560117995003019984918) (lf 135804653068439) (lf 135804653068439)) (lf 3514795))) (node (node (node (lf 1409392645) (lf 3547567) (lf 1409392645) (lf 1409392645)) (node (lf 15235063971) (lf 1053936877919010860) (lf 15235063971) (lf 15235063971)) (node (lf 35738356162593) (lf 6272523563778688778248) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023779) (lf 855775194571587622) (lf 15504023779) (lf 15504023779))) (node (node (lf 1433735) (lf 3408249) (lf 1433735) (lf 1433735)) (node (lf 1400875) (lf 8486457137089800208438) (lf 1400875) (lf 1400875)) (node (lf 7047159877) (lf 1044909887320621064) (lf 7047159877) (lf 7047159877)) (node (lf 1908965) (lf 122052099637328) (lf 1908965) (lf 1908965))) (node (node (lf 7822230220957683957892) (lf 702645111196188696) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1369129474381430800) (lf 1117019159478976576) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 6510223439) (lf 891789697402585100) (lf 6510223439) (lf 6510223439)) (lf 8121147479)) (node (node (lf 119857237680274) (lf 8412535038512355262492) (lf 119857237680274) (lf 119857237680274)) (node (lf 9076626847213796245654) (lf 1103512759717183496) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426882073) (lf 720660608680460314) (lf 66526426882073) (lf 66526426882073)) (lf 3326223))) (node (node (node (lf 1105927) (lf 3424597) (lf 1105927) (lf 1105927)) (node (lf 11611185285) (lf 837768493180338228) (lf 11611185285) (lf 11611185285)) (node (lf 15235342531) (lf 6789077433839769534472) (lf 15235342531) (lf 15235342531)) (node (lf 1603336999258325028) (lf 7453376411968333201450) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 10805715085) (lf 83571944194072) (lf 10805715085) (lf 10805715085)) (node (lf 1053937981860438178) (lf 963872580610555962) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 99740291233316286277107722) (lf 666609716033650700) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 130857655943338)) (node (node (lf 963870386017198214) (lf 9150395792063801491480) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12282388643) (lf 1026937269984690260) (lf 12282388643) (lf 12282388643)) (node (lf 14430134467) (lf 7231862348601457147924) (lf 14430134467) (lf 14430134467)) (lf 8121032793)) (node (node (lf 121506840682651) (lf 9150503880653881835548) (lf 121506840682651) (lf 121506840682651)) (node (lf 101717107974297) (lf 1103509462792863776) (lf 101717107974297) (lf 101717107974297)) (node (lf 1558295504352788506) (lf 7305658338692754096160) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3375389))) (node (node (node (lf 352267) (lf 3318163) (lf 352267) (lf 352267)) (node (lf 12282290339) (lf 954862083492184116) (lf 12282290339) (lf 12282290339)) (node (lf 125908377182341) (lf 7305649318299359805448) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808136231) (lf 7453367412465659838520) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14161207443) (lf 100064618348598) (lf 14161207443) (lf 14161207443)) (node (lf 103915460059277) (lf 8634112156672061128762) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388921869) (lf 7305604284502109274124) (lf 44535388921869) (lf 44535388921869)) (lf 16040943823)) (node (node (lf 31337759285257) (lf 7896161310237346398232) (lf 31337759285257) (lf 31337759285257)) (node (lf 103915996995749) (lf 9150621006130030886998) (lf 103915996995749) (lf 103915996995749)) (node (lf 1098995421161226388) (lf 6125057705276382412822) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16577716415)) (node (node (lf 2214846487) (lf 9150620974244193681436) (lf 2214846487) (lf 2214846487)) (node (lf 103916399648939) (lf 1103490771766001706) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832804045) (lf 882793493264105504) (lf 14832804045) (lf 14832804045)) (lf 3309863)))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 1335429) (lf 1335429)) (node (lf 88521223381137) (lf 1035922479140831276) (lf 88521223381137) (lf 88521223381137)) (node (lf 35738356244535) (lf 134703462678598) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510288977) (lf 8560118002699601379364) (lf 6510288977) (lf 6510288977))) (node (node (lf 918828892453732493) (lf 3285391) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416491657) (lf 963870381587300406) (lf 12416491657) (lf 12416491657)) (node (lf 5973270597) (lf 7305793433487435923464) (lf 5973270597) (lf 5973270597)) (node (lf 9076870068535266164902) (lf 1044942872669519940) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117108525703317) (lf 1117009264881107028) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702695) (lf 119853210615872) (lf 11879702695) (lf 11879702695)) (node (lf 5302214727) (lf 8560054939110678544396) (lf 5302214727) (lf 5302214727)) (lf 2023635)) (node (node (lf 828750302635278472) (lf 8486276978811053899804) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 93696104730989123407855638) (lf 1103473177297993736) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951382) (lf 882787995705966614) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3211529))) (node (node (node (lf 4630683653) (lf 3490121) (lf 4630683653) (lf 4630683653)) (node (lf 12013887651) (lf 9150620983040286703660) (lf 12013887651) (lf 12013887651)) (node (lf 4362543137) (lf 7453115184498247565320) (lf 4362543137) (lf 4362543137)) (node (lf 15772475619) (lf 891803991053746214) (lf 15772475619) (lf 15772475619))) (node (node (lf 1187857) (lf 3539321) (lf 1187857) (lf 1187857)) (node (lf 90067113590792198824411146) (lf 8412679167994082541622) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5973352457) (lf 5534689831825006821388) (lf 5973352457) (lf 5973352457)) (lf 61030076604459)) (node (node (lf 84022336846697872777953286) (lf 774702703086764056) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1450157) (lf 9150548943038434689100) (lf 1450157) (lf 1450157)) (node (lf 12396644407632502292496) (lf 8560199054298754662412) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 7986667575)) (node (node (lf 1286173) (lf 837755299040804892) (lf 1286173) (lf 1286173)) (node (lf 35737953558581) (lf 134699570298892) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120901717) (lf 7305703371390492999706) (lf 8120901717) (lf 8120901717)) (lf 3162391))) (node (node (node (lf 581639) (lf 3359063) (lf 581639) (lf 581639)) (node (lf 15369281669) (lf 954862082686713908) (lf 15369281669) (lf 15369281669)) (node (lf 1613893) (lf 675614716802023432) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 1044928579018358826) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11879587985) (lf 1116976278524854283) (lf 11879587985) (lf 11879587985)) (node (lf 1417261) (lf 1053944574500143162) (lf 1417261) (lf 1417261)) (node (lf 120410282221763) (lf 8781316788803793485836) (lf 120410282221763) (lf 120410282221763)) (lf 13503516619794991923246)) (node (node (lf 13745439023113) (lf 837753100017549336) (lf 13745439023113) (lf 13745439023113)) (node (lf 6863008549520194945170) (lf 8486529211176512684116) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8043744303020015894674) (lf 882786896731209748) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 13872496543862660726840)) (node (node (lf 121506572230797) (lf 8634031075386093895708) (lf 121506572230797) (lf 121506572230797)) (node (lf 12416622745) (lf 1103490771363348516) (lf 12416622745) (lf 12416622745)) (node (lf 122610245066955) (lf 7305703374689027883040) (lf 122610245066955) (lf 122610245066955)) (lf 3522845))) (node (node (node (lf 80999653353768227677749252) (lf 3375461) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15503646887) (lf 9150548929844295155764) (lf 15503646887) (lf 15503646887)) (node (lf 1026937276495052932) (lf 747672310303211528) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108608643271) (lf 891813887195267128) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1220629) (lf 954865384644313146) (lf 1220629) (lf 1220629)) (node (lf 792728653582860428) (lf 1026932871938015296) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1495237412451287052) (lf 6051252709085342334988) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 15973810352)) (node (node (lf 48930482233353) (lf 9150548914451132366872) (lf 48930482233353) (lf 48930482233353)) (node (lf 101716973625493) (lf 9150612001129799385178) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232775721031) (lf 7010501420816051503126) (lf 52232775721031) (lf 52232775721031)) (lf 16510599358)) (node (node (lf 4228112411) (lf 810742497369554988) (lf 4228112411) (lf 4228112411)) (node (lf 105015911276699) (lf 134701986218032) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826911) (lf 8560181050895361425440) (lf 1826911) (lf 1826911)) (lf 3244331)))) (node (node (node (node (lf 1597575) (lf 3391803) (lf 1597575) (lf 1597575)) (node (lf 10805772432) (lf 9150503889449974857772) (lf 10805772432) (lf 10805772432)) (node (lf 11732412989545260630046) (lf 134705744511056) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1859683) (lf 882795692824231972) (lf 1859683) (lf 1859683))) (node (node (lf 385035) (lf 3359091) (lf 385035) (lf 385035)) (node (lf 15637881009) (lf 1035927976698970166) (lf 15637881009) (lf 15637881009)) (node (lf 7047094343) (lf 8560172030501967134728) (lf 7047094343) (lf 7047094343)) (node (lf 7047274597) (lf 108857557385286) (lf 7047274597) (lf 7047274597))) (node (node (lf 99516339626117) (lf 125353386082400) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819226795) (lf 125351037239360) (lf 12819226795) (lf 12819226795)) (node (lf 7449731143) (lf 7305739392490930634764) (lf 7449731143) (lf 7449731143)) (lf 1728691)) (node (node (lf 50031738740763) (lf 810733699129049116) (lf 50031738740763) (lf 50031738740763)) (node (lf 135802505339063) (lf 1103486371437723656) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287348821) (lf 891795195497594902) (lf 53332287348821) (lf 53332287348821)) (lf 3178765))) (node (node (node (lf 13221568645) (lf 3375437) (lf 13221568645) (lf 13221568645)) (node (lf 55528894341157) (lf 7822239241346715402292) (lf 55528894341157) (lf 55528894341157)) (node (lf 5033746499) (lf 5903624711100845686792) (lf 5033746499) (lf 5033746499)) (node (lf 15772442787) (lf 91265371340838) (lf 15772442787) (lf 15772442787))) (node (node (lf 5435957261) (lf 3383707) (lf 5435957261) (lf 5435957261)) (node (lf 129204361732267) (lf 1035927976699232310) (lf 129204361732267) (lf 129204361732267)) (node (lf 12101532535097922191368) (lf 6124985642184786214924) (lf 12101532535097922191368) (lf 12101532535097922191368)) (lf 1630361895557480490)) (node (node (lf 84023517546408279781031942) (lf 6715425574329711493144) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691421747) (lf 8486529206778466173004) (lf 3691421747) (lf 3691421747)) (node (lf 5704933443) (lf 675621313871790100) (lf 5704933443) (lf 5704933443)) (lf 2023655)) (node (node (lf 18143888187405) (lf 963856087936139292) (lf 18143888187405) (lf 18143888187405)) (node (lf 66524816023607) (lf 134700107169812) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510288921) (lf 7305793443383040573466) (lf 6510288921) (lf 6510288921)) (lf 3293463))) (node (node (node (lf 1630343) (lf 3359067) (lf 1630343) (lf 1630343)) (node (lf 125906229436549) (lf 1026919677798383668) (lf 125906229436549) (lf 125906229436549)) (node (lf 6778691653) (lf 693629115311538184) (lf 6778691653) (lf 6778691653)) (node (lf 1099005867796758692) (lf 882802289357127728) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 1812111379) (lf 85770967449628) (lf 1812111379) (lf 1812111379)) (node (lf 26941055082509) (lf 9150539925943575281722) (lf 26941055082509) (lf 26941055082509)) (node (lf 129207314768067) (lf 6493929530858903093260) (lf 129207314768067) (lf 129207314768067)) (lf 1958123)) (node (node (lf 31338296188951) (lf 963853888912883736) (lf 31338296188951) (lf 31338296188951)) (node (lf 31339638464533) (lf 9150621005030519259220) (lf 31339638464533) (lf 31339638464533)) (node (lf 1531272257522516036) (lf 999880487445659668) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 1121531563521933496)) (node (node (lf 121506572181645) (lf 9150566931048665137180) (lf 121506572181645) (lf 121506572181645)) (node (lf 1531963) (lf 1103489671985922086) (lf 1531963) (lf 1531963)) (node (lf 999920078253867210) (lf 7305739403486046912544) (lf 999920078253867210) (lf 999920078253867210)) (lf 3277089))) (node (node (node (lf 95117487743109) (lf 3506533) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416508069) (lf 1053941275965521972) (lf 12416508069) (lf 12416508069)) (node (lf 6912925767) (lf 765686709349597192) (lf 6912925767) (lf 6912925767)) (node (lf 128108608413863) (lf 101160975990840) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 46732801155093) (lf 117656804573248) (lf 46732801155093) (lf 46732801155093)) (node (lf 1433647) (lf 981901273039798336) (lf 1433647) (lf 1433647)) (node (lf 121509793849485) (lf 7305631306099873546252) (lf 121509793849485) (lf 121509793849485)) (lf 974947)) (node (node (lf 88520954929301) (lf 1035911484024815640) (lf 88520954929301) (lf 88520954929301)) (node (lf 9002839869819446395028) (lf 1117018059967332448) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 7305658333195195957270) (lf 65426780905495) (lf 65426780905495)) (lf 991297)) (node (node (lf 6375858207) (lf 819749694476828716) (lf 6375858207) (lf 6375858207)) (node (lf 855787295844221082) (lf 134702523088952) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105784551419033653416149022) (lf 6789149506826970382372) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3457325))))) (node (node (node (node (node (lf 155659) (lf 3309873) (lf 155659) (lf 155659)) (node (lf 35736342732825) (lf 837764092986343468) (lf 35736342732825) (lf 35736342732825)) (node (lf 12685107373) (lf 1103490773510832196) (lf 12685107373) (lf 12685107373)) (node (lf 14967070927) (lf 7453250307880231714852) (lf 14967070927) (lf 14967070927))) (node (node (lf 95118293049477) (lf 3457383) (lf 95118293049477) (lf 95118293049477)) (node (lf 15637815463) (lf 9150620987438333214772) (lf 15637815463) (lf 15637815463)) (node (lf 127008023109831) (lf 7231952413996934955016) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805726941351) (lf 891817185730150462) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 86321931657363) (lf 128651921014848) (lf 86321931657363) (lf 86321931657363)) (node (lf 3154468903) (lf 1117009263874179136) (lf 3154468903) (lf 3154468903)) (node (lf 990904631520952460) (lf 7305649320498383061004) (lf 990904631520952460) (lf 990904631520952460)) (lf 679987)) (node (node (lf 101715094462601) (lf 6641602571436743295004) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638441930775) (lf 9150639028225121796196) (lf 34638441930775) (lf 34638441930775)) (node (lf 122609976631447) (lf 792716003695263766) (lf 122609976631447) (lf 122609976631447)) (lf 3227907))) (node (node (node (lf 872488965) (lf 3211583) (lf 872488965) (lf 872488965)) (node (lf 11208532131) (lf 9150539918246993887276) (lf 11208532131) (lf 11208532131)) (node (lf 35738356228145) (lf 5460866824533992112136) (lf 35738356228145) (lf 35738356228145)) (node (lf 7181492323) (lf 90165859713060) (lf 7181492323) (lf 7181492323))) (node (node (lf 1187975) (lf 3539315) (lf 1187975) (lf 1187975)) (node (lf 1044931881714614408) (lf 7896161326730020814902) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5973352517) (lf 8560181037701221892104) (lf 5973352517) (lf 5973352517)) (node (lf 1908967) (lf 111056580640842) (lf 1908967) (lf 1908967))) (node (node (lf 7822122132367603810436) (lf 6641530511643681980440) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450033) (lf 1053967664244621376) (lf 1450033) (lf 1450033)) (node (lf 14966972615) (lf 7305766414088694906892) (lf 14966972615) (lf 14966972615)) (lf 2007221)) (node (node (lf 120409073885339) (lf 819740898383806492) (lf 120409073885339) (lf 120409073885339)) (node (lf 7010591510958326464662) (lf 134699301928968) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769431) (lf 6789122479731647971354) (lf 66526963769431) (lf 66526963769431)) (lf 3244303))) (node (node (node (lf 13221666949) (lf 3342673) (lf 13221666949) (lf 13221666949)) (node (lf 12148056227) (lf 8486322028001467220020) (lf 12148056227) (lf 12148056227)) (node (lf 15235326147) (lf 666607517547266056) (lf 15235326147) (lf 15235326147)) (node (lf 1603338648727339076) (lf 7305793452179133595690) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 5436088337) (lf 954846692946640920) (lf 5436088337) (lf 5436088337)) (node (lf 129204361715875) (lf 9150620988537844842550) (lf 129204361715875) (lf 129204361715875)) (node (lf 99739700883462732043010058) (lf 7231790286609372577804) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 129207851638955)) (node (node (lf 819738705199775878) (lf 7896017195049270280216) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12148170915) (lf 9150548947436481200212) (lf 12148170915) (lf 12148170915)) (node (lf 14295916739) (lf 7305631310497920057364) (lf 14295916739) (lf 14295916739)) (lf 16577650871)) (node (node (lf 88521223397525) (lf 1053928081825726492) (lf 88521223397525) (lf 88521223397525)) (node (lf 66524816023577) (lf 1103490771094913056) (lf 66524816023577) (lf 66524816023577)) (node (lf 1558297154224275530) (lf 1044919782925336602) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3277083))) (node (node (node (lf 684626317392527492) (lf 3539291) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10847144907794593103878) (lf 8633995059783214399540) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377247941) (lf 720650713075810312) (lf 125908377247941) (lf 125908377247941)) (node (lf 65427989127207) (lf 1044931877553242160) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 14161191059) (lf 954862086109429812) (lf 14161191059) (lf 14161191059)) (node (lf 97318390292621) (lf 1053944574500405306) (lf 97318390292621) (lf 97318390292621)) (node (lf 1053962173398212802) (lf 675616915825278988) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 1958095)) (node (node (lf 18143619751945) (lf 1053925882802470936) (lf 18143619751945) (lf 18143619751945)) (node (lf 103916265447603) (lf 1053959967663194198) (lf 103916265447603) (lf 103916265447603)) (node (lf 121510330671253) (lf 7305631311597431685142) (lf 121510330671253) (lf 121510330671253)) (lf 16376365244)) (node (node (lf 8117414155484147122316) (lf 8634103132980131954716) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1414162721943142426) (lf 1103512761730449446) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832853205) (lf 855771896036704288) (lf 14832853205) (lf 14832853205)) (lf 3211559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473717) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87046200935750735069642768) (lf 963864884029161516) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12684992669) (lf 1103509465208782916) (lf 12684992669) (lf 12684992669)) (node (lf 53332690018337) (lf 7010591500505180471332) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 774704907479523460) (lf 3457387) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12416589989) (lf 9150422830154240180278) (lf 12416589989) (lf 12416589989)) (node (lf 1035945575865442438) (lf 8560117987306438590472) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9076870068535266394278) (lf 8560181070686570725444) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 117108525670547) (lf 981901276059746388) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468967) (lf 1035945568885194816) (lf 7449468967) (lf 7449468967)) (node (lf 5436465223) (lf 7305658327697637818380) (lf 5436465223) (lf 5436465223)) (lf 2007251)) (node (node (lf 720660063086346376) (lf 7822194192156302082076) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 34638307581975) (lf 1103464381204840456) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116066455) (lf 855766398478565398) (lf 135804116066455) (lf 135804116066455)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 3457347) (lf 2483134469) (lf 2483134469)) (node (lf 11476983971) (lf 1116987273641721900) (lf 11476983971) (lf 11476983971)) (node (lf 4362592289) (lf 6493884492663606050824) (lf 4362592289) (lf 4362592289)) (node (lf 15772459235) (lf 882796791798988838) (lf 15772459235) (lf 15772459235))) (node (node (lf 1695879) (lf 3449251) (lf 1695879) (lf 1695879)) (node (lf 58827026571307) (lf 8634031089679745056822) (lf 58827026571307) (lf 58827026571307)) (node (lf 5973254153) (lf 999873890375893000) (lf 5973254153) (lf 5973254153)) (node (lf 16712016101) (lf 127550328864848) (lf 16712016101) (lf 16712016101))) (node (node (lf 7822230220957885309060) (lf 8486204919017992585240) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702701) (lf 1117021358502264896) (lf 11879702701) (lf 11879702701)) (node (lf 6510223437) (lf 891789697939456012) (lf 6510223437) (lf 6510223437)) (lf 8121147447)) (node (node (lf 119859250954395) (lf 8633895967397272535068) (lf 119859250954395) (lf 119859250954395)) (node (lf 9076653869361651826838) (lf 1103463281961631756) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288981) (lf 7305649328194964455450) (lf 6510288981) (lf 6510288981)) (lf 3178773))) (node (node (node (lf 73735) (lf 3473749) (lf 73735) (lf 73735)) (node (lf 15369347237) (lf 8486340042399976734772) (lf 15369347237) (lf 15369347237)) (node (lf 14161633475) (lf 7231799291609604079624) (lf 14161633475) (lf 14161633475)) (node (lf 1603338648727093284) (lf 891806190077001770) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 11879456909) (lf 83569326358539) (lf 11879456909) (lf 11879456909)) (node (lf 1053944579064430763) (lf 981886979388473402) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 99740291233317385788735498) (lf 666609716570521612) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 129207784521898)) (node (node (lf 963870385950048390) (lf 819738699360550936) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12282388627) (lf 1035944469373648980) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 738671708655091732) (lf 14430134419) (lf 14430134419)) (lf 8121032761)) (node (node (lf 103914386186389) (lf 954848889352650780) (lf 103914386186389) (lf 103914386186389)) (node (lf 12416639129) (lf 1103473179177041956) (lf 12416639129) (lf 12416639129)) (node (lf 122610379350219) (lf 7305676353091263610912) (lf 122610379350219) (lf 122610379350219)) (lf 3440925))) (node (node (node (lf 614411) (lf 3342687) (lf 614411) (lf 614411)) (node (lf 15503515811) (lf 9150539922645040398388) (lf 15503515811) (lf 15503515811)) (node (lf 1026937276964839618) (lf 738665111585325064) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 108203214782563847118798918) (lf 882806687403638840) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 12013756563) (lf 954863185621057590) (lf 12013756563) (lf 12013756563)) (node (lf 97318390243469) (lf 9150620990736868098106) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 7453178237092054122508) (lf 42336231399437) (lf 42336231399437)) (lf 16040943791)) (node (node (lf 48929945329673) (lf 954846690329395224) (lf 48929945329673) (lf 48929945329673)) (node (lf 103915996995733) (lf 9150639020528540401750) (lf 103915996995733) (lf 103915996995733)) (node (lf 9003002017000365523092) (lf 6272631657866327261206) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16040845503)) (node (node (lf 4228128799) (lf 9150638988642703196188) (lf 4228128799) (lf 4228128799)) (node (lf 103916399648923) (lf 134701583564842) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832803997) (lf 882793493800976416) (lf 14832803997) (lf 14832803997)) (lf 3326247)))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 1597573) (lf 1597573)) (node (lf 88521156264080) (lf 1053936877918748716) (lf 88521156264080) (lf 88521156264080)) (node (lf 34638576148527) (lf 1103509465343000646) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332287299617) (lf 7305766427282834440228) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 918828892453707908) (lf 3309935) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15637880997) (lf 981884780365217846) (lf 15637880997) (lf 15637880997)) (node (lf 7047012421) (lf 7453367386077380771848) (lf 7047012421) (lf 7047012421)) (node (lf 9076870067985174806694) (lf 909835981749305414) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 99516071190661) (lf 981902375571374166) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819243183) (lf 1026940568519524416) (lf 12819243183) (lf 12819243183)) (node (lf 6375989323) (lf 7305703363693911605260) (lf 6375989323) (lf 6375989323)) (lf 2023603)) (node (node (lf 828750302635262088) (lf 8633850931400998748188) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 101717107957911) (lf 1103475376321282056) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108003719927611542) (lf 882787996242837526) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3227913))) (node (node (node (lf 9463472261) (lf 3162443) (lf 9463472261) (lf 9463472261)) (node (lf 15235113123) (lf 9150638997438796218412) (lf 15235113123) (lf 15235113123)) (node (lf 4362477601) (lf 630578719991365640) (lf 4362477601) (lf 4362477601)) (node (lf 15504007363) (lf 891803991590617126) (lf 15504007363) (lf 15504007363))) (node (node (lf 1140957193) (lf 3187075) (lf 1140957193) (lf 1140957193)) (node (lf 90068884478223274941366282) (lf 8486466144289054965814) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7047094281) (lf 5682263784414951669772) (lf 7047094281) (lf 7047094281)) (lf 1630363545429098570)) (node (node (lf 84023517438318590189256710) (lf 7822194189957278826520) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879686289) (lf 9150566957436944203852) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 1044912086343942156) (lf 1728595) (lf 1728595)) (lf 2040055)) (node (node (lf 18143888236565) (lf 9150422815860589019164) (lf 18143888236565) (lf 18143888236565)) (node (lf 31339772813337) (lf 134699570364428) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973385241) (lf 7305739400187512029210) (lf 5973385241) (lf 5973385241)) (lf 3211543))) (node (node (node (lf 1122439) (lf 3408215) (lf 1122439) (lf 1122439)) (node (lf 99517413499013) (lf 963869282075672628) (lf 99517413499013) (lf 99517413499013)) (node (lf 55531042021443) (lf 8191029983444245594120) (lf 55531042021443) (lf 55531042021443)) (node (lf 1099005867797004484) (lf 828759094365454384) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 792721505079361672) (lf 85770967187484) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 26941055131685) (lf 1116994970222854202) (lf 26941055131685) (lf 26941055131685)) (node (lf 129206375243971) (lf 5903633720499123699724) (lf 129206375243971) (lf 129206375243971)) (lf 1648378493358686254)) (node (node (lf 31337759301653) (lf 9150422813661565763608) (lf 31337759301653) (lf 31337759301653)) (node (lf 1482805) (lf 8634103163766457532500) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 891794095449096212) (lf 1744981) (lf 1744981)) (lf 136905708437736)) (node (node (lf 88521223348365) (lf 9150539909450900865052) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711622837) (lf 134701180911652) (lf 16711622837) (lf 16711622837)) (node (lf 122610245066907) (lf 792721501253402656) (lf 122610245066907) (lf 122610245066907)) (lf 3178785))) (node (node (node (lf 81000833945388945089052676) (lf 3391845) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 127005875298467) (lf 981883681256456244) (lf 127005875298467) (lf 127005875298467)) (node (lf 8412670172895966150788) (lf 747672310840082440) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805726957799) (lf 8560181064089500958776) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 46732801122323) (lf 963872583899070522) (lf 46732801122323) (lf 46732801122323)) (node (lf 846773498580123788) (lf 1053954470104891456) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1495239061920055308) (lf 6272613637970259607564) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1949872)) (node (node (lf 48932092911641) (lf 981868288093667352) (lf 48932092911641) (lf 48932092911641)) (node (lf 103915996881045) (lf 9150621008329054142554) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232775720983) (lf 7231862349700968775702) (lf 52232775720983) (lf 52232775720983)) (lf 15973728446)) (node (node (lf 6375596059) (lf 8486313016404165951532) (lf 6375596059) (lf 6375596059)) (node (lf 105015911211163) (lf 134701986283568) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034775) (lf 909815091565248544) (lf 53332690034775) (lf 53332690034775)) (lf 3309867)))) (node (node (node (node (lf 1335443) (lf 3440955) (lf 1335443) (lf 1335443)) (node (lf 1335331) (lf 954857685445673004) (lf 1335331) (lf 1335331)) (node (lf 12819325111) (lf 134705073340504) (lf 12819325111) (lf 12819325111)) (node (lf 6913040483) (lf 8191237164420267802660) (lf 6913040483) (lf 6913040483))) (node (node (lf 385031) (lf 3391859) (lf 385031) (lf 385031)) (node (lf 15637815433) (lf 1053942375476887606) (lf 15637815433) (lf 15637815433)) (node (lf 5436399625) (lf 7453376393276635529224) (lf 5436399625) (lf 5436399625)) (node (lf 8121032807) (lf 1044943972181082182) (lf 8121032807) (lf 8121032807))) (node (node (lf 117108525670533) (lf 126452897726560) (lf 117108525670533) (lf 117108525670533)) (node (lf 16040452267) (lf 126450683084864) (lf 16040452267) (lf 16040452267)) (node (lf 7449862223) (lf 7453313345080875483148) (lf 7449862223) (lf 7449862223)) (lf 1108019663920054450)) (node (node (lf 85231410240267290920763402) (lf 7822230220953321111580) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642841255) (lf 1103489669972656136) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973401685) (lf 8560181045397803286550) (lf 5973401685) (lf 5973401685)) (lf 3195149))) (node (node (node (lf 10000375941) (lf 3440973) (lf 10000375941) (lf 10000375941)) (node (lf 10773132750418740527108) (lf 7896026217641687826484) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 97322144410151951708749891) (lf 6789068426640514777096) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 8634112179769926238370) (lf 7305703380186586021930) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 2214731785) (lf 100064618266635) (lf 2214731785) (lf 2214731785)) (node (lf 102815948431523) (lf 1053942375477149750) (lf 102815948431523) (lf 102815948431523)) (node (lf 12101532535098593280008) (lf 6272559594774731063308) (lf 12101532535098593280008) (lf 12101532535098593280008)) (lf 13355938164155175485482)) (node (node (lf 100615582834835) (lf 6862999526919656341528) (lf 100615582834835) (lf 100615582834835)) (node (lf 3959857203) (lf 9150611993433217990732) (lf 3959857203) (lf 3959857203)) (node (lf 6107619411) (lf 6789095454835348815892) (lf 6107619411) (lf 6107619411)) (lf 2023639)) (node (node (lf 1279039888305635348) (lf 981870486714056732) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 66524279136281) (lf 134700107235348) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120901657) (lf 7453376403172240179226) (lf 8120901657) (lf 8120901657)) (lf 3522841))) (node (node (node (lf 1122313) (lf 3391835) (lf 1122313) (lf 1122313)) (node (lf 8412526040113556504708) (lf 1035926877187342388) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042086981) (lf 6789122469836043321352) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 882802289893998640) (lf 1892455) (lf 1892455))) (node (node (lf 1812127763) (lf 1053928083772227612) (lf 1812127763) (lf 1812127763)) (node (lf 1351106279510458404) (lf 963872581281824826) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 981897982156300482) (lf 7231799293808627335180) (lf 981897982156300482) (lf 981897982156300482)) (lf 16040943823)) (node (node (lf 48930482233367) (lf 981868287690801176) (lf 48930482233367) (lf 48930482233367)) (node (lf 1387139475112869924) (lf 9150639019429028773972) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1531272257522515988) (lf 1044916484390453268) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 136905574121656)) (node (node (lf 6936696433977169445004) (lf 1026906483659112476) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 34638576050203) (lf 1103490771497566246) (lf 34638576050203) (lf 34638576050203)) (node (lf 999920078253867162) (lf 7453313356075991760928) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195173))) (node (node (node (lf 112709673787525) (lf 3539301) (lf 112709673787525) (lf 112709673787525)) (node (lf 11208532105) (lf 1116991671688233012) (lf 11208532105) (lf 11208532105)) (node (lf 56630687883331) (lf 7231916385199915925512) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407143526599) (lf 1044936275599687736) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 46732801187861) (lf 6442975239) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719403) (lf 116554675683392) (lf 3288719403) (lf 3288719403)) (node (lf 121509793800333) (lf 7453205258689818394636) (lf 121509793800333) (lf 121509793800333)) (lf 974931)) (node (node (lf 84122774184073) (lf 1116976278525444120) (lf 84122774184073) (lf 84122774184073)) (node (lf 9002857884217955877012) (lf 1053968763756265568) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151174) (lf 747680007421476886) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 794689)) (node (node (lf 1318945) (lf 7822239236948668891180) (lf 1318945) (lf 1318945)) (node (lf 855787295844155546) (lf 134702523154488) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12913153249393756454942) (lf 7010510435711887654948) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3522861))))) (node (node (node (node (node (lf 286731) (lf 3375413) (lf 286731) (lf 286731)) (node (lf 53328528777241) (lf 9150422824656682041388) (lf 53328528777241) (lf 53328528777241)) (node (lf 12685107357) (lf 1103492972534120516) (lf 12685107357) (lf 12685107357)) (node (lf 14967038159) (lf 765702102512386084) (lf 14967038159) (lf 14967038159))) (node (node (lf 112710479093893) (lf 3359083) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416508041) (lf 9150639001836842729524) (lf 12416508041) (lf 12416508041)) (node (lf 963883583311200390) (lf 7305739390291907379208) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407143297191) (lf 104459510874174) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 99516071190675) (lf 136347495432199) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243499) (lf 981902372551442496) (lf 4228243499) (lf 4228243499)) (node (lf 120960037978252) (lf 7453223273088327909388) (lf 120960037978252) (lf 120960037978252)) (lf 1666396739890462770)) (node (node (lf 88520954912905) (lf 6715389547731715719196) (lf 88520954912905) (lf 88520954912905)) (node (lf 31339772698647) (lf 9150639029324633423974) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068487) (lf 7305739397988488773654) (lf 135804653068487) (lf 135804653068487)) (lf 3293443))) (node (node (node (lf 1409359877) (lf 3277119) (lf 1409359877) (lf 1409359877)) (node (lf 11476967587) (lf 9150548925446248644652) (lf 11476967587) (lf 11476967587)) (node (lf 35738356228129) (lf 5534653800828964536328) (lf 35738356228129) (lf 35738356228129)) (node (lf 6913024067) (lf 1044925280483475492) (lf 6913024067) (lf 6913024067))) (node (node (lf 1433745) (lf 3252619) (lf 1433745) (lf 1433745)) (node (lf 1044936279761125512) (lf 954863183003811894) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7047094341) (lf 909801896888844296) (lf 7047094341) (lf 7047094341)) (node (lf 16712016103) (lf 1044946171204403274) (lf 16712016103) (lf 16712016103))) (node (node (lf 7822230220957885309074) (lf 6715317487938654404632) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11215908654132681342992) (lf 1117018059967332416) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040714439) (lf 882782498684698636) (lf 16040714439) (lf 16040714439)) (lf 2023543)) (node (node (lf 120409073868947) (lf 7527091322972686172188) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076653869361651925158) (lf 1103503963624030216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901719) (lf 7305631313796454940698) (lf 8120901719) (lf 8120901719)) (lf 3260687))) (node (node (node (lf 13221798021) (lf 3375445) (lf 13221798021) (lf 13221798021)) (node (lf 15369281699) (lf 9150404814656219037748) (lf 15369281699) (lf 15369281699)) (node (lf 13624729795) (lf 5903633718300100444168) (lf 13624729795) (lf 13624729795)) (node (lf 1603338648727339044) (lf 7453367404769078444074) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 5436219409) (lf 963853892201398296) (lf 5436219409) (lf 5436219409)) (node (lf 129205167022243) (lf 9150639002936354357302) (lf 129205167022243) (lf 129205167022243)) (node (lf 99740291179273090748661770) (lf 7305577262904345001996) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 130857656139978)) (node (node (lf 963853893275631750) (lf 810731502253277208) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12148170899) (lf 981901273442500692) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 7453205263087864905748) (lf 14295916691) (lf 14295916691)) (lf 2039929)) (node (node (lf 88521223397517) (lf 1116978477548437532) (lf 88521223397517) (lf 88521223397517)) (node (lf 11511308769138242404376) (lf 134700912476192) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1558297154224275482) (lf 7305649331493499338784) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3293467))) (node (node (node (lf 106507) (lf 3162463) (lf 106507) (lf 106507)) (node (lf 10847144912193109417990) (lf 9150503893848021368884) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 117111747289221) (lf 6272631650169745866760) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273252903) (lf 855785090176237624) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403111059) (lf 1053941277911760948) (lf 10403111059) (lf 10403111059)) (node (lf 103915460059301) (lf 1116994970223116346) (lf 103915460059301) (lf 103915460059301)) (node (lf 1679437) (lf 5903651734897633214476) (lf 1679437) (lf 1679437)) (lf 1958063)) (node (node (lf 31338296188949) (lf 1116976278525181976) (lf 31338296188949) (lf 31338296188949)) (node (lf 101716973740197) (lf 1117010363385905238) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269653364932) (lf 720658409657204758) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16577847519)) (node (node (lf 8117414157133615890572) (lf 9150611967044938924060) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 105016045559979) (lf 1103483075184492586) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832853197) (lf 7305793446681575456800) (lf 14832853197) (lf 14832853197)) (lf 3227943)))) (node (node (node (node (lf 1106053) (lf 3506485) (lf 1106053) (lf 1106053)) (node (lf 87046201075363972919787536) (lf 94564442964012) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 851282596235411612) (lf 1103512763743715396) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 53332689952801) (lf 7453313358275015016484) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 918820095555379332) (lf 3506539) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879620745) (lf 918834384642506806) (lf 11879620745) (lf 11879620745)) (node (lf 8486466157489704943750) (lf 7305766411889671651336) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8781695141208057757862) (lf 107758045757508) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 117110136283283) (lf 116557293027412) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449600047) (lf 1053959967663112256) (lf 7449600047) (lf 7449600047)) (node (lf 6376005711) (lf 7305676342096147333132) (lf 6376005711) (lf 6376005711)) (lf 2007219)) (node (node (lf 828750302635278484) (lf 7895981168451274506268) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 65425170161703) (lf 1103469878763061256) (lf 65425170161703) (lf 65425170161703)) (node (lf 1108007568553951430) (lf 7305793441184017317910) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3383707))) (node (node (node (lf 4630618117) (lf 3211591) (lf 4630618117) (lf 4630618117)) (node (lf 12013854883) (lf 8486529189186280128556) (lf 12013854883) (lf 12013854883)) (node (lf 35737953509409) (lf 7231754255613330292744) (lf 35737953509409) (lf 35737953509409)) (node (lf 15369789635) (lf 882796792335859750) (lf 15369789635) (lf 15369789635))) (node (node (lf 1695919) (lf 3473785) (lf 1695919) (lf 1695919)) (node (lf 58826892337187) (lf 9150539923744552026166) (lf 58826892337187) (lf 58826892337187)) (node (lf 7046995977) (lf 1044909887320686600) (lf 7046995977) (lf 7046995977)) (node (lf 2040041) (lf 130849266401360) (lf 2040041) (lf 2040041))) (node (node (lf 1237015) (lf 9150287705672744402968) (lf 1237015) (lf 1237015)) (node (lf 1450159) (lf 8634031101774372962380) (lf 1450159) (lf 1450159)) (node (lf 5436448785) (lf 8560181039900245147660) (lf 5436448785) (lf 5436448785)) (lf 7986798679)) (node (node (lf 981886983818403986) (lf 9150404801462079504412) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9076653868811560468630) (lf 1103489670241091596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769429) (lf 7305658335394219212826) (lf 66526963769429) (lf 66526963769429)) (lf 3195157))) (node (node (node (lf 188423) (lf 3490133) (lf 188423) (lf 188423)) (node (lf 12148056197) (lf 9150422829054728552500) (lf 12148056197) (lf 12148056197)) (node (lf 15235375299) (lf 7305586267904576503816) (lf 15235375299) (lf 15235375299)) (node (lf 128108474425541) (lf 891806190613872682) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 10805715081) (lf 1116976278524854279) (lf 10805715081) (lf 10805715081)) (node (lf 1053944578930204834) (lf 102261024358458) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 120410416455883) (lf 8191020978444014092300) (lf 120410416455883) (lf 120410416455883)) (lf 1957999)) (node (node (lf 1253401) (lf 9150404799263056248856) (lf 1253401) (lf 1253401)) (node (lf 12550824099) (lf 1053958868151566420) (lf 12550824099) (lf 12550824099)) (node (lf 14698569923) (lf 828743701202665492) (lf 14698569923) (lf 14698569923)) (lf 8120901689)) (node (node (lf 121506572230805) (lf 8412670146501176623132) (lf 121506572230805) (lf 121506572230805)) (node (lf 16711622839) (lf 1103483074781839396) (lf 16711622839) (lf 16711622839)) (node (lf 122610379350171) (lf 765699903489130528) (lf 122610379350171) (lf 122610379350171)) (lf 3473693))) (node (node (node (lf 1155085) (lf 3490145) (lf 1155085) (lf 1155085)) (node (lf 12282355879) (lf 963869282746941492) (lf 12282355879) (lf 12282355879)) (node (lf 954875284410613892) (lf 7231871349203642138632) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 108203214755541699262988326) (lf 882806687940509752) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14161240211) (lf 1035927978913873974) (lf 14161240211) (lf 14161240211)) (node (lf 103915460010125) (lf 954875276826345536) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 693631314334793740) (lf 44535388872717) (lf 44535388872717)) (lf 16040927409)) (node (node (lf 48932092846101) (lf 9150539907251877609496) (lf 48932092846101) (lf 48932092846101)) (node (lf 99517816152213) (lf 1026940568519573594) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653250196) (lf 6493992586751244533782) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16510730462)) (node (node (lf 6375612447) (lf 810742495222071340) (lf 6375612447) (lf 6375612447)) (node (lf 103916399583387) (lf 1103509463463952426) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832738461) (lf 891800692518862880) (lf 14832738461) (lf 14832738461)) (lf 3162411)))) (node (node (node (node (lf 1204359) (lf 3309881) (lf 1204359) (lf 1204359)) (node (lf 10805805208) (lf 1116987273641459756) (lf 10805805208) (lf 10805805208)) (node (lf 11732417495893935505438) (lf 1103512763877933126) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6510223393) (lf 7305793448880598712356) (lf 6510223393) (lf 6510223393))) (node (node (lf 253969) (lf 3342703) (lf 253969) (lf 253969)) (node (lf 15637717129) (lf 100062001102902) (lf 15637717129) (lf 15637717129)) (node (lf 4765294601) (lf 882780299124572168) (lf 4765294601) (lf 4765294601)) (node (lf 1908841) (lf 8560199086184591867974) (lf 1908841) (lf 1908841))) (node (node (lf 117108257235077) (lf 117656804655190) (lf 117108257235077) (lf 117108257235077)) (node (lf 16040468655) (lf 1035947767908483136) (lf 16040468655) (lf 16040468655)) (node (lf 7449731147) (lf 792710506137124876) (lf 7449731147) (lf 7449731147)) (lf 1859795)) (node (node (lf 1269787) (lf 9150359765465805717532) (lf 1269787) (lf 1269787)) (node (lf 105015777091751) (lf 1103478674856214536) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568553853078) (lf 7453376400973216923670) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3260681))) (node (node (node (lf 10000343173) (lf 3195211) (lf 10000343173) (lf 10000343173)) (node (lf 8338730055520019054755) (lf 819754092523339828) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1597507) (lf 630578720528236552) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 8560199068592405823526) (lf 15504007331) (lf 15504007331))) (node (node (lf 2214731789) (lf 3219847) (lf 2214731789) (lf 2214731789)) (node (lf 90068884532267569981440010) (lf 9150548930943806783542) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7047159817) (lf 5903624713299868942348) (lf 7047159817) (lf 7047159817)) (lf 1630363545429098538)) (node (node (lf 84023517546404981246148614) (lf 774702705234247704) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1450129) (lf 1053954470105055308) (lf 1450129) (lf 1450129)) (node (lf 5839167571) (lf 5903633724897170210836) (lf 5839167571) (lf 5839167571)) (lf 16712130775)) (node (node (lf 18143888236557) (lf 918820090991345692) (lf 18143888236557) (lf 18143888236557)) (node (lf 66524279136309) (lf 1103509461450686476) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426865689) (lf 828746999737548826) (lf 66526426865689) (lf 66526426865689)) (lf 3227927))) (node (node (node (lf 1237127) (lf 3424599) (lf 1237127) (lf 1237127)) (node (lf 125906229502117) (lf 981883680853590068) (lf 125906229502117) (lf 125906229502117)) (node (lf 5704884293) (lf 6789095448238279049224) (lf 5704884293) (lf 5704884293)) (node (lf 1099005867797004452) (lf 7305766433879904206896) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1204243) (lf 954848891969896476) (lf 1204243) (lf 1204243)) (node (lf 26941055131661) (lf 9150503897146556252218) (lf 26941055131661) (lf 26941055131661)) (node (lf 129207314784459) (lf 6051207673089068548108) (lf 129207314784459) (lf 129207314784459)) (lf 13503516619794991923246)) (node (node (lf 48929945346069) (lf 918817891968090136) (lf 48929945346069) (lf 48929945346069)) (node (lf 31339638579221) (lf 9150611997831264501844) (lf 31339638579221) (lf 31339638579221)) (node (lf 46734814781461) (lf 891794095985967124) (lf 46734814781461) (lf 46734814781461)) (lf 1121531563521933496)) (node (node (lf 103914654638221) (lf 9150548916650155622428) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711622809) (lf 134701180977188) (lf 16711622809) (lf 16711622809)) (node (lf 122610245001371) (lf 7010591498306157215776) (lf 122610245001371) (lf 122610245001371)) (lf 3211553))) (node (node (node (lf 81000834017446539126980612) (lf 3424613) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8486322024707295297670) (lf 9150566944242804670516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026937276964839556) (lf 6494019600652427411464) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 131407277777095) (lf 909828285167910968) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 29139004497941) (lf 1035930177937129530) (lf 29139004497941) (lf 29139004497941)) (node (lf 846771849111306380) (lf 1117004865827602496) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121509793849541) (lf 6789122472035066576908) (lf 121509793849541) (lf 121509793849541)) (lf 15973810352)) (node (node (lf 48932092846089) (lf 9150566928849641881624) (lf 48932092846089) (lf 48932092846089)) (node (lf 9002857885867424759972) (lf 1035953265466703968) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 7305649325995941199894) (lf 48934106488855) (lf 48934106488855)) (lf 135255903944894)) (node (node (lf 4228112407) (lf 8633886968994110799916) (lf 4228112407) (lf 4228112407)) (node (lf 102816351084699) (lf 1103489673193881656) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690034719) (lf 87966836457504) (lf 53332690034719) (lf 53332690034719)) (lf 3375405)))) (node (node (node (node (lf 1597587) (lf 3473723) (lf 1597587) (lf 1597587)) (node (lf 2617548835) (lf 8412670155297269645356) (lf 2617548835) (lf 2617548835)) (node (lf 12819325103) (lf 134705744511064) (lf 12819325103) (lf 12819325103)) (node (lf 7181475939) (lf 8781532974780047196196) (lf 7181475939) (lf 7181475939))) (node (node (lf 385055) (lf 3424627) (lf 385055) (lf 385055)) (node (lf 15637880969) (lf 1116992771199598646) (lf 15637880969) (lf 15637880969)) (node (lf 7047159879) (lf 891787498379329544) (lf 7047159879) (lf 7047159879)) (node (lf 8121032805) (lf 999907975236354118) (lf 8121032805) (lf 8121032805))) (node (node (lf 117110136348821) (lf 136348502524000) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226791) (lf 128649974775872) (lf 12819226791) (lf 12819226791)) (node (lf 13893198023) (lf 828739302619283468) (lf 13893198023) (lf 13893198023)) (lf 2040053)) (node (node (lf 85232590957989897410068490) (lf 810733701276532764) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015642742935) (lf 1103490769484300296) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882133) (lf 909809593470238742) (lf 66526426882133) (lf 66526426882133)) (lf 3244301))) (node (node (node (lf 11074117765) (lf 3457357) (lf 11074117765) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 8043600170231632674868) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13356277955) (lf 7231790284410349322248) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 792726998811541546) (lf 1876069) (lf 1876069))) (node (node (lf 3288473609) (lf 117656804573195) (lf 3288473609) (lf 3288473609)) (node (lf 129204227498147) (lf 1116992771199860790) (lf 129204227498147) (lf 129204227498147)) (node (lf 1663051) (lf 6493920523659648335884) (lf 1663051) (lf 1663051)) (lf 131407411962059)) (node (node (lf 118207768879251) (lf 810731500105793560) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959873587) (lf 9150621000632472748108) (lf 3959873587) (lf 3959873587)) (node (lf 5839151171) (lf 7305604288900155785236) (lf 5839151171) (lf 5839151171)) (lf 2023607)) (node (node (lf 1279039888305635340) (lf 85768349941788) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35737953542169) (lf 1103472078725873686) (lf 35737953542169) (lf 35737953542169)) (node (lf 1794139) (lf 891797393983979546) (lf 1794139) (lf 1794139)) (lf 3162395))) (node (node (node (lf 9739988966106397196292) (lf 3440987) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1368103) (lf 1053941275965259828) (lf 1368103) (lf 1368103)) (node (lf 117111747289283) (lf 7231844327605877866504) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273482279) (lf 891809488611885104) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 10134659219) (lf 94567060471852) (lf 10134659219) (lf 10134659219)) (node (lf 1351104630041640972) (lf 8634040099078023069754) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1053955576194228418) (lf 7305586270103599759372) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 16040943791)) (node (node (lf 31337759301641) (lf 83569326686232) (lf 31337759301641) (lf 31337759301641)) (node (lf 1387139475112869908) (lf 981902372954128470) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1531270608053633044) (lf 7305604289999667413014) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 2007261)) (node (node (lf 8117288054694580748428) (lf 1035913683048071196) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 32439015923739) (lf 134701315129382) (lf 32439015923739) (lf 32439015923739)) (node (lf 999920078253801626) (lf 828750298272432160) (lf 999920078253801626) (lf 999920078253801626)) (lf 3227941))) (node (node (node (lf 95118293082253) (lf 3359079) (lf 95118293082253) (lf 95118293082253)) (node (lf 15637733541) (lf 8634103146174271488052) (lf 15637733541) (lf 15637733541)) (node (lf 98531217821735768159698950) (lf 7305703361494888349704) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526567) (lf 1044936275599753272) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 46732801122309) (lf 9060483136) (lf 46732801122309) (lf 46732801122309)) (node (lf 3288719399) (lf 1026937269984591936) (lf 3288719399) (lf 3288719399)) (node (lf 120960038027460) (lf 720652912099065868) (lf 120960038027460) (lf 120960038027460)) (lf 974899)) (node (node (lf 101715094462613) (lf 9150611964845915668504) (lf 101715094462613) (lf 101715094462613)) (node (lf 9002857885867424645268) (lf 1117019159478976608) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511405016791359471638) (lf 6494019608349008805910) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3162371)) (node (node (lf 18144022470681) (lf 7896026213243641315372) (lf 18144022470681) (lf 18144022470681)) (node (lf 846779546229620890) (lf 1103509464403476536) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12913153249393488019486) (lf 747687704002871332) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3178801))))))
set_option maxRecDepth 524288 in
private def p31560 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x224c3ed4783916e1e0a3eec8b70fb91c1e45287069137228c383482d91421c1a3c3c89b0e0d10f6416843c801b1e1c00647858f0a00323c1c78300191dfe3bf800c9ea301447a84f6b81ba013c7b540db83d2036a118c73704613cf62018f3c9dfb010c77e46578e42195a1bdc72506f50df6392837c84ef016413b47558e3e1d522b4c7230ad1122602d84888297015c0a5414d80ae0532032c05500c9052602b8148828f015c0a346558e42195232dc7210cb5196639086588adf1c8c2b7456b8e4615aa2b3c7230acd15b6391856c86f31c941bc437f8e4a0dfa1bbc72506ed1d6e38f875a8917016c245448d80b61232243c05b090d3ba63928ee89dcb111c7724eb980b23ae2177c2ef0ec93e1617e806b1f09051602b81830289036e03480db036a06727dec63900453eee06f8fb980ae05127dbc80306551fee44c87fa9f0702fc7c14d478c5a1b320efc057030205120eec1df0ec6077267ec7370ea9200640081b7036a3322400ccfd0372351a3f8c8010fe13ed605c8051043e0b6c77982629f370b4c1944f8983e601441c68f9a891f016c2474f859f0a0ad23f5c6db0ee91f1e3e387ea9073057c0f883871ebd1efe41488388f4322d43df4781818601b47c486150f021e827d9c0d902a204ca7d8c0e100453e4609e80f08f4f3e4415b426580a20992051c7a701453e262858f889f5f0cbc058482f8f8220ba7d6c3cd074d3bae77580a29ea30c147a84837916e20da7d5c33501613dbe0518f6f02693e9e0f980691f4d3ea61c68f5e9f4f03741c68f8c8fe7009403b47958f2a1fca3d5c7ab01453e96026815902693d563d080a291733d54132489d917222743834fa3809a00a402f4fa182b202f417f8f5e9ee710ac1954f5f809a3dcc43587eb04c600240018f5e9ee701343cc87bb1ee53bae7758266904f224c41347e981461fa41074f61801a028c7b087828feb21ac3fa47c790d61f1a3d1c7a301453d8e1ee80a31ec606727cfc3170de13e763ca879e9f3703740994f998a7a17d42e342b380d60aca40dc8b910353dfe06682ed1efd1e2e3c5884e90bb22e442e47a98f52028a424c8b910913e5e19e835e9f2b0cf41f14f93867a0d727bcc0c91ef10e6602b839902893e1e19e8f869f23028c7b087f08fdf22d43f747e7914e1f9a7c7c7d90f2b229c3ca4f8380a23e0a7c6c04f01463dbc09d4f8b8ffe0caa7c4c0c701453e1e1ae875907c5206645d88189f0b1fc44008328830f00dc0c34f83804e017a3cec8b70f393d3e7a783289f03191c7acc7071eb221ca7bfc03f01193df645b87f09dd73bac3f34f7780a23dda7bdc0a300ea1e8445a879a9ef300d404647a58f4a028a418c8a710613dde11182649eeb10ec2bc847e9ee7017c0008132900322dc4004f719ede028a402c80501451ede45387b69edf1edc775c8a70f4920163d38eeb02651e263c488048f6722d43d94f6d809e00a405e81591eb7017c79fc0a31e7e1e423e2c8930f891f8e7ad87e29ed707c40994f69916a1f8a3e0c8b70f813d9e11382d09ecb028c7b1c7c11ec322dc3d147818f021f5410647e99e7e1f523dcc7b911261fa27afc13300be3d763d98f5b916a1e423d7c8b70f5d3d6645d889a9eaf1e243f54889917222227aac7eb01461e243d44f5386360b327a8c22304c53d3e05187ff1e7f22d43d048158dc21dc23c6c78d10291d6679f881884631c8c3ac422f845e08c438e478b8f1622c27a6c14107553d2e04085069e9306640de4809917220227a2c7251e893d1e397847b0af93d161a083789e8708a401148139176204a7a0c7230a8217b408985689e7f22ec4034f3d8e460d0c08c83789e7714e42ae4f398b4611ec7514f3782620e4a793c71f0e6a3c9a44fc89f0e0d3cd63e6884b915a212a799c0ef10b703b438e47578e3e1abc3ab478f8f1e216c2e24f3190c621c44104f2f8d5e1bc2796c8471e5722ec42d4f298e3e3c9e35787549e4b06641f24f23898206646de4f218b8e3c7e383885f115a227a78ec57d108e214e45d88529e370fec1fe834f05953c66789871c9e2f1f34405c8ad10153c5629e85c69e27007400f863c9e2308d418e82ca9e1f0c6c1644f0d86320b2a785c59d1e1314dc2ad4f078022007c2374f059a4e0b6c72e4f0387f60ffc1138f0186360b2a77fc22705ce0b222c1c5890b0603c277ec36f01c6048a2cbc4470b2d3bee28f844709c93be60bd8ef781be048a77acef51952126c6504ef59dda32ac24f8c9e9de70ca43f188b50ffd3bc620283fe9ddf02a47734eed896212646524ee78c123b9c2ca418780aa033c0c380649dd7224c3dc4679891219ce33986790e393ba6201834306ed162e2c5873f02993b9e39e8608845702b40114229845208ac38e4ee580b6147c2434ee38a421392770c6f10df20c5c76fc52901613b7607285529db71c4438b85929db3289c2028ae09daf1cf45b34ed58a1614ca433c8b510cd3b4e05282189da3285c2028ad48ebb1c7c3ae4ecf8e3e1cd43ac45978a3e13722c8c5970e261642766c72504a2196a765c70d1d9317bc20687649d8f17bc3b24ec5863a0b32761c22d059121d645c88749d8313042e54ebf81de06aa75ec5450a8e008a75dc33f08260f8275cc22d063209da75bc5f50a7a1712758c5a30a5a3ac275ac5a70b722c22759cb110b462c82758c47b0971) (ReplayFast.packedGroup 6 0x13042e24f378e663cda87cc5370b42157287bc61f056243d626086baa1e714e42d880fb21e315741af90ef90222142876c5430bc143ae2f987728ce319c438e50e987ae4372873c88d103d439643c86449b630ac40cc8db0a1c7213c2ae50e18db61bd286fc1b919fd437639b8756a1b7152430185e2a1b31cf43b950d78082024286ac1410a82159c869c5930b2a14947df50d1846608d438e50cf8e3a08d41ff50cd81ba1e52865c4df09ca179c84050c980da145441a423d843e08f2863c60b0bfd43161fa81a8a187034c05850c18a4e123285fc31105c61e8e11382c888fb03740f8804f0f461e947c687830fce11f413450bd8a96161c225871ca163015c85850bb8a92413a816c541205942e630f864aa16f13ac2748cc4a16b212c44550b3999a058465950b180b61642857c5270edd42b60658ccaa157010c0944ced898233b2854c68704ed06760f880dd0339429e21f8594a14b164c2ca805b0a4a02c27b7c31b01611e560278f6e85671e5415950a385ae428611182b2a13f011c011509d8c6a1d0c38e509b81060bd23f8c2fd064e1fc415942b585fa088416a82b4a133039c0a650978a4a123283ec51f20f93dc60f58f71027142561a0840b06f1424e1fa90918636108a847c3f51e1d42360668090a11717bc04581e69afb38a41c28d7ca113187432350878a6e166c2ae508590fe21ca7c0c61d1f01420e0888378a10315242ee412d81c206a2093c12d0022049a83fc5430acd41f62238488a0f71ab43aa50798c8a414e438888a88ef414c279446d88da005423b5077808213e4220846ea0eb20441ae50738e321962838c5e50a8615a2837c7030c8941b642488750c8a1c042ad506b8a8615b2834c25706f9419e128837aa0cb1d142cc50638a8215aa221c7170cae1954023844308dd41862a08568a0bf0d041bd47f7910e1fda82ec4650cb1416e3a28141075141661608ef0a0af18b436350558bce135c2ed5053910e20ea828c7450282164a827c1a50bb941363188022a097217c425855c875b18c41d650498a86176a7d5c32d1f55411e2028764a08b034c10a5043823e0df2820c1130ad140fe07e81c0a07b0fa43b2503b90321f2a81cc2c10d9140de16083f8a06b20fc4305033867a0f92818c227059506fe10481bea05f187c35d502d823e15a2815c5390b9540a639e8776a04f01b428b8834a04b032c05850238ec613fa810c5e70bc1407e020808e88370f7420d501d8c661b1a80dc035011d40662a485daa02f039c0d450158baa3afa7c3c73d0ee13ace37782a68c4f05fc7dc453b83ee0e3409941039d660c14111804d00d6009c7c180d90f221e4c3bf8f690fde1ebc7a88f77056e1cc41c3838b071a189c7c383e30206207429d8882a02706547dc5011887e16247eb500f835206b407785da9f7b18ec7de500d8cfa1a0c38e500b8a7a3bd42bf50098c7a1c72803c5ed0ec9401639f876ea007112c224871c9ec701ac1838f62a003102c1bb47a780d60c1c1ee87a69fff3bb41f04ffd83ae1d927fdc5410acd3fe6372876e9fef05fc7dd4ff5843e3e8c3f182629fe70d041bb4ff18a4a123a7f7c31508453fb60bf81229fd7060c10a4fe98dd61dba7f3c6db0d951fd6182822300d601443fa4fe580ae02c27f1c61d0c953f8605a802500bd3f7e2df819e9fbb049409680e306ed1b7636e80b09fb7037c0a64fd9917611ca21ec43d10593b7e1918ede9f1f3e3c1064fd78a4a121a7eac33d07c13f4e2f585689fa318541064fcf8dce02c27e6c02108e13f2e38f87649de70bfc3318ef304c93f2609a87b30f593bb641187068feb1ea47ab87f51dd93f1e1c084229f4b3e942114eed84c60adc1c08eec9f8b17ac3b24fc3845209727e0c5271f7f10fc2444eb3817e0bf416a8eb29f671c9438f83d89f4f1e1c4034fa586461dba7d0c73d0edd3dd6191852701613dce14b86f89edb0e1c7a887b91ed53d5632984729deb216444d4eed87b6108a775c43f08e53ace1108029056a1e5402f4cfd9eba017a0ecc1d703b21d9245dc44508861c723a8c05f1eba3daa1d6c62f00450e961d2871507590f1e3a883c69173014445c48b780a23baa33cc05b0cf122d60f58f6c915b0c047b948a786163e9a452c5151ee9228e34b8ef491433ad4759489f83d63eca44cc1eb1f49225e0f58fa08fe7019c3f9489589663bb22c5c0570b15017e026805e833b01a40ce426380a2098a03bc06700ed01e60338078856b01ac15a419f80d2067a039c06700e5131e03684c688ff014c23f426980a209a2133c05104cd04ee027813a826b013c09a4137809e04da09cc04f027104ce0278132898b01b426244c980da1322265c06d099501d60338074856f01ac15b44cd80da1332449c71f19f9220e456889e90ef22b44414857915a215a438c8ad10ed1e1645387848fbf229c3ef47b1914e1ec241ac8b51ea91dfe45a877e905722d441a48239056208a408c82b10211ff641587fc8fa720ac3e947bd90561ef2437c87110dd218e438886290b321c442c484f90e2213a420c871108120ce43888328fa321c43e8443d913210f2446c8991119221644c8884907f226441f4879913221e23c3c8bb0f0d221e45d888690ff22ec43f48299052225a436c82910d92116414884490d721ac44a481790d6205a3f0c86b0fc121a644988688fb7)) (q (ReplayFast.packedGroup 6 0x11c48d891972342327a8d8c01b001e11c402d8055234b32848d0c6ab1885465e02d80550d5622528c0c05b00b238d48d08e329aab388c2598e209887310c25984b51d41310e74d84b71d393106621805b00aa31046aa84b31aad310e62184a1093a3562621c055188a1264621478b8f161d4a866c4530c36193c322891a9243125464b48d192422342769c7170e221652763c7251d8d234606e8f2700aa234465449218ef22482727c0571b4202940a78159043637da490d0cd0942125c76980dd1e4e006c00786a5124211ec48c8e8f0d56393a866cf2711a203748664f558e82465a769c0dd00b63b4c7aa84b71d35433602d8e9a9eab3c9c468805b1d413b4e25084a301ba3ab2349c80906c51a3e34987110d1d369e2f5906091a316e42d685a312263dc448c4531892e39b20e6c01b001e3d5206ec05b00aa073406e8c87096639ca06ec90b01ba14c429681cd219a3b4c4684ceb99d6369c0dc8cfa99d706ec0da8cea9da7053c25484b5096602b402d805700aa006c0078c13234a3a847458d57031a18248c0802720e2179c23986531c463e8c3c9879d1da61d940d981d700ea34b2468d0cd121612cc0e68f2700b6015c6cd8d5702a62342866d0cd231b06248c851818036003c3558470a2f31c1437f857ca19b242c25981cd00b6185c6f840dd921612cc06e814f2322468a6e0c7210ec934ee0ac8d3a9187016c02b8d6502a6351206ec90b095212cc0e6852d0a62016c00d800f01ba230c8668dc108e63a2a866c0ad00b6015c2a091a520e23b9a6e0cdc1095212cc02d8e8a9b8312d4259805b1d4218fc2b8865300b6016402b8055001e366c71a8d57031a388c01380d9043e3e8c3c887930f661e743ee8135047e07c41698dc122b63b4c69681b300e9409e3508741230114ae26b86c681bb242c25484b50966073429585311e4e0374468c77911a103762b8805b0036003c0c48ea11d1637c406e8e4f9ee211ca06ec05700b6366c0f580591c6a006431f86531c4600a47d1821f0f221e4c3d987dd113204e411f800501ba0e3416988b51b823a14182908f1c9d242e0e6852d1e4e016c02a90270b7216b42dd86150b46242c48c891311a231842f5818920c1409e0e6805500b63282757c08b0a0d32c610f9178839b127424d849900aa073465748f78e7646320e6c491093a126402a81cd193122f60f890cc839b006c00781cd114f1aac23941cd893a126429585311e4e02b4055805900ae015400c8723234a314c63a8c8b1ee2182483885e50eca469c45e9185039a316c03481f119621b6c370876d05a2324463d88a707ba11ec47b4cb180b2015463a804b19623abc1869026917b0dc402c805518ea015c6298017001e46c4091814f0312319445e8c910eda23be14d86f4917b10441c688bd102a11ec47751a780b2015463a805718a61cfc3b3873b0ed63abc8d38c909ee31cf48cb48bd80960e3418588bd1ee146c61b8811307b146be3bc877d121146b611d864ca35739a4643518f879e463a8d4c61d0c8939a624e84a91cd1469e1c688eea34b016c02a8cad093a3a7a8d1c05b00ae12746cd81591be1468602d805900aa12642598c70a33f3e9c1ae519da0ea4222757c05b00aa32c43358ca09d0f016c02b8da11d360e343358e870eda3aba8cdcd7918da05646e45199a33216a42dd8916a333232c2d188c6a32f016c02b85410b29328e1eb8ece98ab016c02b8055195a31542bb8ca2a32b311c0b18c5ca327056c61c4d3982a2312a134c26902e205640b28d3884d309a46a1815f1a6d09a60a9816b1ac104ee13487b902754646052821aa31f1ce43ad508b881a422a8c6c05b00b21b84349518b88061d92763c40b1d8d46262f48764a30f43bc7cb518580b2015c20e8349075d230e3be88c2a307095c8398376a303016c02c917f8c561a4277ac72f1dea3d1a8bec0fb210d45ee3a29002a2f30bfc45c51778e2e1c6c11b517585a20b2c1a49173880a0fea8b8c21f22df0c34132516d806a0324032516b802a006c0108ebd0ad545a61158488a2cf149c2444925925e24a41e08924a2cb110426e51638e7e1dc22eac5d5036145862038ec6a2bf17040cf515d809e07e43d4515b8196071c04651598a96455e227871ca2ab0c4c172822d059507360e6812ca2a71c7429186bf089e137a8a8c88d0d69453e4468860a29b221c4034f21867e06647904b3b8c3e189459d512380e2448a8a5c6e122931cec3b751478a8245163a2871ca2871ce41e78756a283116c89fc61f0c8944f63a28592a2771bf437f90f0a2730f2c84a51378a92176c83e8598a26b116434f8644a2671c042ab864aa2631a6c30e864509e244be420887aa25b1d142c7506f901621c4837835ea0f3187c83c86b4a2570d1c087837ca253187c893c873110e1ad2892c40d01160bd2891c1c31e6a157a890c0410129447e30f911d8c8e41d683a887ca237114c2b54dfd870a37f288cc411102b1cec40a511788221dc26c9c8711039338e2f481e299bb364c67184e919b9364e27584ed1b253d8621d8f60a22b1b3c3ba511388ba444644d910f909e156a886c84f1135442e2f785029a7b350c69e81b71981438e871880ea213191c883c8791019441619d80f706bd440e19d835ea04f1b5443587a89f17409c7c551018c3e191a87fc6cf21fb187c15886b6a1f7) (ReplayFast.packedGroup 6 0x74403c87b1014a003c04780170356179c02d84f9237e1d923d8c0a5001e023c00b81ab0bce472c27f47ad80b6005c17f830b060a395c8628e3c8f4306d40d98165017a016c052805900ae012c0078ceb1b5e36d46af8dbb1b86023c0f584f91b7a0a6c036850b1b663e0c17f8f3e841b07ac62041d18f5a074403c800102ca02f401380ab00b6016402b804b00be1e443d987a1041a38cc6cc8dbf113e06d40ce8f8907020f6c2118e82841b01e4000816501ba232c1eb81d9a36223fa0e8c0790002059405e805b00b207440ec81eb041a34ac68684b51a5e0a6c68a889707021ec417f8fa91a491ec605583e908451eb603c800102ca03cc02d805700aa39c40c5878381ba232a106c001037607440ec81eb00f2059405e802700b6016400b820d01ba38cc3c181a907de0fa47268e83060a3ea23c1c05900b638cc0f58165017a02ac00c8407081a0b2472683051f523d7c7e38e82841b07ac05e8c4083b3000402d80571b0e366466f80dd03b107460528017001e074461a808c83b302ac02d8057003206ec46d8407081a0b2446f8d8105ae0b646c1828d1aed01e602d80550002321c85880791941037630780dc81b706ec06d41d380d6088c3c140db816e01d204bc745075d01e605280970b5a01e410c805500b6015c627815701e606344654079812e155400d800f00b601542ac8c9308de139c2d68057189e055c06c80f3015600640d985ef03a630c401580db03b231640f281f1080e103409a82c90f6a31e43ce807500f202e463540db80aa016c61880f318c2079c05b80da83b3015402d8b9f03921d920e9c01b001e11bc02c805b00aa31c402b8c4f20ee022c64e8c9f00da2254285829b18fe0bfc063879503d607c4630915b18b1025e02a805b00ae313c0ab80f3002e1f6404b8c3103b231640d581d3038e06344629061118d076602a805b00ae313c0ab80f30fb2025c6188b9f014a003c0ec808f011a08343d687b1122a066482388f48f63369c4868199208e23ca3d6c05b00aa13f464f84a51925083646c8da711ad076602a805b00ae313c0ab8097186203cc0ec818d118a231c2f6906083b3015402d8b9f03b1025e02a805b00ae313c06c809718b207c47e4820c812f00ac02a805b00ae313c06c805918e2005c0d581b1036604043d687b10f661e7c29d8135191e025c1fa80731c9e31e23ecd0711e4e1f5e48785b91225083601581b90201036e02a805b00ae313c0f580d900b231c4055804b195a08343ec87d70f6e1f0444f853b0702323c21183db07d2036c62c4cad80b601540dd8c31014a016c02a8017001e06cc0da8cad011946de32a918d8e2e15b2858c05500b632847c7c5a30b4e3c9c48f4e4f85ae31ae16c8c7f051a31aa490c49b124131060ac88c19f1e017a45fc2db00ed22d61c088b68c1b087c131457b85623aea2b9c407035500062bd91c91bce310400088b50ae602948db91bc8ae722d42f990b100aa12642b99199122e062430648b580b601542f990b100ae327c6508c4f0c1646ea000cde70be642c402d8057000222d42598d9902c215d446383d7123216e448b48b580b6310c8c080571d3639846cd850f05fe0a546aa918d1be2183c46088b4800317cc858805900ae128424e8e3b1b42398c7278519009607e42bc88bf017e0bfc41a87950f22000402f51cb92361d92306c60d18c547268668de780b6379c8e2d1c50942471e24e8e7aa38b39cc8e1c4b31ce146e602d8055236a228c8dc8499195547068e08e8b096e3a328e0c4ad095e3a828dfcc11095230128dac4a1236946f62f990b100ae01546328ca918a6183c2bc8916a37715d448b50cd864a016c02a829b237622548de90cd193d46f624f84a1195546ee8dc91b5219946e602d8055114632ba8dac49d09463ab28d3c2231171469611d83632343441c3264f77860a3dda86ac74521a94616374901ca19b016c621829b1eab397c2598e609bcf016c02a8c87191612646444cad98b230d620281a8923b2e9424f8b9e8eab1cd43aa491b8036003c391872108e523de65384ed1869234639f9184914f379c24e8dea8af7246c4688f27123e016c02c88a70af6128c25091a52342247447b8f55122e1cac3a988ab10ea433439d91ba8af7229c4688f27123e01542bd88f7123a1a748da8cae8af7229c48d88d11e4e247c02b80550d2e46d46568c532372468448e8f55122e15ec8d387530d2e016c02c88ab10ea43348ddc6e10d29468623d91a0a37301548dd48a792362344793891f00aa243c2d988a7237246ee64c8491195146e64688f27123e243c2d98055114e016c00d800f08e6228c3558cae914f2344793891f121e16cc48d849d09464694756801b001e229a8d2c497232f1274747491b91a23c9c48f805b00aa465c8d2890f0b66328474584af08b63a84355891aa3631dec48f51a580b601548d291b5194146968cb805b236a468e74584a91d35465e4688f27123e2304620805b00ae01548cb91b1234a11948c0891b0d3e46d47508ca11ce63a7c6cd82950182355414d8e6105fe46346f891a303d622d47d485111d0a1db475151b78312086a8d2cf27123e016c02a801b001e243c23985b3234946c64688f27236146d64688f27123e169c8d051b39012440a8d8c91f00b63a6c2d985a7121e46867b88916a32f016c02a801b001e))) (q (q (ReplayFast.packedGroup 6 0x20162f28804886b142c21a490b8816420a47fc5ef1d5d23d619090a891e717a485d47f3816a1fca007c31b001d237e088913891b71b0478848d986323b0a46bc03f04b9232e165831d06221bda463c6a50911231627084df0a8611042b648c389c2137c010844d209e0b3a460c299053e1bda453c1a50bbd228e0d2889f8bba1c6c1ff48998a52225e18e80b0912b1c541fc42df84760b7a402c1a509851fbe1a483a68fbf03ec87c47dd8822458a3ecc3fb0802101478847d78c5a195a3dcc71b07551ece1a1840307f51ebe0a58fdb03291eb639e85490c06163a3d0c60321011e7e021812a8f3b0f141e0893c8f2f117485c47938b3e14dc2bf402b8056437c6d5478384d2322c6298155188905be1348783189605bc61c478384d2058c0ae8c5c8c5312748e045a58b4a228a313c3ff05c63c0a2eac5a51956225465745a5a36a310a2bbc0ef0ba904e63dc81388a7f087c185826289fb032480d44c5806e037c0be81248987150c2ee447d8e3a22ec21ec637004510d621c84e909890f5e33b9166872308b4786438b86160e0c45b42e582d6017a0e8c17103a10ace802842284c310248c1423f8c721354363423d81be0e54313421184222bf42cf8b208423166c2d28b04841b089413b41f785820bc20ebc0410119073601d806480eb19ac8b7400180ae01d400081cd094212746d041cd80ae0154629849918a107263cf87df047d071e2f5856c833b14e42ad413584721932080c7e504c9037614d838a80f3175c0d5400f87ce3bfa000c00101b2379c03a8059001e128424e8153237238ec14d8e63017e3e0c17f87910f663da414a8e251fea087c13280791d0e3aaa015c1bb036a33ba007c075000203cc02a802b0932124c2bb8c97001e245c2dc8100801f006c00780dd1ee211ba080cde723320f5c48c40dd9b4e3c9c3eb85ad0b66247a015c0dd0056015400080f300ae063463287831951012e38b85688057379c03a91b9026a000406c80dd00aa32a428680ad015602940258219036604040e48c91038e07341c0842307b600ac05187950f8a15c42bc8c55033a18240d28c5a8057015400080751952029410c802b174a07c462d81cb0ec907366f3807523720154654800101b2037428681c7014a08640808135009620140fc890b1e4e076209ac05900aa31d417f8134838f01540e341c980aa029410c810100b231d4025830b071a07dc40281c7818e04d614d8c828203019c0348c37038e316a06ec05500020544632814f232100ae0d9850d00b2015463a80d90156012c00c81d7039210342038c3718b60b24033802b017607c463d830504463d8c23e8fc71921036e015806701b207ac06d80b70f3e1e6c3db8785106a0984099407983f215e409a407580f2016c8e2807900b608447aa82e5123603740008079004e016c052801b001e02fc11e815301b201d4106918105fe3e0c3c987990f5e1f743c482951aaa087c15984fd020211cc31f823f05a63ff40464101814a003c2aa810103660732159c0a50036003c047846f03660aca03ac05b188608f40a980bf004e016c8c08f830f221e4c3d9879d0fba0a546aa80751a5612cc6964075843e006c007807505b6139c11f863f08e101d602d801900ea01dc0dc88bf05a60b5c1c88dad211e380a11ec05b00ae366c2598d9880e70b6c10f82ff00e61e7c3ef87e7047a098c1aa838107b101ce16d80728723016c02b8d771c2a036429d42e580f2016c172438b851a195a172d1a3096612b474442118536083602d8c42820712bc60240dd80f2016c06e8ddb0206374c106805b096e37c2106c29b1be5040e000805b00ae03746b280d900b2372c07980791186005c7c182ff0f221fbc3d9853b1bc6040c0d9820d19f633ac86281a91b9a0f6c851420d800201e406e805b020606cc07988c300b2372c7c187990f120bfc05f80a5001e07367cd808c8207016c02b8d6501b203cc46180591b963e0c3c887b30a76378c3c987dd0f5e1e7401381010aaa37bc02c805b1b9602fc05580a50036003c00c84a9096a229c6f981cd08de11cc6e384e70c7e087c03a823f19f60b4c16a84fd011a3734164908f080e078206ec00100f2016c02c8057017a0594081820d05ca07ac6bd8d991b0603747c187970fb610d410842e580f200040b2805b00b2015c1728e331b32397c06c8f830f221ecc44c8f8f1d350b9603c800102ca02f401380dd11810ace2aa8100841b040c03c80bd0002009c02d805705660374172820d1b0d0b9615980dd00f212d40818001017a009c106805b00ae0a6c6ce42b380b6433473841d1817a017a081c0790002059405e80a500b6016402b8017001e06cc0dd81b5020638cc6cc8d2b1b7e07ac04681a905a60f6c0e88f7f05ca38847268fa3043e0c1415941d1802e06a41ed805700b6366402c8e331cbe1eb47c18fa90f223a0c3f790c521423932081c001037606cc03c8165017a016c052805900ae012c00784a9096a1e840818d871af6337c6c78d9d011e023427c82d30536365c6c187ad00da142c7c187910f3220d43c48201064d040e8c081eb000203640d9801700f212a425a87a1036a06ec0b280bd004e016c02581d11a3634bc14d8d150f5a3e0c44b8fa90f221e4c1c8838b1a4a1ecc86288991a1e01ac08181d3106a14fc261862908791ec62f3850283a3) (ReplayFast.packedGroup 6 0x20444278f2d06c13d7e11c8f5586660bc279fc333049a0bc2796c7050abd3c463678ecb8d2e1bc22e8c84f0ac109662ec840504b217446f942598bb210142e882588c27113c31e42599bce184c2ec82bd04b2227c25f82ab1b9a343c75c8ecb1e5203f4796877d16fe2afc312833b07663c4435d4f2d96562a7c312833b0d76222c405910306c20ec411c83330d560a8a765c7790ef62c744df8a970c4a03f467d914d0d75184e15585d9113e12fc8a58d0f0c26379e6f38c918ef23242309cdcd1d963c3430980fd1e5327843be89c68c27184c5908abf16f60cec1d9902f1e2345341af46138efa2c9c817845d1116223c42588410ac2184c2784f0d95ee3bfe3be8b389d971dec3bc8dcd163626fc54b8b1d15e240bc22e80fd076e1a64837888a9d871b3c20887749d5f13f417c425984b23aac00f82e305ce137a12cc62b0d42195c32a8259088208ac26f4eab8c561a8432b4e878aa2069c2ee4e5f8a5a247a2e8c71f0e6a316c7e5876f07e217448a94d0f883a241639f877292070ccc37c48eb8e821a2a46ac4470a3e137a44fc5e9034a343a2ecc4050bce02ac45184fb815617646de84fb080a3a1c72744fb880a0fe4387904709f63a0a2ecc0ab0bce411c39084050e1e0fe4384889f0bb2065c7e584cf083e107472f805700b646bc741859900de3aac8d889031212235448288eb11f223ec30f903f06761cb429b87d111353aae471877b11d13a1e29183231cbd225644a87729d070ccc17a4e5f9f56426c0584e578e7a1c726cdc0a70152366a727c3330de939360848f909c7b159c2b484411f6138ce0d580a9003e1392710c4410acd36b64458871227d23c647883b30001310e4848c4311d534962338506815702ac6928dac9bc73cc41f24d259bc634946f9cc791939378e6f98de29c2b1cdc7944df3855612fc692914b1be61c9c39e873f1c07380c3bc877b152e2c2458f8b1d067614dc3128b649c07379c6c7877d16e22dfc55f85390c4a0cec5b24d8f96322cac5908b11153e14e46c74df3857236f47fc877309ca0fc4226844f08821c74058875f0106141a6f3cb2d0efa2e026f1cd251b9b37346e9c7790ef629626e6ca7d0efa298252fca870ef6297a6e5c3c1076e2a626e3c0f306bd36f600d8dbc9b87152c0114dbf842604a26dec0ad09c936ee22784e49b673eac37a4daf909e21ea6d6cda10eea0c6c1594da18a460c746cd4d9d846a089c32b4d9b85a200842724d998752365e07381aa9b1f3adc19d86251e3d360e455880910920d7c382855c9b0342d42ae4d7ba2b213926bbc6ad049a196a692c71f0e6a1dbc29184e5089a113c6924d65841227b26afcedd0e39356e01183511ab3153438e45d58e6a3fe22d2c5a50ba9355e29c902b1e5a156a68ac61f1a2a19125becb7d1ff135562a6814320c934ae07e80fb1251349639a871d18a30fc43b94c35831622843c18959125230d44af4c318d5e1be25bec7090ec90b9e29186f4815702ac17346b98f5e064a055c0ab0bce1ae2055c4d3099e2df4045840d034630c416880ab0622314266fccdf163d346e81987591f25345682986ba986300641138fab05f12df62f381a50d733b2c2ee42e798620b9c2f385dd0e26345425f82ab0ee61dbc20886cf15a61ae45a74b4d8efa2d3235cc6b91122208c7ea8ad90efa2b225a7ca530efa29aa569cb4f0efa2c0a173cc3105ce2b4a5b2c88311161aea572c72f1eb12b76113865885cf345417384bf0bce42042ee85350e260aac3b9876f08221b3c35c888b1122212c4118fd515ba2b943be89b301fa16742ae4ae5959e26c407e908695bb2b2c3be8adc85cf12fc2f390810bba14d438687130e2e345417346bd88b63c2a173c2ab22961d943b9876f05ce0bac20886cf15ca196422986bd0ab63c2c2d68a6e8d7b2134423888d10321af4381862507c22932572c2ab0d72222c438884b15ca1df45b18a7895cb222c4258a5914aa166c2ad84530a0d2b4e6188d150bce17748408ad281570b44055802295a729ec2a887170e261c3429a8ad28eaf0ec43ab4ad38bce133c26982ab0eca1dcc3b782e708220c6c168801302561b842478ad30cae1aa45b28ae50efa1dec5c04b65961e1df45b24ae5938a2ca445080fd08f6355a569cad30efa2d945728b7d1a362de2569cad3161e2c945948d1b867a1cbc30e8ffe94f7297c3be8a7a9a2b179c687c5dd0e1a411a686c3b3220533ee1db910299df11a412c86589883220c4454c31899e30c46358c41099e1dd418e82d1003202c266fc3c1170132b602382f8993b2d443bd8afc96c7116c8a08f0b0d362d8a648c77b163d05be0b7859d12e1323e07d80fd125531fe22d90b898f708240de4c3581fa30d263cc77d0ef22c12638c6ab0cb508b6116831905a131ae05382d1003a06a262dc7350ee5316623d8df098ab1aac32b4c318bce10141fa8c3098a3092c17c4c4f86620be2621c3b70001310618d90c5002e02c261acd491ab2183c6ad4c1d98322f243078c1c98631d9438487728b5f16bc2d8894a927b07cc7b147a783e61e9a490c54920a1247e22c91309237031c19549178a1e431a20dc30708351f6638c87d88f271cac3c942e5804e0b9245fc02d117d074e02881d2922b128c490491383ea457a487c723228d243618a90c2915b030c45648a580a62292453c5e9114d)) (q (ReplayFast.packedGroup 6 0x278e54f8a9b1526189429b859f154126862f387210eca264450e86cf133a343c8a584bf13c626844f449ef8c4a28aa4f4c77b13d626bc4eb89e58c4a1cc419d853715e9278e687914b097e26b43bd8f70935b1aa43aa49ab8bce1c843b28dcd13431aa462d875d07d2177438b8657132b0a3437c49918e7a1e841f487729127006c2f3899d1a1e452c12c8893132226844ca89e5138a27a44d6823b0c3a269c40688790d36191a4c8c5e7143a1b3c4ce84bf13de26ac30f86b5111621c44c88a63131126463be8a63132126ae50e86cf133a343c8a589e313562704312873106761dec35a89e71116316c7e589f71105224e00d8d0f2296096425f89f301fa27ec5598abd142a2ca454e823b0c3a1cc419d8361101a201c43c8787211214dc34b8699161e224c5964abd81fa343c2f3877d1bce316c7e583e90bba14d455e8d0d101e213c5604ab3964a1df45bc49fb81fa179c50e86cf1a1e452c4fd8c5b1f960fa42ee87a10a6a2acc5798b2315321894398833b15eb310435a4ab381fa343c3be8ab315e7187c35a888b10962b0622d855e956703f48a58ab31a1a203444686b50c4a2dda559cab3158218942ce8aa19b021ad2543c62514cb0cec515c7310f0d27ee07e914b1456299430f86b51116202c43889fb142e3e3c54f49fb81fa33ec53189fa94cb2c9c5918a990c4a286650c8cfa945703f48a5877b1456187c35a888b101621c46868a0314c708ec3fb4a2b97063ff456186251432440a50ec7750ede1c4c384903d0bb927ce26789f311ce297c62d8a0d883e28224f9c5e72296133c6e6873518b63f2c3b7841f07d21b3c3d089f311c6282605886af13ff0cdc37c49f38efa12fc53c861f0d6a222c438884b16c5277632d865708d241324e9c33b06b927467cf86f8939f1aac37c49c98e860eaa4dbc73720f526a655f898f1459267620381a51f511fde30f90b90c8e114c34b85070de21be403786cf064a1ad43fb82e083c702040f18dbf03c91d363a6864693271a6c8a0498b866e3eba4c3c69f2281228e16c902e8037096425f914b1a1e228c7ed801b130e26344e989d1135226e44e7899d047618944d3880d10f2223432386b50d321b3c4ea87350edd261e12c8fdb0036343c8a589871316288c5978b59155a2d54581823b00e218744d3880d10f21fec32382e10d2e3e424c5cd0f097e262c57f8a0b152208ec19d8993101a0d741d883b71d9e2c124c5cd0f097e262c3be8a1d0476264c4068aa7134f0cec1d9835c9327187c43c888d13e6191a4c7c33b076608ec1ae498b8efa2d2a4c3cfdb169e006e12c88a31a1e452c00d89ff130e27244ca89e9135a27944e2845d0476187419d83b320ea192a4c3c8a31a1e12fc50489871382271c4c489b70c3e1cd411d876f0f2e1b3c8934987897e343c451914b141223543be89a70c3e262c22e8a63130e08ec3cb8873110e1ad4367876f0e4e1cd439e89af13ae0cec29b882c930f264c4c38731067620b43d68537131d269e45189dc9317187c4c589a7139608ec19d83b30e6a29941ae4a098ef627044c489b7200a26924ffc8a313df266c461c77d133d228e2f4840711462df4461401ba296096425f89ef003627fc57a8a15164a2ca422e823b00e21874500c4f3225e192a4ffc4bf1a1e03f43be8b79166e1174515807109e620f455e880b1a1927de29a8a00803709644f780fd1a1e235425f89f7003627fc504845d14c62034426855f0e0a14dc3d6836104762832504c61f15ee2a3c5048735067608ec3b783610d9e28668a8880c93ff343c46a84bf14321174531880d109a157c38285370f5a0d7c1b083b3047627fa531c61f10f222347884a198efa187c25f8a1904763c3438f8f2f0e6a137c3b7844d089e1b3c38e86b50672222c508c80b06c128061f485dc803712fc12c8d0f13de27dc8a5801b164e2c8c39a86250ede1b3c35a888b111e202c4208a10803712fc8a58d0f04b227bc07e89f714c6280403881b31ee23e247978c5b09be107c010801b003e0054058825d012a04ac65c8cbd05aa29fe19b8cbe940328c45178a010e6a18945324a6396762cf4531873514cb42044064a1181fa298c500807108ae13ca500ca011a1a2842531caa11a1a2bca4fbd14b1ec527be8a584bf13de29944fb8a7f15061174038861d09e620f443886450d2e1a643aa8a8693df12fc841861f14c611744f7807109e620f441d8871110e3c4689f89f39e221ad24f7c9ef0efa27ca531ca510efa298a841ca5b0efa29e2840c88d20df1dbc36786b4a0cb13cc897913ea09f1b3c37a501b807e0252802c23b06760edc83a8796914717a420388a29fff11348ab4ffd95860ecc5934fdb9e7e137c7e4c5231f631aac3784fa98bba3e6e38687649f230c9437c4f8f84760cec1b04f899e5e137c01082cb06220c7437a4f2f8a463cba79fc44f088230c63558654913f11bc32c45d9807e023a12cc5d904b2175426f801b1f5630c212ccdf30bb209646f38405113e12fc6878dcd1e7e3e0e7948f5f8ef21dec4df4f3fa29603f47b18f0d1ee22a7c19d8f5f1e7e2c9a7afcf5f0f2e3dfe88383609ee303f43be8b7f157e1894398833b0766440c4068807111a1e1c35a85370d9e3b5c3b74f6381fa1de43bd8a97163a0cec3968cfb0c4a2034403888d0f0e1ad429b86cf1f422c22796c87b10fa) (q (ReplayFast.packedGroup 6 0x298e01e80cd0119224e4498dcc94bf0e441fc4a2b8bd6288e0438d2493230ffc78083fa91271e0c00d8991112613847af85ed080e2df2510c349121d26463c1889309c226443c1889309c6007c0d984e1035611042268021003602bc1658ff90e2a0ffc50fc7630acd224e00d85eb1126187c391914b1a1e411c3bd8779163a283c54b869904760cec1db911c91271e0c4494a19896212ac24f8e8894231c641fc4893934205ba3c6c80b10e20d843c6864a8f9f17942a1856720e2110402284708f071e0c7ed88930f06006c2a185e50bba065c40284bf08ca15b447680f3142229844d18a850c4a29f463d87cf111a2862508c01b11261e0c40284bf1422287c50ec77d13c128462f284650a8615b407988ed0bba1c8c5958625143a280468786cf0e222a7c35a905d0676222c11c8a10943f179423285430ada03cc2ee8197097e1df44768a1f1442222c448880b0fa60d8c21981bc94432dfc3128a1994321ad250fc23918e128663678a1c942b18c4123865691271e0c00d85e50a8612fc44984650ada03cc476877b1b9a1de46878b1d143a2a5c31286cf1431280681e877291db18ac350865491273f6c3c1c01b0f06224c6e688ed1402179450f8a15142d287e2f2877d145a285625f8a1d0d9e2392500c01b100a224c794801b0a861794476861f0f06224c6e684bf142a2bdc5008a16942b006c2a185e511da187c3c188931b9a12fc3be8a2d1672280611d807114022826229856693f70ecc50148ed9126072a473c7410e39224e3c18dcd0ef605bc3bc914b1a1e283c58e88e7152d1e3622980f30ad91e0e00d85e50e0f1c8c82345d581e641c223ec74308f913ee2f285430727011c05dc0430ad9006e05d801b15a502ae3bd8b02803713ec1c980ab00363cbc6de85d50dce28222eacf2f0f0513ee1c980ab0e3e13ec8234393803613842ea80aa85cf27ec16540ab8176006c1738893160a268405d8d0f15220cec8a58b010c4a0edc00d8aff0d320e4c05588ec87271cb457d84bf09c2148c7fc87750e7a104457c853d11361c1c3c388630f1a22a42e283930aea1d4a449c0bb0ef628323fbc8930fed28363be8b5093fb0d2420048dd86660be2173c8dd0177006c6de82e7017527ce19d919e817702ec6f349e38a72228a4bcc5371147116c447d141221e21ea3d7c5390af314dc5b040bb8036268400d8dbd01760b9e62d85d5141902ee00d8efb01761cf47fc84e5089a163a0e5cb7b0efa2c9a05dcdcd003602ec0558d0f229636f425f82e709ca1e0c22086cf0dce15e40e5861f0d6a223c43187af1146275c4f08eb713b5228e07e8f7113c627cc59547af9ec63d7a0e5c16f03962e0c3988ac285cf343c8a584bf0152148c7fc82e70de21c248b0829b053a08643d78193024e30d43bd877d1ee227822bcc57901611e0e2728441004236f43ba876f083e1c5438482cb0162458471986f507fe03343b185068af317bc7a540ab803636f420284fb01562df47d541cb82de2dec3be8d8e82df1de43bd8b1a81b711746ab40bb8036452c68784e10baa3fe4393873d0a463734271801f029a02bc0108277088210dc00a850901523bec25f82e70de215e4701806b05560ccc12e809105360a740e58191043605bc0c88783114608ec05d8dff1af235346848dc908ba014406d48a3926e1de449c45799a1e3fe439e814d0baa02a4057833305960a6c14e81cb032215e410d816e8397343c7fc873d029a1c540958129080e064c5be81cb07fd15e60c8821b0f0625e43bc897e82df16b40b740bb9a96380470e8e171a0635d470c8e1f01ea03ec18480bb03f215e43ca4797907e22343cb88a309e527ee3188adc93ef14e42d6845b0ab513ee2f784fa93cb011c23949ab88ba41b2055c4fb015644924d0cf3f1f9213924c8c33305cd2446384870b0d1523e629186f091db1dec5058aff16022a44473c23b0d320cec1db919c91bb29b43bd8a529127441c4d34877855640ba354c0fd1e5a42e22e8c5d110f5096639b87568037006c26984cf0bce3a1c50e86cf0dce1aa444982590e421d944c88ad31a1e452c25f88dd11ce23e45808af901621894398887691cf452c68788dd169a0ecc00084bf0c4a1ad4445880b134e08e435589dc91bb12fc55588ed154a1894058872f10ef11ec35a888b10ee239c33642598036179c44986a9143a1b3c12c84bf11ba2bfc58188e51415237600d85e711261aa450e86e71a1e452c267825911ba288c4888b5516b22ab4058823b0c3a269c40688790c8e239e34b89fe91bb179c50e86cf1a1e452c25f88dd18b63f2c1f485dd0a6a239c19d89ab11ca2d4c31289a09357287c510861f13431cc457a48e7897e27f44728aa891bb12fc46e88e50ef62d5a472c61f04761ad482987f691bb1dec51248938d52006c2f38a1d0dce133c52988e50ef6282453646a98036179c4ce8e8709a6224c4d088e7135623744e2877b0d5227b24d5c7210eca264468780fd135a26ac54e8b0f13ee2cb24d5c0fd0ef62b1c5b68d0d0b3a14dc87148e791ce297c354c6a90eba26544ee49a18bce1c843b28991143a1b3c4ce8d0f229612fc4d589a113f626ec4e189e5134927ee3908765132228743678d0f229603f44d689e313e62c3459589f78b3a14dc8718cfa93e70cec07e86250e621ad4445880b110633ec4f4c5371621) (ReplayFast.packedGroup 6 0x409c260845d1c02065c815885f10c221c43cb4e018686380c5c083ff1e060aac1be86bb01e6222c4258e0096771de4793801911e62cec552877d0a722cb455e86971e3e1a6c5954f1f8dc21bc26d6c77d142d2d36303876e90ef36b486740199e4e21dc00c8de7193a373430f8f1f15ba428c3bd8b4d141e2c2454b823b0a6e27ca851cb670a6e084278fc407155606940f14211957e44c4472401990ee3c9c0e78b3b1bce1de43be8dcd0c3e2c44108853700322c640f18a9f067643cc78f885f097e13047cc8f0d032e428a00cc537080e069400c8aab15ee2a7c22e833b0e664442851d1610e1e17bc20389910026008423984fe96773c9c63c41e3883a1cfc59d8d0e8033458438781a50bd2428c2038d251e060ffc4c88391002608d40f1801890ef3c9c20387250686455c8af8de722c2409c64e916f0ef62dc45b388770b4225f48c0c3d3121545be58f8b0904224472876c87510924404876855ca2bf455c1a187251e4e101c63c87790efa458458c8b11165a2bdc1088876a2b70eec1dc896ea2af101c2f487250ec9454e25f902ea2a3203443c8a092171451e399833b113544e62608f1ea06b441c85c4daf9b5e42e2278d03509e13c7e399853d1e3d1e3e3c78872a10313048404a5f8692297c3f74d25880e007469251318e66449e19d8fa6a23b2c4c43b8af0a21f116c88850f386761ccc44150f1906621ea78fcf1f1d6d43b6079823906f9438e2f68ffaa1bf114c32550cf8c3e1ada866d0cf1321431e3fe887ca1772bd444e50b5934e441c88050b18476447a854c45b1f1d428e30284cf0bbd42862908608a137148c7ff84e4a10340ac83fd14f0d6941d60108552a0df157c6d7913ea0db0cec1da90f29f1f3e3c7b850538d364222826c5ed034a43b281ec4c109e1363e11d89d2897b21ec41984bc9aaf0f547674877898211740ce8d57109a065c446887707fd360645d8470957b16b445149ada006123a221c45d033a36bc32642e788ba223a0e7c407135a110c1a18abd1b02370417381cf1b1d409e786877b15e1401629c90f09fb71cbc7e5c53722213f2623d8ea09f5f152c72b4fa98a4213827cfc54b0e393e4679585c684b7046c12d837c9f1f217c425819c9ec73d8c02081e48887110c2f484071b813cbe29084de85cf0ffc1fd831b05cd3c2e22b8f0a9c3317cc8374dbd954a1de43bd8b1293df1b9437848eb82822d2a458d0eb0b8d20fe36785c90be61dba221cdcd157a3e3c221883b8ef22a9441d85ad0a72379c260883e90771de478644439f1e2af47978d8111622afc59c8e0316e22e0419d8457098227bc0ce8b4310761cc45bf862b088520ee55f833b170228b459c8d8116aa20ec30d862516fe110e4768eab0dc21a8402388eb088610fc6de483b8f0e220c403883b11160d7427982d90d7527be59c84c1108e3cac2e285f3229627bc5bf48b18ef62c4c3bd8af1152e0cec39683b70b66379c2608457080e06746ab8851109e065c40888b11c320d743a982390d2e195a7c7cd8118f2360464e4f898a7213042d6883f88ae14b42ad84f1107e21327b8c5390b8d3d8e0f081e50196024204bc141012d0b9e17382cb1e97004c010846e9e5f101c3908f119696224c46dc73f083a0d2468791630dca236c30485850e393c0635582530cb523ce30188f29d0f118432c4e3387822a42710c5b51b7d387e52c83bb148138762d68abe9c331c6431889909c2f16e457e4e0396e214e45a84e018abe2d426ffcdff14fa16b45364dff8b7216cc5354dc78b662a9a6dfc97d16f316b44b7493b96c624ec49f83bb129528ee5368a53077628ea56ecadd16a92d0e5a185ad0b7236fa161cc4107f1006600c8237058602c25a1cb430b66371a5a1cb430b4e2d425b1cb5916f22d8a6e3c59d16cd36fe2d18b449b7b1c8475590270e8208a46a54d8f84a20df26c0c4070bda37026bccc4107f535d629486089a9b150472b4d4b880e31040118d2583422642681c4071556068468149718b7a169c4b84d03880e051c5a54cfb81521822620c34f06a2008a61ac72d0e562a4a5becefb0f052de61e083b3077e253a5b1cb63153d2dde0f081e50196086a5b1c3b512cd2d661db83c3078225325aacabf07662c825a9c31105952d3e18e8770969b1cac3968ab096970d2420e873f14be0eba59dc609166f14a43b84b2f815e1822592c465161b110426f4b038e420d3c318871c95eb14d43828dc70ad92bce0cb8ec095bb0edc1e08a9695a71a443468ac18a4e121a55ec72122c12ace0cb85ca95570d2420e83fa943f0aac449c349083a0fe242bc44109c515f62be885710bd07160e281aa8f073ee42cc401b943e224c50f878300362aac6f34a1f943e1e0c6f34aada20e4222554c32f05411e0e3c1801b15522aac79784e0955717ac79784e5089a3882554c783143f006c39185430bca177439a8a00935304c466a49a18bca41fa3fbc4650acd1e0e3c187f7112713847fc871500361c8c44985ed080e1d92472c9a91641224e27184e1003e148c0d58e4f088211340108a1f13211fde6e6878300361fdc38985451ff213923fbc7831126006c39185eb0eca411c4d08aa5097e343c0e5861f07b61fdc3be8a9f1da20cec11d88e50f1a1b3c42f876f1d6e1cf458847f7964228b455f823b0fed2a965b8877d16312a863a186370e39))))) (q (q (q (ReplayFast.packedGroup 6 0xb5416d8d109a13342416b8e06a16b068c85a51458a92451279fcf3f09bd47a618882c8a3cf0ac41f051e59c22348416d8e54a3c7089c16751e186860de28efc0e71f71352e5b08d4b16d9477622080229a77138c31784410cb1227e0098021113d31168ee8d491a7631128eed1db18a605946b351db82a2054c63245998a4e16628ecc44d09b9475e0a383aa9b8f16e46e34e0f8e361c6470751d58a4a12228e9c3412289437e2f490dea3a304fc0c650df8aa2068c86f91cf9e5e178286fc5e921be177426f81a3045515e627c8579169147363a18e210e3945a621f9168a397404c0c549718b7225c28e4c3ab238b03ac38e51bda2a20f046ff51bb893612d46434d598e8a35628dcc6cd0dbe0b228dac6570e3218bc318837d2363042c01151a3868a0d1c0114e21869638828d0ca2d0b5a28928cfc54921bd38861a680229b7f38846df85bb16a14666895837d068a008a5afc55b033a14dc5af5035823e0dfa813d027206946463a2854d069a1c728c1c5ed1d7a008c08685688b23050482885910a9612228b7c7451e99442e045910aa2bf05041d2515b82220dfa8abc71b074d387670e8aaea2a3385c58285ad1641385e2d98e16a29f399c72a842b1bbd44e621284271ba904a6022846f02520d0445d5135a2b62aba071c0e301ca1c72898c0a90435449e10980b0a23b17bc28250df8bd2176a545c33d06762a2a3d3c2230f4d42d62a885dca157093432c50a380fe0bd281ad0351609409e813859f204e16dc4ad502795f216ac4ac4f7fa04e16d47bf5035962216844b34e339c661d1c1db8a3a92d716cc2de896aa04f2d142d4896e9eff16744b94f1ba3420d72788c13114053c167dc85949cf32a744b28131161d24ee30f913491c71d1c49d83c5077a28da470c2ab1cf1000647080010776238a760c1a50bc139e625f86ba9c1f11446204e01887e122a6d7cb63127629841dc8a469a9713045994b5591561d4a5a7c1311b112c1e19d90b0926f1ecc1bb48f18a7214dc58348eb9b5e0672474cf051c351d2e3a588e891cb14e482585c691a30cec8884861883e1b9c3b848058e66449c4c7474b91e2242227cc5390a7a2d120e7c41f169e0fe205dc5ed0ad1006600c81cf01763c9c0b78b7a83c7453c76040bb8ef21d2c00ccf271bce201446883390e3600642f680bb03c615a42b380f30226114c4758af30b7a24da108d03506b9078e05d877b11d6084400c861f100a23441a4834306a21c54387871b1e4e2b745078b1322c208ec81381e309823d0446d83d91cf1084605d8019100a23ac27c8860817720147938d4b16e223441a18a7d145a08ec00c85ed06920d441a787150e1e1c6c0e78b5511ca084440691611e8221e459c88db07b242e42608e0f08a602ec12e4d4b9e4e2014468834314fa28b427c8018900b20145becf271bcd2bce11d8f7f2171236e7d48b7c900b1de440245c98d6a453c2e44805803220147a088d106920ce438d8f2711d62d8c78d88da93e7116478648058032187c46883490e1e0ce479388eb0efa2c4450b8a9f22c23c3427c9139154913e6468871b0bda0ce411d83491e4e101c40281a50bc2181427c811316c6236a27cc5ed0ada079427c88c491b717b446d48eb91a20d0c69248dba2a20d72468cf271bce006457988db11d617b43918f27080e187c700877b141e2c4c8b0823b204e13040f185410e7a23448668add1a95078e3bd8b1303c62c2429e89f29c331c5c2a28ad29c03187c00c8af311b623ac2f687231e4e101c516823b16e2458459c84c10422150439e88d1219a2d546a5c1971c3108465b8861f16ce078c29e821096771d0438e843d8c6a10f2136c63704da1a4246dc0191e4e37342f688eb1e4e101c08f837d03b2236a50fc45f0ad923ae3bc8a1e91a3234448785411e8217b43918745080e224c4758235023a159c45d8d4a943f006459d85bf0e46101c78880191c0215047a08b3b0bda1c8c7938a1f080e37345b18de70efa187c39e9161142e4334786823b032e130470cd08110be222c70c85c8a10321c4405836306ba03cc38190df0ad9380659d85bf03c63c9c50f8b3b1c02379a78dc23b1b59380669280190e463c9c30f877d22c22c4454f8f0d067644e2692cf271b99340e20e873f14bd2d2e58c83b315712cee00c8f27154a2bce0d2840707f61c8c2a188050ed6433250fc0191e4e101c08f837d0bda46bc46d48eb8bda418468148db849e091475e85688f67091412780228c2f185c5ea47978e8a0f347a640198032073c0b780190e97073c79381ca80331e5c59d886116761d2c3d98797003223cc79384071bce1dec6e6861f162608ec29c89f3069223ac5a588931a4a257c46d80fb0b6e2f5c8558bbc93e72a5c56e872d13e521863bd8a0e8e971ecc3cb801911e62cec1a187251e4e101c6f3877b0c3e45845899027223a14e422e874b20de1914079887306fa3cac5798f028f672cec7938c9c8f2f00644798b3b0e7a3c9c5a88b711c061e5c7938b810c3e101c3d98a7d0ee21dcc36786e70be63c6c0cb85c710be2184405888d11ca287c35b47b38e4a1ecc0cb877122c21b3c84090268f2f2cec7938b810c3e00644798e03145a10745908abf0f2e29f411d88e5067642d440387870d2e1cc478f8b7e8f2f2cec7938b810c3e2d4400c88f316e228b4203872522c2) (ReplayFast.packedGroup 6 0x15c069821a80af0a14148829d014a1c240a78c1900ae2f845d28bd701823e8c3c88f690a7e300c6ff890ca51b0a745c84c9d98f22d9a5f9c0c1017e2fca63cc77d16212de627a912f0c9916be381835c814b029463c85af01f616cc38f872316f21c7c4be45af8e3e1c942d785b314f931e664e871f0e4631e264ec71f0e463272945cf590c894a26606804724f94a1e25684b3181138ce30e8a64947738cc51d8aaf07662c12942c32f0de94a0e07e89d6814b1c8c38f8b430e1202946ffc6071ff1029605287230e3e2d0c02b80b1065e1c8c38f8b4300ae15667e786f4814b02a405380a50e3e1c8c3928dff22a21564893877b0efa4a0664e91a181fa27822acd28100c603cc0ca87250e3e1c8c6ff875f0e421d849418b5116f6156407e89e113fe079c03f8081052a4684236823b17a14a0e38f87230efa4542940c71f0e4649fe3bd9150a4fb1c843918eeaa4ef015c384870d24ee3b842c785270de149de02b92770161275638f87230e4a29b44b780f713a949ee3be8b7ea4f31df454f5277865e3f3c37940578e121c3402b805b0b2949d656886f0a4e729cc07d8972a4e3260407d8a84a4df11b45ce49bb8e461c9457c8a5501fa26ea2e4c4c10b9149b619e926b85620f92934c07f05f1499e391840d200d113622685d309c9499639183ab2392243c0a351178d9e445a345c6e90d153f360098fcca4c700f404a4f1f8d4a3c7a930c77b12bd497e1e0895ea46712a472e47f78bd61fda54aca95004547d637086a10de12b4629491f4914f135c4534a838a52148480e447d9c4211f2526c54923b1284e5098b2905622b424fac9f5149a0ac45414e4d8a860d240d38e4ca45315048abc74502821652828c7231fe717943b24fed8ec60bd272cc5ed245100d601a8e589e3b15048308567008a3fb2754c54120a11e3e29c861f08ba1914260878e9d3301142b34e979e1214dc78e4d118a7a43ea03cc2c107fa0fe438c80ed00f21b32494c6331a2106d649481b50372369271cc5ed0ad938de1e48ff283c31d843af81e0925306ec0da4927925224bc1dd89269c631c9438e42678616099a6c2c71322ad09b63a0826d2466008a6a2c31d05a1350635587d69a7f17ac2b74ce988b21912629c7050afd22fe45f8e371d2e19ac75448bf917e38c43308e38917f199c3318e988393072466341b7999a35040db8d48839335140db8d3e836b33dc0da8ce8805b00b416d81c9117d312e6c28c4b02ba056c6454c4b9b0a312c0ba8c529b0b05cc0b881591b113126624817302b23612624cc4902ba320a683c4c11a0d49760718122a4b74344164525987ea403a92bc52122c949568688f0e9fdb037c7f652538352493e008924ea3270cfc1f141fd82ce07f4134919318791fc611082d50fe1494659981311545493e00f84709ad7008400f83531175277e0a8815b1981270e6b883831ad524b64ef892d0416270a7e8c0c51fa1493607381469def00dc77b524b819e086a924c51f088e123a923c00b11713cbe2208f2e83a7147436b410183a60402922c6990cdd490e8b682a0a483135c810523f82fe2a3e06f8148947348fc54783c1147148fe1dd83b714a148f607e9102a47717943d052398282064a91bc04704b948c61e99230a46b100c1be52338c6a120c348523184a22854766865706f611140228107004548be08f9094a45b1c5c2ee85e1089e3cba915c52109b948a675e8566a44f1d8c2b452258a9a16528f0c61f10f222348f08646837f0cfc0df84130f9620641f15223808e47728cfc603233d3cc679885c6a4432b1459583b31509487e75c86890edd487616682c9046a1b1a90dc62d0d91246636d86c88987179426148fb92320f0447d521987623b3a733c38d1ccd485e20890eaa42b3c5c0de5213834a101c1fd4f9983323e62908d0470031483e24b8e90a41b1c6438883aaa4170cf43c3520986721e1a0eccf2703b1481e43a888921124786867823905560bc281bc405206d246e181891a883707cc20d511d811644728adc40b22b53b062f48ec0a08317b482041d9a35e076212dc40b04b536863618da083ef10140fb48bf817222fa85ac5e9216902d620191e080e702d4039453f870614fa45ec069117948160228f070249480e1028f34a40300dc03251ff90ea19328fec40904920dda8fdc0fd1f2d47e62048764839f1dc418e81cf07fa03b40d54fcf8dca3f3a8fbc4cf0bb53cd629c80f90aba3cd47a451f5862e430a8f9c77b153947c60a1859523df47542c951ed875209ec1d74a959c42356251fca3f152a295a89cc13d07552a561db8a94947f0f041dd8a3e9e0311a47804e4b8562392a72cc0c90121387e31784630ca9379689c8e59085e37926e3c2b11fa936be56e8e1e988737fc8a883b31b8d2d8e32d86570c5e11ba3a5cdaf16c6238a000c74b00020f046214e339c6628ea8f5c46b1e01453638c87110751387613582368d0b1a1438e4dc79b8e38727cfc5430a8e06c26cecd9d05a1390e20685ef1b81227e318889e9c7f008c0d08d789c27152c2284e0b869245ba704c7451f3d34e617b82f9065a0b4216ec2b105b9348e7098d2305b2390a61ec26918ba34e461e4e07a29a1ada702c11320e122ce40888b30ea5345e23185450ad9344636c86c89a0f341c70482d71c0934266848e3f1a2e0b647054d099a12)) (q (ReplayFast.packedGroup 6 0x33142528cca8ce319d43384bc98e7e107420187710db6297a5e1cbc3232e32625e1c491092e32a2538cdbf14a316cc2de85b912d927c61bb8f45008604924a0c94113e20f0c1df8af693e329441e28a6693ab1de493040f5866603d24ddc16f039526366d68a2c930b1df451641b5836a34f24aec0c71f0905de0bb8c651bbe057c6b34177a32a05840bb8d6082e71874922416d82c205b40b98d36926b24d416c82d519b524d666b82d71add24c62c6871c9247248c498898d01f62612498c0f701f227c2491c935124603f4498494b8bde13fa4a4cde5229d25064b489410782255a47dd29118311f8e7d187e322e1235e01e812a8cc319843318667182d19865f2866117b91716020927c81ff03fc24d84b5173d09a629c904b0b8907f607681a882ab09a461e81fd1876055462348d3893a124464d48cf894e3a6a27bc4f70b9a495a452c6cf1f6120be2a088e68fe73aac13b82a4836f14dc2cf855c805700ac0db477f898241fc2e2468b8562206475d46658c4a14f453246418d2e128c8e046238a263d820e4cceb0391115622a862318520b54616462385ae0b646344617914a20bc48944559856319c16d8c7686b71cec319868a86af15242f143538042007c1a943258492456a172c5eb08ca463482e42e1803e153c0d4902083ef008c0d38d7883c3117c269850482cf0b0420281f7026f0bdc080c0cd011d03d6204824905e102b63018fa0800303d400040a58ef22c22000c00101e604dc0b383c1014a02b41ad83b7020226ec3918af90e422c2c22d8bd718161d843af81e7007e1c84391872508da11cc845802111ad04061d8810102d71de454b4167826e0d6c0568001076203cc3af87210ec21c7c391872502ce03d45888b27160a03f459089c703ce116c080816b007e0784604907708e6008446b910b08d907863b0875f03ce1c7c39087250a5a2bdc84586f911ae0a5c00e91ca82d7185c5e1410182021be207ac0ad000203d41d880f302d503d607a813682cf04dc07a8167000203cc1d880ad02d70a3c0ca41678002029447d41018e121c3c7a681410516062a07fcba902d6306a056c001014a02b40b38bc8815b02b400080a501e61c7c3918725180603fc1e0895901fa24940f08197020217cc39189591292116c3018f8f12b9040660e895e81ff1c9461080ac81eb0d6c0528bd6815b000405280f30ebe1c843b0871f0e461c943f9894b12de25fc46988cf06b60d5c17280ff01ea079c03780ad064a27543208101017a188c5ea82ed1272235c10e8225044e0a441708bdf17da017c60d87f90f2221c43bf845514e119061478bd682030c943b080f30ebe1c9438f894b05ca079c037872312de03d407f872112fe2e44176893911ae0874112822705220b845c98b9517521fe41828871226629c422a8641020219944414a71860a1c7c390897f1796192c32f81008c4700043f987250e3e252c1ad80ad13aa031425487250e3e252c391896f01fe017c3c883250ec203cc3af82e503ce01bc07a88cf11a61c844bf8bcb0efe188c538893921160bb42368bd097970c943b0875f03ce01bc38f872112fe1c8c21b862114e224e484582ed010a11d45e84a7185c2431c32549d5978e2f0c1478291171e12d45e540ad80021c9438f87f31296029405688fb979210bc5fa47f38002059c0528bc885cb1c7c4ea80fb01fa24ba056c71f0e46259c07d8b0480af3e743f94001826e000438f872314e2015c4b783bf1609015e538814f06b623ec172800100ae0ec4384870f0e3e1c8c3928b0514760ecc0564a7180ae000437a80fb01fa1c7c5388bbf92fa1df44b34a718e3e29c43be89c7042646bc7e74a7193c207641098fce815b3d340a0827f051602b247dc0010e3e3272000c001026f1c9438f8dcc815b2e445f98b91026e2efa000c057179a0f041db835b17c2053c02b83b10e121c3c391800115f22a447a6814120b61be418f827f051602b45c88bbf016604da000c3c117c2015c38f80fd000229c447d8eb3137500061e083b70e3e1c9400089a51d67084c2ac4a719d660d6c5f083b10e121c3c7a6905b063e02b405480cf14e2116c352827f17a22e445ea8fbf093a2f4a759c3c1076e2f841d887210e121c3c3918b0b15322bfc7a6905b01fa0c7c05682131381300e3928c0307863da25f0c7250e3e2f841e18dcc97c31c945f08c218ef624fa5f0c3c10ef2257a4a4c7210e4a2f844b083c112912f86390872507860f1452d4bcd8d2e1be2056c7090e1e0ec47a680590282015c05880ad0de9166680b8592815b02b4384870d1dbe1662172c0570df104de17280d91eba04da538cc1b17b22ea424e84a9251230520b5c49d1829015e0b5805701a649da0b5c16b00ae1c9438f8a730e4229c4052869f183d05ae38f8c9d06b6015c06983b1014a1c2438f928f02d60c5447d80b11dc23fe20b5c7090e1e0e9c13c8bd680af015c0b58be106b60ec4384870f0e3e0a441428bbf07562f349478387156d2f861d887090e1e1c7c3928a7314aa0eec14283ab147905ae02b816b029e0ec4052871f0e4a060460c8ba501824a4c5398a5507760a441428bd717c23fd41868eb318414a4e052835b05222f5a948c49d18254a3e1db83c1152505ae38f87250522300c0b5928d06b629cc7b4c3c514a9300e38f8725128a25cc1e0895a80af) (ReplayFast.packedGroup 6 0x7a421780c30f521e24195409985f602740998cd3003a026c04c86d904ed02661a683810266334c04f8cc7013a026c04c8bad0bf632fc17e8301197a330c360839f07420e5c38e8cb3198203bc65a815f184a06041458cb719a2277c1e3415f82be1d440148cb904fe1e02099c09f198e026c1818cbf05060a143c08c24813f027404d8bad013e332409c8cd3061e04cc6614139803e007447a86870d7e0d34307413385f6005c04f8cc90a3e02c404e809b003e004400e8bad06120c0c09c8cbd197e1b14486813304ee19ec3448281066233041648d5b016a1d7463b818b0e9504ce04f8cc90a3e02741848cbd0d8a026c5d6834d0742356413989ac813f026c04f809901ae0c141c0834d0c2e330c1cf83970bfa32cc660867f19a60c241818cbd197e42fc65c8283184a057c0148cfd026519fe00f8687064e15343a080f08c2f0d3404e809b003e2eb4187830719a632f434386c10c1f356419345fd87b60c141c0809b013e035c1cf8397196617f46128181196e277c09987b50f82183c293852519a6333c1848913197a0fd465a460f8136007c09c8cd30d0e12222fecccb0136007c2fe8cd30d0e459a2fec09b0606225c65f430581360bec00e827711ea19ec6698cd1060632fc1418304813b026c04e8cd3060632fc2fdc28505063344182c4351849027604e852719b5027617d8017003a02c404e82d1197a0bf453f409d85f6005c058809b003e004400e8bad188202741718277066e107460e8cbe85c719fc342409d803e005c0088c4107b6026c17d80d7003a03ac2a880ef1966139465a8cc9013a19743438cc70142185c66b40a1a2e60e44200409d84ee10748ba89fc81370bec00b801d19760bfc1828cbf197a026c04e8fab0595027665d830b19860c346698cd719760c1465e830d19a61b0c66486b10616330c04e83f5196a0f6c17f8cbf0136005c4868cb71996028404f80d7003e183c2e089130f921efc43684cd0bf610ec2b88ac1198d027665d82ff197e0bec04d8835184a0c2c6618ccb060a32f41868cd3003e00745d682d10d82108c1a68d590dd20c9c45e409b99760c3466985231992149c663843b0a52333c6658305197a0bfc65f830b1986028404f809d01360bec06b801d0dd60b2c16882e307b60fd465c8cb5043e170448987c30f921e1443680290bfa309430787fe98431dbc38886c69237148c35f90ca917b12746634897896a0a146684845999a12646634675853a0a0c347426780d60b547a741df8fce3eda02dc05b087e19d202dd1d5199a016c65d867b03bd04e617d83030271016e1338ccb0a4a060465b805b05f60bfc09cc835197d016e8ea865d0a4a121c2b88589196607ac09c8cc3018a305c45e8cbd00b632d2133cccb030232dc29284870b1232cc0f5857123aa19742888cd3185a04e61c6813904cd15d60c08575196d205e2598ccc8aeb057466640c5818203142ba47ff830232da3ddd0d105a11a8e16884e507b63f7a2fbd0b3184915d665b818118490cae181832a878f060465b842f1ed61eec40b83c7199907b606181ed0ffe22b229fc575199910d625a8cca864f149c24742b581a63f92131c2871981077e0ef8cd0830306046688ccd03bf12c4665418199b6308414b8cb90302330c185829f053a330465f853f084a1f9c401826319a6077c65e82d518d20c9a131c29719720604661829f198214fc3f38803053a32fc21281cd9236332a0c0c1810399077e29380cf00aa225a0e6ccdb00aa033c7b78cbd052e32e414e8cbf060a087c14f825f03be098c3f28f7d056a1ac47ba8cd30d66332483e84471df61a8c33a803b20e211ca0c0cc210a3e14942848055019e3dd46698c29061a0a5c65c821f04be0144664806d199e332c0638181198a42dc14f81df04c61f943f687e7106e21143d284350bee3b520c0ccb9043e097c06781cd053e06040ef8cb304c63d5c8ae41df8702033c65d8cc1070e32cc0ef81810022019209dc0c71995001e1ee819e800b0014003813a99b72f7466346d185fa1b4266bc76d199d31de1cf814d10b703a48e24741863e2eb400e80ed10b61c746ac874104ed216e00f801d063e19fc13b91670eda35523c0c4a319a1161e2888cca80b70fd402d85251ede02cc18d8587197e034485f8c25197205643c08cbb1f8e3fd23c0c33111b1161e1fa85770a4a3dbc5d6878119923b942eb8d9b0b0e06c4362885a8f0331dc1fa85770a4a3dbc5d68781199931ae35882d08f03013c1fa815d0f0206cc8628c6b2126004400f8633239931de027907d23aa332400f8ccd218a05740d9878098d3332c0638c2898cf0a4c660483580aa034405841ed83da0c0441a4c3d9176427a616c76d198530ae17f8c20801300241314c29853a32fa610c28b197530761808cc28da30b5419446278a421132007c3f1001e189c35886eb0da2334a60bc06b234d300e8498cb4893f0a5c668849f19992fb62868cca97cb175c77d46638cc60bfc10e806b00d2001c65e8cb51de609941fa831b05a61fb416688290d621b4a10ec2ff00a222e43d48cb11e9e0874111886b19720b4c65e86d3001e423c78786b107e226425f0c49919992f766668499199506160c28bd5984a2f362508ccc92bb088c4ae8bcb80ea331a4aec223061a0a5c65c82d504ca197483e8cc90d6625746654675999a))) (q (q (ReplayFast.packedGroup 6 0xc8c661831d197a0f741118317197e04ec05180af00d2026406b801f0fca1f9c7be87c10f4a0adc0cf85130d62002a04dc0070006334c1908cbb063a32f41118317197e04ec1918cc3015e039c65a80eb01d202645d6865d201a331c0e187c704c9000e0038003197e0c441898cbd1976026c3f2809f0cba3dda04fc09b0fca001c0018cbf062632ec1888cbd04462f2c0038003197e039c18a80e90d9e02bc00f848f0b0640a204dc0e7196a001c0018cbf062a330c1888cbd07ba0c4c65d8223014602bc04c80d7003e3df43e082b7033e1ac4359800b8b7e139466440038016331c0018cbb000e02bc00f82710911002e0018cbb0016309402680e7196a001c18f8cc3063232f409d80a3014e01a404c80d70a361ea449e8789036607342158425196e3fac660400b81ce32d4003800319760c7c6618319197a0f746618181196e10ac09d87f104fa32e2001c13b0146001c05780e7196a01a404c801f0136333c28e8003184a002c663815f027632c460b8cb9197a0c6c661838b18cd002e09d866b1962127c65c4003814601440738cb500d202643d288310f523d5c04f8cc70cd601d445b800b00060e0423f8f5b0ae2053c0a5409f800e02bc07580e9003e2eb404ec679086a334204dc58700a204ec051800701ce32d403480eb01d2026400f87a90f123d5c04e8cc3013630940c088ad196d026e00380af003e026c04f409d827602bc18d8663197a3344111895d00ea309404e8cc68147001c05780e7196a03ac074801f03ea07a46678cb70302309404e809f979a331a04ecbad086a16246688673091d001e0738cb5003e02745ee8cc7000e07d4667809b8b12121a003c017013a02c40518cb7215a027c66982b5197e144405980071986026c65d80e7196a01a40e9821c8147027c669858701ce32d40f481d30266332404f8cd3002e027405880b3013632ec02880690132035c00f801d01461ea43e2886b182e1b5c65e86b10d45074e5ee8cc7013a007c0afc65d091104ce66d809d003e121c04f8cd30a2e005c04e80b10166026c65d805101ce32d403480e9013215c42c18ccf03ea170405188690c01027e00b809d016202cc0038cc3013632ec02880e7196a01a407580e90132035c00f801d175a1da43b6871d199e07d404f8cc90a2a170405187a90f561f144348f570f7e244c30083db0ae204cc1688cbd1f8e3d42099c6b10c661334193843b198d027e35f832a813b026c65d809f013a32f428480071986039c65a8bdd198e149428f8527199e332466981f50d661fd204ec0e7196a02740fa815e813b027428f8cda813b039c65a80690132142404d8cbb00a2028c3e287ab0f7e027406b801d199204cc16883db1226057e667852519b504ce6648cd30a1201a404c80510f561efc3d4886b0d62415c09985c1199e1494663866b0da504ce284801f00221334264843909ce11c4662409d8a12035c00e85270a52148c6638ccf19921704489843b0139001e04d8cbb00a2039c65a806901d2026406b801d082207cc0af809f05c61f1400385090a4e14a429187ab198e333c66487bf0b82244c21d83dd03a61332003c2e30f8a057c04f80e7196a104404d8cbb01d603a400e8bad000e19748068cc7038604cc65e41c383e6026406b801f04460f7460b8f77033e144c3f285bf19923df427286b1056d04ce3748132800f0b8c3e2815f013e039c65a81f30822026c65d80eb01d2035c00f801d06020e5c0e18cc9061204cc7718cbd0b7e001a0e1c01f02be0e5c04f80e7196a02640f9809b1976014407480eb06020b8c41387c50822035c00e8bad060a04cc65e876707ba24f420d871d033e105c1c783890c36170c44187cd085a070a182c051175a1ac43b3871d0d820c121cbc15f013e039c65a8069013207cc04d8cbb00a2007c07480eb06021eac3df82e30f8a104406b801d175a333c1cb8cc90b82244c1ee8cbd02661b04358871d099a10ec663858d064d0e5e65a83090657139426f85e70bb90c2602886b10d860c163d38cbc86032eb41808ccf0a3214546638cc906070c9c48d893086030bec5f68cc685f7162419342e382be027c0738cb503e6026c65d805100d203ac0748099175a028c1718ccf199614342858cc719921624806924885c7143c665415f813e057a0e9c6b1026632f20afccd301ce32d40f9809b19760144034809905c60bec05187a510d220c40af857103a6331c335924708fd074e2b880e7196a07cc2c48ccf199a245c665415f81ce32d4034809903e6026c65d805105f61ea4435801f0602333c0af866b0916331a0afc09903a61ac40af4301813632ec0738cb500d207cc17d801f1fe2331c335830107163302180c301030a052a180c09b197619ac0738cb500d202640f988b485f703a4073851d0a36145c6678cc71992160c92442e38e760b8a0afc0e7196a07cc208809b197603a404c801d02bd0b8e32e8cd301ce32d40f98411013632ec07580e9013200745d6871d0c66057e0998cbd0b0e305a099c2d122e60b2a04dccdb01360e7c07480eb175a0e8c38e8143003e1a04193848f0a4a1dda04dc0eb01d200745d682770136331c061c6810d121c7204dcbad01d603a400e827705c6039c65a809901362f5204fc0c51995027626683db18d5026e669851b00a611e403481810cea0a1c65b8cbf1982) (ReplayFast.packedGroup 6 0x325a0e2c1c50d1212b42528c9e8d133a242598c92838b07147454685a35639c2341c7110e320c22340c11d021a10f2307c61d0d32167c307467f8232418233dc6030bca1eb446a90488cf343c47584675847a08c2331c5e92421188e1dc84130bf9185e07c8d488c2b18147fc44bd99d2116425e460f8b5e3c22306c1970bc1180619c889c8bfb0cfc79b45fba2da05522fbc3a70752365c05045c38e7e2aac1a4841d1b3117062d58b4e8b5f4394426458d8c3a1a6c33645878d3611ec74641c5838a3a6a2c1c31f1d720fe22bac0fd0ac106f607e81bc8ae702c430286eb184114fe39f91d68a3f0be417984051a8914762d3896a8a3349d437c45138bd6159a20bc417126a3362288c62b11cd0d4e1a990028a13165406f8f0489e30cf41b0431f863e09da272c199040a104c7a4903b2325133610b815489931874132449f8db61b1a11ec54120c2159c0228471003e111421f859502fe3ee411e890e891f0cfc44e447f8c06248223ec23b10ea20242d7864687a30f4486e444d8bda079c0ee84071f3d10ee6fd8e0d071a35c20acc15902ba30da21cc1691fa110d60e9863d1e26004c091442f867a3c6a215c6992339109664b84eb1929106e66e8d90882f01bc49a8d6d05b635fa1eed003090d0f5e009801d02490f2e18f8422878f00740108f4b13ba11ca1d1c0451fb10e860208fd8872f141c2f384e50a010e3e0678f6e87173e943b9438980da188a1c2c219064f029c21140e581ca370a191c6b721ce0f8218ec3ad04ae196218cc0e103550c5e0658311807a023a184d00309150c1615582f48607095c0afc76302be41cc1be43018db63e1a17ecdaf15ba29f217dc02105920b3c18e823e85c7135c7f342d787a6456a15bc2c1080a0bda15ac24b11b90a1e36d877084e31b7c36e42678812468c1be426588ba1912131c467038d09561a083cb022a0dea112c3410796416a111c54120c248a42b381170212120c23e4039808600e40c8421d86820f2c8b7420f881241a20fcc409049238da0fac2f305f21d8c2028da10a0507c62838503088213920efc57307f1074e00f80150245073607c80fb133d07165e184a91941019e03382fd05ae3d3a02cc4c109e2344200bc059002d05de625817683870cf411d926d05620b7c0dc8360833f1aac91841858a821fda0c0c0fd230e15820afc46308d615948cc413b8bce04e639291f88267102c82140ef832e40ca062c2392171028e16086cc813f135c366409d84aa04841be409b81c2071204cc4070e46401a034c7190e220e9a02dc24d1d55013e1a19234802f089461e400f887e121a001cccb0006205c612400b8fc21e62001cccb000633442588ccc8007060465b80031966332c062829d05160a5c14f8cbf197632e46608c2b085e0e1c0ef860c8007332c0018181196e002c0f78ccf0b122112001c003028e336c0a78181196e016c66781ef1996002e614800b1856060465b80c517c2331c14f8cc1085e003c0a7805b041e333c3ea850f002e3b9466488fd2191005e0c08cb7053e3304217814f041e1f54433805b199e15c42ff400f996e031400181470b12333466781750a1e233446487e88017060465b86151999001e3168658800b10fc1eb400399b6000c659804f00162eb400380051976003c65a81f1013201a43438cd304e21a2432e80170ede1b542928829016202cc3d5400f81da03bc0614005813630940018cb3003e2eb400281f903e2333c65a852501da03bc04e4005803e005c0088003196600141c68cc30132001c32e800b013e0e040518cbf0846310466580c5009e305c65e9093196a03c4034854d11721ea410f886b1972003c24340a3800e028c33e86830a4e0264005865d000632cc002838d1986027c1c0801f0022005c00e8bad0846356c24340a3813204ec00580070cba305c65e8003196600141c68cc30702334c10e80691805027e18a831b197e32f409d8c16813700140018cb30136000c6598181196e07ac0058007000a0e0402780991996031404f8cbb0d0e0a1c13e828313be32e465f805b04ce487c65e409f800e002c0018cb3030232dc0f58ccb018a19740028bad070e330414c8293053e32fc65c8cd11962198c0348cd3196a1a0c33e8f328137330c1c6838504c632ea005c509000a000c6598ccb0a1614442878cc919a6333c0058cbb071a30b2003c01f0912000c659809901ae1424292851f199e332466581f900da031404d8795000e32ca04dc0031966149429f8cce800b000c659809901ae001428485250a3e333c6648ccb03f201b4062853f1f1900166658003196600146678ccd013612cc612409b8302016c0ae8cb6800b031400f84890cba121c2a68571000632cc04c80d7175a07e42878f8d00d2001465a8cbb01da030a005c003003a2eb4288850f19a6333c47a8139069a2f9422680f0800f15d42fb40038132035c00f8bad01ce03a40758cb500d2001c051800319a60c5c191831d064232fc6618cbd197604ec1ee80510136002c66382fb199e0c0c66489130a2a3d92005c0070006334c1908cbb0646330c18e8cbd00163d441c18cc1030a001c0018cd3064232ec005831d197a088c04c80a7062e32fc132866719a20c8c6618f51070633040738cb507ba04ec14a8cb90fe210ac10d8cb68017001c0018cd3064232ec02880e7196a)) (q (ReplayFast.packedGroup 6 0x38a2282c6f9084f140c066825887c70f2484a43d18e3615142a387b302650f3e22e85d104c9096628181d709fd08c654186088447080430e8f5884031a6c30e8ce8839b0afc31d8e1c837b018c15041818fee1c5c82e40b78b4614f42fa8ef480ef11ec397887310fe413c2c6405b881a3ca2017c40d00b608c40178a1d00b602dc0178231039a3c7c202876300ee2b9c5b8819903020efc56e897d0e8a43545a88e0301fa06f440e882110961f44431855f207e40ac22984ed00de12fc2828b38837b06647ca8411084e1dcc7a485f31f221f2a0c0c763030206f407986d2837b2dc40cc8f97100e203c40c87d11f2a10b47a4418196e206642aa80fd23f61e54403880f157e3cac40c87d10e8a1bf203bc77d046100be118877d016e10343b08763080a102478f82230e6e08c40e682d3005e27645a38ae300ee43a44ba4077877e16d43e4818116dd00be3b08763044600bc87489b315b203f410b812712a60efc1028d43079e2a2c2da9004805f00bc4e6807721d224ac1df85b50fd101de8748c8e805f0664017807701ee43a44b640778f2a2a9c1e8896d077e1f9a017c1990ae214e407e8259037a47ec1008807101e3cac3e8884f2056171c81f855f0a2a13b401780770bfe219c3cd4231839a3c7c02d80b7081a102420287630ec208c458989bf16422c7439b822315fa14e407e83e320f62c6a1f1c61d0d36116c2d7855e846302dc20681cd1e3e016c20484050ec61d841188b19137a2c5c1118afb07c62c5430e80fd0b5a1a6c22d85af0ac10f8e11880b70ec21d8c2028409081a3c7c02d8b1904462bec39b8acd137a07342d681819aee1ab4229875b07620602118c82f1c2a016c5938f1f00b63854595861d0ec21d8c2028409081a08c41f182d31da206645828909016e073434d873d0f023fec229864510e620647ca84110ee20c0487586cf165a3f3c2e487f11e190f8e4e38223137108c60e6805b081a102420282d30b5a08c44e389b104b21fa46518d2a84631d8c07e8f3b108e214479587d307c63b44118895120da450c54443e383323d243088f70847b1874887423187a209644d88845102e43bc79d422384460f4439b85411ff61f0c11e8d6b23a9088e2a090610f8608f40e991d4839b02dc204840d080a073411888c30812103420280b7039a08c4111877d1495088e204840d080a02dc0e682310332088a118ca571336066452441cd90d23c7c05b840d081210143b181cd0be606b4118823d0fca266c5248a530b5a328c1f147e58ec606b43be82308d131cc4888423d8e6e1504344423194b2267c6518217128e08144db8dab046216d453541cd90d202dc204840d1e3e10143b189b70462420c11e8a591496073453a423d8efa295c52985ad215108c639b85411ff61f0c1188f1d047a117c8f741cd94d614e422d85c710be219442588230abe1f940e683d114811fc604181f18ec607c23cacd0d0eb21f9237ecf9518f610445b88e0311611b4e8308b508d1308c478e859287c724fc10387f084471df453a405b881a3d7c3bc877b116e21ac41880b7081a10242028b130332088c34e869f163a016c58d42239626076419e87470ec61d843ca868922a216f44af822305fa3e5c403881922320f8a344c73d03b21d1c3b187610dfa0ec41e18add12be09cc0a0868922be1b4c208886d1f2a2bf440e884b1e751bf619e8f971166201c37e8f2b1032171c90b83e28f2b2c743948795078616f44594795963a1ca4589833d0e8e257c3ca88b315ba06b46e28b1d0e52435457e85391e76211c3c386ab0c3a2c6a459c8b31f2d1e5639e91510a8241842b38109035e22f4914859505fa3c743ca8db50942315a45ec73d087e1ed424448b98ef62c7245bc405116b1de444bc77b159d21b62a0906124521ea421f856683eb07d437a486b8e8e21a62048dcc839b29ac0e68946908b03cc4d88a4901fa41845644831881a10244188f5f0e8e03f46e648318ec603cc3a390611be520be19989ce8fdb057461c412b803e0054095479d8f3a1fb41df89549053475476941bd833247ec78b81bc904f066429c8f312325205e544923d14911ffe4cc83c1135d1fd6121824b00451fc652b893f1e6a294a3f6c79d149d1fa68c38f3a8fcf3e5c1029214816f101420687c680ef02dc03b47e58826464a3f0c33d223d1f5649287d513460f144cd47d5924a0f0c1df89c68f93116c0c047c78ec616662a486030f421cf42cc47c5850a08b417947c38e6e08c478e85948f8328e45338af707662a8a3dfc56121de13c23dcc6db01591ede38a870f0e361eea3dac607215d1eae0d485e080b317d429680588f53042408b80228f4f126c46946df8e4620ba0f0c5e503c10b8626982e080f3101403c41738e5205ca341c01d0dbd0e3e385868280ab01541c7409d881202723d2c5eb143d0c961e983248f2b05f477b47858bca412218bc1d5062d1e0639e8dfe82533c1c09441cf883e073a3bbc40b23691d462038e3e8e830d348e446df8022437a36ecdcb1ff9055e0ab91da8daf1c948e9451d8a3a3dfa36acb5911c51b4e1a58aa08d8b17a44ce46c39dca140a360c0cb203d1a8e51f8b4b14ed14ee2eb90a08a37010c7a140098f6e1f9c004853a80eb087c03a87ed105219ac186851b0da91a662eb8ee28d131c4c3dc41c5838a2f0c25084990926) (q (ReplayFast.packedGroup 6 0x31ee3178631128931de390862d23212fb69268bec92f71d148f8492d925a0814104897a8bb3176417a4c6b80460eb4634c4610ca9319e317857298af148412c4c4b815208623bfc6250efd312678980e28d6b1ad436791629883262c37c48b98ef222e261ecf13232130de4c582a498671a5c51f86f8985f130c2908c28985b48743654c2b88aa494c2614c298a861794612c7ab01c2178260ec6d90de1305e391871c94d31c8c2a1871c94af00f417c49bd8b56295a4a2c121182d250e2f589430ad2159c22f87a8928717ac2a28a110f52119c2b745b786921fbc4de80a0874313fc1d085028b573a642b4459f8b3e250c2d58a688b3f167c2db89448c6b1a3434786351fad300e2a18c02835f03840d74c17821e008a1f9c34d2271068e0d183f298071c8c27d8fc294bf1cfc20e8a5f0b8529e653c8b1a97db037c0154be58bd613fa3a0c74123ad0956127825494f30f0453c4be181c204925eeca1110d50f461e8856897ab136c36349358bde24d234ac69520392f3619f8b6f85622dba5e5d24f0fa1244e36d8913050d26662098998978718241c54b59911a2d62306c4bf0c192eb644390f696cb0ac45b241e3833214f40f14b77867610aa5b7c4c10a7a06646f185ca846308c48a54b59a2a61e120f1c1e321ed2d5639e86030ee5244e48988b68f6b1ed42c74b4f90e6221c8674ad18a822b425a5ca110ad1297e4648a5e91ef0ac481748c5918a1eaa303c0a7043115de1218d4505e90856054821489df181c05844eb8aee2d2a274cb4f09de13ac2748d1889df39ac2778d1c884b109447b84e909de30ca5a7cd1f1cee13b47364b4b8f0a06c25a3c11f07c52cee11d842e962f31246ea4b15829a064217bc40d05ed2b961538ae505452bee15382a300762b96068806495c7477c5bb4add87ae0df256cc0cd0125208e0388cfe83b3076441147d183b21f4244cc1d911311e6e0ec879a8aa307642a847cb83b21f2a3e4c1d90f91146e0ec851a87a307641e8405f83b2017a3fac1d90fe91ea60ec87a88d030764340451983b214624c5c1d913150c0e0ec830284cf0764133431d83b20c720cfc1d9033d0f1e0ec83c681cb0764072443d83b210f2568c1d91675057e0ec815e84e307641384acd83b230f2560c1d9244515660ec8558957707648e641f783b207da1d6c1d907592ace0ec8d5a9563076472c426d83b209b2161c1d905852a9e0ec8fce8ea307643a84aa183b2449a54ac1d91c1d1dde0ec8776951307648ee4a8383b2460a53fc1d9234529d60ec8e208f6707643d94a6b83b2310252bc1d91c79292e0ec90c2948307647b7490d83b2243251fc1d91f5528e60ec9024943f076476f40b183b202c2011c1d9004528460ec8ebc93bb1b6c16089dc8a771b6c81c82c10e321c447f38ef10a761dba4efc2910de9277645b876e93b318e47d749cd8be61e3a4e1caab137b49341d449b78692107482d49b386860f4c8fe47598eb2263a4d5d07d0f5902f60ec86db017a36cc4d1c6db09ae0b8c295921d0e220c6e18d82868d2b3b9434a40bd83b202bc05480bc933f1b6c3f5876f0e261c4439f85dd212624624cec1970f412666158832292eb403c2ef496d93562d524b5c61d15ca4222492c925103a0f924aec7150e320d144a9c2871e1e24623a6c23b01fa3cec426885110f220441b083630e061d3249ec76d0de91ff6764870906661ff48928227126224de1688d4506361dc249ac40d011644740f284bf156524c636d8e4e85ef022c17b4913863648744899254916f3f9c45b891892573d9c17a4925867e1cb44414921898241e21adc6a506b5246e36d86f0911f14dc4474917803a41d21adc35b0b2e4612489c71323b2174c7f449098e5e187477648e78e321db436448e38582284405148a7914e0fd492048a789ae1db4365409fa0aa229c38b809e91bb101c8c4409f8bce135c04f92590bbd234e38e88cf83b23ef2466c10703b224da464c1d9048a1ecc31c879a918714ec36348b78c7248aa458c11920e106863018592820b0684082486d8dd24522435c45f0a2521a60ec811b2361216e06f81468b5f216c0a34425884a30ba21dc43b0b5e270c6b944558bca41aa0b0c4551a12058420b48678e3615b2432c11f10511ff6206808b05f1070e439887d10321ff440881c290971164038852d16f12116038852d08b213d2291c5230edd18a63148cab241e3a723d3c31b0f6d18a631487a7194920c623285eb236d20a62f6856e8fe31cfc3f841b781f206da411c72301c6158c28d48178e7a434a407c33d10123e4c44e82390c36195a3f8c01907231074143422d845a0e441f382f88fd3125446747e79d263a842488eac8ba7174c29091d88fcb10141fc40db8982036a3e8cebd0ad91f2e7048a948f931ea42b540f1835a03c23e1c53d15f51e6e38e85518aa2153c011441b99ba106c67084ef1b3d01ae035806d1ca11e5623d859d1d091d6e051852320710ace1598774839311ec0e446fd84d60a82369c63b057e1b22308c40505820bd20efc1df080117fe46c8f53074d0fce2a880f083fb0fcc0fe45c9957611ec55845c78e463f122dac01b0f0916be1c38dfc8ae720a476d4105820a07722b8c39f063d15562a48592817b13642b9405f8ee22b443b94027804e02f40b2805e8a2b1024124837e80eb3a047088e7300ea) (ReplayFast.packedGroup 6 0x85c7af89d51196283c5788071075a25146858d011a2634cc69780d7000600c410181ff055a0abc1c447ad876a1aac69586d58e8e0ed4355869d0daa31ea1dac16f076a1a743968d3d0f591f7e3bd877915e11eb63a98793915621d44c343b5876a1c022e0c7ad20fa32921dac3b50ef617023bbc73d0e4a0d0c6ad45c19a7a170478f80ab0eee05bc34e872d0ea622ac40d88750ef23d7c507893b15e217ac2e3879308062c4c67e8ace8f271cf465a91df0f411dde34e872d0ea622ac43a886508a644fc0b745c19e3e102412485c1076206da2e0c72d02de1a743a988af08120ccc82791e0876b1cb434e86d50ea622ac40483b50b821dec57f8a0b1b1e294a2e0c3b50daa02ac3bd816f0d3a1cb43a988ab101221d43a3913f08a6170465d8d8f220624cc07b89888b8315044048e3901e6440c6e643b58d3a17043bd872d0daa1d4c4558889101221d457f8a5312b2187c89f9101076a114c11c89b911c224ec57747018e8e37ca2e0c77b0d3a1cb436a87531156202443a80ab24ce170449f8961067624ec30f913f113a255c22985eb15e91706017872d0daa1d4c455880910ea1d1c3bb910104721704380477794b60ed44e04701805e22ac43a874707b2440411c81b68b830ccc3528cdb05f106de1998c66815706dc8f981b70eee1a7478f8ab5036e17043a988a910a61c04055877b1e3e39e4594847b0f251dde3bd8b0e8b830eec1de8964836f1dec0db4313862609da0dbc7010d3a30d42e08a91129a2a4c29b88a3153247d43558a9b036e11ec3a98ea10daa380476645c1986a1c0434e85c10eee0ef478f8855110225644b1895b0c4a11ec33783870f2517063bc8b090d3a30d43a988a910a6204c45788851156212438085c11e3e1f7c29b8f0908a6249c4a8c25118e1249e4518b0a8fbf256468c8b008b8330d43a988a90e8e0f646c885c0836f22ac4248f09036e1f7c22989a5146e3b3454e8a988b831d1c1ec85c112b2258c49f8537150d1dde4248875186a1a741d886d51e3e1ddc548894d15262a6c29b81b70c4a22744938339200208e4128908915311dde1d888751a3e0ef4312895912b614dc24789511dd208e4128908919ad096e12d8776953b102c62745c182961702380c69d1e3e2ad43bd8b23153a39e45948965161e0ef43a988af11522214409885308f6314c2bf858108221c042f991150cd92c8e3bc877b16462a5c69ec3bd13a9229631288a496472c8c34e8f1f0ef21dec3558e1f091634f2452c47b114a19b269ecb091f922c7263dc3d91cfd2c8e3bc877b152e1a7478f8ab518f61d4a585c7531152214c40988af110a1dec4b08b0b16463466098847b0c4a16043368c530be63b0a63dc8a910a622ac43a87790ef605bc4af8b09163a44fc49d813108f6114c578857f0a6a144a634cd1915c9319e17882f91d72490a493c7471a7a249a172d05d18f60b9204ec40922560c7432c8719013923361a188cc91c718ac63348bd917a38021dac3b522091fce20288e283a300a40e84683803e1a0a3d3c62f18d11e961f887a68e6f15143d240738d561fca012c02500e519d639b86748713014c1c440678172019a4f8c34113e10f1e00983c6948b291491048e185ee238488e4d918d4a39fa627c8ab189e22a26bfc0451fb9313e30f8537241243b2617c083189d04b661484df025a30ba6bcc8bb1aef011423a4d6f8e36151c2a287b306f504d62f5856d0f4a35bc229813506f535ce29b82e6810f021c0244d71881640d21e8c11f07a10e8e1a187251fb20e8c127804e9adf0d144a2826314fd314e0988c531e6d2be620f80b08f871f0c57c4d6d88a624d26b3c5ed2059358619f926a933b17a44ce42ed85da42322e0c3bd0b8123361e98403119a02d2042c40d010a0ad2664c333081203d475c82491991177e00d85de9ab70c648664ced80e206646764b658c4a13045b24d558c060e2a55ac7291569297629c90fa948b29141db83bb14b9291654d83c1148907f60fe812d06f121a66aa824f048a21a23c1c549216a1e0a6acc71b068e3c126aac40b20020dfc08d8a7e90d3102c4348a7f06f134f61de83c5134934de29b910c95bb0d1456e416b8ef605aa698c71718492d9619f8b649a5709443bb86570e32096a151c40901ea09241998eb905f20a9415183d322d92ad6395872d1569290e0388a429a3f0eec1de89629a3b04fc63345d98bb20bc245cc69712051bde372898a8d3b1bdc34e88b89a33274413b4d0d81960bd267ec33f05623c92675cc2920e100363c4800c99d30f4c79e4c9fa24213046984c9384a20b5a568c72315a124568b682a48c83190448a8c93094e327a66ed1bb1912128c7384cdb87b245b41544cd98a8217ac43587a920c1335e1dd83bd12c1334e3bc8b1a948703e400146f7a3ea1a7c0b746e38dc2262c37b468f9b96290c1dd8a5a890b1b8c242868e99a3118c5414ccf954e3b2a666d24d23d9332e2068dc083cf492c01a81e699933abc1524cc78ef61de45074cc59d961b946588697196d330e90d8d4719831bac26e40e381c6049265fc03f0086079a65ec62b22fe10fc5694cbb8ef22962015c02b1ebd32e63c08cb1196f27fc0584cb58c06179489b4cb38a9a25ea658c4210dce458a232c4650ca932963019018994728442b34ca18a8e323a64ac2511c6d323e12982470045)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44a48804641891a0712314c6410c5114c666e883c84c31a1413085311911245648a85bb0b4625ca48ac97d0b522d9a479c8f31912126464348f38942470a41ecc8d1cfa127473a4827928a0de2407c1311585174622d85d122811dde4b98b67040e275a37fc2b114491b564f38ae91586209c5b942619cd21244642425784c2095c6bf837e8cff262c4e746539356467a31ac3ad14ea243a275c54709d50f462a183d10882178221ed09d087a2aea1dbc33304e61a9448a82f886431cfc139914b0dc21a9431a431d95e2117457e42ad91e60f92133c2ad011e34e2107c3210ee105ae07e8362813b02740b541a188b6183a0c2c5eb0e0d04d62a4873d03410276648877b013902ae79d819d01e635b204ec09d0156067c0c2409d84ce083c0558135013a06141578725063a334c32987c70e8e187c3bc8f5f1be6283c5678b13067e0ac41db46538e021de47af816f141e2b3c30f833f05621d942f38b13076f14e40cc8924863b0614133820f015604d404e84030e4a1d942f3840307a6233405a854b0eed099e0c28ec70139083e0558135013a0614157869d005e0edc12b8267022a041c18e846114fe0ddc1d8872d0e8e45443a988ab1092083c380426784ae0df413387191d0d083e0798115020e083c2b0426784ae0df4133871919dd0ede0558135013a06141db83b1136647f407a8601868a21521dbc2af005e1cb434e87470ef237cc0b7813b162614e48a887531156187c30090ec855f17ac33f42658a82144a0c2c09d026a1a74157818504ca1d1c8a888f10e5a1d1c3a988ab10121b52132c135013a0abc0c282650e8e00648a883e5076e1cb434e87470ea622ac3bc8df31b9a2c4c56786ab0a72203a1f2c73d1aa90abe132869d127d09964178265015604d404e81050e5a1d1c15789270ef23d7c6f98dcd02de2c4c07e833b2206187c29c8fa6855f099434e80ab026a0274082802f0e8e249c7af8df31b9a05bc05680fd22060ccc36791e11019099609a809d02bf00bc2e34105811617bc017873d0ffa1e04430833305ae2a848928cbf020a089c157409d8ef609943a39151013a0f9434e80ab026a1de44df8a0f15e201c433d87811626138426086ff023219fc8318453224213cc699883d10e244fc0b7865302bd1bfe0558135013a1a7439e85410e4624fc37f86310452315237fd1f50a821bfc831846308d6205c09f80228dff1ea43558e1e813b1dec37f813504ca385c0558119013a41c483184530d3a1de45788b1b162624843678781113b28fc37a46ff8ef609943a3915104ca1d3c37f8779105e2c6a37fc135005e1a743a387791b9a2bc433d833b223e2c4c11c833309820bc4155902f111621c449d43e58ef6099405581351e82385a132c77b015609940cf83e504ca04d434e87470ef2373457882fd0f021bfc79f867b162613043558ea687cb09940558c93015604d47a082650e5a1a743a387791b9a37cc17e91f50f021d4c58e8f3f11521894532919f0a722c4a16bca3f24d202c2132c13501562274499816f0e5a1a743a3861f05ae1de47af8a0f15e21e0403883e51be609941e7896d05ce21cc07983b10a72221c05a8b13159e43fc05643e595e2150408c867b0ad62c4c2708c9e85af1a743a380191e820b5c88087791be621cc5078af1159e110c40c833f05622c4c4ce83e485af08e416b4933913a02ac34e87470ef205bc578861f12ae37cc1e780f31265255e08c8932927f1d1c3bc816f1b9a283c17e8b06924f1d1c478c77905f92276396869d0e8e1de417e889c826b1dec09a48a587a6419a04ec1190139215638a8d450f4a1dc2042c6ab010a2d8a40fc113080a22943d447c393161bd23c5c8f10f851b9e37386f48407187c94541358156080c09a819f0d3a1d1c3bc816f1be6155e3c58b08826b080c0558135033f067c12883038e32315209ac303076202ac1018f3d02323ad4396869d0ef205bc5848acf0c3e3c7c28a833f163a283c23d82b1026a2154440866f070e0e0c2bf858107c214f42f9881f16b22c4a09ac11910ea249c49d8535026a2bc2181c69d0aae24fa107c453063902761818257013a083c68b846b14fd24fe34e872d1d6a1d4c45588750e8e24fc0b789871be524fe34e872d1d6a1d4c4558875040602ac08c877902de249c89f893b0a6a114c0e38af092670f4c28a49278c3e1cb42478ce9159d080e3a383b704051b566f98f5f247a3732101c2030d3a155e3968eb50ea622bc44287790daa2c22101c69d0e5a3ad43a988ab0e8e155c3a38dcd0d3a1cb475a889d0bd61d4c455887502de187c89f8453040522763a988ab10ea1de40b7893b15e10ede1db8dcc8dff1a743968753115620243a38f5f247a37ca2abc6ff1b9a1cb419d8cd310ea1d1c30f913f113a155c6f946ff909246cc37f8a5891c314d488d48a5869e0af43d6c31907fd1e2e2d389788dff294c8438a548dab47d44528b1c87a3150c8e784c2815727542de80aa877b17b41e843b586ba1bfc3a94389823a04341d642af91fe2a2488542ad814e0cd43db82f08407202419d90ba815702ac0b541ff9e26395a055c0ab1921035e624812481571dec3d686d5076a0944638845301561a7439687471be63d7c4ea80f9077a1e2c2b040ab9e3e20bc1288c550d56285463880ab23d61de417280950c5e1a743c088bd164a) (ReplayFast.packedGroup 6 0x1c9461e81a90f0213843a38a512036112a528cc7d034200ac1e78725079630f491781a912da1e04270874720be498c225c7790ef63d7c6f38af1159e283c6768b12879f06843928c7d06820f2c1e78cb304d61cfc0158a51049e09fc13e8a110e3a18f4222844b0c51328e3bd87790e8e3d7c6f38acf141e36c45894a5183421c9463e834107960f3c659826b0e7e00ac82f8e370ec62b5a1e7c1a118fa00ac1e583410232417c39f82451e8a1d8c12a87d080570f2c0d08cc50056237c1f180f314a21d1c3bc877b1bce37cc4dd8af10c3e0f3a015cca30e4a0f2c0d08cab187a32a4127901b035232ec092874714e200aa65dccbb043932fe225858e994732ac65483cb034233141a08c7d0e8e09fc8b78cbf07c603cc5388ca2997f06846558c7d068232a413f916f0e4a0f2c61e824f0e8e406c0d4812514e245bc015c217005532ee13c86f88c1f1d1c3bc877b1be626ec584831d0c1e2c72655c72503420d04654873f061232aa659c73f0a7e3c4c3a04cab88da1f9a654c1a118fa417c1e580f3198a1d1c93f8ca38e8e320e6f38df30ba226ea5eac63d1abd252613c827f0de52366544856690af1bd414286f085f7233c17d80228aa7233c5ea802287971b6c47c8c7d03422f241a0872520be40041bc83cb0242043c64143cb8e7e1b6c3b78cb107ae0b247f385210f850de682f873f050e1b6c6588bc906821c9412a8119020e256c4a488d924aa4874010916f037a154a0d0c09d0db623e41bc809d0db631f43928ee912ba0dec80083770ec60684090810f12b6233c36383cb09b213443e144d98db61bd419791e9004232321e5c6db0242043c46786c709b21f0a0d0c09d0db606847c389130796108c5548b2510ad327e36d8c7b0dea1c448f4891899371b6c4cf86050f850de604e8c7d1936068479e81191ade25749138378993731d404e4c97813a324e36d88f883431d1c3bc877b1be626ec58481a11639323691582b2837b13644c581bd0161254e77486db12a60dec08a810712b647a437a49538e2a1c644a94c8ba44e3d1256bc10f02421c9401188bb15ad3226170863d22890e9e39f842104de0e9a262c3ab098a0a824a4c8cf00463ffc4a44c878ec64182598cc8500451f466b787d11c623c4c5984c8588be3ffc8114c838e7e233c38e926504d628424ecc73f1a062aac20e89d91999297e774840306821c9452f4c818a86179408f8c2498fb0f24477809c92db17942cc49138db61cf43dc89128e5b1cb44b64c7b8db6244e489876e98eb1b6c3c087c298df1b6c4778c6e98e71b6c637c8f91dd1265614a899491df1b6c477891a8417082c10289e0840f081c629820b13c131b607c899698d31eb411a8c5c98cf41f43c291d5217a425a62ec3191321314e4b38207138d313e4b38159142d3126574897f158617f45b44c3981f2289261ad07d1f821b1a58bc97f16ae2dcc57489e724062c9a0acc15923360b6c58b4af595ea24ba615c56920c21c4c70c4c279bda37dc2548c64983b430437847e98d562d8a057d07d015e00843f44b5984a2315438c837a969b35bc2b44b318e4a2b341bd4b298d5628546344b25848224ea591c03b13fe019256bc1211945219e433837a953335bc2b649ad95d20ac451848579ef2141a115c8571e5e30aa0baca9915ad0576801822b1359056e0ad8de102ba362a0b1c15b02c605d46b44a9d98ba2a746ec4417953e259c50b841716210e0e0bb838295332bdc5518a1b0af62d02192c6a504920c940db4a198c3a19b484286468dff2d7437f8ada85f70bec54c47e98c7225223f3c1c5052e124e3f38a1909263a4424c8e8c8fcf1f9c3f48e8f09363a2a249c4a509263a720dfc199037d04de09b82f0960f277c5838b5686271a9460e42a785520c4c1534b0f93be2c2e82990b9170d2c1e22b845b1679277e22c845b166123e64ef86f08bc744d4582432b8bc623e41954207840e0814590415b9b46056c73f4af592fa08244b34aef9536272a55dc09d03c52a7624b8dda95372b5c5518b3509ca2bda4a6c0a704ed02be244916720fa02bc6164949a3721b1a1c1c949070625320f1c983125e25cc4bb895512fe25a40f189388dab1cf43758b4c8d7f1b545ab44db8e4a180c056855106ae136c35f8a7f1cad2a6626a86cc82b7056c6fc4a93930625cc4bf89691ae625ba548d0030b29296e7e085a4946f007c6594a359f76164a4b1c46d0c51249e4b18926926724cc51a84ad0966396a51acc81094a31f2499c933190527061d6871c91b7236c00f84e292b327044ac84b7095612c464b41bb988e30e40dd8c268dbf18cc36f49c192b2270425684a51955270664d84b31d2126e603884c120c926ae00f8472907b20f451a415999ca056467f495992b226ac25384a9195d26ae65484af1d5926961d68c54927f24fc246499d89c23ea47fc498785a20bd24bcc5c708e1105e098841691e723cc4b046d98db21a52413ca7f104d25964b8891492c7258c63984ad1c59258e25984a518dd258673991c71915256e46786c892b33a4c74784b51931038e02280e292af31b4712849d1c4524fe2928ff89277011423946878d0e4302499d2331cc5249e63a8e2f095238ea1c1c9270706399c6c44383870e0e0c6c649279afa38aa120c01f002a0492005c00b0481249624381c4907b28942e88a308d0b)) (q (ReplayFast.packedGroup 6 0x352c0388f10842b279c518813508dd026e3d6821501360fec48680550549157e1e48165247e0dc41b9802907aa012c006809307a61c942b78ff3048235dc0e58bbf1e1a085c2af8a17138e2a7c2c2cb1118a601c44d4455f943a082c4c280711a0233e43218cf282671ebc22e855f108e204c0998205224515be01483c907aa0f4c00680930096059407981af123615b655d81610ac60e665778217143a082c0388ce7154a1df40cc8ae682cb059416ac995009d087e1108bbe82cb00a41ea83c9001a024c1e981650a3a085c5df81db82723bfc50e820b19fe35240388c3883771c4448c400381f2000c2b180711535059601483d507a62efc1e483d3029600a41e483d507a623bc006809302ca0a4c838821702c2082c50e8c4502da30ec0ab81ba82cb0f4c10b83d503b61d8c1be871b02ca15aa0edc56f07aa0f4c10b816592ca2c8c6224161942e271c54f8af716222b5458c8bcd1659012e1e9825118e2012c1b88dc10aca4812025c3c904a2315400683d30e32186c3eb809307aa00a4027837d0ec6012c0b08939129e259c4c0897312de260c4aa87310a6e0cfc776857a82c31f5c62a863113a20b2c09c851d042e082c6a48cff1b92373c37f82d918d9056628c838a8097012c62a4139942e271c57b8a43160904d64078b68826726bc4eb8623136902fe93d8b2a8127406c56c8f790126025415280a7002609da012ca17138e2bdc58c8ad5033201c4678400d852a0a6c0068371004a02fc075c13903b60be205fc025001a0dc42c2829b052a0f4c39280bf0e7a03ac3558a5701ad03ae1e4873d06d21c942a08e571fee03665488572817f003414f83d300d600940068371053e0a6c14a81210272159417c80eb011d0096006836901e6161414d82950d2e0f4c1ea80290d56009439e80bf026611b45838a710032386c72e883d14520b5472440bf8792009439e86ab001a3fdc014858507aa0da41b880f3053e0a6c14a869707a61c9493180bf160e2b74120863d1cae14d42a48c5d1452158c0b0896f130641bc4bf40bf8e7a3fdc0798541196a395c6348a290ac605845df40258d5600342c2829f05120a6c14a869707a60f5401480bf08da2c1c28e8e2f1932386c72e80d90366046c0128d27012203ae054864081b32c1c079926311d220f205fc3c9001a3fdc01483d5053e0a6c14a83d3023e498c10b8915189e2cc4015c217122a313c015898480d70904902804d89160712018ca17138e2a7c5968af716222c64038813109823382015c965042e0562006c585052a013c006840901ea18041be400d87921aac2c2829f0d2e0f4c1ea802900562c1c0758365026a0f2414a804f00520f541e98697053e1aac58380eb0e7a28a43c0846d05120a6c270816508160df45388d591aa632647178e1b1cba39240358d95118e00c4026821f017e1b4406c843700190d9639e872507323ee41a381fe82cb00a41ea829f07a6085c4e08bbe81d711b428e8d5319322a4c0a9814b1b2900ae1e486ab0b0a0a541e980eb0e7a15b41a38fb9196a0f241e980eb052a1614355856d068e3ee41b2804f053e0f5401481b1005621942f68f628057085c2a0873d11b61aac5e48bbf1e1a2a946f389bb08b213040158d5102ca37a25e4c541102d2cc63be897c8adb150439e872506fa395c3b1856d14a33f3445d863c81d70ef43558295009e161414f83d307aa0f24014821712ca41c40f18c45029203ac927856a94533b147a98770940f2e1c5b68077235127065388c44882f34244c28416932f44c45e14221829208820e8c1d112cd1b2e5738abf0c462d9a2c2c29b21c1158e50b8a071272280c4cb84e51451155e36486cb0c7213721ccc54d0b0a0e643b9446f80e2081466a42218a3a31120e8c9550826253a0a8c02301ca037c2c94029805207e4498809c824b059c01e82b681c704dc36686c9002a3302015cc3f18be054462640299e3e00ac0148950805b141c01e808d09fe02a46dd4029805609442ab83c920be1d1c662802903a23ba41a0873f0bfe002c0838461008a0eb470e80228017118412883c920be01141a0873f05ca400439280e3024a193c572846f04a20b94273863f0a3a389c729822100160a0c8b68e65005a34d2005ce7f04a2389c31f8355055232bc822800b1bf1074601581d112a111be38b897a83a3155c1a0802b0e4a1cfc45d82510792417c022846f0e4a01140878563138100a6528802a80170744014800a94a309446a04557805609441e5cd41013906863b3922b0d8d00ae78f81a1005631f45e4402b8796068463e802b0aae294437ec5eb245e1d141a0872519621e044b68c3d0b8e35ec058898b0a06408c7bc807d08be008c3d986fc94a300ac763855700560f2c0d08c7d14a227c63a283410e4a1e0461e89f10ec61f1c6bd83a094a31c940d08341079600ac2ab821d04d6322412a87450f0230f46bd8fd904de09ac12a83410e4a008c058900300c618a4811827f1c6d155e01581a118fa155c1e58a5116612f760908bdd12892cc61a087250e7e32cc2e3826b15e2417c645824f14212bc63928121021e2cc2528c557005604641e581a118fa417c12285eb04aa0d0439f87d08aaf0f2c0d08cc508971d1c3bc877b1be6379c2ab89ba879f322c09083410e4a38dc3b18d810acd00ae63e81a100560f3c1e5922f12da) (ReplayFast.packedGroup 6 0x4b47ff8c28823f00ac01280950e7e0d04001872520be3d141228251049e1d8c3cd922d1e2606a204ac0031d9e02540018029023e14740998249081206da099c217151e498c5df8f0d040a261450e820b1045047e04a802b004a150c096810f02421794614802111b102560018ecf000614540158029042e41c428e811f039605e40ed8f79012a0044110411f80062d62015c0031d9e047c015873f004a000c1a083a70e4a04cc1eb82411dba1c7431e86ab13fe27bc05841338052009401581f9023e498c39f8003068217fc10b8725021e048429f826b02ba25145088fff1176114431781e302b215c44b2813302ee285c13e82831a11056639f8147075104ce10589651bda37d467f84ed1dfd047e001802b06821cfc0fc8217004a00a4392905f04a232cc13f827d0eba078c0aa839f22c635d43b9402b804a000c01581331d9e03cc014851d02b2072c08f81e702f105660d780f3000600a40ac926302c2158c1cc8b30826700ac01280031d9e04840018029026606c4124840923fa0d1413341b1835e03cc931856c826704840878251134900ae012800302663b3c0018515005205845ac81e30056085407c8a1c8267000c0128ecf0006145410b802902c226140d881e3143a082c77f80710266406c8f18cf719ea0ee456382b1151906c6001825102670dec1bf871b244d00ae01581e302c2158c57781330429058e3b386f482b7093c3e841598812095a09accc30882351a085c0a91785009601283410006042c1b7836d036e04d209cc16302b504d64ae802482170094001851512b90096649802500060ddc3b18c9a81b71ddc629847b1259009600191fd0e4a009406d83d7193d036e012810f0242233c00191fd0db6246426c86c680971cfc63d402b96d225fc58b85a116ad0096001800d99260dea001c003001a240a001c3c900561cf41e987250006100c1a180250c06152402590cd23be1552025c02b0f7200960018343080600ac1e98725004a012c00c8c691a9a01ae1eb8c5c8097003448d402585aa000e1e4802b0e7a0f4c392800300d60da408d810b004a180c2a4919f0f06395c46788d4804b1c941e4802b0e7a01ac1b48025009635e41e983d500521e044898a2909c2047c53880da823f2c9c4b38a9f16562bdc5828ad516322c8422e861d0e620cfc29c85b12221036e06d877d1c05036e7868aa51be6379c4dd877d13be130406d861f16fe2afc5738e4707be1a22035c003079200ac156804b079200ac39e83d30e4a244c1b2806b06ce024c3d980d98a962a42049c54d03fd01ae1e483d30e4a00ac489804b06ca000c205873d001a0df438d8345068e00c40d8806b006a0a941978337214901ae0ac81dc8097000c0068d2a804b0ef4001c3c900561cf400683d307aa00a43928093009600943c0891307ca000c1b983d701ae00c401b8c36800701ac598800300d704e44b340039be61df400189e0804b012c1e4800d00560f4c392891b06ca00941b485411cae1cf406c402587920f4c025802b001a246c1ea802912da26ec0d68781012601ac595869b004901ae5df896d09c206b410b806a81d71df404dc69b16fd01ae1058f0d154a379c3be84c113c220046d4404b80560f4c02583c904a2315463887171e0e3ee440b404b84a2315438c871718e20f2439e83d3117a14241288c8706f900ae015840b00960dcc04d802b00d6003448d801880d700ac0258373081601ac04dc33301d501ae015804b023e03cc1e483d307aa00a428e809b0bd204d40e5817903ce2a7c5958b11160a2b54035833f0e62187469b417982f2253a0f3ceff141a11742b088470efa204c36541358816370204dc3d50056012c08f83d30a3a00a407983c9076204d4477809a826b00ac025836906e6003412d409b83ce08543d7855d109a211c4288879111a204c40c87bd02ea087c09a842d189209dc19f809b0bfa2db45b090f7144d09de1008aec843f2a345618a03157243dc5634135826a25fc0bcc955067e026a09ac179026a04c45b68b61144e43dc5704215955e2d245a28b5b16ae2b6c0d184f9067e24220f3ca17153e2cac57b8ad50f162c64596873116c9068e5578b5d144a15ec56d406b962243e4582404b801a240c015804b0bd20f4c20583c915c600341ea802900d60944149836703460ef410f9131091a258a035c02b009617a41e9840b079200341be8715068a079c30a8031186d012e1e9806b00520f541288239001a072c025851d1236277c107caa51be605964758de680d70f54014802b08160f241e9804f06fa0ce438a8719068a0d1c0a483bd0a3a31540e5895d132e0b3c035809b929e25a44c0897312de1cc430e8537222501ae6228299006a105a025c3bd005700ac00683c9199100c613b831f041d00ae00683d302ca0dcc1b883690abe00ac56e891b13222f8401b806a805700c40b2802907aa012c1e4800d01260f4c3e78bbf00520f241ea83d3247e17941b483730f0a18144c5809b00562b5c3b388c0840b085c50b89c7153e161457b409b9f9a2682018c3d3001a05941b9837106d2157c1e487ad1d72026c91f802907aa012c049891b18ba0084271848b1f9a00c449c8969130225fc49780710d36116469440318062085459e89cb167e4944102869b1ad1085610a845908de27ac2c389d688df08146f48cf91ac6))) (q (q (ReplayFast.packedGroup 6 0x2dd47cc8b7e823f2c9c08f86be82431c940ad812115ca08bc018415b800617ac433837b15f60d14018408d9ef2298c01e82a1129a02320a5c2170a3a377c06d8e7281cb152431e8e5680e72654001872500e60394085c5e70f8e1d92072c02907a6042c53880e4823728a418d81a081cb03945988aa51be61df44f0920315cd01ce039810b07a60f2400180290e4a147410b80f90bce0b843b2848b06e2046c5958b1118a6316208dc51d166228341058617143903e610b851d039602545988a0d0416287422d80f91bda2c946a4410b8006042c2e383711b4d04463228de70efa21cc5738a2d0d162afa085c0030bd601cc1e983c90052171c1b88d3f0ad241c42338713012a052c10b896502162cc40328c44812b259c58885a9164e259c54f8b2b16222b5458c87310c3a04c423d833f201501ce04a83d3079231544a886ab0f0227443188b23131601ca072c9c712ce2b546298b051e6a2c6204acc55071e0f4c4a886ab004b2c8c2d24003800602541a191fd004a006404a800318e5025601280030362000c76780250816044471b8245047200a45a383e30236076c00183410e7e17fc3928c951af2237c5838a7102ee392432981b710d2039404a41118052076c01281bf04720944088815b055a26ec58781af10e6206444381751bce1df410f8ae70af628b20adc1e3022306fc12882390052076c0ad81bf04a20094001823902c2242c38d81110175058601481db039600940148965077a2c1c0b041bf83b60094205800300520dfc8ad8d7101e6079c53881be83cf0094001840b06060dda0f1cd670049076e01280030362257464990008363102c0fc8325120505e62968618804b000c0128ee9049e09140bc855104a20d0c39281b11cae1cf430181db197e18f20edc73d049e09141a187251192069c26d41b180063b3c0d88003004a0d0c8fe8ee904a2091411c84030052076c6818f030b0642642368b07168638bc7378d9502c20e1c56141db800631cc01241b182f2000c0128ee9049e09141a184030e4a17944138d5703621cf48ac8ca48363000c01280b51e7a0d0c8fe8ee9049e043c52f8fbb02f2406c0148725177e0814105821712ca319c6ef8df107721df42e441a384fa0e920bcc02500063ba4122834323fa02d42018c9318b9056e5838b4302c226ea0acc47b1431038e5a2847b16b5012e1a08f4520be1d8c122825102b50096012804b03f20f94001804b23fa0d14071885501e9038e001804b23fa1c64204824903f2009439e81a301c5012e012873d00061c943c089130096180c2a487c70ee607f41ab90cb089e1b5c1c54095a00644b458785f310e63cac7868aa51be629746f3404b812a009401487251226355c02589bb160e06bc0ac869b170e2d6c5ba8b3f1f122dfa04ac095068200940bc8119042e00a46ab872512262efc087804b13761e04270873d035e076c1228acd0361076e012804b012a000c2a0873d079d06c61058f0d154a379c22c84c11bd1025601481790232355c3928025122603cc5df804b13762bbc04a8459036105e601280290e4a244c6ab804b000626ec0bc8239190e0dfa0bcc179142e271c5958af716421a6c42541af9e1a02565528de716562c8429684c1123d012e39e800304a22d644a886ab18aa011422289ff13a228542778150804b000c7678025012a0464025811501e600a45a181af037f26ec64181bd8d3602fa0d7c2510fd1012e0128095022a000c02581f9049210248fe8715026e068e15d81a188460a1a025c0250006012c64983788097012c0128095020e045400186db1926256c2a988cf1d720b140de86c680971c940258025012a045408380030e4a31ec36d8c930e22256c8488775034200844a9411f95d2104c5614095804a000c01487250a2a047c04a83410e7e17fc12a905f114a068c4588ecf04721cfc0bbc30916863f64583816102ed068e012811f012a0d0439f82550006417c1228f450ec6068c11c8515114a17fc014872506123f647678b0702ee2d0c10741a3914a000c3e8409580063b3c04a4161961621ec6f9884f1e12327204ac003004a047c04a8161116200a428a846d160e2d0c0d7823923c6392437f81b7161e21cc43d8f0d1032213c78481a3162106de4d68b84835f009408f800302c222c45a18029160e11b428a837b06fe1c6c38a8345068e21543b186150f56123425f81771d1607142498e8f09360a7437a8a070d9e41e20d1c1a31e162db40d78ab682ef2e145748a3116d22e0c158847b1c89058612888a506fe1c6c38a8719068e1d8c32c87ab0882137c7978522812b047c00185150052355c5ac809502ee058410a845b036303ac0ac41af944e15ec5704177967a2e1457489e715862dcc5188bcd16d10256014811f000614546ab816116b202540bb823902f327cc0ac8b0b0d3621cc5768b8716ea2cfc5d68a3282ef00a4001851502c20dec1bf83390ec62a6422981590d362bb45c389eb16d62dd459f8b6f146505667868aa51bce1df42609065145a01c44f0413398962f0a08fc003001b14544ae800c812b2cf457489e715862dec5b98a3100e206fa015c6cd0d8e1bb43d1402580063b3c08f8725004a00ac04a83410e7e04cc12083d7042e000c0148bbf0c2a137c0bc8cb301ae004401b81590ae205da0bcc251192a31543b18d308267) (ReplayFast.packedGroup 6 0xf2c39f81bf0e42001c316846b08c629d438e8a69142204d416382bf18f507f60fe83cb037e079c2de89d482c300f40b041fd879606fc0fe80030d3a079c10e821f8fbe1d1c3bc877b13aa379c6e68f5f163a2c4c07b87290c4a13044598753159e22ac20e88890d6908764b686030b6907f60038c7703f908562f2820f834e0f42105c5410f91081629e920a83c70f342e141bf905e082c0df80030e8e08140f1859f0782409a0f1c003037e31c489086ab113e35041e5869d19620b2c0f14205841606fc001869d0e8e1474102420b87961aac65c42098e8e46f20dfc69d0e8e08240df8b430ef21dec5848b1d0d5611ec60e8ea0837f0ec43c081be8413000c34e874704122d0c1024209879605044718c54840b37347af81bb1be506fe355898b037d07fe38b83891c7107f623584630c6907e667590711342110409641e79d5248a40a091d511c6118c32c41e3824e394c7138d351aba0b64491419f833e11520edc54120c216ac0e9897b024506fe1548b630076196a0c8c1410322455c01d9168837703f489d8d830ea506de06882f88363474401141af8db6486a0cfc1d3025905962dc816480af015c7f0418f8ec60be20bbc16700820ada0bac77b1d6905962d38a6e82c304dc18880a705a10576338900d0c51056e45d80e68297115c74b4133875a1e6a098c2b1020d043e377810e823f047c38e41218106156208fc2371421046631c86db191a3f9a08ac977098225a2088cebf1b2e164a087c0d5154d042e3198694804b00945964107969e440207cc2c10376277207acaf7165a130458c40e784524022072cb5116f62e045b3800d111d00fe01f82ec81af434449b40b5865a1bd204ac5370b360b9a039c77d165500a65578029156d01ae1048c52809f1dec54b404d809a2adc3978ac4809b1cc43998b6a805b2dec4f38209164d00a62cd8abe804b35945c0400d96a2117459c40039e3e000a005c0411a71000e6ab800b0806000c71b83c903f20d0c392800d23022764434400d8016000c2018e37049e0f240fc83430e7e10745558a5f01ce0ea2001c00b0686100c001872522c2171c3b285e7004a1cf43c088611316012c6bd80b1139e024c1d181ab0a020ffc04190311dd20f4c00640258016100c00185c70e4a45841a18025049226cc41782a323fa013c1208b25053e0132012c0030016100c39287650bce171c8b08343004a00a462e806b00422332014c2d501690096637800a801b0d0c2018725009e2b7412080e500d5002e0018ec700e6002c8fe80f506661c541a290e1126d002e00180730e4a00341a0873f004a00a43c0810b009617fc04a800b13e230f408a821d044a00b44a4876d0b21002e039800d00521cfc1a087810096002a04ac0030f02012c2e3837505ca1bf2025c6db0f8500a60128073001a0d0439f80030e4a00a402580f90bce0b8430a876506ea025406b8107022a262c011826b0989035e39f80d7008a00f41cb40f980e6003439f8025000600a402583410bfe1c9404a80f9020e0454016824502ba3f643f3402d8e7e0d043928e370ec63f6401680231ffe0e82016c26b005a08da07cc24107ae2f5204ac073001a1cfc01280290682002e2ff819f00061aac4ff8951199e002a025c341000604642e3810f23ae09ac578402986821cfc36d8c9306f2215c42d83aa804b01cc006834100061c947a2905f16b209141278025192630f40b04025801a01cc82f824f16b21cfc1a08725192600947ec83090fcd009639f804a801b000c0148725001a009408580f90222067c04a411180e600343928003021603e4012802902ee025207cc73d0db64a140d04095937637cc22d80bf0c3a1a6c0889151011b2a944f18de6804b00343c0873d000601cc39282af0b8e1504012810f06ea0db40908c85118e3c12012c00d1b4e000a006c025012a03cc0148003001a268c0468b43033e37cc4dd845b0ac2379c64188470d3620645768b2b158a15ec519409580520234001800d134601cc5ac8df313761c942f3876505c200945a1809508b608e4122824f23c60dac31e84730f36392458586ff10f6213c35e8b110efa3b5a04ac37b0e2a0d1430a803114fe01840ca82a11552292a006c00d004a03cc014808d168602540cf811f01f21ebc641855d0d36211c5768f2b02b502560468b43004a003408a810701e6000c01486db119e0bec4ad86c7058a12fc5528df304d217cc159400d811a0094039802916b2003407c8029023e2d0c04a845b06f608e40b28aa481f3085458240958e2a0d1c099814d031d0236012800300e604642f58b4c804b000c039872502ee009404a85e70eca03e41eb8375011a2c9428340f98006025417089a3004a1474014807302ee072c10b848b0296178c22d80f91bda10cc62940f9931a05d46f382b10a3a11cc009801100760b3c1108dcf0866259a04ac02500e605dc01480f8804b00a403981770396263400187250b8e06bc547836d012a32044d18c67134212fc0988453004a1a5c6f382b11a2902560d78a8f01e6000c0398177005202545ee8021091604c4552877d13c22afc272897c835f000c2f58073169904c65768a8d12aa2b840ba813108f6361a0bbc00304a23c04594411f96e62da408f85f516f505d656a8a8d077225520b0c7630f96008c17d8613088a13fa0adc9eb16d6)) (q (ReplayFast.packedGroup 6 0x5043a2805d00720902166c00305990b3e367858c859b053c78f874f0ef21dec3a481e3198a1d1c6e68cc7163a2c2411d873f0c3a11ec8448a1910e61b3c40c885310fe458c3b7866f082210742f98acf0b0245e47ca8f6d07c101261258048848717ac86a42098046284407841e38666078c37c413d880a41442e1404980c20122078c34d027a042407841e38006079c1048243020b0ccc017810508fe43842ac81e3010630bc2bb86f48487000c0f382090666090c65887810ab22a8403f806301a9090e104802f0e8a000c1d8805d04860a4413f829703ce382c1f982bf0f3e06546258607147231d44c342bfa2be24f475442bb8006079a15bc73f0db60fcc2ac86d30ede154c67d42b3897e114c83c42098006079c1048333198a438431f844a84131a9415985eb06661c8c1d8904721c20784090820883c30ccc39f90e10bd61c8c3b282b707e61564121824b05de008c05481e103e10126044811708ce012215bc2a100c61562159c33300061d1c6e683c10ef21f7c58e8b0900ee08020fec41d0fdd079e3bc81e703f90abe00e834b04d6475a08dc7130e2e046a151c40714560abc10f423f813a0a8c11f82b318ea25c2159c0bd1e8205d2157c45f09aa252a151c23f013a1d1c63a8b42847f027487086db18ea08fc37888f91e3e0a6c15142318bde101c7cd8230855b150c152c60523ed08c626b8ec0843f0a943a840bd8e8e02f400188f08237046c48c40bd800602f434b891b013905861558928817b058404e80bd043e0b047f384d10095087e0b0809d013e1b6c05e80b50462374c3bc8ab5013a2a2c3bd8acf152e26fc5898b1d1612066430e853d11363c8443185f30b9612fc61040b58db60c0405a8422817b331c04e8161013e02f42e3840f055a21b41188815043e1b7a156c7471b9a1dec3bc823b152e2ddc58e40bd8e8e37347af81671be5027e36d80bd0a561c5c388809f050d0a9616382c28547122c03ac28500e909de229887684d3135c05187f30e2e027a12fc01f035505ce229906282c3325c02ec05d000e05ba09ac1611a7101763ef80030ef609a40a781350762096c3a3874f0e9237347af82770ef22c2412d873f1ebe33141c0832108b22c748d4861d08f621cc43d887f106605cc33684bb0972097c18686cf00ba14bc150876f1fea0ccc56c9097198e01c4682427799621de466287810162262c03182a104be09cc22c8b1d235221cc43d887f109e05cc2ba847924522bf2134c0030ef604d43bc81fd83fa296209ac1350fbd070620e8815187a06aa085c73f0dd209cc08541358006096c0038747026a0d2439f841d04d21c8c3bd87791a1e458c29482771b9a3d7c40a81c10c12288404981ab0fb1070639185e50a8629a4823922d141e065c038823b21021f342ea81c084ef096c137c41d0e7e0a1a134c13504b6107439f8cc5000e1d1c3bd87791a1e17cc40a82871be6379c307878f0c062c4a09ac77b04d21c8c12d873f1ba604d466287791922187c567833d2162331c78f8333163a1ca422c913f251621cc43e85351022035c7cb82f101e61d8c90585350ad109a63bd8dd3026a096c662874704de379c3bc87471ebe0c746f98269227d09be4d88167159109a688391fa826b1dec498825b081e04d439f82678e46414463d4135826a2b245298a0b067a08ec2158313160104d612d8cc508ba1de409a826714b2331407e91a5198d099e4cd8b3b131104d65248a05026a26c208cc1191231096e3a3800311e2027412b877b0ef22a5c36d8f1f06762c74215823b1c9e331a12bc0031ba509569478a55077628f2128c7230e7a150406b424f8bca0f42004c38d001109263918d4c848b1514435424180063f0a11bc723018508963158d1c843f0fc4473409f914e027a104c27f0f890026185800882ef0a041d741678b6606ea03cc2c100f22252092c16702ee0494008801508aa082438c81ab20b10826051875b09b907fe3678876826b03f48d24085a20e46b2003ceab000e021409a41fd8786257a0f3c3c1078a251a042d1eb18e21aac50a8cd0800f31c409a80851e963504003813500061a7400c82cf04121d1c3bc877b1bce331c56782b10d56394a0dfccb1016106b6210826f22bd04e6231846b14ea1a0c1d68a68800f04d40039267010904a667d8898800f04d4003812903fe1962094c007026a1aac50a846308d62a0a003c00307961cfc34e800718e21d1c538872102521aac6f989d51b9a03ec6ae400798e2001c09a8019079632c4166869d198e1fa435583cd0082348a003c1350796001c316873f0e4232c40d786db050e1b1c3b7841d09ee174c665925a826b0f2c0df8135076206b4001874703ce085c3ea869d0d5631548f58c71105e32e41d6912117da04e44ea41e7800616f42dc925f128d06b60df83cb00061a740f38d41196207f40d686ab105e367465141fd8bca07f20f3c1bf0796079c11041659d6a0f040b241fd905e103c6e04135826a07f40ba4135826a06fc1e580030d3a089410f85430bca41c40fc89a10b56085409142258fbe06fc09a83cb0e8e07f411082250cb20e3c4d08d3b035a3d7c3bd87791bce2c2458e8b13159e11ec791422583fa20bc70091211ebe1de43bd8cc700e22c2458e847b1a59088639f87210692107468791630a5218242a18e4d160604cc23589a0826b) (q (ReplayFast.packedGroup 6 0x37cc588872f08f617d474b8ea11d3e114c765876d18e21954314827d00d105ee3c0867e81e31aac50a91f50e421cfc8f58e1f1422008c53a871d0c3618b465c817b044203c42f681e082f70ec40bd8191035a02dc19e819283f3005c4dd41e78f4e1ea441841e182262d2a0c0c245030232843fb41cd871e380432a41c188c211a453a41bd9512140a0cec405155505e6796864c82e3206436787dd1fa9056622a8b50828f066453b413d83323e52098c5af1e26051a085c1d30e6d01ae11d806a820b1b3c33640fb8e2e1c6c3a04017802e1ce43ab40df8d3601ca035c69b02b100e635286e2802f005c00180390762042403580df020a0d2408587451b9a1df4687841d00560a1c4b385f30c0602842d880fb027a065c472410b802e0ec439f841d050e06b2082c0390006005c03580df021605ec08481051b9a1df44b385b101f618fc34d8c82820b31d401c8003002e064c03580df021605ec30e810903221cbc29b8dcd0efa482c4b3884722f901ae00b80030c7e0ec4391806b06921cfc20e802b01320a1c05081ad043a0702035c0390006005c085817b00d61d1400181930f02262c084869b1b9a1df40b885c7009600bc08286f5142e1b3c11d813082e3259c2dd869b0c3a25041008e5f0a5a12f443d84bf02e221bc0bc85f30f0a1dbc36d80f483271e7456a406b8072000c00b810b07621cfc157819102f6042434d806b128204b622c8679040101ae0c8817b08f6259408485eb025a091410b87d5091601ac6f8419194e625cc1df8b1082f7260459583bf150904f653b8977077e2c62096c24514462a0a085c32104e61a9424286e282132c844be83bf14f9041653d8983077e2cb206fc96f160a0efc536409b9fa611c42b5408d869a037c16640818d3628ca039c5370b3a228a00bd143002e000c01c863f076201cc040809b196226dc3c0845b13160424017810508da373405f8f0d040221cc43d8819109e02345908ae7086610c4214833d07c237441558a3905e9023622d85ad0efa02340ce87b91631042622d83b1136e00e48708dcd1bce02fc34d913f10e620640468b21145a2b9c2148dc6811b02fc34d85ad08fe023204dc1410e8a09cc352920d0dc21a32039c07308b60202039c01722862d0c01c805906421cfc0398b7f01362d9a039c73f007201cc63c809b88f61cbc7848e97109a17cc44282cf0edd01ce01c80728103005c02cd1431be5012631c857280571cfc0fe401781020ec400b81e703c1005e024802b0102005c1d8833300b21cfc658813d013605041218ea921aa13bc49b80631fda0c5c0c9409b8762020400b802b009200e402c873f228604b402c813d03f101661998109022e1c8c02c85450e7e0a1c469839d057e0ada043d0d1026d016608481170f521fd453a81cc80930ec4085802b8102005c31f83b10e7e0ccc78f813d00561cdc02490e103c229d4135863d14d20822015c3b101023c7c02c8017027a0ccc01c8ecf0e7e43840158455025900ae31f8453249e05ec043809b0efa00aa0bdc5e50a86185446240eb8692107481b4081802e0ec4040873f0bd61c8c0018765081e10740f387ee8103005c01c83b11d9e1cfc31f80030e46020408b8cb101d6050412185411d5211fc3c089b7122613bc3d4825d1316018c54882a905421a5c1ce8f871e1a2a946f386cf021f116449040eb9d9e064439f8723021e03ac096c1bd010d043e001863f1d9e0204931873f180604b439f8615069210748b183a9131605ec0be810f055104b678684591b9a150c2f280f30e46103c1338c25025a379c7ff833915e626320c8c08102170c84121922909061ea2040cecf00063c7c02c81bd0e4618fc04080eb0e7e021e7868aa5010e379a075c73f072231ea043c459227e2484439887b0d9e3cac420876f207a17cc2968d1116cd020639f872308aa3f340408349083a22ec1708a688103115492785430bca103c133822b0f550166121854120c628dc0c84017a4ce005a015cb1115ee2cb402c8b18802f00e400b8697231e1a6c01580eb165500ae08985ed04e630aa00bc03907623b3c4c682e5002e006420e82a2802f0ec431f811305ca1cfc01c808702161c6c1d38ecf1e8200ac41480390006151c38d853504721c8c1d88453002e19346c28873082220640408ae714fa371c66f40818c9a21cc0018dcd0642379c3be861f16222cac56a872f241500ae3d18717022600ac36484d104e22a84040844c82171c8c1318240810f044c39b80870216101c00c841d043d042e76781130e6e021c001873f1e82410429a8a1104d645dc514810b09160bb45738a7d16ce0b9c5bf42ed800637343be823b21c2246c450829d12ad0b9e19e823b12d5021e089806108ce021a172c03907623b3c4c6803907623b3c702873f1e821c8c001809918f62a947868dcd1bce08ec26091010d0a21cc3678f2b110e1dbc87b85f31a222b82170c2870c790b560919070859b09cc4e44275808609720f3c26b1285078e2688c2c8073000c01c81e6835b1cfc20e85b6832b1cfc1a48407083a270a01cc0030e9e1de43bd83b10c7e078c16680390e8e37cc6e68cc7047606544df874d08fe2c4a0cac747035a1e0405880630ef21dec4db8acf1be62a840ca845b01e61efa121c34b04d645ba01cc039048633641a5827522dd00e62a08f410e46) (ReplayFast.packedGroup 6 0xe40b1c1090276014c01385e703da09740b18c030ece23e20b1c9e509fd04262f381ed0036177c2ed870d0e262802029c027048e094c2a886ab0212069c8108039899e3102013c0270e42315478087170e321c443188133034e4084267867e804f009c171813b0bce00e400c8505004e00e40b1809d00a5058e09d80190bce07b41a48163083a1cfc48289fd22c60e8480a81a7154e140c27f845f00fa008c16a822f1f59058e1a4813b0032179c38687610bb60fe43b680a7884e1bd2029c5e70072140c27f80410d5e07b434b8ca5014e11cc2a78ec100a5029e35285e7007213fc65285030082114c35781ed017e1a5c1ed87230b6a41342e38543055a117c810898b14d6069c1f486f505aa008c3b3822f1f5a029a071c0e31585029e4dd8dcd235221f403b8811156e3b644c78b108073009c2f381ed099e134c00d85d700da00e400981f703d101b600d87150ed6100201cc5e7004e07b400d85d7014e133c01c806c814f1d8438783fe80db184c2f381ed0036189c2eb84d3099e237438e834914d631042f387a100da119c4d0406d813a1abc34b8053968626ec6e68de71be617440399282804f179c01384d709a6029c03680530c4e08cc3b083eb0d4a058c38e90d10c79058e01384d7099e179c05380531316058a119c02709ae179c0538053099e1d9438783fb03ef1db43e141ed8e4a462a029c0530bb9029e1f785d70eca1c9400d406d8276009c26b88cb046a08cc26985e700da189c378876d0ece0fec3b0871c80db0cac029c01b0e1a462a013c0270bce1d941f790210a861c4c1f583a0804f1ec43868ec10e461c9481081a711ae04ec7bc83f50bce16fc273825909fe029c06680cb00fa1bd437c800503ee1ac41638023086e09a41578053004e2eec24e8bb880a72e8c5cb8b9b17422e7c036850b00a607b2157c7910f3220ac3c484cb17e222b46004269971e2f1c24e8bc483ef1c8c165802108e504ee202813b066607dc17c82f10106226437a41f783ee179c2028765027609a417487b084d30ccc387840505ea1f940418a1f0de909565a1818d070507de09d84050bce175c26781f70eca1014387833322e60ffc5208083055d07de09d84d3099e175c2f38405003a00441a881f707fe290451f808305f2141c00885e71b82095209dc13b0bce10147cd85da827709a409d801a855f101417a82f90a0e0af456042a98bd2411c38783330d8a24f490942a3829e0692138c09f1571069600181a484cf1b3c08341df883a0d240ef40ab8a7202aa077c5ef081a022c07782f684572934115425d8042005412e425592f22792122cf271be5090e01782f88463000c091422b8b2e163a113c3271481079611d8647220e3e4a077c1e5055603ba0a9c2310031015e0a9805680eb0a6c03a42218a722af210fca5b12b1083e00b8a3a82f303f40bc4209802e1a3a0fec01704aa29cc55b83b3162107e60fc81fd18c6126463241fd893a12846fb41f99bde31842598df083d70ac47038f9682ef1c4438c8177229907a6535840083c342fc37941cd8db63ec2005c0470015069600b874a832b459c3784187802e29120b6c22700060972051d0590e32028a0b4c1a523121c3c77841579dca380427f40e38476038a07dc23b1fc5038e0018a4681b719dc8604081988a05b4040815702d2311a040c16d0fda30ea033c01113550146508856a806f005c0408037198a25c4714805106421cfc00b81e880a3005c73f838122da0a7414b8d211caa384417f8fb4806f0c8439f82af010200ac00b80db1d9e25947148051127e39cc0fc916d006e061c03280d11a4239ec6ef8e5521c214340e6893700ce390206dc73f0102005c767896517fa353c07d893f1ce6036c05d80e28103005c1398081198a25c473f828b03d5020613980172286259439f893f1ce6036c0ca808124ce1ff40f04081a28625941398017010207e600b896503d71cfc0f4c93f12c10206141828b04fa45b473f91e5010228c20f0c46d03c1038e071927108f649ca06dc965042e036c6ef41e7869a3c6207dc71301f507865838e6e839b07ac0f48d89249a36da00bc003002d06be51c82f8835b074c8b541939a1a17620c8c229010d05963d282f4802f064c4178016827311ec0a54069a12e492424584490bb5005e09c8069002e29e40bd8017027201a453c86ab23ea33140b281cd035e064420e8d0f22c614a428c8ea11316379423d8b1c832301a409c81af002e29e48fa86ab039a059450a81ad19620b2c6628ea11ca611ec0c841af94de0f04584419194260f044fa41398ef201a2084c6ab142a3c046354069a432005c0348b7b0d5632e40349219002e2dec8fa8b7f16ce11ec658873f145a1aac50a8b21021207340d682cb035e185409c8b51032210cc21484311be21e544868e60835f005c5bd91f516fe1aac0e68b21142a2d9c23d81af16a206447508433085210c47658df10f2a3984372890c835f2dc45c091f5039a387c0f382211672138c57384c11c9503c63a188ed0d4203c209cc6ab142a17948f58e1f030241444d08023041e04e4207406980d232c40c986ab0e7e185465b41ad8e7e0a1c0d7841d1e1d064e90c81f881e309cc65e4069a432373490c81f900d206440788aa4832305ec5a14069a4322a9490c83b103f21aac0788cb923ea1aac0e6877d017e))))) (q (q (q (ReplayFast.packedGroup 6 0x54410b800b04fe069439e80030a821c8c021871924ba014453583510216236c0248ddd01ea3ee42fd81b480a3000c005827f008648ec0a881a5042e36946a1805122da021c04b80f703a2023204bc147149d0236005802f1bae0c9c2e3808e810f09fc497815501d23ee2028c1b51e51010e39185411cae48ec005873d000600bc78f8fc502a2085c13f81a5005e236c6ee80f5105e294421a8043036a400c0e9404984fe069410b809d013e05446ee4045947e0be201ec4e9045d002e022803d010e15042f683930e461d140058229009201440ad8ab0808b0144022803d010e002c02487450a821c8c073815b000606b2028c03d049600bc2e380510e4600bc3b24051808a00f42f680510462023414681c080a315040058723213a021c2389062808b002c02292290a821c8c0618796808b3aa491485250e4645ec244403d80a2011401e8f410282002c3a2802f0a821c8c8318117026e036486887a880a3011401e8ea9245214940a08087001600bc2a08fcd249e10fc3d4802323aa08dc020803b012e0be4486818c808b00f40a0854104ca3f4c2338044807b00f401783b6807b00bc005803d06fa021c02487450a821c8c19982f1187a499c10e80d70356067201ec0510016243c0178087009200f41db863c807b00f4005890f00a218dc2b94051801600f43a2872301b1011600587450a82165489e843f23aa1504391890f087a1a04093403d810e002c3a285410e46050c01e8045117611c401190d105ee000c028403da1c600bc02489a10632048c009803d033a34e2091c1430461021e8f5800b121e18bc2a08039146e18d2028c1270245010e31e80e70026021a005c00b00a20d2c1a48049005e010c0c981411e8209941e69239055a04d40d1828f02c9064e0c98043023a0d2c0058ab08327010c1a0834d06960d24024802f02463bf401e8d388087418c005c00b06960d340218023087e48a48b685410e8a005c0db404380920d2401787450a821c8c19982f519621eea005c34b06920124005802f0a82022413180431a71002e00a802f0a8216ac2f6800b0416418c77e813480a300bc2e383490092499c3038c4b0f6e292c0c94049800601241a5834d00a209041498023088e48a4139429380921c6424f4273a4ce048a0d1c293034509060288207807a00bc15a4051805e4144103804900a21c642a082630b2e418c8c28c34840f014402490630e8a005c2a0803b036f16541ca88f280cb45b40db806483a745b454e405180920d2c028804906960d3438c8a89093d05de1ae81a6809305dc48786390c7600bc83180490286008c02082b48093012448741778e8a000c487863b0c7205dc19981d283b7309c25982bc83a700bc2a087230f52234c08e81d282ef050c4878541227a1d149128525038205dc18a83310161074e0e9851b14ae048a0e0c143069a1d14912890f038228dc33e86f2838315040a1913d0e8a4894292801f118d05461038af4824f07040a881430e8a489451b801124fa000c093854d069a00e4120815f249d05460e0854d02860d343a28003024e1c8c2b2922503b6023480688c1069a000c093872303b6050c3a292250a9a007c008801d02a214941398673186d070600e801f0f523c1c03381c11d5628da0e0c011003a1c840e086510f950b866928f9302990b563178e12810b02146c742bf857e418c16a82e5249e3f3417042bf85c60afa16ac5411e0a165407482d485c30b848b442d58a9a007c00882d520c50b962a090d320c50b8e0e9812723aa150451a42e180223ee215fc2bf024d0b5e2458e0122d50b5660b864f01350b3e00e80111e262aca157c2af249d017e486805e84c318a414d8260859b11ec78f80be82531cfc202841d1126343c0948770858f3e5c0a642bf8a82142215ecc2718c612b46f542b783f23efc6134047808e0902027c04f157d0abe00e894300cd0ab64a184fc854b1a0c207427f80060f62134c781037d09560dc853a84a708e40034247802e1ffa024c633009104b634d812c8467009c4d1422f8fbe3c320fbc0170db907ce2f382a4809b2ad402641ed802e1a8a099c721026507ae00b8c4283d3103416b41e180c62a9a029c0530fad059e0b3824483731e0451f90e0834f374c7938a7c82e3005c17e40eb967203ac1548b7101f205c45c040eb866603ac4178b7b00060bf455f89e114fa101437a90e10d9e2e048f08171101a2dc491e905116a103ae4f0800314fa101420e8893155603ac40a91630556065c5c080bf0d9e05c431286b716e2224482887d3207e09120b8c4c102e220bc5bd417188b241920acc0f301fa0562019c23b0c3e0cf41588f931a360844406880700661fec446881905be0b7435b86bb1faa02e40dc84ed061e145c0f98f7a82db0ac400b8f9703d605c44034163a1fa445c8f34153891222f43178c30829b225c7938ae682772ea460a84971819038e0718a02822b14b427a912f0401042623d8b6c81eb27b44ed84c11395027e08a898280db027407a86a30f82130453d83b3158d014e0f0921a804f04ec0a9802680731c842884027813e009c2f381ed0276014c12e810902c6133c34c862700721a94357829104fe0a5414b88c7034e1d84301802b03d2039c036876b02da40c4008804309f6181c0a6825483d30d3c91b81c4834f1d943878f028073) (ReplayFast.packedGroup 6 0x195c0ec8654807f017c0c0803f0092077201fc03f019a435c32d4049839a06044f78e1f09be001c04c84eb0175001e00181cd0302387c07489ef09be001c2f2854320a2178422a8049081e0fb42358b030265001e0c089ef0de21b8407581cd1c3e121c0408007017e000c051801701dd028e4f789d1106a14c2003c007013a0a3c00b853080bf03a44f7805e810303a44f7829900be0a340e681811c3e41c427180eb010206348fa81950cae001c38b80bf050202ec56c8d9701461bdc45f40819c3e09fc4b280f120e20b5c14680dd066e0a64271865b000e1c5c86b80bf177e02ec04081511b2e028c6fa40eba0f603a6355873b039a1c442328e1f0cae0654075873b0e6a1cfc04e80bf0e7a000c07480ef82e207f4036809703d903ae3888e1f0cae195423281cd000641446478049842a0a92019ccc5002e1dec3bc80031962069c075817b0f022c6c0198a0f004a09140778049037608e40f48f5e81df1de43bd817b163600cc50780251c2d03ae3bc8cc5002e1dec584872b1d6a1d4a023c7230452011c13a856a81d31aac37c828f051a14c2073c15503162efa070c6330db103662028dc1011e04a2035c72f00d5035611d9109134d034e3dd891705a1014e36d805281871df40a640b58062116c10740b380061a943578186815303cc07740a381ea07246a5409f8b9a006a04dc77d034d025e2fa8eb70a7a1cbc23d85a30af9023e55585cf1a1d0236420882080f7014411f87470ef61de46f9822f22a22a5c34f872c80f31b6c3c087b90602155c07c822680cb010c66340518e8e000c3bc817080871de4019c003034e08ec3a3817100660274358804f067610ac03240338006069c11d874702e2010c39f877b1ebe00cc143826f082205347c9833d100e10ac40c8b1d02c20f82019c8fd1202000c0d382d300322c7c0a6861f006605b2021c1b3017a1de400181a70476005c662847d11560124021805106c6203443c9101211201963bc877b0e8e2c741898de680a31de400181a701e603f4122906302e9010e02187790006069c11d81b3017a331400b82d30c7e114c91b842f234a09ac0a680f700560f344ea4043836602f43bc8003034e08ec00b8cc508fa22ac024877b0e8e0174021845302f2469412280f31b4e2282024ccc5002e1d4c1da86fb2211010e0d9805d0006069c05e8cc5002e059c289854102e901061d88ecf054500e616381a6806308240fb8a80804b009400580b5005b00bc2e392670e461cf42a08025024a08a401685e5247626f4652402d804a0b0439e802f0daa01e42ab876d022208ac0514025801600bc00487550b8e00942f686ad0eaa1cf400190e90d4e0afa012c02f0b8e370433a400980160274933804300ca01ec4a1867b00120cd439e802f0a82073c27787b501610026021806500f6250c33d80250e7a00bc2a08041001200c42c9802d09dd00c639e802f027e008c01684ef016212042c7402d883e0ae402440098e7a010c012806500f60104018813f0046014421f87231176250c33d80a909c200e4004800b005e0be417a876505560fc42b280630ee2404c367829504f600b413680be80a3010c01280310012418c0be80d4807301ec020813f00461cf401783ad08c60b5417a82490b123142018c043004a019403d804112861cf42a087230b2a00c421f8a6b156611c401c857280631504021873d0b2a019403d80a9004a00bc39185670f923fb406c848305f20aac1f880bf0ee21b3c0a9802d847226ec34d81071bcd00262a08c4b0c0e00b40698008805b1cf42778fe50b250026021802500ca01ec020873d005e1c8c0678031005a008c0288fed05f200243d28acd20060712028c73d0006150483085671df2429a020c02f002a32b410540098e7a1dc43b980cf0086019403d89430cf6312c2708003004a002c017854105a61c8c0248031005a01440119173045e002421f8ee7028a23cc0b8806d0a5a3a5475284a1194d002606780b31286053c8318a951266062477c88f5124e0bfc1948803084a13a420d883900da00246dc4031849a090a012c04300ca01ec018873d0e460094020801f044a2aca020c07b0062008c1d6846321550096021806500f600c4016802480630054020820a805b007c157820a804b010c032807b1286023c0658101055a01bc39e800b005e008c0128479087e120c4ac80bf00621a5c37a86cf005a0a8411c81cb14321cc493c80ea805b256414a8137055600b44dd808788b208ba016c9590d2e021c01688771bcd021e0ed8c5e804b010c032807b055a250c33d808f00461c1c065873d001600bc2a087230b1e07140fc85a51dde114c45d8565005a1a5c8098295026e0aac1f887710d9e21dc012407b8e7a1504009801d00422c0c1a7809b103e2b442f285c080cb010c39e802f0a821c8c03280130b8e0642032c00b04a2019439e80030a821c8c156807b0f920d4c0e2407b92860ab439e80030e4635ac02086c10f5206c2032c02f1d05014639e81ab07ee007c167924f02b90126161825f07f9010e39e800b005e150413f82170086477c03d815f0f02014482880e111b6012451f81551ee6019203dc01100a300bc82881aa8087010c1038050808b00bc3c0804480a3010c91d8151042e002c13f81a50e7a150413188db1bba1e0407a8a3f0ab201ec0da4043a476)) (q (ReplayFast.packedGroup 6 0x25c3af8035023a048e77285c509fd047614c8283053a1c8438587090e3e1c94348811d182a2fe40c3869b0061047614e849b0932307a084c47b030d00ee04b875f0e421c8c5d98109175e11b436185031762110424e847300762e22084c4a709522edc14e8b8881671c84391875f012e01bc16981090166047408686c308da048c2558125894e3062091cc090962302a086c6970ebe1c843918c11094e12d4602810d173d0476059806f012e1d7c3908723023a306c60a86c308da30342528c1e823b02cc14e811d02462e8c5ce84a51749048e04b870b0e1246fc77280db0d8e2d4c0108fd70edd047603780970ebe1c84391846d0d862e7c08ccc110966304a059c0b3022f1274088c4a1183102ce03781110ebe1c84391811705360a745cc8ba309222e742368503088224ec5c5800108f602ca08bc75f0e421c8c60d8ba909220434606411180de1d7c39087230d2e125424d8c09174604362368067078e0462084c06f012e1d7c3908723021211b403386c3021a044434b84a3078e045c08cc03b0379045e5ca82d9172104463af809700de1c84391810908da1b0c086811701ee1c7c04b8725059a07f2084c06f012e1d7c08481190d86043424a811082331c8438f87230215045e08b82d917de0a6c5f3411797b20a6c5e741118212125c08882d917de0a745ca4111a51a2f62086cbd305b22faa085c043160d04265e882d917d103e6020871f05762efa07ac71f0e4a27e4075c9fb142d025e04b829d0e3e03ac19b81a501ea09a47d940f78e46010a07acb9917f612cc5fe40eb812e03ac37783370f023e1c57c8fee81df2e4c5cf866b175503ae075870f0f2d03ae1428097866e49da021c7470086379c021807b0e0202743c9803280f701240b7404380f609bc02181cd012d01ee02181cd012e010c001807b1962438419980eb1315025e05e816e80f7017411c80331156202400b87471b9a3d7c0b58df28087010c03d809d039a05ba021c747001a000c01988ab1036025c658828704de104402187fd01ea04641558dcd0ef203ba07ac6db0c2a2272078c1a701df3f540a64043812e09bc029804281d71bac0f140ab947e028e20690a30ab101fe658840d00fd025e04b8033115621d466287470ef21dec6f380a302de44fc22988ff0639028e3bc80331156202400b80030146390c12982e0812f0124021ccc7008605ba03fc2690f020cd403f892b03d1003639f800d00f61cd44dd800d0e7e073404e400d848a025c00680f701e202ac19d80f50e6a1cec05f80eb0e7a1c9c38880ef16ce2e047e584531862037c5bd40f78e2603d40f987350e7602fc33f810081df03c4055833b012e003407a80eb0e6a1cf4393871101de2db47e584531862116c5c240ef815603c4075877d0e7a1cd44f4833b0e4e444422987350e7602fc39e871118622c4406f89ba8157025c00685bf01e21cd439d80bf01d61cfc39e87270e222abc55b80ef0a6e18940138a8d067a44442298c3101be2b0a006c7350e7e003455f87350e7e49e2006c7350e7a02ac5b382450e7602fc388800d16f630c40e684531702189407c400d8e6a02ac39e8b67048a03c419d873b017e03ac30e800d1fb502ae05587351be502ae05580f10e6a1cec05f80eb0e2203dc61881cd18aa114c11c8f0910a220444d380f90c4a2cb207bc0ab01ee1cd439d80bf0c3a277c07cc53701e20cec0758727222103de39a89ba81571cd439e8c78812f03c439a873b017e03ac39f873d0e4e1c442bc809701562d1455b833b01ee444430e862516d207345b640f79666114c22e8c3116d102ae04b87350e7602fc075873f0e4e02ac5578abf15722a8c2fa81388157025c39a873b017e02ac07b80f9025a2cd207cc7350e7602fc07b861d015603c419d80b681ef1cd46f9873501f203dc5b940f98e6a26ec39a80f1015617d419d80970e7a1cec05f80eb0e4e073405b8625168204240a540ab81e2025c39a873d0af21cec05f80eb0e4e1c441228b39015618743128b7b039a2e02055c33b2222114c22e8c3116f5025e39a873d0af203c439d80bf01d6000c39f8727012e03dc080810b01f2091455f8b7b16e202ac51688051641042e2bc8b45156e2d845b4833b14ca226c8888807108e218c229855d01e603f44eb893503fa363c51340f98e6a1cec05f809701ee040439f80f924f1040630e8625170903e6078833b01ee1cd439e85790e7602fc8a3884f016e2d2435e8b7281ef025c39a873d0af203c439d80bf01d61cfc38886ab18aa30c44e88c1d1be6114c106855b108e213c42980f701f22adc5438b6c81f311ec7a38ea11c6a17d432f9147157103de5b38abf16e219945c04097839a091439a873d0af203c439d80bf01d61cfc39387110db624643638eb9097e492407c847b012e38d47518abf01ee2dea07ccab716d20cec11e409788f6025c79c8e3516e62ae407bc66908b62342055cabf21e6451c42f884f0aba02ac8d040f58e221c4c295876720a903c600187351b9903be1388ac680a71aac02940eb8e7a1cd45a140e98ef205da06ecb370ee503662d18f46814705ec06c405980b202060248aff04b63c9c582405f998e2632024c6ab007f27bc620400782f6273c355803f000e03a437886e100be387c3d486310091017e10f80d1240100fe0748e1f007e047408683ad0093) (q (ReplayFast.packedGroup 6 0x116408a40398e7e10744828815069210148b9882f00ce405404780c70355008e011807a806717c4020402380a2010c011803300ba499c032403380ca010c9338239017a331401988ab10ea191c3818809000603a2011c04300ca061401185e700ca035c01c88b5047e00cc455880904ae3e5c07988490d7a008c3bd907100b1008e0818257047e00cc455885d10362024454838109ce019401680230152018407f853d0c3e18843bd89c503323c548198f950b9617e40fd83070832131c41b882480c3010c11f8065001600e63bd80cc804708fc032804300161dec5658061004603cc11f804304ae331401988ab10ea44fc229861f0d2600e4289406184ae08fc01988ab198a008c0798065115e040c021800b110a202456f835f0e561c0c1998f1f15d6018437a402380ca08fc6628033115622bc08180430016221443a802308a644fc56f872b06663c7c57586f50c3a018623d81048047010c39b806100ca08fc2f581c70a0e1c4c38b871b0a8e0224011826b01660bac02040398a6a095c1aa823f006622ac40488a90e561e1c1ac877900710186032823f198a00cc45580430bd608e48ff845300c2141a081c93100c903fe395820481f324340d740f7849e1152075c01701d503d611c8c2e81df00745e540e1902a1dcc3b880bf0be61b3c3bf40db80b6024206bc02f0081034e22d859d1f95033679380a481533e4c7cb8239015102960528b108003000406940c78002079a060c001026102d600080d68167000408f40938002024a04ec00118f5025e0008912812300048c4408b8002198a03ec00107b901b6000925a80cf0004823406180020bba02bc0010e390106000876480771b6c3b7403580023b22018c00122c100b67938dbc802b00b429d400f869217da002c0010e7e09bc20e890522c62a9c37288150692009c2e381f1213601f4811845f0c1200041a480931442077c11a80228003000400786f480030054000800f053e1be2000c0050e3e1c8c39281eb000a005c390871f0e4a000412d80308003001407c801500c2005c390871f0e4a01040188001006a03d45eb823b1b99000600a80f900c21c8438f87230e4a00ec605846d08e617140458c130256240c5de86a5000211ec05f4041801e001407c801500c21c8438587090ec21c7c3918725176a010417c829704fa307c01d803118161a6c7758691017d01060078bf5000a005c01a8bd705b603d201ac0150e421c8c392829704ba307c2398125181500165fd800f0df22ff4002849917f1001600284a517ed005600a80350082005401a84a109663042020c00f0df21bd40029286806b005400786f90dea2e8c24c84a5173e00145ce4015974a005400787210e4623ec0608bf5181611b42e2843f2022139c5da893b13ca2f045de803517ad00ee390871f0e461c9405a403585b6015a00ac015174a005460c800f0df21bd401d80150e121c342548035181500ee00a8ba5001e1be437a80db11f50056384871f0e461c3400a812f0b262d0a00ac00f007600545f980c7172d00ee5d1800f0dea1be4384871f0e461c345a19287006b00142c7401589662e9c01a88430fb61c8c30582450e3e1c940b88d25171a2e6400a818302fe2e3c5c581ef01fa10e201ac60b0a1e1c84391853309661294273926e802b1c7c3918a70801f025c01d8015008201b401a8527001e02445ce4015853201b404b80352182019c04e801517f5027604b803500da149c00780410962129c605406d80ce010434b803b0e161c24348833300da2e7c608828f023a0432036c0410076126c0368ba305322fea033c041006a00ec04b868705062472020c041050a010401d82831751010601a803b012e010486080671752305414c8bff00db025c38f8725021207f2033c6ef00690106352803b17520a645ff8015802e005404b87090666038404e80f4806b01b401d872300ce0a1413c8283050201045d48b99006a005c1e382a680cf01b404b8709127e01b400a87210e3e019c3308333017e1a7c517406780ce0a6414e806d0e3e1c9460a8c2317c62ffc335818680cf03dc036803b012e1d7c38f80bf00ce055c077406d8d4a1c2c384868d00822442033c03b0e421c7c391806680831c2c04b8ee50d8e00ec3af87210e3e1c8c141827917562ea45c8869d00821b0c033c46d160e2e72020c69d0076025c7728ba10e421c7c2e29155173a2e5432186b3170900ee01d875f012e010409186c28083025c01d8ee50ebe1c84385871f0e461c94236806705220a6c14280db0d8e03346038bf7002e0104059865d00d201b2066c7210e4611b494380c189523062059cc0917a22f6c60780c10fc5019e390872308da019a01dc1170231005604b87210e161c24391872505a6005412e828f13ca0a4413c8ad3091600ea048c4ab1749019e03384b7095a3032033cc0b095e307a01dc13b006b00d40818b9e806b12542518b9c802b02cc16980970ebe00ec0338015053a0a0c14c803517f6048c5ef8c1b0e161c2438f872518221a443338186802b019c059803b05a600545d181111821019e059803b05a6047400a80ff05a602cc01d811d002a024414d80cd012e1c8439181c511e6019c0eb8017162a075435c4091812e1c7c39180f90a3a2ff414d85a4802b033404b875f1dca171427f8091002a122c3528958823b) (ReplayFast.packedGroup 6 0x1faa039c05b002a379c78f80af0db6000c08d891b0dea23e463a832f034200342e3840f0176044c0d2896500e9016e00a89311bcd005602a800900f201cc02d8f1f017e017c4dd807d022a01fc0128015014901fe4dd823b0e620cf4312807f005a02044058871110613c407d80f311c1020603e823b05620cf43fc881d11160b7c16e8d6123ce433c47b80b9033610547c5407f84760cf42a185e50f1a20744458d610c1a23da03ec7590af501e60018dcc80e7002402d80030d563734003805500be3c7c05f8731067a18941588df30de21b3c4cc83230d6e104444588830a7214dc0168b550199016e41789bb004a3c7c05f807300b601be23d806e80e73c7c026882f137602fc34d804100f2002419f80730446080c22d822f0bd637ca039c06f13763c7c05f869b00e614f40169051048901e634d804f022204b403980ff0bd6022202dcf1f009a20bc037800900aa000c6e689bb1e3e02fc34d8625067e034c02d8003066601e453290f3228e123c1018807103a216444084530cde01fc1af807d02060474209813d005901f619f8625016e1df403e802d0a86016203fc171070e168c2bf407993763c7c05f83330a6a189419f80d30ec60914504869b00f101f63b1869b0c4a1df402c856708a601e603b864480df03343be810c80ab015402740478aca2c5408f81490999011614e8260806b1c1429e810921620172012c0031b9a00d411c823b00be00946f9845b0372379c0178781147e0bc415586f5117207fa01acc751bce00d4022802d0e7a1e0431f898b1e3e02fc829869b10fa204402387710d9e041c0188023000a17ac03380f320c1011e6f3873d006a2184022802d00061e0431f841d0002017c00c80230a82019c0799063008e369c7e69165224208bc1658d0680cf000c6e6836106c60cec0b880558efa023a011c003004500d601a8c751bcd00d60048045005a000c6e6861f00aa02fc40a8411006a2074405887109e231fc32580f302e637ca01ac0031b9a002419e813d23ce3e0c02f8013806a004a02ac0031b9a0cf4022802d0e7a414c34d887310f6447c40c8887109e005c0b881630efa27dc02f8025010101160018dcd0f7202b43018b551bce1b3c3708045082202fc00490530d3621cc3428819097e3e540cb90da808b379c0018dcd0116009c2da81291f050056397861d04760cf46f9800d0a6e20b44418f81111a207434b81631236379a009c1b3001208bc0018dcd24ce016c06d800d1be600b429c80151bce004c26080e1082201f4001817100823734004833d045e045c10882390666063c178806f055613cc04680f0802b0d6c029803b12360a1c05f89bb116e1a5c20882ab0992364c7ea4013a4ce37cc0d980db10750026061810480030004202804500aa00546f3882f0012171c1178f55080a414401684c10b8e000c93389bb0472004c19c84592172373443982111e5605c475b81fc8027101419985d905ea1be40648012802b005402ac405008a3d540018055008a101411c8067083a003403c8de7105e26ec03f809f0be218546198094813f0ccc0514095801a10141178df3025602540b480ab005a27347fc409580a20254059407f93761e040558a3f045e1be417a8dcd022e37cc34b806f0d522de429680b280f301e429d4055800600d402a807d905e26ea02ac05504aa379a02ac027005a22e4011c2450a72116c110906f00463732022c333008a0b041558405024e03d42ac4045845e0b04001882f137611640228de707e20fd415584050002015415484fd00ce414404f846d001a436c30a807d0389015617c8239217221cc44390cf0d9e338c85c887b109e373482880ad1be61af43548050808b0b046f3882f1376187c1558405005a08bc87a8459008a222c03788710189011630f84c121ea116423b401387fe1eb46cb829501cd00061998013000203e410b83cd0709000609281b301f2004c13f839b01b64384933842100fe000405140138df21aac07c81230df21a5c4dd80450026015410c8c4b0196033c44e90e10ed21b3c370876d1bce031c0d484c3005a041c11c82f3045a0a82083c685098208ba063c547018d01564dd804524ce004a022c0f902461be434b90e10ffa108437a8de70432312c367876d01960114179818f055609dc283404584723d9c34282f51fda12fc4ba81f0802726ec37c8697008a004c00190e10dea379c2ac86cf0196041c11c851e808b26ec07c81230df21a5c00190e108421bd46f386cf0dca28e4083823905e6147c02a8021008a11d449241078256041c02d830482573734094c1170d5237ca07cc4050252181c10c8c4b01f104a620f8405024a086c89880f9819603e417a861104720aac093cde7117220bc37a826713750496109855882471b9c21140c5818a0be2011c023250103ae01180ea81c3008c07040db8046036a080c023020100a6011802881cf008c073411f80462efa071c02301c5047601181588233008c0a840bf804602fa072c02301c9045e01189de80b7008c02d41158046241a088c023156d04360118b668213008c539410580462b52081c023164103fe0118aa281d3008c50d40d78046299a05ec02315ed02ce01189e08153008c530408f80462a7a044c023155d01ee0118a2c80cb008c50b40618046271a02ec023144d014601189d68087)))) (q (q (ReplayFast.packedGroup 5 0x21cc19d8853009e0364088400f801e1b6c14383010e224284363400f801e00b400580030012008478f80110e2a1cf40068735080202845978007017e40c41658101003a162c015843b00a900ae6e6801f9376038c11d833b00f602dc02e401181ba00f4304400f801e1b6c14383010e22230a007c049001200840d58351003e002c78f8ee30096024c006876719f6003c2f58258801f002401081ab06a2004400e831900161dc47c3800d165e001c16583f90ec603ba004c03f00120104017800b00921cfc78f8003081e10741a48d0f1e4e003c14f8289079a0ebc10b8119018216240fc400f807e3c7c39f802f083a002400b802b001e0a2c5aa806911e5002639f8f1f007a24fc0248017007e000c00486e50d5e00cc47981e1006d00ce14f83cd12ca085c08c82b6801300fc3579163083a000c01e802f0016012439f803f0d2e3c7c05f8de713760024019824501be264c02e810903860142019c5eb0bca021c019403d809200e601f86af00ad00be0058cb10e7e3c7c00186db04de00ec616840f0a42010405884f721c2034405781c4801724c400587150e7e003439a80210002379c20287e50b8e0aac01f86ab13761a5c199904f010e21da005c03f0d561a5c78f800b004210143578333000202fc6f389bb02021dc4367920711020094026806f0cd9002e005803f0d5600e47938b7d0c2a00f40178b0d08da493c61481a901ed00be01f800b00061aac00b80391e4e1a5c4dd8b7d0c2a00f4035823900a63c7c02d8763031e0bc427e80b50a9200ba02dc03f0016000c35580391e4e2df430a803d00b6014c78f859900da067c031802e80db26ec78f80bf007e1a5c5a1810b01ca46a43be8077014900f601f86ab1376179c01f869700b6227404186cf0a0e0acc281400b807e1aac00580030072005c34b8f2713762df403582391c9e1bbc09081f4801700e401f86970d563c9c4dd8b7d1e3e02fc0198453001500ce01691a900123e0c1178873033213044908f2b107d002e0058f1f007a00be49f81c48017002c0178032807b267400b8f2709fa00fc14f803c80d700243f08dcc80b71cfc30a81be80af00944dd40538e7e185451f40059e3e02fc4dd869b004e00b431280030c8a373402f802310fa01ac0028811019a263c088404b83563afc0768f1300ad0056357801480433c9c00ac0151bce016c01080530e22185402540539232014c8f490e080a71b6c363823300a601b414387cf001901b648c82c50db61b1c11980730ed6174c0364073807600342f2899e8043016c00a8de70db601cc04b809d0e2224643638075004248ac37a8fef0fd501d61648f0f165e) (ReplayFast.packedGroup 4 0x2140274007807e3c7c35780be800b00fc357803f0d56003c002876d1e3e02fc004802d001600fc34b8003137618746e68f83004a017c00f908910f621f4420881100ce03f46f98007045e1164422817113761874324887d102221ec420822f1b9a3e0c02f89d3108a013a003c5eb0dea262c19b8c56800b00fc355800708a60024010802d0016000c01f8697137600446f3801b1b9a3e0c012805f047605e46f980050d9e26e411785eb0016029a008c007001e0024010803f00761c4439e800d123243841f3829b053a01042e3924f008d001e78f80bf001e0024010800b007e000c008876f0e261c4439e800d000e26ec00e8c21123212fc92483e70b8e08bc72f8171008a438200ecf1f017e002c00389bb0c3a000c0168009007e1a5c6f3802b220221f4408806701e615aa008c0030012008436d801b0d9e1b6c01f80110d5626ea008c0111bce00b401f8697004500466f3802d001600fc34b800717ca26ec087822e801f00b400580030012008401f86971e3e003c3f5877318b6006c3ba90d9001a02fc6f386cf000e18944dd800508a62f940158106800b002c00389bb0012008401f869712420014117400f809200e400788ef0be600b401f86af00920ec40058003001200fc34b8f1f017e379c4dd8101006a373400f9101223e)) (q (ReplayFast.packedGroup 3 0x2a40048031080e026405e80590016019400c8007039a023c4dd809104761174016844303d60212005cf27000a002404c8059001a00c405e81b301b60004498802d1bce14e407040099e4e0014009803f002a005c7938105000602a478f80bf0d2e019402489bb0c3a0792003c7f1000b0014001800f0135001601f86af000e00240108005004e002c01f80650206018405e86ab00e2010c4dd400f807e1aac0048021000a009c7938007001600fc34b800313761874008820110f621040078171076603ac4228246801f00fc34b800b0012008400280271e4e26ec003861d001e004607480d501fd003e22c805f0efa) (q (ReplayFast.packedGroup 2 0x600281b3007e1a5c0188099001a001c35580db000224c44dd802d0ee6379c2f98df30f1e08ba003c0050132101c0188f1f017e002401f86970006006400381cd1376024430e800f001637ca007c01101ad002e016853908ba1324439887b1b9a00943be8e33109e00a45af4009800a00fc34b80031e4e) (ReplayFast.packedGroup 1 0xfc3578009007e1a5c78f8003017e000400a8005009226ec00b8dcd00be1df411d8aad05c1001600080130009)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31560 : (runProg 6 (evenMask 217) (s31560,get4 s31560 0) p31560).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h36 h64 h69 h79 h84 h96 h104 h108 h112 h118 h120 h127
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u100 := (R u36 Z1818 36)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s31560 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3546,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z761,Z5216,Z761,Z761⟩,⟨(R Z1499 u125 125),Z6578,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2427 u63 63),Z7504,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨Z288,Z3786,Z288,Z288⟩,⟨(R u84 Z1001 84),Z5406,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1802,(R Z6834 u104 104),Z1802,Z1802⟩,⟨Z2655,(R Z7765 u108 108),Z2655,Z2655⟩⟩,⟨⟨Z462,(R (R Z4443 u96 96) u112 112),Z462,Z462⟩,⟨(R u7 Z1137 7),(R Z5612 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6944,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R u57 Z2945 57)⟩,⟨⟨Z577,Z4896,Z577,Z577⟩,⟨Z1341,(R Z5848 u112 112),Z1341,Z1341⟩,⟨Z2214,Z7231,Z2214,Z2214⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3595,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z817 1),Z5272,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u127 Z1597 127),(R Z6698 u108 108),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u57 Z2515 57),(R Z7547 u104 104),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z316 7),Z3839,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1017 84),Z5458,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u36 Z1827 36),(R Z6865 u108 108),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u120 Z2693 120),(R Z7828 u108 108),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z486,Z4702,Z486,Z486⟩,⟨(R u71 Z1174 71),(R (R Z5636 u96 96) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2018 71),(R Z6997 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z631,Z4948,Z631,Z631⟩,⟨Z1385,Z6006,Z1385,Z1385⟩,⟨Z2246,(R (R Z7283 u104 104) u108 108),Z2246,Z2246⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3677,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z888 u20 20),(R Z5320 u112 112),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1692 65),Z6741,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2563,(R Z7648 u108 108),Z2563,Z2563⟩⟩,⟨⟨(R u7 Z341 7),(R Z3947 u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1058,Z5494,Z1058,Z1058⟩,⟨Z1879,Z6891,Z1879,Z1879⟩,Z2758⟩,⟨⟨Z529,Z4788,Z529,Z529⟩,⟨(R u121 Z1265 121),Z5748,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2112 121),(R Z7064 u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3058 121)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4985 u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1407,(R Z6218 u108 108),Z1407,Z1407⟩,⟨Z2310,(R Z7379 u108 108),Z2310,Z2310⟩,Z3443⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3738,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z928,(R Z5350 u96 96),Z928,Z928⟩,⟨Z1744,Z6786,Z1744,Z1744⟩,⟨Z2619,(R Z7714 u108 108),Z2619,Z2619⟩⟩,⟨⟨(R u65 Z418 65),Z4254,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5557,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1921 u69 69),Z6911,(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u127 (R u120 Z2856 120) 127)⟩,⟨⟨Z555,(R Z4832 u96 96),Z555,Z555⟩,⟨(R (R Z1313 u30 30) u58 58),Z5794,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7192,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u126 Z3206 126)⟩,⟨⟨Z701,(R Z5040 u112 112),Z701,Z701⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6434 u108 108),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2346 u125 125),Z7451,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3564,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z774,(R Z5236 u96 96),Z774,Z774⟩,⟨(R u126 Z1544 126),(R Z6610 u104 104),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2449 u79 79) u112 112),Z7516,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩⟩,⟨⟨Z292,Z3803,Z292,Z292⟩,⟨(R u84 Z1005 84),(R Z5418 u96 96),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z1814 u100 100),(R Z6843 u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2659,(R Z7798 u104 104),Z2659,Z2659⟩⟩,⟨⟨Z470,(R Z4462 u96 96),Z470,Z470⟩,⟨(R u7 Z1145 7),(R (R Z5618 u96 96) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1977,(R Z6955 u108 108),Z1977,Z1977⟩,(R u121 Z2949 121)⟩,⟨⟨Z584,(R Z4924 u96 96),Z584,Z584⟩,⟨Z1352,Z5954,Z1352,Z1352⟩,⟨Z2233,(R Z7253 u108 108),Z2233,Z2233⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z845 65),Z5290,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u64 Z1613 64),Z6717,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u57 Z2524 57),(R Z7593 u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z322 71),Z3858,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1022 84),Z5467,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u36 Z1831 36),(R (R Z6874 u104 104) u108 108),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u120 Z2703 120),Z7842,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z490,(R Z4738 u96 96),Z490,Z490⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5643 u96 96),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u71 Z2023 71),Z7014,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4956,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1390,Z6022,Z1390,Z1390⟩,⟨(R u36 Z2251 36),Z7301,(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3388⟩⟩,⟨⟨⟨Z87,Z3708,Z87,Z87⟩,⟨(R u84 Z901 84),(R Z5327 u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1700 65),Z6753,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2584 u58 58),(R Z7663 u108 108),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4021 u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1070 u69 69),(R Z5511 u96 96),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1895,Z6895,Z1895,Z1895⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨Z543,Z4793,Z543,Z543⟩,⟨(R u121 Z1274 121),Z5766,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2121 121),(R Z7078 u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u64 Z3078 64)⟩,⟨⟨Z681,Z5008,Z681,Z681⟩,⟨(R u84 Z1422 84),(R Z6334 u108 108),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7407 u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3449⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3754,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z943,Z5373,Z943,Z943⟩,⟨Z1757,Z6795,Z1757,Z1757⟩,⟨Z2626,Z7741,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z427 65),Z4306,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1108,Z5575,Z1108,Z1108⟩,⟨Z1925,Z6922,Z1925,Z1925⟩,(R u127 Z2862 127)⟩,⟨⟨Z559,Z4857,Z559,Z559⟩,⟨Z1317,Z5805,Z1317,Z1317⟩,⟨(R Z2185 u108 108),Z7200,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u7 Z707 7),Z5047,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1476,Z6462,Z1476,Z1476⟩,⟨(R u126 Z2384 126),Z7462,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3570,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z784,(R Z5241 u96 96),Z784,Z784⟩,⟨Z1553,(R Z6634 u104 104),Z1553,Z1553⟩,⟨(R u64 Z2464 64),(R Z7527 u108 108),(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R Z296 u69 69),Z3809,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z1009 84),(R Z5433 u96 96),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u36 Z1819 36),(R Z6852 u108 108),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2663,(R Z7810 u104 104),Z2663,Z2663⟩⟩,⟨⟨Z478,Z4574,Z478,Z478⟩,⟨(R u71 Z1158 71),(R Z5623 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1987 7),(R Z6978 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z596 u108 108),(R Z4930 u112 112),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1361,Z5974,Z1361,Z1361⟩,⟨(R Z2237 u108 108),Z7266,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3645,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z853 65),Z5301,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u64 Z1624 64),Z6724,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u121 Z2542 121),Z7612,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z3863,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨Z1032,(R Z5474 u112 112),Z1032,Z1032⟩,⟨(R u36 Z1835 36),(R Z6880 u108 108),(R u36 Z1835 36),(R u36 Z1835 36)⟩,Z2719⟩,⟨⟨Z503,Z4768,Z503,Z503⟩,⟨(R u84 Z1220 84),Z5715,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u36 Z2048 36),(R Z7023 u108 108),(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R u57 Z3033 57)⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z4966 u96 96),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1394,Z6074,Z1394,Z1394⟩,⟨Z2255,Z7341,Z2255,Z2255⟩,Z3415⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3715,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z905 84),(R Z5341 u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1706,(R Z6759 u104 104),Z1706,Z1706⟩,⟨Z2596,(R Z7674 u108 108),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z366 71),Z4042,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1075 u69 69),(R Z5516 u96 96),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1900,Z6899,Z1900,Z1900⟩,(R (R Z2847 u56 56) u63 63)⟩,⟨⟨Z547,(R Z4813 u96 96),Z547,Z547⟩,⟨(R u121 Z1280 121),(R Z5772 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2128 121),Z7146,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3091⟩,⟨⟨Z686,Z5016,Z686,Z686⟩,⟨Z1430,Z6370,Z1430,Z1430⟩,⟨Z2326,Z7436,Z2326,Z2326⟩,Z3456⟩⟩,⟨⟨⟨Z267,Z3763,Z267,Z267⟩,⟨(R u84 Z950 84),Z5384,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1761 u100 100),Z6811,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2640,(R Z7749 u104 104),Z2640,Z2640⟩⟩,⟨⟨Z436,Z4362,Z436,Z436⟩,⟨(R Z1124 u118 118),(R (R Z5601 u96 96) u112 112),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6930,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,⟨⟨Z563,(R Z4869 u112 112),Z563,Z563⟩,⟨Z1326,(R Z5821 u112 112),Z1326,Z1326⟩,⟨Z2189,Z7205,Z2189,Z2189⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z716 7),Z5198,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1484,Z6510,Z1484,Z1484⟩,⟨(R Z2396 u112 112),(R Z7470 u108 108),(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3589,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z808 u79 79) u96 96) u112 112),(R Z5261 u112 112),(R (R (R Z808 u79 79) u96 96) u112 112),(R (R (R Z808 u79 79) u96 96) u112 112)⟩,⟨(R Z1578 u63 63),(R (R Z6674 u104 104) u108 108),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2476 u46 46),(R Z7541 u104 104),(R Z2476 u46 46),(R Z2476 u46 46)⟩⟩,⟨⟨(R u7 Z305 7),Z3830,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1013 84),(R Z5437 u96 96),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u36 Z1823 36),(R Z6859 u108 108),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2668,Z7822,Z2668,Z2668⟩⟩,⟨⟨Z482,Z4614,Z482,Z482⟩,⟨(R u71 Z1167 71),(R Z5630 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1995 7),Z6993,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2962 121)⟩,⟨⟨Z609,Z4937,Z609,Z609⟩,⟨Z1373,Z5990,Z1373,Z1373⟩,⟨Z2241,(R Z7273 u104 104),Z2241,Z2241⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3670,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z864,Z5316,Z864,Z864⟩,⟨(R u1 Z1666 1),Z6731,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2550 121),Z7622,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z337 7),Z3875,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1051,Z5486,Z1051,Z1051⟩,⟨(R u36 Z1839 36),Z6887,(R u36 Z1839 36),(R u36 Z1839 36)⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨Z518,Z4782,Z518,Z518⟩,⟨Z1235,(R Z5736 u112 112),Z1235,Z1235⟩,⟨(R u57 Z2089 57),Z7043,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3048 121)⟩,⟨⟨Z657,(R Z4981 u96 96),Z657,Z657⟩,⟨Z1400,Z6142,Z1400,Z1400⟩,⟨(R u36 Z2259 36),Z7364,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3722,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z909,(R (R Z5345 u96 96) u112 112),Z909,Z909⟩,⟨(R u36 Z1724 36),Z6772,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2611 u118 118),(R Z7701 u108 108),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u1 Z389 1),Z4086,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1082,(R Z5544 u112 112),Z1082,Z1082⟩,⟨Z1911,Z6905,Z1911,Z1911⟩,(R u120 Z2852 120)⟩,⟨⟨Z551,(R Z4828 u96 96),Z551,Z551⟩,⟨Z1296,Z5779,Z1296,Z1296⟩,⟨Z2151,(R (R Z7163 u104 104) u108 108),Z2151,Z2151⟩,(R (R Z3120 u108 108) u128 128)⟩,⟨⟨Z693,(R Z5029 u112 112),Z693,Z693⟩,⟨(R Z1443 u96 96),Z6394,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2339,Z7445,Z2339,Z2339⟩,Z3471⟩⟩,⟨⟨⟨Z272,Z3780,Z272,Z272⟩,⟨(R u84 Z997 84),(R Z5397 u112 112),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1765,Z6822,Z1765,Z1765⟩,⟨Z2647,(R Z7755 u108 108),Z2647,Z2647⟩⟩,⟨⟨Z453,(R Z4430 u96 96),Z453,Z453⟩,⟨(R Z1128 u118 118),(R Z5608 u96 96),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1957,Z6938,Z1957,Z1957⟩,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩,⟨⟨Z569,(R Z4883 u112 112),Z569,Z569⟩,⟨Z1337,(R Z5839 u112 112),Z1337,Z1337⟩,⟨Z2207,(R Z7211 u108 108),Z2207,Z2207⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u7 Z723 7),Z5206,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1495 u125 125),Z6542,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2412,(R Z7484 u108 108),Z2412,Z2412⟩,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3547,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z769,Z5220,Z769,Z769⟩,⟨(R u126 Z1533 126),(R Z6586 u108 108),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u127 Z2439 127),Z7505,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨Z289,Z3787,Z289,Z289⟩,⟨(R u84 Z1002 84),Z5408,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1805,(R Z6835 u108 108),Z1805,Z1805⟩,⟨Z2656,(R Z7777 u104 104),Z2656,Z2656⟩⟩,⟨⟨Z464,(R Z4446 u96 96),Z464,Z464⟩,⟨(R u7 Z1139 7),(R Z5613 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6951,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R u57 Z2946 57)⟩,⟨⟨Z578,Z4899,Z578,Z578⟩,⟨Z1346,Z5855,Z1346,Z1346⟩,⟨Z2226,Z7241,Z2226,Z2226⟩,Z3319⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3596,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z823 1),Z5273,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6710,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u57 Z2516 57),(R Z7548 u108 108),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z317 7),Z3840,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1018 84),Z5462,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u36 Z1828 36),Z6866,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u84 Z2696 84),(R Z7829 u108 108),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z487,Z4734,Z487,Z487⟩,⟨(R u71 Z1175 71),(R Z5638 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2019 71),Z6999,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z632,Z4950,Z632,Z632⟩,⟨Z1387,(R Z6010 u104 104),Z1387,Z1387⟩,⟨(R u36 Z2247 36),(R Z7288 u108 108),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3692,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z891 84),Z5321,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1694 65),(R Z6743 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,Z7650,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z342 7),(R Z3998 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1060,Z5497,Z1060,Z1060⟩,⟨Z1883,Z6892,Z1883,Z1883⟩,Z2761⟩,⟨⟨Z535,Z4789,Z535,Z535⟩,⟨(R u121 Z1268 121),(R Z5754 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2115 121),Z7072,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z3059 121)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4986 u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1410,Z6294,Z1410,Z1410⟩,⟨Z2313,Z7381,Z2313,Z2313⟩,Z3445⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3739,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z938 u20 20),(R Z5366 u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1746,(R Z6788 u104 104),Z1746,Z1746⟩,⟨Z2620,(R (R Z7723 u104 104) u108 108),Z2620,Z2620⟩⟩,⟨⟨(R u65 Z421 65),(R Z4262 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1103,(R Z5559 u112 112),Z1103,Z1103⟩,⟨(R Z1922 u69 69),(R Z6912 u104 104),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u120 Z2857 120)⟩,⟨⟨Z556,(R Z4833 u96 96),Z556,Z556⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5797 u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2171,Z7194,Z2171,Z2171⟩,(R u126 Z3209 126)⟩,⟨⟨Z702,Z5042,Z702,Z702⟩,⟨(R (R Z1470 u30 30) u61 61),Z6442,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2347 u125 125),Z7454,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3566,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z777,(R Z5237 u96 96),Z777,Z777⟩,⟨(R u126 Z1545 126),(R Z6614 u108 108),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2459,(R Z7518 u108 108),Z2459,Z2459⟩⟩,⟨⟨Z293,Z3805,Z293,Z293⟩,⟨(R u84 Z1006 84),(R Z5424 u112 112),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1815 u100 100),(R Z6844 u108 108),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2660,(R Z7799 u108 108),Z2660,Z2660⟩⟩,⟨⟨Z472,Z4546,Z472,Z472⟩,⟨(R u7 Z1146 7),(R Z5619 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1981 7),Z6957,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2951 121)⟩,⟨⟨Z593,Z4926,Z593,Z593⟩,⟨Z1355,Z5958,Z1355,Z1355⟩,⟨Z2234,Z7255,Z2234,Z2234⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z847 65),(R Z5294 u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1614,Z6719,Z1614,Z1614⟩,⟨(R u121 Z2535 121),(R Z7601 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3859,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1023,Z5468,Z1023,Z1023⟩,⟨(R u36 Z1832 36),(R Z6876 u104 104),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u120 (R u84 Z2705 84) 120),(R (R Z7843 u104 104) u108 108),(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩⟩,⟨⟨Z491,(R Z4744 u112 112),Z491,Z491⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5645 u96 96),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u36 Z2035 36),(R Z7017 u104 104),(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u57 Z3021 57)⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4960,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1391,Z6026,Z1391,Z1391⟩,⟨Z2252,(R Z7303 u108 108),Z2252,Z2252⟩,Z3390⟩⟩,⟨⟨⟨Z88,Z3710,Z88,Z88⟩,⟨(R u84 Z902 84),(R Z5333 u112 112),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1701 65),Z6754,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7667,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4022 u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1072 u69 69),(R Z5512 u96 96),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1896,(R Z6896 u104 104),Z1896,Z1896⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R Z544 u79 79),Z4797,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u121 Z1276 121),(R Z5768 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2123 121),Z7087,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u64 Z3088 64)⟩,⟨⟨Z682,Z5010,Z682,Z682⟩,⟨Z1423,Z6342,Z1423,Z1423⟩,⟨(R (R Z2320 u46 46) u61 61),Z7416,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3451⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3756,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z945 84),(R Z5375 u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1758,Z6799,Z1758,Z1758⟩,⟨Z2632,Z7742,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z428 65),(R Z4318 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1110,Z5577,Z1110,Z1110⟩,⟨Z1928,Z6925,Z1928,Z1928⟩,(R u127 Z2865 127)⟩,⟨⟨Z560,Z4859,Z560,Z560⟩,⟨Z1319,Z5809,Z1319,Z1319⟩,⟨(R Z2186 u108 108),Z7202,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u7 Z710 7),Z5049,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1478,Z6466,Z1478,Z1478⟩,⟨(R u126 Z2391 126),(R Z7463 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z795,(R Z5242 u96 96),Z795,Z795⟩,⟨Z1554,(R Z6638 u108 108),Z1554,Z1554⟩,⟨(R u64 Z2471 64),Z7529,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R Z297 u69 69),Z3823,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z1010 84),(R Z5434 u96 96),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u36 Z1820 36),Z6856,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2664,(R Z7813 u108 108),Z2664,Z2664⟩⟩,⟨⟨Z479,Z4582,Z479,Z479⟩,⟨(R u71 Z1161 71),(R (R Z5625 u96 96) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1990 7),Z6980,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z597 u108 108),Z4932,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1364,Z5978,Z1364,Z1364⟩,⟨(R Z2238 u108 108),(R Z7267 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3658,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z854 65),Z5305,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u64 Z1625 64),Z6725,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u121 Z2544 121),(R Z7613 u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z334,Z3864,Z334,Z334⟩,⟨Z1044,Z5475,Z1044,Z1044⟩,⟨(R u36 Z1836 36),Z6884,(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z2735⟩,⟨⟨Z514,(R Z4771 u96 96),Z514,Z514⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5723,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R Z2054 u56 56),Z7025,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u57 Z3034 57)⟩,⟨⟨Z652,(R Z4972 u112 112),Z652,Z652⟩,⟨Z1395,(R Z6082 u104 104),Z1395,Z1395⟩,⟨(R u36 Z2256 36),Z7346,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3422⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3716,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z906 84),(R Z5342 u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1712,(R Z6760 u108 108),Z1712,Z1712⟩,⟨Z2602,(R Z7683 u108 108),Z2602,Z2602⟩⟩,⟨⟨(R u71 Z368 71),Z4043,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1076,(R Z5517 u96 96),Z1076,Z1076⟩,⟨Z1902,Z6900,Z1902,Z1902⟩,(R Z2848 u56 56)⟩,⟨⟨Z548,(R Z4819 u112 112),Z548,Z548⟩,⟨Z1282,Z5774,Z1282,Z1282⟩,⟨Z2131,(R Z7148 u108 108),Z2131,Z2131⟩,(R Z3095 u58 58)⟩,⟨⟨Z687,Z5017,Z687,Z687⟩,⟨(R u84 Z1434 84),Z6374,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2332,Z7437,Z2332,Z2332⟩,Z3458⟩⟩,⟨⟨⟨Z268,Z3775,Z268,Z268⟩,⟨(R u84 Z952 84),Z5388,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1762 u100 100),(R Z6813 u104 104),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2642,(R Z7750 u108 108),Z2642,Z2642⟩⟩,⟨⟨Z440,Z4382,Z440,Z440⟩,⟨(R Z1125 u118 118),(R Z5602 u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6932,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨⟨Z564,Z4874,Z564,Z564⟩,⟨Z1328,Z5826,Z1328,Z1328⟩,⟨Z2194,Z7206,Z2194,Z2194⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z719 7),(R Z5201 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1485,(R Z6514 u104 104),Z1485,Z1485⟩,⟨Z2401,Z7472,Z2401,Z2401⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3591,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z5266,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R Z1579 u63 63),(R Z6682 u104 104),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2507,(R Z7542 u108 108),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z309 7),Z3833,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1014 84),(R Z5438 u96 96),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u36 Z1824 36),Z6861,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u36 Z2669 36),(R (R Z7823 u104 104) u108 108),(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨Z483,(R Z4650 u112 112),Z483,Z483⟩,⟨(R u71 Z1169 71),(R (R Z5632 u96 96) u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1996 7),Z6994,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2963 121)⟩,⟨⟨Z615,(R Z4939 u96 96),Z615,Z615⟩,⟨Z1374,Z5994,Z1374,Z1374⟩,⟨Z2243,(R Z7274 u108 108),Z2243,Z2243⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3671,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z882,Z5317,Z882,Z882⟩,⟨(R u1 Z1672 1),Z6733,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2551 121),(R (R Z7623 u104 104) u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z338 7),Z3881,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1053,(R Z5489 u112 112),Z1053,Z1053⟩,⟨(R u36 Z1842 36),Z6888,(R u36 Z1842 36),(R u36 Z1842 36)⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨Z519,Z4784,Z519,Z519⟩,⟨(R u57 Z1239 57),Z5738,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2091 57),(R Z7049 u108 108),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z663,(R Z4982 u96 96),Z663,Z663⟩,⟨Z1401,(R Z6150 u104 104),Z1401,Z1401⟩,⟨(R u36 Z2260 36),Z7370,(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3428⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3733,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z910,(R Z5346 u96 96),Z910,Z910⟩,⟨(R u36 Z1726 36),(R Z6775 u108 108),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2612 u118 118),(R Z7707 u104 104),(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4094 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1088,Z5549,Z1088,Z1088⟩,⟨Z1914,Z6906,Z1914,Z1914⟩,(R u127 (R u120 Z2853 120) 127)⟩,⟨⟨Z552,(R Z4829 u96 96),Z552,Z552⟩,⟨Z1302,Z5781,Z1302,Z1302⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7167 u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R Z3121 u108 108)⟩,⟨⟨Z696,Z5034,Z696,Z696⟩,⟨Z1447,Z6418,Z1447,Z1447⟩,⟨(R Z2342 u125 125),Z7446,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3472⟩⟩,⟨⟨⟨Z285,Z3782,Z285,Z285⟩,⟨(R u84 Z998 84),(R Z5399 u112 112),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u36 Z1773 36),(R Z6825 u108 108),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2649,(R (R Z7759 u104 104) u108 108),Z2649,Z2649⟩⟩,⟨⟨Z456,(R Z4434 u96 96),Z456,Z456⟩,⟨Z1129,(R Z5609 u96 96),Z1129,Z1129⟩,⟨Z1959,Z6939,Z1959,Z1959⟩,(R u57 Z2939 57)⟩,⟨⟨Z573,(R Z4884 u112 112),Z573,Z573⟩,⟨Z1338,(R Z5841 u112 112),Z1338,Z1338⟩,⟨Z2209,Z7220,Z2209,Z2209⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u7 Z725 7),(R Z5209 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1496 u125 125),(R Z6550 u104 104),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2423,Z7491,Z2423,Z2423⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3550,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z770,(R Z5222 u96 96),Z770,Z770⟩,⟨(R u126 Z1535 126),Z6602,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u127 Z2441 127),Z7506,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨Z290,Z3789,Z290,Z290⟩,⟨(R u84 Z1003 84),Z5410,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1808,Z6840,Z1808,Z1808⟩,⟨Z2657,(R Z7778 u108 108),Z2657,Z2657⟩⟩,⟨⟨Z467,(R Z4454 u96 96),Z467,Z467⟩,⟨(R u7 Z1141 7),(R Z5615 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1975 u118 118),Z6952,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u57 Z2947 57)⟩,⟨⟨Z580,Z4921,Z580,Z580⟩,⟨Z1347,Z5858,Z1347,Z1347⟩,⟨Z2228,(R Z7244 u108 108),Z2228,Z2228⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3608,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z840 65),Z5275,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1611,Z6713,Z1611,Z1611⟩,⟨(R u57 Z2518 57),(R (R Z7557 u104 104) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z319 71),Z3841,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1019 84),Z5464,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u36 Z1829 36),Z6867,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u120 (R u84 Z2699 84) 120),(R (R Z7833 u104 104) u108 108),(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩⟩,⟨⟨Z488,Z4735,Z488,Z488⟩,⟨Z1182,(R Z5639 u96 96),Z1182,Z1182⟩,⟨(R u71 Z2021 71),Z7002,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z635,(R Z4953 u96 96),Z635,Z635⟩,⟨Z1388,(R Z6014 u108 108),Z1388,Z1388⟩,⟨Z2248,Z7297,Z2248,Z2248⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3696,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z892 84),Z5322,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1695 65),(R Z6744 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7660,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z343 7),Z4010,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1062,Z5501,Z1062,Z1062⟩,⟨Z1893,Z6893,Z1893,Z1893⟩,Z2764⟩,⟨⟨(R Z540 u79 79),Z4790,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u121 Z1270 121),Z5759,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2117 121),Z7075,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3060 121)⟩,⟨⟨Z679,(R Z4987 u96 96),Z679,Z679⟩,⟨Z1413,Z6322,Z1413,Z1413⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7393 u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3446⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3741,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z940 u20 20),Z5369,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1755,(R Z6789 u108 108),Z1755,Z1755⟩,⟨Z2622,(R Z7728 u108 108),Z2622,Z2622⟩⟩,⟨⟨(R u65 Z422 65),Z4274,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1105,(R Z5568 u112 112),Z1105,Z1105⟩,⟨(R Z1923 u69 69),(R Z6913 u108 108),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u127 (R u120 Z2859 120) 127)⟩,⟨⟨Z557,(R Z4834 u96 96),Z557,Z557⟩,⟨Z1315,(R Z5798 u112 112),Z1315,Z1315⟩,⟨Z2180,Z7195,Z2180,Z2180⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,⟨⟨Z703,Z5043,Z703,Z703⟩,⟨(R (R Z1472 u30 30) u61 61),Z6446,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),(R Z7457 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3568,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z780,(R Z5238 u96 96),Z780,Z780⟩,⟨(R u126 Z1546 126),Z6622,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2461,Z7522,Z2461,Z2461⟩⟩,⟨⟨(R Z294 u69 69),Z3806,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z1007 84),Z5429,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1816 u100 100),Z6846,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2661,Z7801,Z2661,Z2661⟩⟩,⟨⟨Z473,Z4558,Z473,Z473⟩,⟨(R u7 Z1148 7),(R Z5620 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1984 7),Z6964,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2952 121)⟩,⟨⟨(R Z594 u108 108),Z4927,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1358,Z5962,Z1358,Z1358⟩,⟨Z2235,(R Z7261 u108 108),Z2235,Z2235⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3627,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z849 65),(R Z5296 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u64 Z1616 64),Z6720,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u121 Z2538 121),(R Z7607 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3861,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1027,Z5469,Z1027,Z1027⟩,⟨(R u36 Z1833 36),(R Z6878 u108 108),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u84 Z2707 84),(R (R Z7844 u104 104) u108 108),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z492,Z4746,Z492,Z492⟩,⟨(R u120 Z1212 120),(R Z5648 u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u36 Z2041 36),(R Z7018 u108 108),(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u57 Z3022 57)⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4962,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1392,Z6030,Z1392,Z1392⟩,⟨(R u36 Z2253 36),Z7313,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3412⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3712,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z903 84),Z5335,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1703 65),Z6756,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7668 u104 104),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4023 u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1073 u69 69),(R Z5513 u96 96),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1897,(R Z6897 u108 108),Z1897,Z1897⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R Z545 u79 79),(R Z4800 u96 96),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u121 Z1277 121),(R Z5769 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2125 121),(R Z7091 u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u64 Z3089 64)⟩,⟨⟨Z684,(R Z5014 u112 112),Z684,Z684⟩,⟨(R u84 Z1428 84),Z6350,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2323,Z7427,Z2323,Z2323⟩,Z3454⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3757,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z947 84),Z5380,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1759 u100 100),(R Z6802 u108 108),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2634,(R Z7743 u104 104),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z430 65),Z4330,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1114,Z5579,Z1114,Z1114⟩,⟨Z1931,Z6926,Z1931,Z1931⟩,(R u127 Z2866 127)⟩,⟨⟨Z561,(R Z4861 u112 112),Z561,Z561⟩,⟨Z1320,Z5812,Z1320,Z1320⟩,⟨Z2187,Z7203,Z2187,Z2187⟩,(R u127 Z3257 127)⟩,⟨⟨(R u7 Z713 7),Z5052,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1479,(R Z6474 u104 104),Z1479,Z1479⟩,⟨(R u126 Z2393 126),(R Z7464 u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z805 u79 79) u96 96),(R Z5243 u96 96),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1564,Z6646,Z1564,Z1564⟩,⟨Z2472,Z7532,Z2472,Z2472⟩⟩,⟨⟨(R Z298 u69 69),Z3824,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z1011 84),(R Z5435 u96 96),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u36 Z1821 36),Z6857,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2665,(R Z7818 u104 104),Z2665,Z2665⟩⟩,⟨⟨Z480,Z4590,Z480,Z480⟩,⟨(R u71 Z1163 71),(R Z5626 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1992 7),Z6985,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z598 u108 108),Z4933,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1370,Z5982,Z1370,Z1370⟩,⟨(R Z2239 u108 108),(R Z7268 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3661,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z856 65),Z5308,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u64 Z1626 64),(R Z6726 u104 104),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u121 Z2547 121),(R Z7614 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z335 7),Z3866,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1046,Z5476,Z1046,Z1046⟩,⟨(R u36 Z1837 36),Z6885,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨Z515,Z4774,Z515,Z515⟩,⟨(R u120 Z1224 120),Z5730,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2083,(R Z7032 u108 108),Z2083,Z2083⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z653,Z4977,Z653,Z653⟩,⟨Z1397,(R Z6086 u108 108),Z1397,Z1397⟩,⟨(R u36 Z2257 36),Z7355,(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3424⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3718,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z907,(R Z5343 u96 96),Z907,Z907⟩,⟨Z1720,Z6761,Z1720,Z1720⟩,⟨(R Z2607 u118 118),(R Z7693 u108 108),(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4070 u96 96),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1077,(R Z5519 u96 96),Z1077,Z1077⟩,⟨Z1903,Z6902,Z1903,Z1903⟩,(R (R Z2850 u56 56) u63 63)⟩,⟨⟨Z549,Z4824,Z549,Z549⟩,⟨Z1288,Z5775,Z1288,Z1288⟩,⟨Z2136,(R Z7153 u104 104),Z2136,Z2136⟩,(R (R Z3118 u108 108) u128 128)⟩,⟨⟨Z689,Z5019,Z689,Z689⟩,⟨(R u84 Z1435 84),(R Z6382 u104 104),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2334,(R Z7440 u108 108),Z2334,Z2334⟩,Z3469⟩⟩,⟨⟨⟨Z269,Z3776,Z269,Z269⟩,⟨Z958,(R Z5390 u112 112),Z958,Z958⟩,⟨Z1763,(R Z6814 u108 108),Z1763,Z1763⟩,⟨Z2644,Z7752,Z2644,Z2644⟩⟩,⟨⟨Z450,Z4386,Z450,Z450⟩,⟨(R Z1126 u118 118),(R Z5604 u96 96),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6934,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,⟨⟨Z565,(R Z4876 u112 112),Z565,Z565⟩,⟨Z1331,Z5830,Z1331,Z1331⟩,⟨Z2196,Z7207,Z2196,Z2196⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z720 7),Z5203,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1487,(R Z6518 u108 108),Z1487,Z1487⟩,⟨Z2402,(R Z7475 u108 108),Z2402,Z2402⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3593,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,(R Z5270 u112 112),Z811,Z811⟩,⟨(R u127 Z1592 127),(R Z6690 u108 108),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u57 Z2509 57),Z7543,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z312 7),Z3835,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z1015 84),(R Z5439 u96 96),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u36 Z1825 36),Z6863,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u36 Z2674 36),(R Z7825 u104 104),(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨Z484,(R Z4654 u112 112),Z484,Z484⟩,⟨(R u71 Z1171 71),(R (R Z5633 u96 96) u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1997 7),Z6995,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z620,Z4942,Z620,Z620⟩,⟨Z1378,Z5998,Z1378,Z1378⟩,⟨(R u36 Z2244 36),Z7276,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3674,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z885 u20 20),Z5318,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1680,Z6738,Z1680,Z1680⟩,⟨Z2556,Z7636,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z339 7),Z3915,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1054,(R Z5490 u112 112),Z1054,Z1054⟩,⟨(R u36 Z1844 36),Z6889,(R u36 Z1844 36),(R u36 Z1844 36)⟩,(R Z2745 u61 61)⟩,⟨⟨Z522,Z4785,Z522,Z522⟩,⟨(R u57 Z1242 57),Z5741,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2095 57),Z7058,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4983 u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1404,(R Z6154 u108 108),Z1404,Z1404⟩,⟨(R u36 Z2262 36),Z7377,(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3439⟩⟩,⟨⟨⟨Z141,Z3735,Z141,Z141⟩,⟨Z915,(R Z5347 u96 96),Z915,Z915⟩,⟨Z1729,Z6783,Z1729,Z1729⟩,⟨Z2613,(R Z7708 u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u1 Z398 1),Z4106,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5552 u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1919 u69 69),Z6909,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u120 Z2854 120)⟩,⟨⟨Z553,(R Z4830 u96 96),Z553,Z553⟩,⟨(R (R Z1310 u30 30) u58 58),Z5784,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7168 u108 108),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨Z699,(R Z5036 u112 112),Z699,Z699⟩,⟨Z1461,Z6422,Z1461,Z1461⟩,⟨(R Z2344 u125 125),Z7447,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3489⟩⟩,⟨⟨⟨Z286,Z3783,Z286,Z286⟩,⟨(R u84 Z999 84),(R Z5401 u112 112),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1779,Z6831,Z1779,Z1779⟩,⟨Z2651,(R Z7761 u104 104),Z2651,Z2651⟩⟩,⟨⟨Z459,(R (R Z4441 u96 96) u112 112),Z459,Z459⟩,⟨(R u7 Z1132 7),(R (R Z5610 u96 96) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1968,Z6940,Z1968,Z1968⟩,(R u57 Z2940 57)⟩,⟨⟨Z574,(R Z4887 u112 112),Z574,Z574⟩,⟨Z1339,(R Z5843 u112 112),Z1339,Z1339⟩,⟨Z2210,(R Z7223 u108 108),Z2210,Z2210⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨Z758,Z5212,Z758,Z758⟩,⟨(R Z1497 u125 125),(R Z6554 u108 108),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2425 u63 63),Z7492,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3563,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z771,Z5233,Z771,Z771⟩,⟨(R u126 Z1536 126),Z6606,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u127 Z2444 127),(R Z7508 u108 108),(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨Z291,Z3801,Z291,Z291⟩,⟨(R u84 Z1004 84),Z5413,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1813 u100 100),Z6841,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2658,(R (R Z7787 u104 104) u108 108),Z2658,Z2658⟩⟩,⟨⟨Z469,(R Z4461 u96 96),Z469,Z469⟩,⟨(R u7 Z1143 7),(R Z5617 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6953,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z583,Z4922,Z583,Z583⟩,⟨Z1349,Z5864,Z1349,Z1349⟩,⟨Z2232,Z7250,Z2232,Z2232⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3610,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z843 65),Z5283,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1612,Z6714,Z1612,Z1612⟩,⟨(R u57 Z2521 57),(R Z7562 u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z321 71),Z3854,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1020 84),(R Z5466 u112 112),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u36 Z1830 36),(R Z6869 u104 104),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u84 Z2701 84),(R Z7838 u108 108),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z489,Z4736,Z489,Z489⟩,⟨(R Z1203 u20 20),(R Z5641 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2022 71),(R Z7012 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3018⟩,⟨⟨Z644,Z4955,Z644,Z644⟩,⟨Z1389,Z6018,Z1389,Z1389⟩,⟨(R u36 Z2250 36),Z7300,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3707,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z894 84),Z5325,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1698 65),Z6749,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7661,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z344 7),Z4014,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1067,Z5504,Z1067,Z1067⟩,⟨Z1894,Z6894,Z1894,Z1894⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R Z541 u79 79),(R Z4792 u112 112),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u121 Z1271 121),(R Z5761 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2119 121),Z7076,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3071⟩,⟨⟨Z680,(R Z4989 u96 96),Z680,Z680⟩,⟨(R Z1419 u20 20),(R Z6330 u104 104),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7404,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3447⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3750,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z942 u20 20),Z5371,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1756,Z6794,Z1756,Z1756⟩,⟨Z2623,(R Z7737 u108 108),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z424 65),Z4298,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1107,(R Z5570 u112 112),Z1107,Z1107⟩,⟨Z1924,Z6917,Z1924,Z1924⟩,(R u127 (R u120 Z2860 120) 127)⟩,⟨⟨Z558,(R Z4836 u96 96),Z558,Z558⟩,⟨Z1316,(R Z5800 u112 112),Z1316,Z1316⟩,⟨(R Z2183 u108 108),(R Z7198 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u127 Z3254 127)⟩,⟨⟨Z704,Z5045,Z704,Z704⟩,⟨Z1475,Z6454,Z1475,Z1475⟩,⟨(R u126 Z2382 126),Z7461,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3569,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z783,(R (R Z5240 u96 96) u112 112),Z783,Z783⟩,⟨(R Z1547 u96 96),Z6626,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2463,Z7525,Z2463,Z2463⟩⟩,⟨⟨(R Z295 u69 69),Z3808,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z1008 84),(R Z5432 u96 96),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1817,Z6849,Z1817,Z1817⟩,⟨Z2662,(R (R Z7808 u104 104) u108 108),Z2662,Z2662⟩⟩,⟨⟨Z476,(R Z4562 u112 112),Z476,Z476⟩,⟨(R u7 Z1149 7),(R Z5621 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1986 7),Z6975,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2953 121)⟩,⟨⟨(R Z595 u108 108),Z4928,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1359,Z5970,Z1359,Z1359⟩,⟨(R Z2236 u108 108),Z7265,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z851 65),Z5298,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1623,Z6723,Z1623,Z1623⟩,⟨(R u121 Z2541 121),(R Z7608 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z332 71),Z3862,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1030,Z5471,Z1030,Z1030⟩,⟨(R u36 Z1834 36),(R Z6879 u108 108),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u120 (R u84 Z2710 84) 120),(R (R Z7845 u104 104) u108 108),(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩⟩,⟨⟨Z493,Z4749,Z493,Z493⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5713,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u36 Z2043 36),Z7020,(R u36 Z2043 36),(R u36 Z2043 36)⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z650 u69 69),Z4964,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1393,Z6070,Z1393,Z1393⟩,⟨Z2254,Z7325,Z2254,Z2254⟩,Z3413⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3713,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z904 84),Z5338,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1704 65),Z6757,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2589,(R Z7669 u108 108),Z2589,Z2589⟩⟩,⟨⟨(R u71 Z365 71),Z4041,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1074 u69 69),(R (R Z5514 u96 96) u112 112),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1899,Z6898,Z1899,Z1899⟩,Z2825⟩,⟨⟨Z546,Z4811,Z546,Z546⟩,⟨(R u121 Z1279 121),(R Z5770 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2126 121),(R Z7133 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u64 Z3090 64)⟩,⟨⟨Z685,Z5015,Z685,Z685⟩,⟨(R u84 Z1429 84),Z6362,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2325,(R Z7430 u108 108),Z2325,Z2325⟩,Z3455⟩⟩,⟨⟨⟨Z247,Z3762,Z247,Z247⟩,⟨(R u84 Z948 84),(R Z5383 u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1760 u100 100),Z6810,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2637,(R Z7744 u108 108),Z2637,Z2637⟩⟩,⟨⟨(R u65 Z431 65),Z4350,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1119,(R Z5598 u96 96),Z1119,Z1119⟩,⟨Z1937,(R Z6928 u108 108),Z1937,Z1937⟩,(R u120 Z2911 120)⟩,⟨⟨Z562,Z4866,Z562,Z562⟩,⟨Z1322,(R Z5817 u112 112),Z1322,Z1322⟩,⟨(R Z2188 u108 108),Z7204,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z714 7),(R Z5195 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1481,Z6486,Z1481,Z1481⟩,⟨(R u126 Z2394 126),(R Z7469 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3586,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z807 u79 79) u96 96) u112 112),(R Z5245 u96 96),(R (R (R Z807 u79 79) u96 96) u112 112),(R (R (R Z807 u79 79) u96 96) u112 112)⟩,⟨(R Z1577 u63 63),Z6650,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u64 Z2474 64),Z7539,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u7 Z304 7),Z3825,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1012 84),(R (R Z5436 u96 96) u112 112),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u36 Z1822 36),(R Z6858 u104 104),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2666,Z7821,Z2666,Z2666⟩⟩,⟨⟨Z481,(R Z4594 u112 112),Z481,Z481⟩,⟨(R u71 Z1165 71),(R Z5627 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1993 7),(R Z6988 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2961 121)⟩,⟨⟨Z599,Z4935,Z599,Z599⟩,⟨Z1372,Z5986,Z1372,Z1372⟩,⟨(R Z2240 u108 108),Z7272,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3663,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z859,(R Z5314 u96 96),Z859,Z859⟩,⟨Z1659,(R Z6727 u108 108),Z1659,Z1659⟩,⟨(R u121 Z2548 121),Z7621,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z336 7),Z3868,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1049,Z5479,Z1049,Z1049⟩,⟨(R u36 Z1838 36),Z6886,(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨Z517,(R Z4777 u112 112),Z517,Z517⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5734 u112 112),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u57 Z2086 57),Z7038,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3047 121)⟩,⟨⟨Z654,(R Z4980 u96 96),Z654,Z654⟩,⟨Z1398,Z6094,Z1398,Z1398⟩,⟨Z2258,(R Z7358 u108 108),Z2258,Z2258⟩,Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3719,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z908,(R Z5344 u96 96),Z908,Z908⟩,⟨(R u36 Z1723 36),Z6769,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2608 u118 118),Z7698,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨Z387,Z4082,Z387,Z387⟩,⟨Z1079,Z5540,Z1079,Z1079⟩,⟨Z1905,Z6903,Z1905,Z1905⟩,(R Z2851 u63 63)⟩,⟨⟨Z550,(R Z4827 u96 96),Z550,Z550⟩,⟨Z1291,Z5777,Z1291,Z1291⟩,⟨Z2145,(R Z7154 u108 108),Z2145,Z2145⟩,(R Z3119 u128 128)⟩,⟨⟨Z692,Z5027,Z692,Z692⟩,⟨(R u84 Z1440 84),(R Z6386 u108 108),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2336,Z7444,Z2336,Z2336⟩,Z3470⟩⟩,⟨⟨⟨Z270,Z3778,Z270,Z270⟩,⟨Z969,Z5395,Z969,Z969⟩,⟨(R Z1764 u100 100),Z6818,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2645,(R Z7754 u104 104),Z2645,Z2645⟩⟩,⟨⟨Z452,Z4402,Z452,Z452⟩,⟨(R Z1127 u118 118),(R Z5606 u96 96),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1955,Z6936,Z1955,Z1955⟩,(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩,⟨⟨Z566,Z4881,Z566,Z566⟩,⟨Z1336,(R Z5838 u112 112),Z1336,Z1336⟩,⟨Z2198,Z7208,Z2198,Z2198⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u7 Z722 7),Z5204,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1490,Z6538,Z1490,Z1490⟩,⟨Z2405,(R (R Z7479 u104 104) u108 108),Z2405,Z2405⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3594,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z814 1),Z5271,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u127 Z1594 127),(R Z6694 u108 108),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u57 Z2512 57),Z7545,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z314 7),Z3837,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1016 84),(R Z5441 u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u36 Z1826 36),(R Z6864 u104 104),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u36 Z2680 36),(R Z7827 u108 108),(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨Z485,(R Z4666 u112 112),Z485,Z485⟩,⟨(R u71 Z1172 71),(R (R Z5634 u96 96) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2016 71),(R Z6996 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z625,(R Z4945 u112 112),Z625,Z625⟩,⟨Z1384,Z6002,Z1384,Z1384⟩,⟨Z2245,(R Z7278 u104 104),Z2245,Z2245⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3675,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z887 u20 20),Z5319,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1689 65),Z6740,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,(R Z7639 u108 108),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z340 7),Z3939,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1056,(R Z5492 u112 112),Z1056,Z1056⟩,⟨Z1871,Z6890,Z1871,Z1871⟩,Z2757⟩,⟨⟨Z523,(R Z4786 u96 96),Z523,Z523⟩,⟨(R u57 Z1248 57),Z5745,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2097 57),Z7061,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4984 u96 96) u112 112),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1406,Z6178,Z1406,Z1406⟩,⟨Z2295,(R Z7378 u104 104),Z2295,Z2295⟩,Z3441⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3737,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z917,(R Z5348 u96 96),Z917,Z917⟩,⟨Z1743,Z6785,Z1743,Z1743⟩,⟨Z2617,(R Z7713 u104 104),Z2617,Z2617⟩⟩,⟨⟨(R u65 Z415 65),(R Z4226 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5555,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1920 u69 69),Z6910,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u120 Z2855 120)⟩,⟨⟨Z554,(R (R Z4831 u96 96) u112 112),Z554,Z554⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5789 u112 112),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7181,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u126 Z3205 126)⟩,⟨⟨Z700,(R Z5037 u112 112),Z700,Z700⟩,⟨Z1464,(R Z6430 u104 104),Z1464,Z1464⟩,⟨(R Z2345 u125 125),(R Z7449 u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3491⟩⟩,⟨⟨⟨Z287,Z3784,Z287,Z287⟩,⟨(R u84 Z1000 84),Z5404,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1791,Z6832,Z1791,Z1791⟩,⟨Z2652,(R Z7764 u108 108),Z2652,Z2652⟩⟩,⟨⟨Z460,(R (R Z4442 u96 96) u112 112),Z460,Z460⟩,⟨(R u7 Z1135 7),(R Z5611 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6942 u108 108),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R u57 Z2941 57)⟩,⟨⟨Z575,Z4892,Z575,Z575⟩,⟨Z1340,(R Z5845 u112 112),Z1340,Z1340⟩,⟨Z2213,Z7227,Z2213,Z2213⟩,Z3317⟩,⟨⟨Z759,Z5213,Z759,Z759⟩,⟨(R Z1498 u125 125),Z6562,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2426 u63 63),(R Z7497 u108 108),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3545⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31560 ok31560)
