import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s40183 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162395) (lf 8781442893991406600212) (lf 90117)) (node (lf 15235063971) (lf 963882479503720524) (lf 15235063971) (lf 15235063971)) (node (lf 1564847) (lf 981883682330198068) (lf 1564847) (lf 1564847)) (node (lf 14832738461) (lf 1103489670777962516) (lf 14832738461) (lf 14832738461))) (node (node (lf 221195) (lf 3293511) (lf 7231952421693516349462) (lf 221195)) (node (lf 1044931881714614408) (lf 128652189499498) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 98531217821735768226848774) (lf 1026920778115612726) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273252903) (lf 1044909887320227848) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14026940553) (lf 3391859) (lf 891813885987192864) (lf 14026940553)) (node (lf 16040583343) (lf 8265123215508996046876) (lf 16040583343) (lf 16040583343)) (node (lf 130306155323533) (lf 117655261069384) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726117) (lf 7231790286609372577804) (lf 15906726117) (lf 15906726117))) (node (node (lf 3825475593) (lf 1035926879402246196) (lf 7453313361573549899818) (lf 3825475593)) (node (lf 135801968320663) (lf 8634085127377715462188) (lf 135801968320663) (lf 135801968320663)) (node (lf 46734814781461) (lf 9150611997831264501844) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023655) (lf 7674755338759085572108) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597573) (lf 3227941) (lf 8560199058696801173524) (lf 1597573)) (node (lf 125905692565667) (lf 1035944471588290644) (lf 125905692565667) (lf 125905692565667)) (node (lf 1597507) (lf 1116991671688364084) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 7231754255613330292744) (lf 1843297) (lf 1843297))) (node (node (lf 112709673787525) (lf 3211601) (lf 8781541974282720559126) (lf 112709673787525)) (node (lf 8633913990596238000266) (lf 6715425576528734748700) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729796874309) (lf 102262098165818) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407143526599) (lf 7674593206973476683784) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14161207443) (lf 9060286475) (lf 1044949469739221024) (lf 14161207443)) (node (lf 3959873587) (lf 7896017206044386557996) (lf 3959873587) (lf 3959873587)) (node (lf 14027448523) (lf 1117018059967332424) (lf 14027448523) (lf 14027448523)) (node (lf 16040943823) (lf 8559964867118130970636) (lf 16040943823) (lf 16040943823))) (node (node (lf 8043492070650799079562) (lf 963870384875814966) (lf 7453340386469849055280) (lf 8043492070650799079562)) (node (lf 1515703) (lf 8264961099116549947444) (lf 1515703) (lf 1515703)) (node (lf 1540295949585891398) (lf 1026938370301657174) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 2007229) (lf 693635708623208468) (lf 2007229) (lf 2007229)))) (node (node (node (lf 1409392645) (lf 3178801) (lf 909809593067241494) (lf 1409392645)) (node (lf 10847144912192639614982) (lf 117657073221718) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8338874188302428700867) (lf 1116992771199664182) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007363) (lf 7674512142180183867400) (lf 15504007363) (lf 15504007363))) (node (node (lf 647199) (lf 3391835) (lf 6789140494130157486106) (lf 647199)) (node (lf 130303739125901) (lf 819740901605031964) (lf 130303739125901) (lf 130303739125901)) (node (lf 113813212455107) (lf 1008908578629353530) (lf 113813212455107) (lf 113813212455107)) (node (lf 57731273498697) (lf 7305739390291907379208) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 117108525670533) (lf 1026906486276390940) (lf 8560118002699601379364) (lf 117108525670533)) (node (lf 1387139475112869924) (lf 9150422824656682041388) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 62127843418185) (lf 981896876469731404) (lf 62127843418185) (lf 62127843418185)) (node (lf 974931) (lf 828739301008474124) (lf 974931) (lf 974931))) (node (node (lf 846763051944411276) (lf 102263910105146) (lf 7674737348549831868472) (lf 846763051944411276)) (node (lf 105015911276699) (lf 981883680853655604) (lf 105015911276699) (lf 105015911276699)) (node (lf 14430036119) (lf 9150621008329054142554) (lf 14430036119) (lf 14430036119)) (node (lf 3252619) (lf 855765297221861396) (lf 3252619) (lf 3252619)))) (node (node (node (lf 73735) (lf 3359035) (lf 7305658333195195957270) (lf 73735)) (node (lf 15637815463) (lf 123154631360608) (lf 15637815463) (lf 15637815463)) (node (lf 125908377182341) (lf 8486466144289054965814) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108474425541) (lf 8781325793804024987656) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 7600842271574581133446) (lf 3424615) (lf 8560117997202043240474) (lf 7600842271574581133446)) (node (lf 7449485359) (lf 1053928081825792028) (lf 7449485359) (lf 7449485359)) (node (lf 44535388921869) (lf 1035940071326974024) (lf 44535388921869) (lf 44535388921869)) (node (lf 1630363545429098570) (lf 8560181037701221892104) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 118209782145171) (lf 1008900883859898412) (lf 7453313359374526644262) (lf 118209782145171)) (node (lf 34638441930775) (lf 7896161321232462676012) (lf 34638441930775) (lf 34638441930775)) (node (lf 5839167571) (lf 8634040113371674230868) (lf 5839167571) (lf 5839167571)) (node (lf 1108019663920054450) (lf 6789194529629104635916) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12819095703) (lf 116557561364552) (lf 8560226107782356140102) (lf 12819095703)) (node (lf 12685058205) (lf 8265096207105371308084) (lf 12685058205) (lf 12685058205)) (node (lf 190221619118106) (lf 9150621013826612281444) (lf 190221619118106) (lf 190221619118106)) (node (lf 3293453) (lf 6494001592850987663380) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 155655) (lf 3293467) (lf 7674674278363839266836) (lf 155655)) (node (lf 12013887651) (lf 1008918476045942860) (lf 12013887651) (lf 12013887651)) (node (lf 12819325087) (lf 8634085131775761973300) (lf 12819325087) (lf 12819325087)) (node (lf 1843419) (lf 134703730999328) (lf 1843419) (lf 1843419))) (node (node (lf 1269899) (lf 3457353) (lf 8560117995003019984918) (lf 1269899)) (node (lf 1400875) (lf 136348770959472) (lf 1400875) (lf 1400875)) (node (lf 127008023044291) (lf 9150620988537844842550) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029808136231) (lf 6789140484234552836104) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1543675923) (lf 3252619) (lf 1071957873766367264) (lf 1543675923)) (node (lf 11216124826914795126800) (lf 8634085118581622439964) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8117504253868195217548) (lf 1035947767908483144) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676909) (lf 8559955859918876213260) (lf 15906676909) (lf 15906676909))) (node (node (lf 1269787) (lf 98963563118599) (lf 7453340383171314171946) (lf 1269787)) (node (lf 9076626847213796245654) (lf 8634103141776224976940) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1531270608053633044) (lf 9150639019429028773972) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577781943) (lf 5682272796012252938260) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1597575) (lf 3260711) (lf 693636808134836246) (lf 1597575)) (node (lf 15369347237) (lf 116557561593940) (lf 15369347237) (lf 15369347237)) (node (lf 5033746499) (lf 8264979114614571089974) (lf 5033746499) (lf 5033746499)) (node (lf 1843409) (lf 5534689829625983565832) (lf 1843409) (lf 1843409))) (node (node (lf 95118293049477) (lf 3375445) (lf 8560226081394077073430) (lf 95118293049477)) (node (lf 26941055131661) (lf 7896017197248293535772) (lf 26941055131661) (lf 26941055131661)) (node (lf 12101532530700077023300) (lf 7896161328929044070458) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 135805726941351) (lf 6789167505832317108232) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1220629) (lf 136348502523915) (lf 7674593222366639472676) (lf 1220629)) (node (lf 12282405043) (lf 9150395803058917769260) (lf 12282405043) (lf 12282405043)) (node (lf 13893198023) (lf 128650377510984) (lf 13893198023) (lf 13893198023)) (node (lf 1076488969238724782) (lf 6125012663782550487052) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1286173) (lf 1008906381418037302) (lf 8560172052492199690288) (lf 1286173)) (node (lf 16711622837) (lf 9150404814656219037748) (lf 16711622837) (lf 16711622837)) (node (lf 1761491) (lf 9150621006130030886998) (lf 1761491) (lf 1761491)) (node (lf 134156258083004) (lf 6493947549655459119124) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 4630814725) (lf 3326257) (lf 6272631657866327261206) (lf 4630814725)) (node (lf 15503515811) (lf 1026940570868416602) (lf 15503515811) (lf 15503515811)) (node (lf 55530505183301) (lf 918834387058524214) (lf 55530505183301) (lf 55530505183301)) (node (lf 8634112179769926238370) (lf 675614713043927048) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1302673) (lf 3539291) (lf 6789149501329412243482) (lf 1302673)) (node (lf 103915460010125) (lf 7896044218846057807900) (lf 103915460010125) (lf 103915460010125)) (node (lf 129206375243971) (lf 9150611983537613340730) (lf 129206375243971) (lf 129206375243971)) (node (lf 66528037642341) (lf 8781478916191355863048) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 954848892909928580) (lf 1116978478823964700) (lf 8560172045895129923620) (lf 954848892909928580)) (node (lf 1387139475112755220) (lf 981879282807144492) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 101553310987325458780586000) (lf 9150593979034708475980) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 679987) (lf 936825693675978764) (lf 679987) (lf 679987))) (node (node (lf 8117414155484147122316) (lf 963872584167505978) (lf 8560226100085774745656) (lf 8117414155484147122316)) (node (lf 855787295844221082) (lf 1053941275965325364) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16711950551) (lf 8486529217773582450784) (lf 16711950551) (lf 16711950551)) (node (lf 3416479) (lf 936830091722489876) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122439) (lf 3506491) (lf 8781397859094644441110) (lf 1122439)) (node (lf 12416589989) (lf 125353386180708) (lf 12416589989) (lf 12416589989)) (node (lf 1026937276495052932) (lf 8265123229802647207990) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130307766132933) (lf 7305604282303086018568) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 3288473613) (lf 3359083) (lf 8560226083593100328986) (lf 3288473613)) (node (lf 4228243495) (lf 8265060165114212745244) (lf 4228243495) (lf 4228243495)) (node (lf 1495239061920104460) (lf 963886874261880904) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407546245323) (lf 8781559980984648679432) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 963870385950048390) (lf 1116987274648551468) (lf 7453340380972290916390) (lf 963870385950048390)) (node (lf 65424633159703) (lf 9150539918246993887276) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839151123) (lf 8412697198885266473044) (lf 5839151123) (lf 5839151123)) (node (lf 2007221) (lf 8560081960708442816524) (lf 2007221) (lf 2007221))) (node (node (lf 2214830097) (lf 123154362794056) (lf 2214830097) (lf 2214830097)) (node (lf 34638576148511) (lf 954862084565925940) (lf 34638576148511) (lf 34638576148511)) (node (lf 14698569883) (lf 1053968764158951526) (lf 14698569883) (lf 14698569883)) (node (lf 3244303) (lf 7674593213570546450452) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 286739) (lf 3178785) (lf 7453367392674450538516) (lf 286739)) (node (lf 55528357404707) (lf 1117004866834595916) (lf 55528357404707) (lf 55528357404707)) (node (lf 12819341489) (lf 8634103146174271488052) (lf 12819341489) (lf 12819341489)) (node (lf 1843359) (lf 1103509466014089296) (lf 1843359) (lf 1843359))) (node (node (lf 42333143965709) (lf 3244363) (lf 7305793441184017317910) (lf 42333143965709)) (node (lf 90067113590792198824411146) (lf 7527046286976412385308) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1035945575865442438) (lf 918836583665827898) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 108203214755541699262988326) (lf 7674584199774221926408) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 3422740499) (lf 3449251) (lf 936856480001851424) (lf 3422740499)) (node (lf 1450159) (lf 9150611967044938924060) (lf 1450159) (lf 1450159)) (node (lf 8707854109071898083468) (lf 1026943867054456904) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856929895) (lf 6124994649384040972300) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 85232590957989897410068490) (lf 1116991672963498036) (lf 7453376411968333201450) (lf 85232590957989897410068490)) (node (lf 3825655861) (lf 1035922479812231212) (lf 3825655861) (lf 3825655861)) (node (lf 14832804037) (lf 981902374027870294) (lf 14832804037) (lf 14832804037)) (node (lf 8121032761) (lf 6493929535256949604372) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1335443) (lf 3195179) (lf 7305604289999667413014) (lf 1335443)) (node (lf 125906229502117) (lf 1008923973335646294) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624713411) (lf 918834384642572342) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 6124985639985762959368) (lf 7181475939) (lf 7181475939))) (node (node (lf 7527046280383705464964) (lf 3490133) (lf 765696601867157530) (lf 7527046280383705464964)) (node (lf 1351106279510458380) (lf 8633886960198017777692) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1663051) (lf 8265105217603160948794) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394278) (lf 7674611221371986198536) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3556941829) (lf 837755301926486044) (lf 8560054952304818077732) (lf 3556941829)) (node (lf 12550856883) (lf 8264961094718503436332) (lf 12550856883) (lf 12550856883)) (node (lf 16040714439) (lf 8486457149184428113996) (lf 16040714439) (lf 16040714439)) (node (lf 7584211025) (lf 7010456379322219577356) (lf 7584211025) (lf 7584211025))) (node (node (lf 18143888187405) (lf 1035927976698888203) (lf 7453340390867895566392) (lf 18143888187405)) (node (lf 34638576050203) (lf 8264979113515059462196) (lf 34638576050203) (lf 34638576050203)) (node (lf 2023639) (lf 8412724223781565628506) (lf 2023639) (lf 2023639)) (node (lf 16510730430) (lf 7453178241490100633620) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 13221568645) (lf 3473717) (lf 7453223278585886048278) (lf 13221568645)) (node (lf 127005875298467) (lf 119856096477274) (lf 127005875298467) (lf 127005875298467)) (node (lf 55531042021381) (lf 8412670160794827784246) (lf 55531042021381) (lf 55531042021381)) (node (lf 55531981545509) (lf 6493929528659879837704) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1433739) (lf 3309923) (lf 6789167515727921758234) (lf 1433739)) (node (lf 8707655931444491223180) (lf 9150422815860589019164) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 129207314768067) (lf 1053944574903140410) (lf 129207314768067) (lf 129207314768067)) (node (lf 13282160193960349040712) (lf 8560145008904202862600) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 954862087519248516) (lf 94567060275244) (lf 8781587017975575740452) (lf 954862087519248516)) (node (lf 101716973625493) (lf 1053936877918814252) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085573325) (lf 1035940071998275660) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007251) (lf 8560027917512914272268) (lf 2007251) (lf 2007251))) (node (node (lf 2214846487) (lf 1035930175722176523) (lf 7674737355146901635140) (lf 2214846487)) (node (lf 1548475) (lf 7896125296833490157620) (lf 1548475) (lf 1548475)) (node (lf 136354475983060) (lf 8634112177562782056544) (lf 136354475983060) (lf 136354475983060)) (node (lf 3211529) (lf 6493992585651732906004) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122313) (lf 3277119) (lf 7453250300183650320406) (lf 1122313)) (node (lf 15637880997) (lf 1053968763756265483) (lf 15637880997) (lf 15637880997)) (node (lf 47833655337027) (lf 9150566945342316298294) (lf 47833655337027) (lf 47833655337027)) (node (lf 9003074085041039229124) (lf 738665108095631368) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 5435957257) (lf 3506539) (lf 828753594659684384) (lf 5435957257)) (node (lf 11879702695) (lf 8634031075386093895708) (lf 11879702695) (lf 11879702695)) (node (lf 130306155323595) (lf 1035944469373550664) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407411962027) (lf 5682263784414951669772) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1543675913) (lf 98965375221812) (lf 7674737338654227218470) (lf 1543675913)) (node (lf 101717107957911) (lf 963864885774172204) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916691) (lf 8412724220483030745172) (lf 14295916691) (lf 14295916691)) (node (lf 8121147447) (lf 7674674273965792755724) (lf 8121147447) (lf 8121147447))) (node (node (lf 2617548835) (lf 126452897726536) (lf 2617548835) (lf 2617548835)) (node (lf 11732412989545260630046) (lf 8412679166894570913844) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832853205) (lf 1103463281693196296) (lf 14832853205) (lf 14832853205)) (node (lf 3227925) (lf 6789167512429386874900) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1106053) (lf 3293473) (lf 7674737328758622568468) (lf 1106053)) (node (lf 10773132750418740527108) (lf 981901276328181844) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12752224440) (lf 1035926877858742324) (lf 12752224440) (lf 12752224440)) (node (lf 1794207) (lf 6051162634893771505672) (lf 1794207) (lf 1794207))) (node (node (lf 81000834017446539126980612) (lf 3440973) (lf 8781532967083465801750) (lf 81000834017446539126980612)) (node (lf 129205167038635) (lf 8412490002516081475612) (lf 129205167038635) (lf 129205167038635)) (node (lf 40136939708425) (lf 1008908577555415098) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407277777095) (lf 7010510420318724866056) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 12013707411) (lf 3219847) (lf 1044943972181000224) (lf 12013707411)) (node (lf 1450129) (lf 9150638988642703196188) (lf 1450129) (lf 1450129)) (node (lf 7449747535) (lf 1117015860944044104) (lf 7449747535) (lf 7449747535)) (node (lf 13503521126143398363182) (lf 7231799293808627335180) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 120409073885339) (lf 918834388602028086) (lf 8781559999676346351658) (lf 120409073885339)) (node (lf 1405189058262908980) (lf 1116987273641852972) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 9003002017000365523092) (lf 1008923971792142422) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712016057) (lf 7453160227091591118868) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1089541) (lf 3375405) (lf 765694402843901974) (lf 1089541)) (node (lf 56628540137507) (lf 1035945568885194763) (lf 56628540137507) (lf 56628540137507)) (node (lf 14161600707) (lf 1026920777310076982) (lf 14161600707) (lf 14161600707)) (node (lf 15772459235) (lf 7010429355525432049672) (lf 15772459235) (lf 15772459235))) (node (node (lf 385041) (lf 3424599) (lf 891797393312579610) (lf 385041)) (node (lf 97318390292621) (lf 7822239228152575868956) (lf 97318390292621) (lf 97318390292621)) (node (lf 58829979623499) (lf 981886980865081402) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870067985174806694) (lf 7305703361494888349704) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 99516339626131) (lf 954848892238331932) (lf 8560081973902582349860) (lf 99516339626131)) (node (lf 12550824083) (lf 9150404810258172526636) (lf 12550824083) (lf 12550824083)) (node (lf 62127843434573) (lf 8634040108973627719756) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584161841) (lf 7674539165976971395084) (lf 7584161841) (lf 7584161841))) (node (node (lf 86322065875085) (lf 100064887177270) (lf 7453367412465659838520) (lf 86322065875085)) (node (lf 1414164371814563866) (lf 9150422829054728552500) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 16577650839) (lf 8486529214475047567450) (lf 16577650839) (lf 16577650839)) (node (lf 3162371) (lf 738671705165398036) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3408183) (lf 6272640665065582018582) (lf 11074183301)) (node (lf 11208532105) (lf 1035951068658057312) (lf 11208532105) (lf 11208532105)) (node (lf 125908377182403) (lf 9150539923744552026166) (lf 125908377182403) (lf 125908377182403)) (node (lf 13134550210374361710628) (lf 7305586267904576503816) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1695879) (lf 3457381) (lf 8781415875692177211418) (lf 1695879)) (node (lf 1433647) (lf 981870486714122268) (lf 1433647) (lf 1433647)) (node (lf 8634058123378647646346) (lf 963882476215304264) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16712016101) (lf 8560172030501967134728) (lf 16712016101) (lf 16712016101))) (node (node (lf 3691241495) (lf 963864887317676076) (lf 7453277330577507614758) (lf 3691241495)) (node (lf 9002857885867424645268) (lf 7896125292435443646508) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 114912791199888) (lf 1117004865827897420) (lf 114912791199888) (lf 114912791199888)) (node (lf 2023603) (lf 7453232280287582666764) (lf 2023603) (lf 2023603))) (node (node (lf 4228112407) (lf 1116994971498381370) (lf 8781560013969997512772) (lf 4228112407)) (node (lf 1548469) (lf 918833287546896436) (lf 1548469) (lf 1548469)) (node (lf 1794139) (lf 9150639026026098540640) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 7453223277486374420500) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9731907717) (lf 3342661) (lf 7453277321781414592534) (lf 9731907717)) (node (lf 15637815433) (lf 1117019160485757030) (lf 15637815433) (lf 15637815433)) (node (lf 56630687899719) (lf 1008906379606097974) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003074085041038983332) (lf 882780298318970888) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9731940489) (lf 3309935) (lf 909823886718533664) (lf 9731940489)) (node (lf 12819226795) (lf 8486466129995403804700) (lf 12819226795) (lf 12819226795)) (node (lf 130305886871693) (lf 981902372551442504) (lf 130305886871693) (lf 130305886871693)) (node (lf 1071986469458690218) (lf 6272559594774731063308) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 3825393673) (lf 981883684142137396) (lf 6789194546121779052586) (lf 3825393673)) (node (lf 135802102669463) (lf 981879284283686956) (lf 135802102669463) (lf 135802102669463)) (node (lf 14698569923) (lf 9150593983432754987092) (lf 14698569923) (lf 14698569923)) (node (lf 2040055) (lf 7674728317161321299980) (lf 2040055) (lf 2040055))) (node (node (lf 6644097059) (lf 9060614216) (lf 6644097059) (lf 6644097059)) (node (lf 1564859) (lf 9150548929844295155764) (lf 1564859) (lf 1564859)) (node (lf 15101305037) (lf 1103496267042521096) (lf 15101305037) (lf 15101305037)) (node (lf 3293463) (lf 7305703368091958116372) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 155653) (lf 3195163) (lf 7231952420594004721684) (lf 155653)) (node (lf 11476983971) (lf 963882479772155980) (lf 11476983971) (lf 11476983971)) (node (lf 1564831) (lf 9150566944242804670516) (lf 1564831) (lf 1564831)) (node (lf 8265136760400524181660) (lf 1103509461987557396) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 352267) (lf 3342663) (lf 7305739397988488773654) (lf 352267)) (node (lf 1044936279761125512) (lf 1117021359509012586) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 98531217821735768159698950) (lf 9150611981338590085174) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808365607) (lf 1071931485487104008) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 14027202705) (lf 3424627) (lf 909828284765110304) (lf 14027202705)) (node (lf 1450033) (lf 981870488190664732) (lf 1450033) (lf 1450033)) (node (lf 121509793800333) (lf 1117010363385823304) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726093) (lf 7305577262904345001996) (lf 15906726093) (lf 15906726093))) (node (node (lf 1261038684136980500) (lf 1035926877187244043) (lf 7674674290458467172394) (lf 1261038684136980500)) (node (lf 7010591510958326464662) (lf 1008900882047959084) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 186922681647172) (lf 1035944470044786772) (lf 186922681647172) (lf 186922681647172)) (node (lf 2023639) (lf 8560199054298754662412) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1138823) (lf 3162407) (lf 8781559987581718446100) (lf 1138823)) (node (lf 125906229436579) (lf 1035944469373550603) (lf 125906229436579) (lf 125906229436579)) (node (lf 4765294659) (lf 837769591081353270) (lf 4765294659) (lf 4765294659)) (node (lf 193520556703776) (lf 7453115184498247565320) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 95118293082253) (lf 3244369) (lf 7674755344256643710998) (lf 95118293082253)) (node (lf 8633913991695749628042) (lf 810733699665920028) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535120437257) (lf 1116994970222919738) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143526567) (lf 8560036922513145774088) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 12013756563) (lf 117656804573195) (lf 1071971067906097184) (lf 12013756563)) (node (lf 3691405331) (lf 8264952087519248678956) (lf 3691405331) (lf 3691405331)) (node (lf 14027448519) (lf 1053968763756265544) (lf 14027448519) (lf 14027448519)) (node (lf 16040943791) (lf 8781325796003048243212) (lf 16040943791) (lf 16040943791))) (node (node (lf 8043618172539944263818) (lf 981884783385329718) (lf 7305793455477668479024) (lf 8043618172539944263818)) (node (lf 16711622839) (lf 8412535051706494795828) (lf 16711622839) (lf 16711622839)) (node (lf 1540295949585891350) (lf 9150611998930776129622) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 1941725) (lf 6051225691885624573972) (lf 1941725) (lf 1941725)))) (node (node (node (lf 2483134469) (lf 3211569) (lf 936831191234117654) (lf 2483134469)) (node (lf 10847144912193109417990) (lf 1117010364392734806) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1613893) (lf 8265060179407863906358) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 8559955857719852957704) (lf 15504007331) (lf 15504007331))) (node (node (lf 81605370723245044590002182) (lf 3440987) (lf 7453223280784909303834) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 9150404801462079504412) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410416455883) (lf 9150593969139103825978) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642343) (lf 7453313342881852227592) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 117110136348821) (lf 1035913685262712860) (lf 7453340379872779288612) (lf 117110136348821)) (node (lf 1387139475112869908) (lf 918828887084433452) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 62128917192781) (lf 9150566957436944203852) (lf 62128917192781) (lf 62128917192781)) (node (lf 974899) (lf 855760899175350284) (lf 974899) (lf 974899))) (node (node (lf 990878240020267148) (lf 918836587625283642) (lf 8560181064089500958776) (lf 990878240020267148)) (node (lf 105015911211163) (lf 1008905279020531764) (lf 105015911211163) (lf 105015911211163)) (node (lf 16577650839) (lf 1053962167089184858) (lf 16577650839) (lf 16577650839)) (node (lf 3293443) (lf 882786895388737556) (lf 3293443) (lf 3293443)))) (node (node (node (lf 188423) (lf 3391803) (lf 7453232285785140805654) (lf 188423)) (node (lf 12416508041) (lf 1117015861950873696) (lf 12416508041) (lf 12416508041)) (node (lf 1026937276964839618) (lf 8634040096878999814198) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 128108474425509) (lf 6125012661583527231496) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1187857) (lf 3457383) (lf 7453340374375221149722) (lf 1187857)) (node (lf 3154468903) (lf 85769423749148) (lf 3154468903) (lf 3154468903)) (node (lf 42336231399437) (lf 1053954470104891464) (lf 42336231399437) (lf 42336231399437)) (node (lf 1630363545429098538) (lf 8781541966586139164680) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 118209782210711) (lf 1026915282369413164) (lf 7674674288259443916838) (lf 118209782210711)) (node (lf 31339772698647) (lf 8043735273822407524396) (lf 31339772698647) (lf 31339772698647)) (node (lf 6107603027) (lf 963886876006727764) (lf 6107603027) (lf 6107603027)) (node (lf 2040053) (lf 7305703363693911605260) (lf 2040053) (lf 2040053))) (node (node (lf 1302679) (lf 117656804573256) (lf 8560226109981379395658) (lf 1302679)) (node (lf 12684992669) (lf 8412670159695316156468) (lf 12684992669) (lf 12684992669)) (node (lf 1558295504352788506) (lf 1053967664647323748) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326221) (lf 6789149498030877360148) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155659) (lf 3326235) (lf 8781478922788425629716) (lf 155659)) (node (lf 15235113123) (lf 1026932874555457612) (lf 15235113123) (lf 15235113123)) (node (lf 12819292335) (lf 1008905280094470196) (lf 12819292335) (lf 12819292335)) (node (lf 15101255887) (lf 1103483074916057126) (lf 15101255887) (lf 15101255887))) (node (node (lf 1400971) (lf 3490121) (lf 8781478923887937257494) (lf 1400971)) (node (lf 32438747504683) (lf 6641602571436743295004) (lf 32438747504683) (lf 32438747504683)) (node (lf 963883583311200390) (lf 1053942375879884854) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 65427854647335) (lf 7231862342004387381256) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1812111379) (lf 3375481) (lf 909831583300042784) (lf 1812111379)) (node (lf 11216124826914795126800) (lf 1008892085954936860) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8707800064226900869260) (lf 1053962166686400584) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906480301) (lf 8781316788803793485836) (lf 15906480301) (lf 15906480301))) (node (node (lf 50031738724379) (lf 98963563118603) (lf 7305793452179133595690) (lf 50031738724379)) (node (lf 9076653869361651826838) (lf 1026915280557473836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 186922681532436) (lf 1117009263874408532) (lf 186922681532436) (lf 186922681532436)) (node (lf 16577650871) (lf 675621310113693716) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1204363) (lf 3309863) (lf 6272586621870053474326) (lf 1204363)) (node (lf 12148056197) (lf 1117009264881107028) (lf 12148056197) (lf 12148056197)) (node (lf 5570617411) (lf 8412553067204515938358) (lf 5570617411) (lf 5570617411)) (node (lf 15101305041) (lf 5682263782215928414216) (lf 15101305041) (lf 15101305041))) (node (node (lf 112711552966797) (lf 3391829) (lf 8781587010278994346006) (lf 112711552966797)) (node (lf 24741897609229) (lf 8264952078723155656732) (lf 24741897609229) (lf 24741897609229)) (node (lf 12101532526851584983048) (lf 8043735281518988918842) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 131407143297191) (lf 7231889363602151653384) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3556941843) (lf 774704907143184412) (lf 6789167521225479897124) (lf 3556941843)) (node (lf 12550840499) (lf 819749695013699628) (lf 12550840499) (lf 12550840499)) (node (lf 1695947) (lf 1117021358502264904) (lf 1695947) (lf 1695947)) (node (lf 7584211049) (lf 6272586616372495335436) (lf 7584211049) (lf 7584211049))) (node (node (lf 18143888236565) (lf 1026920779659116598) (lf 7674737344151785357360) (lf 18143888236565)) (node (lf 2039993) (lf 837768491569725492) (lf 2039993) (lf 2039993)) (node (lf 14430134471) (lf 1053959968065929302) (lf 14430134471) (lf 14430134471)) (node (lf 2023663) (lf 6789095454835348815892) (lf 2023663) (lf 2023663)))) (node (node (node (lf 9463472261) (lf 3375413) (lf 6493992586751244533782) (lf 9463472261)) (node (lf 12282355879) (lf 1026940571136852058) (lf 12282355879) (lf 12282355879)) (node (lf 42336097181701) (lf 9150503894947532996662) (lf 42336097181701) (lf 42336097181701)) (node (lf 1876069) (lf 6051207670890045292552) (lf 1876069) (lf 1876069))) (node (node (lf 1433745) (lf 3318163) (lf 7305658335394219212826) (lf 1433745)) (node (lf 130303739076749) (lf 8264979100320919928860) (lf 130303739076749) (lf 130303739076749)) (node (lf 129207314784459) (lf 8634112156672061128762) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129454227529) (lf 7305766411889671651336) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 954862087519248530) (lf 810742500255236140) (lf 7674737337554715590692) (lf 954862087519248530)) (node (lf 101716973740181) (lf 1008900880974020652) (lf 101716973740181) (lf 101716973740181)) (node (lf 101553901283135817486237712) (lf 8486529206778466173004) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1666396739890462770) (lf 6789140486433576091660) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 990895282651824268) (lf 981886982408585274) (lf 8781587028970692018232) (lf 990895282651824268)) (node (lf 855787295844155546) (lf 98963563282484) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16711950549) (lf 8634103170363527299168) (lf 16711950549) (lf 16711950549)) (node (lf 3514795) (lf 1044916484389994516) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1237127) (lf 3522875) (lf 6494019608349008805910) (lf 1237127)) (node (lf 11879620745) (lf 125353654616164) (lf 11879620745) (lf 11879620745)) (node (lf 8412670172895966150788) (lf 8412697182392592056374) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307766132901) (lf 7453178234893030866952) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5435957261) (lf 3391851) (lf 828752495148040224) (lf 5435957261)) (node (lf 7449468967) (lf 918820093407363100) (lf 7449468967) (lf 7449468967)) (node (lf 1495237412451287052) (lf 981901273039798344) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407546245291) (lf 8560226073697495678984) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 963870386419851398) (lf 1116987274916986924) (lf 7305793449980110340134) (lf 963870386419851398)) (node (lf 93696104730989123407855654) (lf 8043744281021662281772) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430150867) (lf 8486484175180238897236) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 8781442889593360089100) (lf 2023543) (lf 2023543))) (node (node (lf 6509830173) (lf 123154631229512) (lf 6509830173) (lf 6509830173)) (node (lf 11732412989545260630046) (lf 9150539922645040398388) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14698504347) (lf 9150639029324633423974) (lf 14698504347) (lf 14698504347)) (node (lf 3260687) (lf 8560036929110215540756) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548883) (lf 3211553) (lf 7674728321559367811092) (lf 548883)) (node (lf 29140078338053) (lf 1117004867103031372) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819308721) (lf 1026919678603984948) (lf 12819308721) (lf 12819308721)) (node (lf 1794263) (lf 5460866824533992112136) (lf 1794263) (lf 1794263))) (node (node (lf 42334217805837) (lf 3342667) (lf 7453367393773962166294) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 7822194192156302082076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8486466157489704943750) (lf 954865381221662778) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407277777123) (lf 6272640657369000624136) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 5570224147) (lf 3473785) (lf 1044942872669356064) (lf 5570224147)) (node (lf 1450157) (lf 1035913683719208988) (lf 1450157) (lf 1450157)) (node (lf 1695823) (lf 1035951066443415624) (lf 1695823) (lf 1695823)) (node (lf 62129856897103) (lf 6272568601973985820684) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 87421711769747) (lf 837769595577647158) (lf 7674737340853250474026) (lf 87421711769747)) (node (lf 66524279136309) (lf 9150620983040286703660) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832803989) (lf 9150566962934502342742) (lf 14832803989) (lf 14832803989)) (node (lf 1693419988264484920) (lf 6789077440436839301140) (lf 1693419988264484920) (lf 1693419988264484920)))) (node (node (node (lf 1597587) (lf 3244331) (lf 7453178242589612261398) (lf 1597587)) (node (lf 125906229436549) (lf 1026938371845161046) (lf 125906229436549) (lf 125906229436549)) (node (lf 14161584323) (lf 954863182198407222) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 6272559592575707807752) (lf 7181492323) (lf 7181492323))) (node (node (lf 7527046286980976582794) (lf 3539285) (lf 792718200034033690) (lf 7527046286980976582794)) (node (lf 1351104630041640972) (lf 810733702350274588) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 50033081294923) (lf 8412679170193105797178) (lf 50033081294923) (lf 50033081294923)) (node (lf 8781695141208057757862) (lf 8560054936911655288840) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5704687637) (lf 85770967253020) (lf 6789194542823244169252) (lf 5704687637)) (node (lf 12282388643) (lf 8412535047308448284716) (lf 12282388643) (lf 12282388643)) (node (lf 1958095) (lf 8634031101774372962380) (lf 1958095) (lf 1958095)) (node (lf 7584210993) (lf 7231817308207136849932) (lf 7584210993) (lf 7584210993))) (node (node (lf 1279039888305635348) (lf 1035927979182309430) (lf 7674701319752812838968) (lf 1279039888305635348)) (node (lf 32439015923739) (lf 8412553066105004310580) (lf 32439015923739) (lf 32439015923739)) (node (lf 1761431) (lf 8486511200076538052698) (lf 1761431) (lf 1761431)) (node (lf 991345) (lf 7674539170375017906196) (lf 991345) (lf 991345)))) (node (node (node (lf 10000375941) (lf 3506485) (lf 7674584207470803320854) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 1117012563415990362) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926090784102505085681668) (lf 8486457137089800208438) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731139018789) (lf 6789077433839769534472) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1695883) (lf 3375461) (lf 7010528444612839030810) (lf 1695883)) (node (lf 8707709976289488486540) (lf 918820090991411228) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8043708269824413548682) (lf 9150639005135377612858) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136904835916005) (lf 7305793433487435923464) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1237015) (lf 94567328710700) (lf 6789167522324991524902) (lf 1237015)) (node (lf 9002857885867424759972) (lf 94565516771372) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709085556881) (lf 9150621000632472748108) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007219) (lf 6494001588452941152268) (lf 2007219) (lf 2007219))) (node (node (lf 4228128799) (lf 1053944576715079738) (lf 8560181070686570725444) (lf 4228128799)) (node (lf 12685107381) (lf 8265060178308352278580) (lf 12685107381) (lf 12685107381)) (node (lf 16644751572) (lf 1035951067114553440) (lf 16644751572) (lf 16644751572)) (node (lf 3227913) (lf 6789140490831622602772) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1140924421) (lf 3309887) (lf 8560054944608236683286) (lf 1140924421)) (node (lf 15637717129) (lf 126452897808486) (lf 15637717129) (lf 15637717129)) (node (lf 56629748359235) (lf 8412724203990356328502) (lf 56629748359235) (lf 56629748359235)) (node (lf 9003074085041039229092) (lf 747672307484590088) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 3288604689) (lf 3162479) (lf 909818389160312864) (lf 3288604689)) (node (lf 12819243183) (lf 954848890426392604) (lf 12819243183) (lf 12819243183)) (node (lf 121509793849541) (lf 1053958868151468104) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407411765419) (lf 666609712812425228) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3825393685) (lf 918833289090400308) (lf 8560181054193896308774) (lf 3825393685)) (node (lf 105015777091751) (lf 9150548925446248644652) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698602707) (lf 8486511196778003169364) (lf 14698602707) (lf 14698602707)) (node (lf 7986798679) (lf 8560117989505461846028) (lf 7986798679) (lf 7986798679))) (node (node (lf 2885984291) (lf 126450682888203) (lf 2885984291) (lf 2885984291)) (node (lf 12819325111) (lf 8486466143189543338036) (lf 12819325111) (lf 12819325111)) (node (lf 14832853197) (lf 1103464381204840456) (lf 14832853197) (lf 14832853197)) (node (lf 3211543) (lf 7453250299084138692628) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1138821) (lf 3326241) (lf 8560181044298291658772) (lf 1138821)) (node (lf 10773348923200854310916) (lf 1008922873824018516) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12752224432) (lf 9150620987438333214772) (lf 12752224432) (lf 12752224432)) (node (lf 1761487) (lf 6124949611188743929864) (lf 1761487) (lf 1761487))) (node (node (lf 81000834017453136398098442) (lf 3457357) (lf 7453376400973216923670) (lf 81000834017453136398098442)) (node (lf 6862972516324592599178) (lf 8486276978811053899804) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57729796874311) (lf 1026922976333332538) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407277777063) (lf 7231871349203642138632) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14161191059) (lf 3416479) (lf 936859778536783904) (lf 14161191059)) (node (lf 1466419) (lf 1116978477548830748) (lf 1466419) (lf 1466419)) (node (lf 5302214727) (lf 1035953265466703944) (lf 5302214727) (lf 5302214727)) (node (lf 13503516619794991923246) (lf 7305586270103599759372) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 120409073901723) (lf 918834388870463542) (lf 7453313364872084783152) (lf 120409073901723)) (node (lf 12416639157) (lf 819754093060210740) (lf 12416639157) (lf 12416639157)) (node (lf 1761367) (lf 9150593984532266614870) (lf 1761367) (lf 1761367)) (node (lf 1121531563521933496) (lf 7674521155976508391444) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 872488965) (lf 3440941) (lf 828744798566613014) (lf 872488965)) (node (lf 56628540203047) (lf 1035945571368353878) (lf 56628540203047) (lf 56628540203047)) (node (lf 15235342531) (lf 1035927976699035702) (lf 15235342531) (lf 15235342531)) (node (lf 15369789635) (lf 7231790284410349322248) (lf 15369789635) (lf 15369789635))) (node (node (lf 647185) (lf 3473751) (lf 909811792090497050) (lf 647185)) (node (lf 103915460059301) (lf 8264961085922410414108) (lf 103915460059301) (lf 103915460059301)) (node (lf 99739700883462732043010058) (lf 9150566947541339553850) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1908841) (lf 7453277314084833198088) (lf 1908841) (lf 1908841))) (node (node (lf 117108525670547) (lf 963856091493089308) (lf 7231952429390097743908) (lf 117108525670547)) (node (lf 6863008549520194945170) (lf 837764093523214380) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62127843434569) (lf 963882477960216652) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129454063665) (lf 8559982881516640485388) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 103914386186381) (lf 1116992772206690358) (lf 7674728341350577111096) (lf 103914386186381)) (node (lf 1414162721943142426) (lf 918833285130944564) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14430134471) (lf 1026940569324912730) (lf 14430134471) (lf 14430134471)) (node (lf 3187075) (lf 765693303332274196) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3424567) (lf 6494001593950499291158) (lf 13221666949)) (node (lf 15637733541) (lf 1035951066443415563) (lf 15637733541) (lf 15637733541)) (node (lf 125908377247941) (lf 8043744286519220420662) (lf 125908377247941) (lf 125908377247941)) (node (lf 1603336999258325028) (lf 7453160220494521352200) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1433759) (lf 3506533) (lf 7453277323980437848090) (lf 1433759)) (node (lf 3288719403) (lf 1008892084880998428) (lf 3288719403) (lf 3288719403)) (node (lf 8634058124478159274122) (lf 981896874993221704) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136355080093924) (lf 8781532959386884407304) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 5838921751) (lf 963864887586111532) (lf 7010591501604692099110) (lf 5838921751)) (node (lf 1499191) (lf 8265060173910305767468) (lf 1499191) (lf 1499191)) (node (lf 123159329751184) (lf 8265105231896812109908) (lf 123159329751184) (lf 123159329751184)) (node (lf 1859795) (lf 6789167508031340363788) (lf 1859795) (lf 1859795))) (node (node (lf 10671579287) (lf 112155286896647) (lf 8560226106682844512324) (lf 10671579287)) (node (lf 1548461) (lf 9150503893848021368884) (lf 1548461) (lf 1548461)) (node (lf 50033349713947) (lf 1117015860944175200) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195149) (lf 7674584206371291693076) (lf 3195149) (lf 3195149)))) (node (node (node (lf 79174032212100) (lf 3162439) (lf 7674638250666331865110) (lf 79174032212100)) (node (lf 15637880969) (lf 1117019159478976523) (lf 15637880969) (lf 15637880969)) (node (lf 47834057990211) (lf 9150593966940080570422) (lf 47834057990211) (lf 47834057990211)) (node (lf 1892455) (lf 891787497707929608) (lf 1892455) (lf 1892455))) (node (node (lf 11879456909) (lf 3342703) (lf 936845484885409824) (lf 11879456909)) (node (lf 16040452267) (lf 8634040082585348653084) (lf 16040452267) (lf 16040452267)) (node (lf 130306155323589) (lf 1008923970718318664) (lf 130306155323589) (lf 130306155323589)) (node (lf 1071986469458493610) (lf 6493920523659648335884) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 2214764553) (lf 1008905281637974068) (lf 7453277332776530870314) (lf 2214764553)) (node (lf 105015642841239) (lf 9150566939844758159404) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698569875) (lf 8486529211176512684116) (lf 14698569875) (lf 14698569875)) (node (lf 16712130791) (lf 8560172032700990390284) (lf 16712130791) (lf 16712130791))) (node (node (lf 11208532131) (lf 9329049672) (lf 11208532131) (lf 11208532131)) (node (lf 12819292335) (lf 8265123228703135580212) (lf 12819292335) (lf 12819292335)) (node (lf 15101304989) (lf 1103463281961631756) (lf 15101304989) (lf 15101304989)) (node (lf 3408153) (lf 7453277320681902964756) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 286725) (lf 3244315) (lf 7305739396888977145876) (lf 286725)) (node (lf 12013854883) (lf 981896878281670732) (lf 12013854883) (lf 12013854883)) (node (lf 12819325111) (lf 8412724202890844700724) (lf 12819325111) (lf 12819325111)) (node (lf 15101288663) (lf 1103492969447112726) (lf 15101288663) (lf 15101288663))) (node (node (lf 614411) (lf 3375433) (lf 7453313350578433622038) (lf 614411)) (node (lf 1044936280432230536) (lf 1117021359777448042) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 118211393151171) (lf 8634112154473037873206) (lf 118211393151171) (lf 118211393151171)) (node (lf 56631493189671) (lf 6272631650169745866760) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 936845489248239752) (lf 3506547) (lf 936849882931986464) (lf 936845489248239752)) (node (lf 62125695672337) (lf 9150566931048665137180) (lf 62125695672337) (lf 62125695672337)) (node (lf 130305886822541) (lf 1008926169741606984) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726061) (lf 7453151215494289850380) (lf 15906726061) (lf 15906726061))) (node (node (lf 1261038683465875464) (lf 1035926879670681652) (lf 8560118005998136262698) (lf 1261038683465875464)) (node (lf 9076653869361651925158) (lf 9150593961442522431532) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 186922681647124) (lf 9150621005030519259220) (lf 186922681647124) (lf 186922681647124)) (node (lf 2023607) (lf 8560226075896518934540) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1204359) (lf 3211559) (lf 8560226080294565445652) (lf 1204359)) (node (lf 12148121765) (lf 1053958870366240852) (lf 12148121765) (lf 12148121765)) (node (lf 5033730115) (lf 7822257256844736544822) (lf 5033730115) (lf 5033730115)) (node (lf 1843421) (lf 7674476113383164837896) (lf 1843421) (lf 1843421))) (node (node (lf 112710479126669) (lf 3293521) (lf 8560199059796312801302) (lf 112710479126669)) (node (lf 1417261) (lf 7527082315773431414812) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 918836586081779770) (lf 57729259970569) (lf 57729259970569)) (node (lf 127008828350631) (lf 8781397851398063046664) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14161240211) (lf 123154362793995) (lf 6789149506826970382372) (lf 14161240211)) (node (lf 3959840803) (lf 8412526040109193527340) (lf 3959840803) (lf 3959840803)) (node (lf 1712335) (lf 126451354222664) (lf 1712335) (lf 1712335)) (node (lf 16040911055) (lf 693631310576697356) (lf 16040911055) (lf 16040911055))) (node (node (lf 8043618171440365453450) (lf 981884783653765174) (lf 7453367408067613327408) (lf 8043618171440365453450)) (node (lf 1515701) (lf 8486322028001467220020) (lf 1515701) (lf 1515701)) (node (lf 12618104419007622332438) (lf 8634112172065223917654) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1941693) (lf 6125012668180596998164) (lf 1941693) (lf 1941693)))) (node (node (node (lf 4630618117) (lf 3244337) (lf 1044917583901622294) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 1117010364661170262) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55531042021443) (lf 8412634131997808754742) (lf 55531042021443) (lf 55531042021443)) (node (lf 15772442819) (lf 8781316786604770230280) (lf 15772442819) (lf 15772442819))) (node (node (lf 1187979) (lf 3473755) (lf 8560027925209495666714) (lf 1187979)) (node (lf 103915728511117) (lf 837755297430192156) (lf 103915728511117) (lf 103915728511117)) (node (lf 129206509478091) (lf 8486529196882861523002) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129454243913) (lf 7674674271766769500168) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 117110136283269) (lf 1053928084040663068) (lf 7305793448880598712356) (lf 117110136283269)) (node (lf 11363446580124630417428) (lf 954857684640268332) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 62128917192777) (lf 8412724216084984234060) (lf 62128917192777) (lf 62128917192777)) (node (lf 811091) (lf 891789696731185164) (lf 811091) (lf 811091))) (node (node (lf 990895282651873428) (lf 954865384912748602) (lf 8781541992974418231352) (lf 990895282651873428)) (node (lf 102816351084699) (lf 1026919677798449204) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101255893) (lf 9150639022727563657306) (lf 15101255893) (lf 15101255893)) (node (lf 3318163) (lf 891794094777696276) (lf 3318163) (lf 3318163)))) (node (node (node (lf 319495) (lf 3440955) (lf 7674593214670058078230) (lf 319495)) (node (lf 15637880999) (lf 1117015862219309152) (lf 15637880999) (lf 15637880999)) (node (lf 954875284410613892) (lf 963870383332311094) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 130307497681093) (lf 6789095448238279049224) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1140957193) (lf 3506535) (lf 8560172040397571784730) (lf 1140957193)) (node (lf 4228243499) (lf 1116978477548503068) (lf 4228243499) (lf 4228243499)) (node (lf 44535388872717) (lf 112157702848584) (lf 44535388872717) (lf 44535388872717)) (node (lf 1630363545428901930) (lf 7674755336560062316552) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 819742003734659206) (lf 1053936880133685292) (lf 8560118003799113007142) (lf 819742003734659206)) (node (lf 30239992635415) (lf 8265096202707324796972) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107619411) (lf 9150548947436481200212) (lf 6107619411) (lf 6107619411)) (node (lf 2007269) (lf 7453277316283856453644) (lf 2007269) (lf 2007269))) (node (node (lf 1564831) (lf 117657073008712) (lf 1564831) (lf 1564831)) (node (lf 1564735) (lf 8486457135990288580660) (lf 1564735) (lf 1564735)) (node (lf 1558295504352788506) (lf 9150639028225121796196) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162383) (lf 7305658332095684329492) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286731) (lf 3440925) (lf 7453340371076686266388) (lf 286731)) (node (lf 1351717) (lf 1035940071326973963) (lf 1351717) (lf 1351717)) (node (lf 12819292319) (lf 9150593965840568942644) (lf 12819292319) (lf 12819292319)) (node (lf 1843415) (lf 1103509465208782916) (lf 1843415) (lf 1843415))) (node (node (lf 1663115) (lf 3162443) (lf 7231979443291280621590) (lf 1663115)) (node (lf 58827831877675) (lf 6715389547731715719196) (lf 58827831877675) (lf 58827831877675)) (node (lf 1035941177349128326) (lf 9150639002936354357302) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 108203214782563847118798918) (lf 7305649318299359805448) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5570207763) (lf 3408249) (lf 891820483057057824) (lf 5570207763)) (node (lf 1369155862660497424) (lf 9150593952646429409308) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 8707854109071898132620) (lf 119854284357704) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1067481769849749676) (lf 5682272791614206427148) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 85231410240267290920763402) (lf 98965375549492) (lf 7674728333653995716650) (lf 85231410240267290920763402)) (node (lf 9076653868811560468630) (lf 9150611975841031946284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14295916741) (lf 8265123247394833252438) (lf 14295916741) (lf 14295916741)) (node (lf 2039929) (lf 6124994653782087483412) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335435) (lf 3326247) (lf 6789095455934860443670) (lf 1335435)) (node (lf 15369412773) (lf 1117009265149542484) (lf 15369412773) (lf 15369412773)) (node (lf 6644359235) (lf 837769593765707830) (lf 6644359235) (lf 6644359235)) (node (lf 1859683) (lf 666607513789169672) (lf 1859683) (lf 1859683))) (node (node (lf 6346382602072256233604) (lf 3424597) (lf 738675003700281370) (lf 6346382602072256233604)) (node (lf 26941055082509) (lf 8412526031313100505116) (lf 26941055082509) (lf 26941055082509)) (node (lf 12101532530700077023240) (lf 8265096210403906191418) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 135805189808295) (lf 7305676339897124077576) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3557007381) (lf 810733704162213916) (lf 7453250307880231714852) (lf 3557007381)) (node (lf 12148170915) (lf 7527091331768779194412) (lf 12148170915) (lf 12148170915)) (node (lf 16040714443) (lf 136347495825480) (lf 16040714443) (lf 16040714443)) (node (lf 62129856913489) (lf 6493947545257412608012) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 18143888236557) (lf 1026920779927552054) (lf 8560181059691454447664) (lf 18143888236557)) (node (lf 1531963) (lf 7822257255745224917044) (lf 1531963) (lf 1531963)) (node (lf 14430134423) (lf 9150639020528540401750) (lf 14430134423) (lf 14430134423)) (node (lf 2023615) (lf 7010456383720266088468) (lf 2023615) (lf 2023615)))) (node (node (node (lf 10000343173) (lf 3391797) (lf 6789140491931134230550) (lf 10000343173)) (node (lf 15503581351) (lf 1035947767908483083) (lf 15503581351) (lf 15503581351)) (node (lf 55531042054213) (lf 7896161326730020814902) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139264581) (lf 6124994647185017716744) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1695889) (lf 3440993) (lf 7453232287984164061210) (lf 1695889)) (node (lf 6936768500368374268044) (lf 8412553052910864777244) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 120410416439491) (lf 1035930176393625658) (lf 120410416439491) (lf 120410416439491)) (node (lf 66527500738633) (lf 7453340364479616499720) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 954862087049461892) (lf 819749699509993516) (lf 8560181053094384680996) (lf 954862087049461892)) (node (lf 99517816152213) (lf 1026915279751938092) (lf 99517816152213) (lf 99517816152213)) (node (lf 101553901350691461298487312) (lf 8634103159368411021388) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023669) (lf 7453223273088327909388) (lf 2023669) (lf 2023669))) (node (node (lf 1302559) (lf 981886982677020730) (lf 8560172060188781084734) (lf 1302559)) (node (lf 846779546229620890) (lf 1116991671688036404) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 136354475983060) (lf 1026943867859796064) (lf 136354475983060) (lf 136354475983060)) (node (lf 3383707) (lf 1071938082556870676) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1368199) (lf 3211583) (lf 6789167513528898502678) (lf 1368199)) (node (lf 15637815461) (lf 1117018060974129252) (lf 15637815461) (lf 15637815461)) (node (lf 1026937276964839556) (lf 8634058111277509328950) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 128108474179749) (lf 7674539163777948139528) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 2214731785) (lf 3441003) (lf 909817289648668704) (lf 2214731785)) (node (lf 7449600047) (lf 9150503880653881835548) (lf 7449600047) (lf 7449600047)) (node (lf 1495239061920055308) (lf 1008922871206674504) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 130307900137643) (lf 8781587002582412951560) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 7896026205551422750854) (lf 837768496066019380) (lf 7674728331454972461094) (lf 7896026205551422750854)) (node (lf 93696104730989123407855638) (lf 8265105209906579554348) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14698586323) (lf 981901274516242516) (lf 14698586323) (lf 14698586323)) (node (lf 8121147495) (lf 7231952416195958210572) (lf 8121147495) (lf 8121147495))) (node (node (lf 10625756950164884652048) (lf 125353386082376) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1432179320012783646) (lf 8043744285419708792884) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 990912328639266970) (lf 1117019159479058534) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293455) (lf 8781397857995132813332) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 548899) (lf 3244321) (lf 8560172037099036901396) (lf 548899)) (node (lf 55528894341157) (lf 963886877550231636) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685090993) (lf 9150611980239078457396) (lf 12685090993) (lf 12685090993)) (node (lf 14698602655) (lf 5534653800828964536328) (lf 14698602655) (lf 14698602655))) (node (node (lf 80999653353768227677749252) (lf 3375437) (lf 7674728322658879438870) (lf 80999653353768227677749252)) (node (lf 90068884532267570048622602) (lf 7895981168451274506268) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535120453701) (lf 963872580610621498) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608643239) (lf 6494001586253917896712) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 10134659219) (lf 3539321) (lf 909835981346619424) (lf 10134659219)) (node (lf 11879686289) (lf 9150620974244193681436) (lf 11879686289) (lf 11879686289)) (node (lf 5436465227) (lf 1053965465221333064) (lf 5436465227) (lf 5436465227)) (node (lf 13503521126143666995278) (lf 6493929530858903093260) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 102815008792731) (lf 100064618414134) (lf 7674755355251759988778) (lf 102815008792731)) (node (lf 8120639543) (lf 1053936878321745964) (lf 8120639543) (lf 8120639543)) (node (lf 14295802005) (lf 8412724221582542372950) (lf 14295802005) (lf 14295802005)) (node (lf 16712130793) (lf 7231799298206673846292) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 1597603) (lf 3260715) (lf 738672804677025814) (lf 1597603)) (node (lf 8412526040113556504708) (lf 1026938372113596502) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15235326147) (lf 981884780365283382) (lf 15235326147) (lf 15235326147)) (node (lf 106993846205060452603936802) (lf 6493920521460625080328) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 7527046286980775231620) (lf 3359063) (lf 828746997589868570) (lf 7527046286980775231620)) (node (lf 1351106279510409228) (lf 9150395794262824747036) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 58829174317131) (lf 963872582355566650) (lf 58829174317131) (lf 58829174317131)) (node (lf 9076843046387410583718) (lf 8781415865796572561416) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 46732801187861) (lf 85771235688476) (lf 7453277329477995986980) (lf 46732801187861)) (node (lf 12282388627) (lf 8486322023603420708908) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 954875278705459276) (lf 1712209) (lf 1712209)) (node (lf 62129856716849) (lf 7305604284502109274124) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1279038238836817932) (lf 1053942377691824182) (lf 8560145035292481929272) (lf 1279038238836817932)) (node (lf 1414164371814629418) (lf 8486340042399976734772) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16577650887) (lf 1008926170815397978) (lf 16577650887) (lf 16577650887)) (node (lf 991329) (lf 8559982885914686996500) (lf 991329) (lf 991329)))) (node (node (node (lf 11074117765) (lf 3522869) (lf 8560027923010472411158) (lf 11074117765)) (node (lf 11879637157) (lf 1117012563684425818) (lf 11879637157) (lf 11879637157)) (node (lf 117111747289283) (lf 8634031089679745056822) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603338648727339076) (lf 7010438362724686807048) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1302663) (lf 3391845) (lf 7453250302382673575962) (lf 1302663)) (node (lf 8707709974640019669132) (lf 954848888547246108) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8634004080183119200394) (lf 1116994970223247418) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638257893) (lf 7453367386077380771848) (lf 15638257893) (lf 15638257893))) (node (node (lf 3691175955) (lf 918828891312324652) (lf 7453250308979743342630) (lf 3691175955)) (node (lf 9002857885867424759956) (lf 1116987273641525292) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159329751244) (lf 1053954470507790412) (lf 123159329751244) (lf 123159329751244)) (node (lf 2023651) (lf 6789149493632830849036) (lf 2023651) (lf 2023651))) (node (node (lf 2080595991) (lf 102263910432826) (lf 7674755369545411149892) (lf 2080595991)) (node (lf 12685107373) (lf 8412634130898297126964) (lf 12685107373) (lf 12685107373)) (node (lf 16644833494) (lf 9150621011627589025888) (lf 16644833494) (lf 16644833494)) (node (lf 3293449) (lf 7010501419716539875348) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4899086345) (lf 3350935) (lf 6789194535126662774806) (lf 4899086345)) (node (lf 12416589961) (lf 126451354222603) (lf 12416589961) (lf 12416589961)) (node (lf 47834058006599) (lf 8486511180285328752694) (lf 47834058006599) (lf 47834058006599)) (node (lf 9003056068993060733092) (lf 792708304429383688) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 5436088337) (lf 3244399) (lf 909820588183601184) (lf 5436088337)) (node (lf 16040468655) (lf 9150539909450900865052) (lf 16040468655) (lf 16040468655)) (node (lf 130305886871749) (lf 116555749425224) (lf 130305886871749) (lf 130305886871749)) (node (lf 129207851638955) (lf 6051198665889813790732) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 2214780937) (lf 963869285364187188) (lf 7674755353052736733222) (lf 2214780937)) (node (lf 105015777091735) (lf 8265123224305089069100) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134467) (lf 8634085149367948017748) (lf 14430134467) (lf 14430134467)) (node (lf 7986798647) (lf 7453340366678639755276) (lf 7986798647) (lf 7986798647))) (node (node (lf 2886000675) (lf 126453166161992) (lf 2886000675) (lf 2886000675)) (node (lf 12819325103) (lf 8634040095779488186420) (lf 12819325103) (lf 12819325103)) (node (lf 14832853149) (lf 1103490769484300296) (lf 14832853149) (lf 14832853149)) (node (lf 3227927) (lf 7674611227969055965204) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 8781541973183208931348) (lf 1204357)) (node (lf 12148056227) (lf 1008922874092453972) (lf 12148056227) (lf 12148056227)) (node (lf 12752191664) (lf 1053941276368257076) (lf 12752191664) (lf 12752191664)) (node (lf 1761439) (lf 6272523563778688778248) (lf 1761439) (lf 1761439))) (node (node (lf 86321394720901) (lf 3490125) (lf 7674737329858134196246) (lf 86321394720901)) (node (lf 8633859947400709554314) (lf 774704905331245084) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453641) (lf 1035930175722291258) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805324288199) (lf 7305658325498614562824) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10403111059) (lf 3383707) (lf 1044946171204288544) (lf 10403111059)) (node (lf 3691421747) (lf 7527082324569524437036) (lf 3691421747) (lf 3691421747)) (node (lf 7449731147) (lf 1053967664244621384) (lf 7449731147) (lf 7449731147)) (node (lf 16040943847) (lf 7453160222693544607756) (lf 16040943847) (lf 16040943847))) (node (node (lf 120409073868947) (lf 954863185621057590) (lf 7674674293757002055728) (lf 120409073868947)) (node (lf 12416639157) (lf 7822239241346715402292) (lf 12416639157) (lf 12416639157)) (node (lf 47834326425623) (lf 8486529212276024311894) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007277) (lf 8559964871516177481748) (lf 2007277) (lf 2007277)))) (node (node (node (lf 2483101701) (lf 3457325) (lf 882787994900365334) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 1053959969877868630) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14161633475) (lf 1053942375476953142) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 7305577260705321746440) (lf 15369789603) (lf 15369789603))) (node (node (lf 647179) (lf 3490135) (lf 936833390257373210) (lf 647179)) (node (lf 95119232770189) (lf 8412535038512355262492) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291179273090748661770) (lf 8412724206189379584058) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129454243941) (lf 7674638242969750470664) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 117110136283283) (lf 1008892087498440732) (lf 7453313358275015016484) (lf 117110136283283)) (node (lf 1482805) (lf 8264979109117012951084) (lf 1482805) (lf 1482805)) (node (lf 62128917192783) (lf 9150548943038434689100) (lf 62128917192783) (lf 62128917192783)) (node (lf 7583965233) (lf 738667307118886924) (lf 7583965233) (lf 7583965233))) (node (node (lf 103914386137229) (lf 1116992772475125814) (lf 8560172056890246201400) (lf 103914386137229)) (node (lf 11584834533905444192282) (lf 954862082686779444) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14430134423) (lf 9150612001129799385178) (lf 14430134423) (lf 14430134423)) (node (lf 3195139) (lf 792714901499150356) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221798021) (lf 3506487) (lf 6789149499130388987926) (lf 13221798021)) (node (lf 12416589991) (lf 1053965467436007520) (lf 12416589991) (lf 12416589991)) (node (lf 117111747289221) (lf 8265105215404137693238) (lf 117111747289221) (lf 117111747289221)) (node (lf 1603338648727093284) (lf 7674521149379438624776) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1695903) (lf 3539301) (lf 7453313352777456877594) (lf 1695903)) (node (lf 3288719399) (lf 1026906483658915868) (lf 3288719399) (lf 3288719399)) (node (lf 1679437) (lf 1008918473160097864) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 7453376393276635529224) (lf 1925227) (lf 1925227))) (node (node (lf 47832446984211) (lf 981879286095626284) (lf 7231952430489609371686) (lf 47832446984211)) (node (lf 31339772796967) (lf 918828889500385324) (lf 31339772796967) (lf 31339772796967)) (node (lf 123159329734800) (lf 8412679184486756958292) (lf 123159329734800) (lf 123159329734800)) (node (lf 1859763) (lf 7453250294686092181516) (lf 1859763) (lf 1859763))) (node (node (lf 12819095707) (lf 112159246352456) (lf 8781695121958818873412) (lf 12819095707)) (node (lf 1548445) (lf 7896161325630509187124) (lf 1548445) (lf 1548445)) (node (lf 190221619183690) (lf 8634112179761805312100) (lf 190221619183690) (lf 190221619183690)) (node (lf 3244301) (lf 8560027921910960783380) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1138699) (lf 3211591) (lf 8560081966206000955414) (lf 1138699)) (node (lf 828759099600830600) (lf 1117019160754192486) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 98530627489893313900199942) (lf 8486529194683838267446) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029942616135) (lf 909801896485847048) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14026940557) (lf 3482023) (lf 1071953475719790624) (lf 14026940557)) (node (lf 12819226791) (lf 963856089681149980) (lf 12819226791) (lf 12819226791)) (node (lf 114912724033677) (lf 1026938369496236104) (lf 114912724033677) (lf 114912724033677)) (node (lf 1062978719843958954) (lf 6789068428839538032652) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 3825475605) (lf 1008905281906409524) (lf 8560081977201117233194) (lf 3825475605)) (node (lf 105015642742935) (lf 8412724198492798189612) (lf 105015642742935) (lf 105015642742935)) (node (lf 8043744303020015894674) (lf 8634103163766457532500) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130775) (lf 7674737324360576057356) (lf 16712130775) (lf 16712130775))) (node (node (lf 11476967587) (lf 136348502523976) (lf 11476967587) (lf 11476967587)) (node (lf 12819292319) (lf 8412697181293080428596) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 1103509461450686476) (lf 14832804045) (lf 14832804045)) (node (lf 3424537) (lf 7674638249566820237332) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 548869) (lf 3277083) (lf 7453313349478921994260) (lf 548869)) (node (lf 15235080355) (lf 1008918475777507404) (lf 15235080355) (lf 15235080355)) (node (lf 12819325103) (lf 8486511179185817124916) (lf 12819325103) (lf 12819325103)) (node (lf 15101288655) (lf 1103475377529241626) (lf 15101288655) (lf 15101288655))) (node (node (lf 1155211) (lf 3408201) (lf 7674674279463350894614) (lf 1155211)) (node (lf 1044936280432214152) (lf 136348502524016) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 127007486173379) (lf 1035927977370370102) (lf 127007486173379) (lf 127007486173379)) (node (lf 65428391780423) (lf 6493992579054663139336) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1204243) (lf 3539315) (lf 1044936275599491104) (lf 1204243)) (node (lf 1369121227842879504) (lf 8412724189696705167388) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 8707854109071898132676) (lf 1026940568519524424) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676941) (lf 7674512144379207122956) (lf 15906676941) (lf 15906676941))) (node (node (lf 1261038684136964104) (lf 1053941278180196404) (lf 8781478934883053535274) (lf 1261038684136964104)) (node (lf 9076653869361651925142) (lf 8486529189186280128556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1531270608053633044) (lf 1053958868554301524) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577781975) (lf 8781587004781436207116) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335431) (lf 3227943) (lf 8781587009179482718228) (lf 1335431)) (node (lf 11611185285) (lf 116557293158484) (lf 11611185285) (lf 11611185285)) (node (lf 5570601027) (lf 8043618185729653817398) (lf 5570601027) (lf 5570601027)) (node (lf 15101305041) (lf 8559919828922833928200) (lf 15101305041) (lf 15101305041))) (node (node (lf 112711552868493) (lf 3342673) (lf 8781559988681230073878) (lf 112711552868493)) (node (lf 26941055131685) (lf 7822230220953321111580) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874249) (lf 9150503897146556252218) (lf 57729796874249) (lf 57729796874249)) (node (lf 135805726941383) (lf 6494019600652427411464) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7748434236364146507923) (lf 136348770959367) (lf 7453232293481722200100) (lf 7748434236364146507923)) (node (lf 3959840787) (lf 810742498443296812) (lf 3959840787) (lf 3959840787)) (node (lf 16040730831) (lf 1117019159478976584) (lf 16040730831) (lf 16040730831)) (node (lf 16040911023) (lf 6051225687487578062860) (lf 16040911023) (lf 16040911023))) (node (node (lf 8043618172539877081226) (lf 1008906381149601846) (lf 7674728336952530599984) (lf 8043618172539877081226)) (node (lf 16711622837) (lf 819754095744565300) (lf 16711622837) (lf 16711622837)) (node (lf 1540295949585793046) (lf 1035945569556414550) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 1810621) (lf 6272586620770541846548) (lf 1810621) (lf 1810621)))) (node (node (node (lf 2483200005) (lf 3309873) (lf 1071939182068498454) (lf 2483200005)) (node (lf 12282290339) (lf 1008926172627337306) (lf 12282290339) (lf 12282290339)) (node (lf 46734412161093) (lf 8633995060882726027318) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772442787) (lf 5682272789415183171592) (lf 15772442787) (lf 15772442787))) (node (node (lf 1187975) (lf 3490139) (lf 6272640667264605274138) (lf 1187975)) (node (lf 130304007577741) (lf 7822257242551085383708) (lf 130304007577741) (lf 130304007577741)) (node (lf 120410282221763) (lf 1026922977138868282) (lf 120410282221763) (lf 120410282221763)) (node (lf 66527500755017) (lf 8560117987306438590472) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 810733704834072708) (lf 85771236016156) (lf 7674728330355460833316) (lf 810733704834072708)) (node (lf 1387137825643986964) (lf 963864884029227052) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 62128917192721) (lf 1008918474234003532) (lf 62128917192721) (lf 62128917192721)) (node (lf 811059) (lf 909804095509102604) (lf 811059) (lf 811059))) (node (node (lf 990895282651873420) (lf 963872583899070522) (lf 7674755362948341383224) (lf 990895282651873420)) (node (lf 855787295844221098) (lf 1035926877187407924) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 16711868629) (lf 1117012562409291866) (lf 16711868629) (lf 16711868629)) (node (lf 3350935) (lf 909808493555613716) (lf 3350935) (lf 3350935)))) (node (node (node (lf 581639) (lf 3473723) (lf 8560036930209727168534) (lf 581639)) (node (lf 15637733513) (lf 1035953267949748324) (lf 15637733513) (lf 15637733513)) (node (lf 1026932878448541828) (lf 9150548930943806783542) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 125909316706469) (lf 7010456377123196321800) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 2214731789) (lf 3309929) (lf 8560199061995336056858) (lf 2214731789)) (node (lf 7449468971) (lf 7822338307344378200092) (lf 7449468971) (lf 7449468971)) (node (lf 1495239061920104516) (lf 1117004865827602504) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1630361895557480490) (lf 8560199052099731406856) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 963857191810515078) (lf 94567329038380) (lf 8781478932684030279718) (lf 963857191810515078)) (node (lf 34638307581975) (lf 954857686519414828) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839151171) (lf 8265123246295321624660) (lf 5839151171) (lf 5839151171)) (node (lf 2007253) (lf 7674638245168773726220) (lf 2007253) (lf 2007253))) (node (node (lf 2214846493) (lf 119856096297032) (lf 2214846493) (lf 2214846493)) (node (lf 34638576148527) (lf 8634031088580233429044) (lf 34638576148527) (lf 34638576148527)) (node (lf 14698569931) (lf 1117018059967430756) (lf 14698569931) (lf 14698569931)) (node (lf 3211535) (lf 7453232284685629177876) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548875) (lf 3490077) (lf 7305793440084505690132) (lf 548875)) (node (lf 29140078338083) (lf 112159515082828) (lf 29140078338083) (lf 29140078338083)) (node (lf 12819341497) (lf 8486529193584326639668) (lf 12819341497) (lf 12819341497)) (node (lf 1843407) (lf 1103509465611436106) (lf 1843407) (lf 1843407))) (node (node (lf 1155085) (lf 3195211) (lf 7453340372176197894166) (lf 1155085)) (node (lf 58827831894059) (lf 774704902646890524) (lf 58827831894059) (lf 58827831894059)) (node (lf 1035945575395639430) (lf 1116992771199991862) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108203214782563847118798886) (lf 7453223270889304653832) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1812127763) (lf 3424633) (lf 909834881834975264) (lf 1812127763)) (node (lf 11879702701) (lf 1026906484464451612) (lf 11879702701) (lf 11879702701)) (node (lf 8707854107422429315212) (lf 1117012562409111624) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 6051207673089068548108) (lf 1957999) (lf 1957999))) (node (node (lf 85232590831888008332066826) (lf 1116991672695062580) (lf 8560172049193664806954) (lf 85232590831888008332066826)) (node (lf 1515577) (lf 8634112148975479734316) (lf 1515577) (lf 1515577)) (node (lf 14295916693) (lf 8412697199984778100822) (lf 14295916693) (lf 14295916693)) (node (lf 8121147497) (lf 6272568606372032331796) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 1597579) (lf 3162411) (lf 7010456384819777716246) (lf 1597579)) (node (lf 15369281669) (lf 981902375839809622) (lf 15369281669) (lf 15369281669)) (node (lf 13356277955) (lf 9150422830154240180278) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 6051198663690790535176) (lf 6913040483) (lf 6913040483))) (node (node (lf 7526974222789667537028) (lf 3473749) (lf 747682203089240090) (lf 7526974222789667537028)) (node (lf 1351106279510458404) (lf 8486313007608072929308) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12101532530700077006856) (lf 954865383100809274) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 9076870068535266394310) (lf 7453250292487068925960) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5704491029) (lf 819740903416971292) (lf 7674611236765148987428) (lf 5704491029)) (node (lf 12148170899) (lf 7822239236948668891180) (lf 12148170899) (lf 12148170899)) (node (lf 1695943) (lf 8265096220299510841420) (lf 1695943) (lf 1695943)) (node (lf 62129856913457) (lf 6789095450437302304780) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 15944730714125) (lf 1035927978913873974) (lf 8560226095687728234544) (lf 15944730714125)) (node (lf 34638576115739) (lf 7896044232040197341236) (lf 34638576115739) (lf 34638576115739)) (node (lf 1761479) (lf 1117010363386036310) (lf 1761479) (lf 1761479)) (node (lf 1958079) (lf 7305604288900155785236) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11074084997) (lf 3424565) (lf 7305649325995941199894) (lf 11074084997)) (node (lf 15503646887) (lf 1053962168901124186) (lf 15503646887) (lf 15503646887)) (node (lf 55531042086981) (lf 8265096208204882935862) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139264549) (lf 6272568599774962565128) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1302667) (lf 3514795) (lf 6494019610548032061466) (lf 1302667)) (node (lf 8707709976289488486564) (lf 837755300114546716) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 129206509461699) (lf 9150620990736868098106) (lf 129206509461699) (lf 129206509461699)) (node (lf 66528037642313) (lf 7674701293364533772296) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7822230220957683957892) (lf 837764098019508268) (lf 8560226089090658467876) (lf 7822230220957683957892)) (node (lf 103916265447573) (lf 1035922479140896812) (lf 103916265447573) (lf 103916265447573)) (node (lf 101553901350691461298454544) (lf 9150611993433217990732) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007267) (lf 7674584201973245181964) (lf 2007267) (lf 2007267))) (node (node (lf 2214846491) (lf 1008908580441292858) (lf 7453376426261984362564) (lf 2214846491)) (node (lf 855786745484361882) (lf 7822338320538517733428) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15034138836) (lf 9150612004428334268512) (lf 15034138836) (lf 15034138836)) (node (lf 3178761) (lf 6272631656766815633428) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1630343) (lf 3244351) (lf 7305676347593705472022) (lf 1630343)) (node (lf 12416491657) (lf 1117018061242564708) (lf 12416491657) (lf 12416491657)) (node (lf 1630279) (lf 981884781841825846) (lf 1630279) (lf 1630279)) (node (lf 130307497435301) (lf 8559982879317617229832) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 3288473609) (lf 3457387) (lf 1044925280483049504) (lf 3288473609)) (node (lf 11879702699) (lf 8412670146501176623132) (lf 11879702699) (lf 11879702699)) (node (lf 114912724082885) (lf 1026937269984591944) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411962059) (lf 5534689831825006821388) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 2214780949) (lf 98965106786356) (lf 8560172046994641551398) (lf 2214780949)) (node (lf 93696104703966975552176150) (lf 8412679162496524402732) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14295916739) (lf 9150566961834990714964) (lf 14295916739) (lf 14295916739)) (node (lf 8121147479) (lf 7453313345080875483148) (lf 8121147479) (lf 8121147479))) (node (node (lf 1335331) (lf 125353654517832) (lf 1335331) (lf 1335331)) (node (lf 1432179319744348190) (lf 8265105214304626065460) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15101305051) (lf 1117021358502314090) (lf 15101305051) (lf 15101305051)) (node (lf 3326223) (lf 6494019607249497178132) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277089) (lf 7453376399873705295892) (lf 77978150488493595035746308)) (node (lf 55528357404677) (lf 963886877818667092) (lf 55528357404677) (lf 55528357404677)) (node (lf 104466222612656) (lf 8634112153373526245428) (lf 104466222612656) (lf 104466222612656)) (node (lf 1794255) (lf 630578716770140168) (lf 1794255) (lf 1794255))) (node (node (lf 81000833945388945089052676) (lf 3391821) (lf 8560172038198548529174) (lf 81000833945388945089052676)) (node (lf 90068884532267569981440010) (lf 8264916049926136627228) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729259987013) (lf 981886979388538938) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805726957799) (lf 6789149491433807593480) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 10403094675) (lf 3187075) (lf 936857579513495584) (lf 10403094675)) (node (lf 11879686289) (lf 1053928082228723740) (lf 11879686289) (lf 11879686289)) (node (lf 5436465223) (lf 123152819290184) (lf 5436465223) (lf 5436465223)) (node (lf 110620845065368920025317422) (lf 6789077436038792790028) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 102814874558611) (lf 100064886849590) (lf 8560199070791429079082) (lf 102814874558611)) (node (lf 8120639541) (lf 9150638997438796218412) (lf 8120639541) (lf 8120639541)) (node (lf 121510330671253) (lf 8634085150467459645526) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130745) (lf 7305586274501646270484) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 7158066364012550996100) (lf 3309867) (lf 747680004065984534) (lf 7158066364012550996100)) (node (lf 1368103) (lf 1035945571099918422) (lf 1368103) (lf 1368103)) (node (lf 13624729795) (lf 1008906378532159542) (lf 13624729795) (lf 13624729795)) (node (lf 15504023779) (lf 6789068426640514777096) (lf 15504023779) (lf 15504023779))) (node (node (lf 253969) (lf 3408215) (lf 855768595756744730) (lf 253969)) (node (lf 97318390292645) (lf 819740898920677404) (lf 97318390292645) (lf 97318390292645)) (node (lf 50032947060803) (lf 9150548933142830039098) (lf 50032947060803) (lf 50032947060803)) (node (lf 9076870068535266164902) (lf 7231916385199915925512) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 83418980840616371454885892) (lf 918820094950866972) (lf 7674638258362913259556) (lf 83418980840616371454885892)) (node (lf 12550824099) (lf 819749697698054188) (lf 12550824099) (lf 12550824099)) (node (lf 44535523156041) (lf 9150539935839179931724) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584161873) (lf 7453178237092054122508) (lf 7584161873) (lf 7584161873))) (node (node (lf 1279039888305586188) (lf 100064618741814) (lf 7305793459875714990136) (lf 1279039888305586188)) (node (lf 1414164371814629402) (lf 837768494254080052) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14430036119) (lf 9150593986731289870426) (lf 14430036119) (lf 14430036119)) (node (lf 925793) (lf 8781343814799604269076) (lf 925793) (lf 925793)))) (node (node (node (lf 13221601413) (lf 3359031) (lf 8781388851895389683734) (lf 13221601413)) (node (lf 12416508069) (lf 1026943869403299936) (lf 12416508069) (lf 12416508069)) (node (lf 125907840311491) (lf 954863184077553718) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603338648727339044) (lf 7231799291609604079624) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1433735) (lf 3424613) (lf 8560054946807259938842) (lf 1433735)) (node (lf 8707709976289488437388) (lf 963856087936204828) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8634058124478226456714) (lf 954875276826345544) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16712016103) (lf 7674728314962298044424) (lf 16712016103) (lf 16712016103))) (node (node (lf 5838659603) (lf 954857688331354156) (lf 6789194543922755797030) (lf 5838659603)) (node (lf 9002857884217955877012) (lf 7822338316140471222316) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008921229322190992) (lf 9150639015030982262860) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023635) (lf 7231871351402665394188) (lf 2023635) (lf 2023635))) (node (node (lf 4228112411) (lf 1116994971229945914) (lf 8560199085085080240196) (lf 4228112411)) (node (lf 12685107357) (lf 8486421107193269551156) (lf 12685107357) (lf 12685107357)) (node (lf 16644833492) (lf 1053965465624068192) (lf 16644833492) (lf 16644833492)) (node (lf 3326217) (lf 7305649324896429572116) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740205138888510980100) (lf 3547567) (lf 7305703369191469744150) (lf 9740205138888510980100)) (node (lf 15637881009) (lf 126453166243942) (lf 15637881009) (lf 15637881009)) (node (lf 56630151028807) (lf 8634085132875273601078) (lf 56630151028807) (lf 56630151028807)) (node (lf 9003074083391570215076) (lf 828737101985218568) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5436219409) (lf 3285391) (lf 936842186350477344) (lf 5436219409)) (node (lf 11745452199) (lf 8043744272225569259548) (lf 11745452199) (lf 11745452199)) (node (lf 112713566560397) (lf 1117009263874179144) (lf 112713566560397) (lf 112713566560397)) (node (lf 1071986469458690250) (lf 6124985642184786214924) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 3825475607) (lf 981883683873701940) (lf 8560226090190170095654) (lf 3825475607)) (node (lf 101717107859607) (lf 8486484153190006341676) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134419) (lf 1008922872280514644) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 7305793435686459179020) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422871587) (lf 128651921014856) (lf 3422871587) (lf 3422871587)) (node (lf 12819325087) (lf 963869283820683316) (lf 12819325087) (lf 12819325087)) (node (lf 15101305045) (lf 1103492968507588616) (lf 15101305045) (lf 15101305045)) (node (lf 3277079) (lf 6789194534027151147028) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 7674755343157132083220) (lf 1335429)) (node (lf 15369281699) (lf 1026937272601968724) (lf 15369281699) (lf 15369281699)) (node (lf 12617973936) (lf 9150639001836842729524) (lf 12617973936) (lf 12617973936)) (node (lf 1008926177661403294) (lf 6493884492663606050824) (lf 1008926177661403294) (lf 1008926177661403294))) (node (node (lf 95117487743109) (lf 3178833) (lf 8560181045397803286550) (lf 95117487743109)) (node (lf 8633913991695816810634) (lf 9150359765465805717532) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 57729259986953) (lf 1053944574500208698) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608413863) (lf 7453232278088559411208) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 12013723795) (lf 85770966892555) (lf 1071967769371164704) (lf 12013723795)) (node (lf 3959857203) (lf 7822230229749414133804) (lf 3959857203) (lf 3959857203)) (node (lf 7449731143) (lf 125351842578504) (lf 7449731143) (lf 7449731143)) (node (lf 131407411994831) (lf 7674521151578461880332) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 6862900449933387776138) (lf 954863185889493046) (lf 8560118009296671146032) (lf 6862900449933387776138)) (node (lf 136901614297269) (lf 7896026217641687826484) (lf 136901614297269) (lf 136901614297269)) (node (lf 65426780905495) (lf 8634103164865969160278) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007261) (lf 8781325800401094754324) (lf 2007261) (lf 2007261)))) (node (node (node (lf 4630585349) (lf 3522861) (lf 891795194289324054) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 117656804786262) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15235375299) (lf 100063074910262) (lf 15235375299) (lf 15235375299)) (node (lf 15772475619) (lf 7453151213295266594824) (lf 15772475619) (lf 15772475619))) (node (node (lf 385055) (lf 3359067) (lf 1044919782924877850) (lf 385055)) (node (lf 103915460059277) (lf 8486322014807327686684) (lf 103915460059277) (lf 103915460059277)) (node (lf 99740291233317385788735498) (lf 8486511182484352008250) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500755045) (lf 7231952413996934955016) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 99516339626117) (lf 1008892087766876188) (lf 7674674287159932289060) (lf 99516339626117)) (node (lf 31339638464533) (lf 837764096207568940) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395977) (lf 8265123241897275113548) (lf 53331750395977) (lf 53331750395977)) (node (lf 974947) (lf 765688905285763084) (lf 974947) (lf 974947))) (node (node (lf 121506572181645) (lf 102263641669690) (lf 8781532985775163473976) (lf 121506572181645)) (node (lf 103916399583387) (lf 963869282075738164) (lf 103916399583387) (lf 103916399583387)) (node (lf 16577650887) (lf 1035947768579670106) (lf 16577650887) (lf 16577650887)) (node (lf 3227907) (lf 828743699054985236) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3277113) (lf 7231871356900223533078) (lf 1105927)) (node (lf 11879637129) (lf 123154362925152) (lf 11879637129) (lf 11879637129)) (node (lf 125907840311429) (lf 8412679167994082541622) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307766132963) (lf 8559964864919107715080) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 1695919) (lf 3408231) (lf 7674674281662374150170) (lf 1695919)) (node (lf 4228259887) (lf 1035913683047874588) (lf 4228259887) (lf 4228259887)) (node (lf 44535388921925) (lf 1026932871938015304) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076604459) (lf 7674737322161552801800) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 84023517546408279781031942) (lf 1008900883591462956) (lf 7305739406784581795878) (lf 84023517546408279781031942)) (node (lf 34638441930791) (lf 9150503889449974857772) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728595) (lf 8486466160781729382484) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 8560054939110678544396) (lf 1728691) (lf 1728691))) (node (node (lf 1302683) (lf 116557292929096) (lf 7674755370644922777670) (lf 1302683)) (node (lf 12685058221) (lf 8043735278220454035508) (lf 12685058221) (lf 12685058221)) (node (lf 190221619183642) (lf 1035953266137808996) (lf 190221619183642) (lf 190221619183642)) (node (lf 3260685) (lf 8781388850795878055956) (lf 3260685) (lf 3260685)))) (node (node (node (lf 106507) (lf 3227975) (lf 8781442895090918227990) (lf 106507)) (node (lf 1044936280432230564) (lf 128650377510923) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 98531217785703672605851654) (lf 8634103147273783115830) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029942616103) (lf 936823494652723208) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 11879456905) (lf 3359091) (lf 882806686598234144) (lf 11879456905)) (node (lf 16040452263) (lf 9150548916650155622428) (lf 16040452263) (lf 16040452263)) (node (lf 121510062301325) (lf 1035945568885194824) (lf 121510062301325) (lf 121510062301325)) (node (lf 1071985919098699946) (lf 7010429357724455305228) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 3825377289) (lf 1026919680415924276) (lf 7305739408983605051434) (lf 3825377289)) (node (lf 135802505322663) (lf 8486511174787770613804) (lf 135802505322663) (lf 135802505322663)) (node (lf 1744981) (lf 1026937270790029396) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 8560181039900245147660) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013838499) (lf 136348770959432) (lf 12013838499) (lf 12013838499)) (node (lf 1564855) (lf 8486484157588052852788) (lf 1564855) (lf 1564855)) (node (lf 14832803997) (lf 1103466581033435156) (lf 14832803997) (lf 14832803997)) (node (lf 3490073) (lf 8560081965106489327636) (lf 3490073) (lf 3490073)))))))
set_option maxRecDepth 524288 in
private def p40183 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41c49aac08103ae0ec40fa82971062246443683eca6a34d44735903302ea42ea9a9c831123221b41f8449380de124a9a8c2e900ca02049a883b103ea4bbe14b92ef10654d4683892fd1d5d4d3e0c88807900e0a5a97ec17521e9201e97e880690e7232c439486f85d201944375303a60620aa437c1d707624a7c1f88827121221ba9a6d34d20c60d848b0534d86ce0d7c842489390ea224a400c917100108fe48489191042209c421821b047e4d2e35e8308a5f3005c97c882aa5c74b8c14b51fb811647ea9a4c05124154a6e061873525354d1e15680e925394d16032823e8fd71fac06153438206148c070534182061494070533fa592026299ec31101c14cee39a854a90ff01bc43f533981061fd299bd2af0f9d1f1603080850f8a4c8a99ac68d1202237a98ac42926294ae695c80c2a6670b8c94f532d90fa223e48c888ea46b022c17780e089af023426b487f8b6e059a43dc0fb01c11fa691a887a8fcb030c3f287e9122e24243e7887f265a11f226dc08d09b54cc603682f101c14cae0eb808126554cbe030932d800e01da995c10f26530d9c3fa532781de146c98953238a2a01842149322a64b0184991c49d08fd4c863e9931f92124c76422830ca637227c2a547ef8fde030a98cc0c30fca245c3e78076a62f16542eb53158dbe12fa989c49f0f8301843e053118fca030a94dd29b06194a8e951823ea61f4c3c0614901923624043a552b9a572090a987c7eb10e323dc43852ab802e030c95587bca61b232c41b530b822a4c2603581e30b66059a982c1d701024c12983c11525c9220e43a8882a60b0fac0c688732607232c4045301a51a4baa964d2c901851f9e3f380c2a55b0ec406192ad03190a461d88290a5ff020c14848639236218a97ec8f710694bee41b88cb0fc12bc604380fb05864b52558caf117ce04bc5584af1825a04cc57852f991961f0a94cd29903d9230648d88c0921f244448752f78fda030a455c91b11554bd618f8342a5e70c7c1db482f905e48d418352d1a5a24a7a978c3a1082d4bbe4848827253d4bb612a8384a5d70c7c1a052e98a4e0382973c33f04314ade07c92b6a5b3062c96c52e580d607841ba8164a5b30c7c96c52e381864aac41852e1922e20ba96fc1f50d12091296ec909104d4b6e48487d28feb018c06187f502bd4b661a08207076d218648e8860a5af20c495e83088fb724643ed52a78e964a9c46952d580aa02b2969c08300ca07d496092d185262094967c91910614ae695c8826a59b019496052cb839e06b4061809725931f9448b87d8a56f021c02580ac8f8f012c02681c88f8b220c06187c70fdd1eee411882b0f761f143e78881256d4b1e3f480c28f83030c3f287e90f761f043e7887f256f4adc03b52c5921221fa961c82b11962202960c1f5047d0c2e18580c2a57f025418387db257b246442152bb811a148407047f58fea4ae648487e886171fb418588478f8a211a95bc00708fd4ad647b8806a5674abc40852b1922e208a401c91910054abe48b887aa55b200c955c9190fcd4a6606192991021068e04481a2a55304540b247f78fee23dc41452a7923a23fa950c08b254148a60469228a54b1f1441548eb923623aa951c82b01861f143f652a185f20a7a0d3c089034d4a7e0fa823c834f04740d3529d860e030c94dc8412533245c3f2529784da107a94ac22d24714a1604481a6840f4a144304205840a081c3b0529387ba4952948c0a50a214a3e0c581b2a51b2434426c91b10994a263b49288a5171dcc23c85a0a5130ca41aa528783fe00da42bc91d10ad4a1648e884aa507158c2c2528182b60db2481c9030e9549fe40688ad922222b245fc7790f611f262ef88c10f921ffe45b85a28f971f2c3ff47cd8f9a22fc2ee527d8bbe0edc93dc8c7119e21a293cc8a924ef247445f527587561062939c5fb038d49c62ef926f8e96230c4888902a4db22a445ac91d116949ae1e483cb066e0a72934c34324cf214c3e588b10b0949961d5841ea4c749643b052618686497e406884f9222213a92ec7770b45496e2b285dea4b300c40198648a4ab180492a525784160bec14e5255814a071a929c77724a3056c2d151ff8e9e47fa927c3dd0f51493617c829aa4970bdc14e52498bfa1c1c22d85068abb1c0c2f984cb0a0d15562aa80cd0ab9491e2b08582a48b00740198464a4870f241e6808b03fa0be414e42bb83fa0aec14d524187f20f2291fc5c10b76049a91ec34d0232051a90ac437242948ee0468529086e136a91cc769074a0f641a95237904648d648b8840a4670f541e652318a5e078c2e0861ea45f0f6c3d4522d87a60cac1a9420181a6036401b41ff83fe08043b0522b80de14a424552298a56136a913c7990bad489629980e0a447046c2be52218bf2143290fc06900f5487608a8148a43717e428852198a4a156a90bc7790f021b6a90ac08d0a52134a313c6270f51482604684312411484e291921180de10bc246520f8a46156a906c0690a461232905c069020201ea904c4ef0a42134a903c523091548161198223006d480e300920187c61ea28ffc3dd23fb18043d451fb85f60a7a8fcc203053547de25c86e491ab246c46a51f58bf21ea28f9c4b90bc547c609281a0a3df15bc2b88036a3db080c17b8252a3d715942ee51e98a7e47928f3c5410a8a35228f2c4790951) (ReplayFast.packedGroup 6 0x43cc1f5817b10da3f9c9678053022a0a5c14a81ef002207cc1528037260a449c0d492d5016a03f495c8351257f06048b0482f85b620ba95cc02126a14a8e03f92be923b01fc9a3491b80fe4cfa48cc0652545245e03292b89223039c9654909809a487a483c085264d1f1628d87c48f77019c3dd480785ca201a148c0830521241616f830c9207021498a48ff85d24caa47ec06725bd23ee037934291f3145c99248f385c64b4a03bc06100ed0636040818c847b019411e409980fe0262149c0830525063e040818e832302040c8447f80ce11fa04ac07f012912f604284bc88fb019c23e448380ce120a240c067090109060328240848b0194122424380ca090a0afc06302bd12ee04284ba812f01fc04b409b80fe026a14bc083052d12fe04284be852b020c14a48ef9222240a470c91111c122e648888b890b7244442d47fd92221ff246bc91111ad225e48d88968f7f24243df4821921220823f8c9090fe1233e48b93108f73245c3dc488d922e23ca43bc917111921ae43b886a90ab21dc42a483f90ee20fa463c8cf118d22f646788bc9163233c458489d919e2272445c8cf1115203e467880e91d323f447748e391fa238a44dc8fd1135222647e888891b323f446c47c3923a1f0a465c91d11d121d643a88fa914f21d4453487990ea21e231ac8cb0c6923de46588f891cf232c473485f91ee217a40bc8f7102d1ef648c87bc903f246440f474b920e1d2a468c9050e951f0e47f874a8c6b234431a40178f86005a3dfc7bf002d1ef63de80168f731ee400b52a98762075c17283eaa4af0194999524d8116495a925c08b249548f6045924ca45b016491e42bb81160aea903c06f240d483e080920e89a7023426940b5810e02d2058c087016119ce3b2867286af1da41ab44d5811a135226cc08d09b1094e03682528547022c151429b81160a6a14ec08b05390a7e045829ea3f3022c8fc42a181160a82246c06f09190596035816482d701ac0b5416d80d605b2057c087015d02b604380ac8167021c059416980d605a20b3c06b02cd19c63b286708cf31d9433c46758eca19d233bc7650ced16663b3859886ab1da41aa43598ed20d621a9c76906a51e6e3b1879aa3e302248f841a1811206820cfc089033d069604481a4891f01bc247449180de1242245c06f091548ae3b4922ca3db10dc915514380da47b2871c5010f511fb616487a881870c04974407b818601ec8b491a121c6462416e808103ea442c07987ed22863dd23f6d10b0fda3b340bd92d12019450e154882e906f01ac954407b818601ec86d915922f602040eb83b105d207d414b88371196202487c914325a23fea8a1c081021606ac0c6407b80f6030c8a18eaf21ea05ec9688ff2a5df191401b52d1822a209e0358826a53f1c0c3d451b190a220f647e883ca28701ec061806b23624a7c73590bb02f6450c7d8529f85be4d528d8c06b1d3e43cc0bd8fe722870454413c1e302c9208e31c86fc83871c1c3d4407b818601ec86d915922f602041d8806505d207d414b88331212209c3f68f6521f2039c0d691b1055644d4137929f06be466a03dc0c305be208c8a190d5010243d407987ed1eba06b4968807b083907060e187a703814b4601c804f225a0ab495f407b80d64b4408a8165019201ea968cf5d1fe6010487a90d5035a03cc04092bf055a4656137912c90631c2c167423f80ca20cc11f8830a2870b7c04181f50fda450c79b90bb05520a4c4188919108620aa8a1c1f501060b7c1d88297232a20cc484882700ca0b7c8a1929f05520d7c7b752c1820e045440392bda57a06b40d58f04a57b3d1c0d78fc6a32b07d48ca82a9054e3d361378f4ca32b0b7c04183b1052e20c448c884310662424410882b1e8e03a48d881af232a01347e351b181060ec414b883711961f844038003012920ae16f882aa32b06a47a381af1f8e04540a3833d06a243b40218218a28720c448c884310662424413806505be4a7c1af9103105703cc18348078106075c1d888070319208e16f9155219a020c0eb83b121e603cc3f68f59055206b414a883711961f8440492ee8fdb01ac07c804b00f514e695e883081874c7c06191692342438c8c4908f05ba02040fa910b01e64d6c7ba82a9035a0a4c41b88cb0fc20254021914304de05dc8d840c38186436c8ac917b20f211ee04081d707620ba40fa836726a60a5a061c2df26b64d8496090d520e23d7404081d7021e0d9c061912d21ea05dc1379180818703a4032806903e20ab4021823d1056208c46589170fda1f0c3f087f91082030c00b809902be0c24210847b0a72166c8c8920723294b0616f808303ea4b448198f1d07620a5c419883112122464410882710864b049a652ef812a000c0c652c1855203a40fa806504de414402192c10612086c35e827b21494b461b381f50106019416f92ef1e6e0aa496852ef86ce07d4041806505be0ec4977536185be455486690631eb2020c0eb83b1021e0aa414a8837119620240c681ad21e54d7e3858506a69b019416f934d253d4d76025921ea6b7012c03480f900f54c7e98f8ecd26b3423c0ba910aa6a300d401982352492053a417c82f05254d3e040934ea63f4d4474f935720c51f4e3e9873b263d4b560418087052e0a540f982a525aa449a987d30f07e14d5e0ba90f2a6a30ba49a883672066)) (q (ReplayFast.packedGroup 6 0x3e0a774c0f3035a381615491a0913f42ec16890f48a7711a4383922089ff433495f9154800f01ec9ad80071d7643e4164c17b02ea3fec9839078800f4d6c03d80071d5e0b247f9930725fa41c20dec1bd0f510b260bd90f4837f03f40df84ff015d001e9ad807b1dce3ba400380fd1dce03cc29a889f00f60b2429d8053260e05d470290a50f32423c0fa82db052623cc419867b10421b6c325827120a200f410d4e05a60e014c07e85351c0a423e15280ad016206f40df93329c0b07d416d829311e64b5c419867b0d021b1496d909b00ee484c01f90928a7705ec0ba93771f31001e9ad807b1dce3ba40038ee7113e01ec29d82c88fcb16bc245453b839e038c0fa80650fca014c98381751c0a428c29d9051232a0a9484781bd037e4c6c849803f21c6038c16d84a70e764c869908076a6370d442ca814d006208d433787a8a32b07d496b873b21c709c4852508f86a24c9a80bc03508cd1f960e780e30192019416d8083211e05ec0ba8f9906ea05ac2db859b202e145c24e87e4a14f1c1c283508f82f6407a003d35b00f63b9c0038ee99cd605ec7d8930702ea40ca003cee7113e01ec1648007003a014c972817b02ea3e62003c1cf01e607d40328ee9000e4c1c0ba90a30a7609c4828453b85b6020c153803d05264b5c41992cf25b61f9c29d8076800f073c079806505b6020c043817b02ea407c7cc806b06ea07840b593510b3616dc46787ef202e1f3c441849d00ee001c23e4ee99dd24c1c84781752149423e98381cf01e607d403282db0106021c0ba90a3094e1cec96b82a50162137441785130a2e146484d932b214d40863b187a89dd33ba40bd90209dd3073c07981f505b6020c043817b02ea3e64035837503c205ac9a885b712321a0480b4ee785a242ea44fd2bf219920be467931a8fa721ac3a54713806208d2164c2d1257e01ec16480f901fa3b9407981cf00ca0b6c041882f25ee211c18687350fa50b2603d92bf05a24d349b48df700a603cc0e781f500ca0b6c041889f1dca0b2497b930d05260a9405680b1037a06fc87142c9913e3b946fb80531dce3a3c16481bd037e4dbc2898df703ea23cc96b867b0e263ba41808729211e1ea438180b09dcf07d415388f325ae1c4c3e9489f9bee014c04381f500ca0b6c041936b25ee233c986889f05260a9415380ad01623a3c0de81bf09ba1ea48ca8ed504e23b9c39d84a10a954dbe15290e301614dae28985170a323b74774932b83ca01bc995536980a6487a9a8c513203e146481181e526554d369a680c901f238fc0b78e5b06ea4dca9a6c1f505b64d340fa82db10664b7411e835b26ba38fc0b793751cb54d3614982a7054a4d74747805526994d1e37e86390c8e08d2417c5190fa71ebc77442d1a57e07d4041882f01de0b4441780ef257e01ec9bc8fc7268e440c3e980fd22364c1c82081d500ca0b6c0419351054e43b49b592f7108e4dbc186535183ea4b5c39a9368a68f4de47e38179261641023e9c07b257e20bc9bc8fc700a6382407782db26a206f40df9347054a0a9c05890ed0f524654280910f223600fc13884a300ee1f4c88e537b908e0c329a8c05301de07d4041935101594de60b8817f2082440c9bbc37526eb07849b9c5b302d54dc62119114a6df09c439d911c85930d4402a9327015e054416582c926db17f43d4534da69a02b29b5c51926d31ebc88f536783fe08d29b2d2db00ed48462989210a6c71f0c425482fa57e07d404193631e8e0aa4074882e9f0709ec7c15363a6b639f29b0c73506194d5e28080b0a6ab038c90f42d19e8e0aa441742cd85a21e941665351854a20ba96bc2db25ae0a4a9a6c0b10c020f740e2534783ea4d0e041882ea67f00c408f835504694cce70290e321454cae18080e0a64b22f446852bfa1e601ec9928e9f257e05ec7f3930702ea418a993c05302a2051c05680b5006203f49248234a64b43cc079935b1eb206b4951c2a905b6020c9518005105d4c7e38282d2a597010c0f991a1812a4bec149519981060a9c0f9882e886b10d42198760a32b0154165850501611fb616587eca32314143d4518990ae212a847c2cb0f5124160f9833f0526086414ac821106501ee03d835b052a24148d04f75835e4ae2482d08f052a01ec1ad8f75231243d48ca8383230224140c08eae920b3d7487a90d5035a4c148969191035a03a416e81d7048620a49588817108207b43db8904a32319ec13991970cfe1a048cc91910a624b2a8cacf5d21ea43540d69305225a4654757817502f641c47f9811500b20d440a3814d262b17fc988c3dd038d46567ae90f521aa06b48ca930585ba4b7e0748043055a4a8a96ac0e92562210416e82ad060d45a6027921e9eeb0a540fa82dd211e01ec1ad8f751e6e0aa4149883325ba495a7bac1f505ba45a414b829307620aa47ba508f852a01ec1ad91a126b6423c969ceaf21ea05ec7f9817525a34c2c83852cb8b6e1242847c29526b601ec9658ecd221605d40bd908f26164032965c1f505ba0d6c92b882510524b3c4388297076242ec0e983eea573042c40351a1a342436c8bd82e5076207d414b916990660e2e96e823c87070e0c3ac838a90db4b0c23f429580f60d6c866916922aa45641d882e503ae21b47ac82a926a60a52436d0cd22d2075c8aa82e5076201ec1ad808726b63a7c9ab906300d6) (q (ReplayFast.packedGroup 6 0x18e4339508585320f1a4e8c89b1189260e1e883d913a2260c831c31f077541063db8a74a06707f414e5023874a0d6253dc313082d26c63d683c8877b0ef43bc85e58f6629ea1dec081010a020c3d886090c1a0f941ff83f9149a28e44d889d10aca0c841de927b0bc9403631886e69fcf0eac3cd4fd98ac6178a7e3c06511024b1495292c7001a4d127bac60125260f740708087038d3d663d287a70a0d3d1e2f985ec9e6f10bc2454e6b80ae02ba704c4d709b610c490d4df78852127c41ac47f10674cdc03b48238c7e1bda403c5fb03950de602580ae85a30bd42938728858b0224307860901c200940d0429583b604740cf423f8e16143a0dfc5e923e106f63c187b081cb076c0b240c3885e170416440738e02208a003c00700e64b4c07f90f504ea46040be917a81774be49a24073800e3d6441a80e3017608fc03a80ed01e201cc07290bb22363d1c04381bd244a440c0bc90a52082442c08a82f3018644d40f0911f0a4605940b3911506b6166c34482d124ad06f617181f500ca0b1402981bf25963824171827704d2447487681bd015a02bc15284fd052a194c88742c5a17644f47e382c50826442a162c10b1c12020c1d88807052e06a4096883315e220843df90ed04320a94056801d00ae0de49b8910e847f20d4071823f1cd642ec073935d1e6d08fe41a8f59000e3dd411f82c51bee39f47f38ec301ce05dc7118e5b010e01ac7c14df7a57e20d2162c0e304ea39f40738e2300a64b2c0df82751bee06f496582c5015908fe17181f520c609ac13a80e3243e012c95c90f301ce08fa7bac8351eb2001c7ba91271cfa03d47724f75a586038c0fa935d20c520d67ec8835217605ec0ba8fb1261640ca1bcc5b702d20de49034835800e3d6441a8fd890f7191c977483590f64c2c41a8f75030205d420990849eeb41040bc8413220520d641a887a8d431a843538760906b4c2c9ac90c305c620d243dd13d00d6489443d8f7525ca00ac7c14f75a27a0b8c0fa806503c6430c80692e30a260ec489e8629261216cc30f81070bb24d3a43dc06503ea0b8c9128413227a430c80692e303c6144c89e806b10f605ec7ba911b1e8e146404380fb223e0bd4070487b8a2644f4035901f0a32408c98482f5005621ec9605225a44a05fc0bd9102a44b3f1c0c09006a01b40340bd910aa27b44f4820817b1f3144f60b881751f8d438e32487609fb33d640fa80071fb239ac73e906321c63b0c0bb930b1cb5438e73590e305c6073c41ac1f507620a5c41a88712279484e2ff87a8a27b0b8c1f642c5858a1ea2871c4131d99418e73e8e3f242605f483192a29fb3001c07f8f5912123f62852c2e303ea42923f0c1ad0fc13f667ec90bb1f6205f48714fd984d603fc171827526ba4af487987e11fb243b40be913ca1e73c147b7817d1e8d418e2098ec29fcf0b8c9124f599eb23a7c879817b02ea3f9c985906286f30dc41bc92ad887610e43b04f6581060b949564f59800e03fc7b290f301ce4d747ac4f65800e03fc4848f64a5cf0f841a952e381060b941d892e2a24f03fc4844f65800e09ac8938fe7008e43340f98f651eb20aac0d780950fba09d441092e722c14c1e3e983b4a5fb148c24652d7829a4b462ff81c6a5970b1c9ab423f9e8e440c11f90eca5874b0c07380f51f014b0e7a380eb22354afe0269354a5733f1c0738f04a5473b3495c8e3ea44b07d476690a51d85484e71f81ab1cf946c62b185dca34314c4246519b86520d4a8cad1b1055d45ee4848ff2a2b300ac0b251558f6e2a2289ac06b03c20382896c4150f5143e638186fca1bb0d8c86e50e384ea437286dc6390ce1435600d921ea187075c0e7910aa14b0ec40eb835f26a60a5a437c35f10dd423e317865aa0f317640c850518762075c0c64ffb87ee03827c1c2f303ca4d0227fc1e509fd3d960258ee981fe487a14ac1f305260a5410d4ee78292054408c83529d1f18fc37e4905884611f211fc0411209001e003823f233643e40be81771ff64c2c83c40c383c201ac06149058556241211fc007047e3a3a75dc43508d13a3e8c090f502fa05dc9688ff29c0b007490f44ff86024892168d2c3090108fe27f81f5047e0aa40749342847f001c11f8f3721ba3b9c0c0935b1cd508fe00382d1047e3dbc0bb817d1e3a4c2c782423f85a2001c9ad823f02f606040ba90072616421244fc42f10bf16bc164c52f091508fe761817702fa396c9858e3e80f7217c414400780f6001c11f917b21f2227c1648eba913f3d948ac82e321b643e40d680e70fc209bc89a47e185564b2a11fc00700f613fc16e889f0fc2435479b81f51c0a3ec49839033047e05d4735423f81e643540fa82dd1e6e0aa4149826f2186010c11f827b21cd381607981b1008238123f0c7e11d1e05ec0ba8ff3260e41c2757c31f07693a3e16e81f51d1e00ec7744e8f82f63c1498381751e391f860798e8f1eba3abc0d6826f0fc2010c8964f4d89ca025a3f0c2dd04f609bc8cb912d03e20ab404a87dd0fc2208496e884704364d2c9a24e8f9f063a3c7a690509d1f3e0c01c81f501e60b740b78f4d1c4638fc15481ad259601141498e8f1daa4c341a885950fc2053404d803309ba11927a6cf4d035a03cc9514f4d9e9a03cc8cc50519c46396c02093071c7d3e0e0fa80f305ba3ba47118f4d03ea0b741538293047e) (ReplayFast.packedGroup 6 0x255c9ee93b29e874e444b0c3e712ba0e944a5808912563d0c096818b1f12056c4ad87b50b8a25829eec08d0112157c2b185ed12b94f6e234850ea74b158c4ad87b527494e469399390a76b0c4c9ed53699e7e4da41d893b4a7b70f6c1c7808701160b4c16687050e1208343d98a6b150218c41d2898d25d6214446c865727b31b344fd53d78cae4f5646c8850a7a70eac7d68090a7a308a416653cf863a04b41a153c7863a0d0a7a1c02b00360e940a34573875602442b98f43132549ce1ee8087011249ca7a1c771071e0e944b6831d1e4a24c409683431096214c45a88b10f6a273c7a189c507ce27342e289c9274f056c2b285a29e8716148bd8563139218144e64573874a15cc792c3dd124d15ce1d58091278600ac00d83a5028e456404380891e7e15cc7924a5d842a3c9a2b9c3ab01220e9452e802b0036051c79f828d010e0ec40c58f430826103c2b993a712f115ce04680890ae617b41f393c7147a157c51293bd13694e9e0c5802b0036051c79f828d054a0234043808b005a4e9c039812d046a292c10a90b39f7206b477a4a5d8056006c0a38f3f051a4564046808701161e8c85983b114ba3d0c9e5c7af0df542ce015801b028e3cfc04380891e4b4f2c8598f0d02de3c929e6c4b3096e4aaa859c2a9055606c4859826921594f2e04380891de20aa41558fa904d23e8a9dac08701124ed49b453c9836240a252ed3a70bde29729e3c08d011602242f6875b0dfe4f163d7841aa16321349754fbb8c62195a79fc08b21623cfc0d681af1f753cfe858808701163be40d58f3ea7871ecc4a353c18f6629aa9d3d3a712894ee6318828d0dc54ec625c85dc948b0c8452243e7811a02242f883e6948b1ddc0ad8a4506d94a067c48eef035a3e2a522cf8f07623e22516c777250102461c789d9137a02449dc8949031629549e085f1145a4ec419081350686214c458917b0c2629129e0c9d901224ee44a4818b14aa26f404680890ae617b4522855f0ada4ef451653bf90a622c48bd53bd8eee056c09785a3277749b42c253b9810e02241ee81c70bf629929dbc563276704cc93453af86864b5e42a88b2924f021c015801b0112249a048c0870056006c044809112920f741d28927a5ae07021f4c3e508350f9e2b685ec812302441f381a9010e00ac00d808b01120e940a38991025a3bc47d182ab1f4d0f9e0d480870056006c045808904d20e940a38991025a3bc47d482a91f4d02464de832112d64ecc1f383e9012112d62b291f2812325ac043808b275e25ac1ed81a9124e0234043807d0056006c045808904d20894169814713221c14385812d150a284c7788fb11f52024425a929ca76b42bc1b38f89205206c478653b3871e021c04583b710ca213c18982cd041a4bac9d8c3a5132145660679158a75f0c4c16646938d261d82857c087011242bc7d281b11e514eb614683bb0dc64556474886694cb455453253ab91b219529d4c28d0316435a858c0870116022479590b103623e9a6fbc51b1bed4e9e0c58a4ea74b2574302896094bb1ed452e53918f6a25829b4c08701123cc67a18f30a16f1ed43d98a608c6b18d400b4fc1888e4da27a1d3911f8206bc7a14f319e6242da9d1c087011242d479781b11f554e863b49040a73f1ecc4c6539d8ab614322b9c08d011215cc2f6539b8f6a25f29ccc77106420e4c1a19397a3120db29cac1b103563ce29c9c7a7083d3eb63d989d49e633eb40d88f30a72306ac0d68efea71f015c058538d8e7e1d142d0538b8412082c3b05135a26a0f8c057532d8a3610a4241932d097d1ee603281f10f714e2628e84290d12120a9c3c0e901e6385a9c2c053270703ec15c80b0a70317e427a87a8a6ff14c4248537d85de0adc9bcc1fd05354dde36686c91a494dc636186c70d7e347a9b7c6310cb54dae27084df1e014da625c91d4a6bb18bc3198c7ea6b31bfc38184d2a143427c850867f20c1120628b849d106612029abc2dd05c23fb297dc2a925f54bfe02c814ca5f7025497d92fea6ab1aac12953538e5a34929a8d2b50fbe025a9a7c2711dd54d3604582f901c14d2e38186f8a687184c942533782464a12999c7bd0fa14cae02e8036a6371e243b052f9862e0f6c38580a705a514e616d83070a724bfa149c2db03e60a9c14952ef8a3e19f423f52e583b604740b652d38b5e4b2e2978490a27b14a489e52c386520f841aa52c1878648f295fc5c508c94ae616392a381f602c2919c3f306620f1a912c6010156072a8c0c62f0cad45ee2b0858482a3045c0cf414b82a200740a542bb85f60aea89ec437091911b632a88d711d9118e231802108d944d607e80b0a23f1d54339511d90aa0d0288dc32b0799445645588d50caa443e3a28582a21715b42cc50f588b61662879c78b070d43b61ec822d06b141061ec87a894eb0f641aa4a7188b619da52dc2992465288e4568864941b18e437b49f38c7a00da4c1c1410b31179631e863b006d0ef62f28a7520820ef452d45e594ea288c46288e91136021403f870f21da29c42f289f31419179653a8a23119221ac8208a5b0bf21c0c04080830bca260c3d445e58ec61792876c08501061b92861c3d50f512936158883d10cd288e8208a5b1446182452649f389d215044f94a39826a06d2511d04114b602040428fd90bc6288c2b285c5147142ee14c86f8a14b)))) (q (q (ReplayFast.packedGroup 6 0x1ec46c8870f0e4e1c740708dab0dc21b8c25c82891a764be45b8828d196a293e1e89232948f212c42a87c3122a19343c94a3d947a04b40998aee947b2ab40978be2945f01ac0b3802b01c128961e887a8943b15ac3c58760868b11342c588af1166236442a865b0e8e0d1250cc44d142f18c432a4a098e821d0c9344a0588921b3432a49cf8f4a106a4e4c44d222927163d287a3136b071c0e2805301610aee31c807305761bda4cdc4cb0a1d264e2738965913a236a236c63108da1b824aec32f027a0d5a4adc3e30e1602ac16949578bf2154c05292550f4a14324a2c05701692506046808b1d1d24fe0948358927718c432b8939a23a237249ac08701161c2411882d48c57021c0458313044a0b32003c0070c5624c67d689d8925f46147b982a9233d18ae003862b139e1edc4ea492b915222d42d1462b93264564043802b0036022493985c9126227242e589c5029218aa003d159125e24fc939895d0b92001c4ad892b010e00ac00d80890b9605244ab862b825e056c9404007812217249399159000e24ec3158945051a0314015801b0116172c0a4921f02b63e3c836817f1c9d18ae2e4893b018a0234017802b0036022c03989410b9624e40a48935243e11a40ad844d1f2a395c0bf9080800f02444cd927322b2001c0c5802b0036172c0a490ae8a770234043802f003614ec28440078122266c2e4927322b202340458089136a259414680071412172c046808b00e64564043802f003611a450b85f90bde18ac5178a0502b64e9250bd3db22b2021c015801b029218245178a19140a024c097815b1ddd28262e4808d0112293c51e83e70bde17b4512855f277926d61f2899b24e626d24b2c5c906420ed443288ad0c1228bc2e58a1912c304bc8bd495d927e49cc4978961012245644b5894912ca25744b58a890bf249cc4a4832101a2022c016808903162824542828d21a240ac1b18361218e434c1298a1721ae1a6c13090d90e66433a50bc08b01120a3470387390e56433c9d684110c621ea43838a6e941317e44b5808d0036022c016808900e61c0c9ed8a6f0dfa1d9c31f87a913fe29f436d83d90d82264411a8215218925968ac80d1011a021c045802d0112284c0498965051a2a143048a5503163ca412989eb8c7e1c7437f4965810e022c0448f2b031625763048a54927f258449f8a6492ab0f943d8495387b20d4a49fc92f0122456406980c5010e00bc00d899b127e253482086132182155c2328953143a27ac5238a090ac6111c2c18f19115249dc2ee84e1274a45b41b191ba92a724fc4a687b7145202448208613125e24fc4a683dd0642034c06880cf004603140468087005e006c04580890382071c7ba841902521e8c232855707ca4f2c50b895d12ca254c4aa853f1f81285e3db8a170ac616144548861076a0a345404a178116279c5028a4f0a7e111c146918c940704a42c2494d87ba021c04492d0927f24fc1f385c7140524fe4a6893f0f6e251a4a6d3690122266c497915901a60314015801b129a0524857818b148e28644f381eb025e29442ad85451f91280e06980cf0c3d2536048899b22b2021c017801b0c26256c50b89e5129a280c049844708ca3c624a6c5f312993c6678c8f6d06c63d5a9d1c3d9252e0d62857c089010e3ca485793a306c64f247c453a5a74a3c7c26f8f18a74b13842719094a6d3166c820c0d3019e410430f53478b36173a860c601129941061f385ce93370344016825313363cce3bd879a936b00ac00d841926d20f640a349a588524aaa4cfd02d20520604723499b81a200b436b8252929b034c062808d010e00bc00d894d01a6031404680870e0e4e724a6c55b08d21422497c92f13521edc4dc492f92c226f40489159134a172c939892f031625340468087005e006c0458089133e41042fc899b01263cac14689b500e626b42358f32a083267c939892f03161d8c4a680c50056006c04490410292487c0978e2b02f23e224d2c609134925864b087b31371410604680870036022c04490d11e5e0a3404982ab136a266c860870320824d1a4b0c09112c24f4c9d293c307ce1d9c9ef93dd0bee42da9eed3dd0f514f7e3d983e7010e0224528818b27be0a345408703141e024c1ca8f2ea7bf022c04493dea7bb1e941ec93e30f664f7404680870036022c0448a51131a2a040c58393268e3cbc15590c0a7bb1ecc045808927b94f8e3d9808b01120a349eec98d072643440c58a50a7a725849d293d3278642dc04891590c124f743d9808b01124f6c5288a8127c3062c14693df872a43429eec7b301a603440468087005e022c0168089141e2944049818b1e563ca4146825315021c7431f93590df54f6e046808b00e6021c017801b0e064f6a9e9c961274a42dc2f785f927a64f0c14687b3141e1ecc04680870116024c7ae84b914a14f4e4b093a5216e17e42f793d29e533cbc78683631e514f4e0468087005e006c04580890f66251c5408a2914a2283c039818b012611ac5358f33889e3cca9dac8d1276722c42c153a5a4e642da9c8c8b111a13d0e300850c948b3efc7d581ad1df925863d989668ae7213497a4091a2b20e3c1d580910ae64f4c9da894d074a3d0c52285ff12c129164a583210056006c045808912ae053409983431096214c42b88b1148a4e942c24f43874a252c190838f1e86) (q (ReplayFast.packedGroup 6 0x29a644788248d6f28fc06c80c714d21adc24f855b20491ade51f80d9018e01bc70046b38d6e1d543594a69947e0364063806f14d238062ad901894d34fb451f80290032126470092d120264fbc2c893f708ce29a41388fda94d30554a0387b5074a29a2a03c70b245d4fde0368fe902aa192c22d866d1fb600f40f893f7054a086c410884504ee3ff407782dd060d4fde063801901623c1c9fb82ad04ee3ff29fbc7b512d14fbe0aa85d69c0300a400c87670eca11a470053ed947e036406393ed0ab640229f6ca3f02aa01bc2eb859527d943fe840817521fd4fb696891c1279712648dd50b98b221ea27a2d3cb217206bc7a253cb836206ac79a47438e921d0c2d053c382aa1752936c175221943d6037806b207e05c47e2508d8ad6417e2fe90f4a09b01b403780691d3a0bac1748ee30f5e3b2a51fc54502aa28fa823c6db04ee09c433d8eb71d16403e0f8919e94e710a425d4a6992d2263c10a8a6c94af085432e4a3f8f6a2a1a518c9511d81289e226856127964a2a495c06f00d2390c24d8e3c8b0f1ddc2b0892b0b0d20d600a80051069286e037806b00d2397c24d8e5893ef01bc0348e81093639ea4f4c3d727d927763178654937f1584945926d22f5254624e84a3236d24ce2f993a082ab4fec3cc925502a914f6037853d0a8f1274251900e8a7b01bc034823b9c7a125471d423980d601a49fb4155a7f61e649e1806f00d6055411c823b093a128c29e817f02f23e5c2ca90908a7b01bc0359083236e05c42ca9004847708e40aa85c727f61e649e1876301b203544f4899513c6056c36c89ed0476187c2b685f10a8e0f743d4853d126627742a189f8926725bc03593ef0e16413410a89508a7b1ea42a381430a79151e4f4806b126607ac81d453d81ae01ac0148019004e16641aa835908ce0cac1128703137e254414e89f7088b0a34836423b932a27a406c80d700d606041c886d712de27c44fc854313ba17f49d087030e5227dc388904684734fec3cc806d00d601a4a0481550b8e4fec3cc806b00d208e44ca89e302b6394c36b8a6913e108e60aa85c727f64f0c11c8545147e26dc0ad879900de01ac0348e591ca60d7c72a86d70f5e39843448a72847301bc0358069134e28c40ad8e5908f21b5c52c4155a7f61e6403580690052006482f86d9211a11a40aa89a713d2286ca038a5682ab00a400c93c30db211a43cc806b00d2017c36b8a27124226544ef89ed13e208ec11c89f90a8e14f45348e531d7e05640aa844494d301bc035806906be0d8c72a8e590f5e1a247304a278a8a01ac0348a27136e29a4a03c44d1d7e0d8c72b444588a21114955508da7864fec82f86d90f3200a400c8469211a4bee4f487b713f142660ac815525554236037849d094646dc014801925f605e4037806b212212744ca835f0dae42344f887af0d12426282fd3fb0f324f0c3b1806d00d600a401280190b9e166ca05940f282205fc0bc8f8d20be05340a48465280e47f2a08c06d0052006497d915ca81f01b4035940f20ba05d4878540f807e128c078806f00da01ac0bc906100ee145c211940d8f9e4abc23e540b80da01a403594099d2e39340bb8e72a80f00a400c866908d15016384922ea8071dfc1d1879aa8030e9c9ffc7790f354fee3bc8fe6a79304cc2c5439f8efe0e7c9e45363a6c60d0249cc93923014fde7c593f727f64ff671b81771c514fee035806902fa4fe60b78e52a7ef01ac7c580691c9238b40b98e769f7f009400c814907c205327c5cf8b030205d40bd8f929f174fdc7df81791f154fde0b8817f20754fd612287f702bd250e4c091fd12854fce72e816f1c814fc638084d4a7871de49e187991fcd4fbe00c80270e0e1c2c11a522587c648929f6c5f5033207129f5c55b1cfd4fa60ba817b1f3547f61f091fca7cf0fe49f2c3d108354f8e2fa87a8a7bf04cc91993dda5ae4bd29e9c06d00d61014198838ca79749b42c153c980da01ac1948388a7870364063855b00d601a49b490871d8a05d4882536980d601a49b48e5d02ee39fa9b4c18102f2410a9a1c06f00da4c3631b86b4a5f71b6423452d181b2031c2ad525580da01ac1ff8382a46704cc8bd519f85ba24623ddc7bb2689447609181190389436619890d787aa0f22869c5f50395433e0f890c785d64d12451d36511454316100848ca18313dc857c43109a5410608581af031d3f063c287b09f2b17a4942480987f24d0a148c3b105520a440c6800300223e52148c809256a4c343ef8291000a02527d6c3d723f93e5616d92fa9eaf0754087815e9e5315d478cc43f0ec123ce171824490eb1ebc1f68ece860b1a2404286df03ea24649a288f3105a0c1443a87169d1f118402c86769c0f0f8c0e3880715df045c9424a41a3ee255e47488c491e3232c42548c78eda1dbc3b8876b0e821cfc3da87b315de23c44638e8f0c1a319451f8a411b4e0ffc30486110c1e1ec46c887270e3a177c2ee80e11b56062425884b91a76255c57e818b1c0e32d2747ca6114be374c63c8d9907fe184c30e861b0f6236d4393871d0bbe17740708dd7031212e46a392931616062c6608e0786620f441e44aef95de298452f8dd318f236641ff86130c3a186c3d88db50e1e1c9c38e80e11bae1b8437184b90512351c97c8b83051a293c6604aef8c1a319451f8a411b4e0ffc30486110c1e) (ReplayFast.packedGroup 6 0x6432c8e9a80030d2c0c380010a2e031c035806900320b1476c8e571cf21e640e880f5208e1c1c384866b01623a2c0218e20869701ac0348187058a3b6472b8e7903a203d43cc851700d2017c1a58eab01060b8c46787d906ca411c06c80c700d200a400c87070e1219ac05884d51d16388476a82ab09c202621b2c701208d0d2e06b8069004e0d2c14e87010dda411c0428ed486971c24160904700fe3882162c5950d15061e0c387690b39061e0128019029a051c3b3924e809302f43128013069e01a401280191bf23b140c38017069e01a400980bd1d8a044c775834b0b2a3b5c21185c500d6397473f81d100da3a8406b8027058a1c2c381829d04ee09c47588ebd1d22020c0fa82a701e6012443a847512b10b1605e860905890d4677284e31c490b161a78069002602f400b8ec502263bac1a585951dae17143cc8e7f00d6397406c802909a63b94162814306ca28041a8815b0f0a26621b2c06901b200a42698ee5010a01ac72e81d100da3a84063805f0032112422584e31c4a06e495c80b11cda3af41658709021e0b740798e91149207c49e64351942228044b9815b0ede26643c993d3121a15cc4e142c581ae0354063806900320b140578e6d1c4a06b4271893686971e640fb411380d200a400c849b092e196476b4017869e004c03780690052006476f8017094219647694017802600a4012859f002e0d2c2c785a90af9005e2cf834f00d201bc7608ee10f3202f473d80f5002601b474e806b1cb20354012859b0ba616548268ed3002e0d444948a53131e056c2b289bb0f0a4f4c94289d71cd24bd418f8851109623a443088b5271a4a2c53c83650e1e14643d8811307ca07d41da436580de01a477187af0e3a3b2c54183b10dc50d463b78793121a242c42688b50b4215944bb815b25ea268c4e5878527a5005e034806f01aa413407a806b1cb207440368e9d1d82035c063805f02860d441628e8d1cd201240f88081021e0d943b787931226242c47188b50b42159c3df8017258e4a940ad8519048a4e34346436582b60e6c4dd434b869e01a40378ec11dc21e6405e8625002637d4012801906ca290c2e285b11f7e053451587a906961a2c3b08ed30cbe113453643658b3e0d3c034806f1d8202f473d80f5002601b474e806b1cb2017c35b836906ca0d9c3c98ecb121a244c426888909561834491904d0f5e1eb477185190d06240421388cd06a23a3402481f1213123364ba92f507f2271a341c06f00da18b434186b9146d1ade034806f1cf603d40358e5903a21adc765806900de01ac72c80d5004a183482687af0f5a248c4d08ee327a6146494287f5021e39a235bc06900de39ec07a806d1d3a01ac72c80d701aa009401383e50c1a26847e0878527a6271c9428e6911fe0ec428a8ead1dba1bcc151459f8c1202f21a7c0bd069e1264251862900de01ac84e8175222d0d3e009859f0179061e3d4834f030d1a2e014801908d21c1c23246598b2a11a42328707123d167e01480250032167c2ca846908ca05340a487650e0e47f22cfc06f00d6167c24e926d2121167e314909502ea44422cec34f0f5110b61f1895e817b02f4215c15514c61ecc52f4213940e150452f4013802601bc0348e3d00d63e5c0fcc1751f8907de30685d28027004c0fc92d1093a01ac0fb41f980261274035862903ef4fa47e44013802607dc2e4815483ef004c05e859b0b5216c4306806900d638a471b805f124a298c9688e411256145c24d81f9085610b497b884703ee11cc13b8e3504e238bc492805f07420e9418389a712f6083c10990988a7b19b471741f7924a07dc52c442d80d203d4716442b80d601a471481d11c5907de0348e3703f201b4718806b1c5237c402f88cd0856391418d869280274f0c034806d1c6201ac7148e3701b238b40e886291c8214f449585170936125407a8799002611e42ce859f03ee07e4089807f010a02047098e3f1c5617ac86041f980d201b471882dd04ee38d20fbc0691c6e1e640368e3103e207e40888e2f11a6242c33686590f2629b2089c1d1123104460fc81f70f85004e034806d1c6201ac714805f1246290c466842d05d20d9c96387f5258a004c088811309061a2c34287fc885b01a435b8e4488574b1c9628483002610b421587f506d21ff2466c68905d64b1c9628483002610b421587f506d20d943fec7930f86242a35bc7af1c7102f606c80c700d2188451f86b7017a156c72040bd8c421adc51f80bd00d201bc31092d11dbd061e1ee8146817b28fc35b80bd030e055406c80c700d2156c74893171dae125c9a74623892e3b5a0c3c0d9018e01a435b8a3f0ab63b1205ec6b7147e02f431188cd0ffa061a05ec6b701b2031c2ad80bc9c0318dc339491f804a00640a681490ed247f205ec069147e3b140aa93171dae108c02484971dd6247c05e82771d7902f603580691cba07440368ea103e203cc05e8874923f01a403f80811c4a39b40f581b9123d21d616e805f25ee4a9484c823c817b01b40348ea105ba01ac72e81d101aa017c01280bd0a3e11dc28d8eed268a3b9441288290f7a21c40878e6d0bd64a141d688748d6f28fc0aa806b0d6e4c5c700849927de4b440ba9094a7df055498b80d9018e156c8884e0181b2031c0378e010ab6445a9f6d3051ef9380606c80c700de01ac2ad81752139))) (q (ReplayFast.packedGroup 6 0xbec070493787ca273a495c2150565249636c93fa92230cc41c248f38dae1dec7f3487787f21ec243ac3ff1f8120d61e983c6905718e4380867290434d6437c481d81fa02ca400c2a710551eee41a87ba8fbb07d447947bd80b2053a3dcc6cb0d8a1b3c6f046b7893a25ca32fcbc519de04d456e45579b0a113c6a944f58d7a1b2c3648d26897b34849b88d1a88ef04947ca442d83e20ba411e437981f20de21dfc06500ce432a1c5c1df02a10afe321803685731a648d042138406492a0fdc7030c8a132437b411383f6094a06cc299059d035615c80bb80ae02b2023c051243d004e34490c6800301ac03480bb124a004c0008e4901b2031c2ad849d00d6410a000c00102f6011c00980bb124a000409480d9018e01ac03480290032035470a81b10426155c2398e5d08ca044c2c881ca8427000405d806b00d2035470a81b1008e004c094818702264b4472e41878c02072a06ac069017601ac6f980470026249496884731cba24ac49b91910425011e00980bb124a03640638047088612642ad865e808f004c03580690176249400080d901ae031c036805f004e061c7268e49057e395c0238e5d0aae25ec26e84ef1c2a396c02081b10a3610a449487d9100221dc25d84bd0bb21b7423b8e470216073c488818d05c60eb41518e4e808f01a405d806b00da39344cc89250002145c50d893701ea09c4725804703e209dc72882dd0716385406a83bf1c8e0f8c0d5893c871724dc00081b1055a10b4089418780d604a424e92d109e904360d88976802718a4035806901762664492800100da017c014801908e61adc72e8e4d0936286c3cc82771ca2004c345838b0cd2171472d8467010a141438582711c2a392c02082ad03e225a40868958802702ec49284730026061c91780bb0d6e24942398013030e01ac0348e5d0936266450d8799000209dc728806d1c9a09c472581f10f520afc02380f705ba145c02f802900320efc70a82ad12d204344ac92bf0b8a137423480990c9613de3ee882104350efe15f80c700d601a402f801901aa02c472384f70216396c7248429039e4aaa15fc0d700d601a4013808300fe02047278e151c8e0afc1df829a821b0b7423c84710ede4d143c9882512161ef445a810d0b451ade49280bb00d60004094849d09eb4fa4821447380d6197c24c849d212905662fe8598817700040b880bb00022664492816f02b218a443a415988e605642ea447380d21e6427a84971cf1056609480d9018e05642eb856b0b3217f42ab887482b301a43cc92d10d6d02ee000816f133211cc05d892502b200023cbc5630b05056606c80c700da01a402f81711ce639fc4bd82771c2e39d402093870c52155c26e815888e702ec4cc8925000211cc0b8879701b2031c03487b90b8a4faa3dcc1710f2e1ee403485d50c5239fa3cbc0130052006423484650d16207431b93430d061e5c2e9481d80da01a427a881d0d0239ca40eca21026604bc4a147b98b96055227ac0691d0111ce0b78000817700040b78925093a00044cc812900d211cc27a89f71c2e1e6413b85d50bae39d407b87b909ee423473e80850852268c492849d00d201b473982dd133227dc3cc80010212011c05d47b980d201b473982dd018e00a400c84670162192c33682a51ce2011c0f8821b1042211418344f588e624944cc8001030e127400980c700d200a400c89f71c2e13d423380b1015e19a490044f5893a01a44fb84f5008e268a27ac069093a385c27b8e7d085202140368e7313ee1e6413b8e7505ba03dc28b810900be13d43368e7103e21ef484c8825047913d6042806900da39cc13b8e7505ba02ee034806d1ce6017c36d867b04e202ec7384473800224944cc8041093a01a423984dd13ee09dc73a849d13ee01a40368e7301d6017c0ac44738052000449289990082042400c84670c9601fc24e806d00d239cc4fb866d04ee39c473a81f105ba0ab410d881d25621ee4239934487170364014801909ea4fc4233415984e239c40f882dd013201243ee8159071502ee0f880ba938f18a44e1c5d90c3d257e13b895e934f17ac0d049a384e239c24bdc01312f526064ba8479130126660008129047125ee16280d9018e006427e8557226a061c3d4492b80520064281892a92ef0ab404a497392e6128c25291e092e7474425391d292bf09a433949258002257c09490f51249257e000817b124924de3108a3e9257164423241bb8be61432089ca3f1279035606a80c7004a00640dd8113015924a60d880e7012d061e01480190bee061a492c06900de000403589239cb205bc73d491f8ce2246e3ad859891ff175c2ea88cd8bfa15ac2cc487580de01a4421ce791cfe125473d46b78c463b6424a8eea8d0701bc03687870d69197e03580691cae196624a8e5c8c47126c3114099855a02622d8c6370ce11686489844a8b3f0d6c48b459d82ea3bca2b9c1f1047911de06a8025250a0f5c0d04475916621541a4444b918e1e4a213c271008638ba1b4c1f512310d9610a8349069f4f5432e434b85c64b32162c0d9018e13ec2ac41878bf21192089c3d5033d02f640f884280930b740f882ad1236026423b87dd25ba4d1200bc71d0f61004e01480190ece1d942344001817a18a400980bd069e005c08986250092125403480290032061c00086591d7d061e03680690052) (q (ReplayFast.packedGroup 6 0x1e14a34887528e2186c2de82fb0e521d9431b931aa99b1dc43b68c52a99718f410f8676a99336dc2b18d78a98f1a248cf539d810e023406280d32739531619b83c6a987122c35954c1811200b4a3154bf82ce0e0aa4cc5430a8a2eea063c0c707ae1de4a5f83e703325262a5fc0c70b8e0f5ca42c3f9117e14cc30f80cf290952ee29584d6818f0f5c063832b028608b41ab40c7818e52ec3da94bd8f6e3082a5dcc0d29731ecc60554b78c661c4437154b58ee21dbc5cf54b38d9e1b1460d54b1883209a420d53438d9e2f1a100cbc30d9e302a063c20108c2116422d85ff26861de42c68595291a031aa57c7b71a5952b61e483cb01160cda9a1c20108b211841eb85ff0eca0fe43d486690cca17542b58783271a06f42999343066e52ae044808b07954d0e06b93430e51529e2b5938ca93f065ca31549d87ae50240cb83d7281251a40ca8166a927033430f40c787ae4d840e581c5271e065c0638036866f0cdc19c8036a6c3022404381c884030f5c2ff94a70bfe08042b587830c361664a4685af027605043c183d707f206f420d841905ea5274394827704ba1ad2100c33d07ae17543bc815529265234a4f85ff0b32050409d80d30a5614bc10093610881524e1eb9492a94b0f2c1e4808b29494d3e9a7850ea953143c07e855aa94f15b41f381990c2e17b4a4184d5006a518ca52c7592931528e1fc8418a9430bbc14e549f8c3e249ca42c1df2909524e1fc9492a93b18ec31b82010e51526e1c88c76a92715aca49549987f249ac1e5949785f61ec2a4ac76f0ee23172a34c331080a1e14a34838ca9271d7c3ab83c903be187ca48c5330f61272e1e389cb0ec1523e4fe89bb07220002a46c765066e18f43b0548b8a8614fc686524b8abe1d249258598a8e30fcc1989470a6c317fc3ad863d0c764d842cc5489831247caa43c6b50d6214c4245548581b6079493554838eca1c1c7d654818312178a488c3f3149e1e2c1d08910a8ff1b649ff547d909a22da45cc8c31172494aa3dc43109b151e645c88c2a8ef51dc36486cf1a3951de6f186cd1a51385e0968e16a8eb0bac48c547381264982a38c167071951be3a38346a8db014ca35c0fb015951a610983c6a8cf1174288546583721662a31c3cd07920be414e54618eba0f1aa2fc31d07220d02930c31d025a0e4493081b4a8bb04a49e3545b8c7a087c33954598f0e1d82a2bc35f11da2384347545580ba01642cc54538aca2d82a28c331079d513e2b1944aa89b4ecc50b544b889a28649d9d3b311b551262b08d92a88f1aec9ff526f8eea49ba948c6012521511647b8880a887113c2268ce2a88304cc2c2543f889e4452a1ec129069150ee018829ca8730a24806543791ce2202a1ad00f1ded4f6e09a93db26dd50ce1988a4f07e61dfc1d1821307094f4e9e988daa8631dfc1d18384a85f0c743ba87c2a85b1db45d249f38cf219cc22f89f2a85700044ef5429863a0d02a13d3d5069150963c48388a7df1e249f74911842624429d7d3af2465508e10a8340a8434f5450b541f92ca285aa0ec84f11ae0d0432b838f0d761e6aa0dc0550169506618e839306813c6621e8f18a82f1aec7f3541586864f4c4295413812613aaa08c855068d503e18e8346a8170f44a04c33107e60f229fbc055015d4fc69ea8346a7b7236c46e885511624f6c1a353ef849e1ad29f5c229059d4f6e3a48588a7a722c42c553cd87ca215c1b54fcd9f6e3f340d68f0aa787113c92353bd886e14a426a538d8f061d829c3c5210ab54dde3bd86b8a6e34bd41a1831d185548061ed9200a6c304ec01b53598d921b345e553558d921b34571534f89b614842884959811a00dc0a38958a67f1b243658d2a930717f422e8982a62f0e4c64052e387420e0a968c3db20414b3647688d7142d01260748048a57f49ec1dd52aba5561edc3d98d78a55735dc3da8d8aa4f300cc010814ca4db4b5c2c1524d80624a12925c129068549061f2836aa4030c4c16b51fd8aea00da8fcc43f09b5464e1038eaea32316248c6c8b111b5432e29682fb219544d64ab85e2a1eb1e0435c50ed887e10c433850cb854600d426d50c7870e42660ed811d03414136486884d11560d0c823c7490b0916c636985b09f2b0c4c11482d69ecb00dc19c8f4d8aee1d8273ec5631fb249e42c14e75909e230a722d063040e4baa71cc4790d1938d647788ed0dcd38c609a917a9c5f11349234e2589161ae270bc393278d385658d81351b15381e42783429bf31ecc6eb447588ea162a6f9c6cb1431080e10182f7054537c611382d69a37243c4064a6d8d7a24e2182c2db0609298e2fd8e0685230b7c1484a5f83ae3d9252cc1d725c5294e08a933e821b03cc086480983be2022524c0f726c1120607884808f8b03c43e246b78a6a1ada06cc70501b1026602180988c47127c311453b8bf214ea15dc7a50575266e2f9899a943b1d9c50e4a3f8d7e4dda51bc0eb1e9928ae2b093bc9207146c48148fd85ce23f2510c1df134d035607d80d4925301044944a1b8bf24f6a508c6bd2301283617f935481cb04740724a07874a43b2500c3d1248120d6195883493ef1c04506447783be11da49ac3df126906fe0ef81be93971bc492649a385ee47e24ccd193231a1264758497b80aa08d24bbc4d709aa15b44acc4310b311eee34487ba92870fe420d493d8a66) (ReplayFast.packedGroup 6 0x62430780e109b60294a8f8187088604a42c395270bbe230c45687971aca22e462c45879ade364c2c38c70aa934a9c508440987ae10240ca83c8aa6f113ca9b5547a1021e6484b552387f2548c3b4814caa731d8c3bc9522aa6f113466d54538ac6514aa93c5630aca3592a91c9cb0f61525e2039497078d547e2fd91950a12029430780e0a32b154c2a880e097031824063495792ae47ca341c397072a2e8a063c0c70eb22e043419194a6df4dbc1a046838eba1d641eb83f9294a1ec404481950c36106c20c82f50e520c6413b868301c1541618c80e0a9f71b844ab85e09703184c5c0519587ae0fe4a5294fb0f61031e063876707ae46545c054d58aca4a5a5c0cb810ba953263c38761057f190415f4a478ee2291aa4dc64304921ad2a4ac4550b3150ce46b884f06920d0409487472a4e16628cac56b07f21e0c4e581bc9c0f1e0c2ea4df9843a08ac01b4d6791e25492468c2890786106420d838f060646541a040c7818e23446b38df90f6637326fcc7b51acf23445c080c71ab7373c488c7b71bcd23461eb88d10c26381c6ad8d67294a0624a1989111bf218c43d98db5118e302c63c8563063a49c26adc8d10c26381c3c18b8107ae37645c28db729920fe4a528d5b0312303448885df042a31ec461831d109e0d041c784189c0f1ed44688d6728662e04a4a8b290c262dec1eb94a50312381aa4acd6711a20fe4a4a8563170250cc1eb94a5122206242ef88c3109e1edc610821508320e3c1a0831d191d52565c0861329a950ce30983d7065652941fc8195286552161158356a59b4b34a92525b81ee1cd4170830a9acf2e049554d5b86561da4a5283f903121ec441a870f13960a242af952512ae177a468c3d7294a0664a4e925b1ab62344a4a94851ace365c5b68bef18ba36343188215063a0e4c2b193629acf496c46887b31bae496c6ad88d10f6652146058561293a52543188c79148f0c741c987c3276a291c48583410ca61e4a468cd5b07ae52940cc925b293a2e046ec8d9b299231ec3188777290a303418e88d1116248ca6adc3d7294a066492d949d170235d46bc8b651ab6359c6278631292a1594a428be1042a4a5e18e839326c5496ea4e83d7294a06640c48b810f6a1edc94b94852936496c6d754fd871e4d8a92dc3d7294a06640c4925b1b8a5454646525b8ac218c46e3925b118654bc64752978f6a4a5c62c549b97f2300c5d48561117152161eb94a5032a06641fc832b286720d4a7e81fd24714a5e6b2950d1add2e06a4285c7290a031c94b8b8128660f5ca5286130312526c6398d71180a54146d8549b8f6e35fc6408c132a2a36ea5c0d51f170151c696b85889703521494b947128660f5ca918b811aea302463b949b294a184c10a95390ac60c741a0818929df53bc4255523a86651c4a42929707ae18c430995470efa52941fc8189117e1c3ca9b95230ac6177c46188c511ae23a4a928289078e0c6ca0e8215170637cc5a5552396ca35dca918c4eaa6f54dc6055547aa722dd2aa2c777063a2342a38d4712a3f171ca42550f889e1134672547187ae5294a4294330efa062430992970f6e547ca8795451c0f381ca3855459b0e2d9c62b8215063a0e441a0885111b2505c7dd550f9ada31bc5bc950f1a19547e5f48c012a3e2f2aaa1c31d07224ebaa42c3d7294a0664a425541a3120d0a3e4c5650f9154fea9f88daa6df4f549b7553f91621e5a4e8d18d26dd139e4e884e6aa7b1f34469553b8e1a1ea2a3ec34328fa168aa91d52319d954e65fd8c691a0a543c6b3434582660d12a9bcbe11786158ca9ac6cb2895527e1eb8031293d54ce3e188d31f75161e0ad8586aa630c741c88133068554be18e877711dd54b60c481c491231efc28e8891097554ae44588daa52f1df41eb832b074e0d4c94b879aa7231ddc9c85529841a0d4aa93c4430cb5549631886e2898f131c19b55238d960c741c89521842a24eaa8fc44d29d51fee42687faaa3b14cc45f551b8a56187aa8ccfd912ae1b82a8bc0350af9545618e8391276d53aea759470aa2712e42735511842a50a2a87c44d02660e44a87543991b6222c2574e7d8972113c3cb8e7d115e062447494390799543e10a8474aa1b159445cc8b924b5542e9568492aa13463432e5507889e5132063c925018e0cac94a550582660e4418e85630bbe39d41a15269863a158c9345503826611d2a80c133282953fe2b093b4a9fb0fe441a829d29f3037c17d94f8a9f70654299861ea9f306f430f54f7824205a2a7ac575271951e6a3c91eaa9e700044fc54f1845a19d2a77d2770bbd53b63cd877d0b9d53ae46194e9915a1e5aa73c56524a553963ac879aa75f04cc9d740c787ae031c0cc94a587f25292a71c52b09a9537e2239246818f031ca6f94e1a97a3032a6fc0c70b7b1ed4a5c40c7818e16f4a6ecdb729ab1edc6e345bd8f6a1ecc6da40c7818e520ca6a85bd0f6e37bc9558d590ac65372703c8c3115a04cc94145bd8b7a031c6bc8d492992376463d84b9063a177446183910266381aa6ac7b50f66375ca4194d50ac6351ca6ec4b90bba536e46188ad288116f61eb85bca9b307f4a5054d78c6e19d2a6ac0c72555534e4868792a9a3158c223853f0972160c27394cf913622ba2ded409032a065c2de54718ac6177aa34c56323e54c6e00f803508c916f652782130662))))) (q (q (q (ReplayFast.packedGroup 6 0x493aaf7c17102de3a02af0c31f0f854cce9998076aa830c74aa0836ea10b0f5484255a7a1760a64a3050bb8e0a42ea7cac3db1f290436020810c94930b84524423f815608faa8fc5f52a3d432e37990ca94e31c1c53840d987aa036204cc0e90131266e381899a8a170f4cad3404980ce0122284c50b0f461422642c35f085921b6344886d0025318e18b830f01c1160eaf08629187a172c62a85c918c615842c188b7251623cc64255ed80b649140a455eb8c82122aaf4c3df044a0d4aaf3c7810e4e1ec2853c5650316177a636c13525e9311e02d84648b0722ac46085830c1231b43cb85dd0886111c22684b1188e429c63f45838bf2160c2238c46abcb4a3c92f92f4abc71ec417d94970796048c0d055e1991a1ecc645527f8ac604bc2c2927f251d577e20c95dd8806100407055db88021ec417a89cea9470f44a5155d985ae0b5418782a2abaf1be44d186b8abab021c046850ea5fb44f497e8506aba70e1c12b838caba31d5c3ac8126ab9f1e241279486ab9b03e405855cb8c761164338429181d20a42ae4c6790ce618ec2324e5182f605bc72855c78706095433995c58eba1d541c346a98d521d82ae1c3dd100d57062b18588ab7f1e2435a495d88c22572adec56d0ae24a1297fc1cb038e045c97f55bb80b60532adcc575088156de5f0879717f548161199204a2f30f840e581c7027245e29fcc28d055d39de7c58e7727f238daadac8f10dc5245642a89150f2556ce22c856f0b3145e60448036879b022404583cca25745e489582ad1eb54936926829aab470234ad155b183ca0f22a61c2ef053d260e4c194c2ab5f0bbc14d55ad851a0ed2ad5c1db02cd28de0228a36ab5307f415055a786560d52ad2c1dd2509568e2188036ab430c7c9db559f8ac6158462d559d85f20a8aacdd58b1651566621e84d2a9831d7c3ae94c0a40b0f8490255978a5e12320c9c19303893af675e91a7093246aaac9d4e30bd95126a9394491add4816902957f2b2556563c4957b0ec1241e16d8906ab2704e41aa559191961b8aac7c3892b1b04843b0558b97720a3460f55898936129c7604f4d8f163d32ac3c6730eba0d4aac2c6730eba18ec31e83572b0704e401b5581863e4ed2abfc32d065e00da4aec3e108b22572abdc3332af50dc61b88760aafb16e42d68760aaf70cd401b47418e82160a4aec14312ba0d5c1968036aaf3050c1ac55778f1615dc19a8760aaeb02ac7a155738a824792ab8c33b0ec155be3d781e3070555b63bf9564aad717ec81055698232046c3b055678e0a1ea2ab2c335070908fe300823eaac70c7c18e8c28aac31e648dd4a5983ea2962aafc0a3038d557607080a314c5447688e8760aab70f8c31c870505321be4aad81990f5e0f2aaadd4830c721c1414c86f90dfa14b42698431045219daaaccbd90a7e2f2aaabc5452916336a7fdc5fb0f510fd61fa8ffaaa731c142fd922ea9e753cc91055058a1a53ce70484c124512da6015953893071e1c358457d8b8a031a1a7c34f0681131e26380c707ae0fe420c838f29e654144c144c78afa2da4263554ba12a395c24e909096d30f5caa580c70b96523c5b495058eb2031c93983d7294a0fe43d881950836183ca4ec2f52a092da606385cb291e260a263c0c70bf615f43b383d70f522da438680c70b8a527406385fb0b8a172c60f898f17f22ea4318877702b6555c18d84c71806159448087feaaaf263c063898387ae0fe4204841b078e183c18c9234898f1d7c4c18199098d28163188a04aaab085459b5553878e1ec4144870f2a4955463d98c1ca9e71ecca79551f833217b2a6acb93042a306a263c75f07ce131c2f654c188820cdaa11c42f091d49c661086cb179939f6142916904fd2da62be83d70656050c1d2835491a31b046f648b9800227f22bec57d117255445b483d7294a0fe40c4819908320e3c468831b1cfa158c2ef88c3109e1ecc60e9423172939f63d98dc291a3031c1eb83f9083652940ca83c705de0a7401392730c1e541245cc57d0f6618c406383d70c1a5294463949d0312066445c831b06562344aa692712aa523465b38c5717d235b46b1821529a922e606383d707f2106ca528199032a0624306949d0afa1ecc93983c705de0a7401380352aa22344aa695531cfa22e4a608c4924522cdca8f82150886274245cc60d174e22e45fb55539802530463748d196ce315c5f4831d042a2342aa8c3d707f2553e1d28418aa9b158c2b08d90aa970fcca7ec3a1083153063188a46a6c70c74a9052759bf20d4a5b4c7b31b0d15f62be9275018e1834198832b0636552c5b480c70bf60f5c30494a507f210641c793631b5a53046e25363831218c49b1952729b7536c2ef536396f6364c63882150ac21ddc9b14b69818e0cc418d8d6516d2362462c82150c621ddc1eb860907f235bc20c952729f9552e5f58c1f18422fe45d486310ac21ddc3e188d31be62f32a9cc01b029a4d8293ac3d707f249d271cc7111c71548e38693a08afb548c2be55339732085461049d193a21e5aa91c60d018d53065018c8ca93f096c1c44a038ac21ddc0ad88b90b46062445b81c51156280a9c1c3a708312e0636088f31b7d161e3188215063a54ca2bec4091702031ca4f83d7298217eca5283f9293a106c1e382ef053a007c01380350afa54e42c393830396548c3a6953a8b0f) (ReplayFast.packedGroup 6 0xffc3c283770ec247e47988fa50cca19247d882e90cf61f12424c01d03dd1fc630786110c121e940d181a107f221240188339078e3c7c04494a10fe13c7e019801d0e061c042334f119f5e3ecc24e8e2a9c670c841db4e09871e528a48ec91d026e56ac7d5491d871e060409b95ab1c5521260ef80890e121c2c48e8467005200cc424491d83be022400c801d109306843038c630fe304141fa841a8fbf0a6c719453983c605aa23dc17d026d0efe7c481751c5504de7c593fc81830df41bb841c8007011c07f85c5000658f405fc3a100130ffc20e4003808e040407c85952b86227c07f86210012098c13d826f00061acc09b80bf01820efc0e8907d20f641dc82d868109364d4a1dfc07f077e3ff47e88fff1fc23fe428b81f10d0251d21dfc1b102de07b483e90772096416c40a868125ba433a060d07f02de400205fc0bf077e019416e80c10a7211ec80e4539836205bc982905688f7409c7ef85171239030616e806500fe11ec28f80c1123a414c0b78fda88f70b74032847b036205bc982904e88f73f5c80c851912390efe1df847b1fca05bc830447b85c201fc033851f123a030489443bfa0d205bc7f640c185c24a6a05fc6b30182074429c80bf14921cd4424847b114e0efc2a7849b20cd11ee3598f97214206c458940bf83a202fc829847b1f3514e60e880bf20ae3e7c23dc1b125bd0efe344873503ce2c4a09bc6b3026e14e416e847b077e074478f8f231e421cd424d86891a4914e677b816f1e210efe1df85170a3e3e1a23dcf1b02de3c0a1dfc3bf1e1205bc79043bf8d020ef4b1c900f09363d3a09bcf151ec63d9c7b58f691ea6074428b849b0cfa0bacb1c4003808e040400480f90b2a570c07f80cd0192032c00187af026d0c160f982a70a7106ee7fa84e11fe504de028826f04f6106c3d283d1026e068c0cf85eb037607be0198466800717dc023810100a2002406580cd04de09ec1d283a10b2a03fc07c86210ece0c1451287a903de103c09b86090f56042423384dd2442541486586dd077e11ec0e781ad03da204c40187db012e43740018fcf20a23f5223dcfa91f4e46647d143bf836224a43ef881703da05bc0e981cf205d0c163d293c483df17dc023810100a2002413180cb019a227c137827b074a0e8407c85952b86172c07f8767144a1ea420786090f56042409b84672442541486586dd0e3a07bc1828f39077e3c347968f351e4e3cac0e885172c890c160d5816f1e3e3c6c7908f112c82126c25e41ef9dfe3bbc7788ef708f63be209bd613214a1ca2084c03500663e42004c04701f2165400496471dde05f478b40098afe0144023810101f203fc44f858d0b2a592420f83d107b60f643d2841d2b86033406580690c42382430487ad0f5e0024084829b1fe242bc0f78f8f0362010409b81ed02fa073c8164137902a20643f88847026e0e447db41ef80c607440b781ef03da20640bb88471fee4024524900a83df01fc0d68fcd1f523ecc7d385192c9d0426310876703de08149c5810903a205bc7f890af1f1a06b47e68fa51f523ecc7d38faf219a14641824f8d83a207b49598f8c9fe317dc910964d2a093e3610290af02ee056c803900520164e247f1410980fe3e340d88109039e07b440c884702fa3ede83a908b210e1cd4b21400980fe10743b3810700223edc10281ff00123e34085810982fa40b2004c00900fe04227dbc0c50ece00dc3d683ff1f230cec21a410983a204240878fa91f663edc7d18519055a496a704c04701fe10743d785f7008e040407c80ff0b9616342ca80512c923fc420f83d107b60f643d2841d2b86033403487671c1248f43d6938a9f1b3e6c7cb8f911f123e7c7c6851726ae073c34489189c1317dcb2686091c11593e154925aac9b1be43ae8647024e25627f8c41f07a20f6c3d2841d2b86032c28687af07fe082c37d85831fe23e3c0d8964b95821ecc5614ff182de05dc7f890070dbe402ab24c41f07a2570c0648f998c12068a7c7cf9b1f323e447c78f9f09c21cd41548b5cac8f05bc0bb8efcac8b020c16d82a72539590e83a906d05b60c3286ec1ad0086025a866d0dd219959063408adf0d962c4aad5c11d2b5558fe026814cac7b05ac0b480c91c0958ee2948437092558e67e3847f001f003cb1bc01512315876b0e85ed0cea10c4a7147178cfa120ca228716ac031c04b0056138c6e584ab1ac06300ca0dbab19c3db14f558c69ad827c9e8f132c7a3562f822a05a2b16c1e102d558ae09a93c6ac53511cb12d62516bd589e18e8393275d58963d98b5cac4714542a554e580ba08d2a23c3ab288d447e1d4822d29ca0d4c3d2911eac4304bc2c5561f8c82122435a561d8eb617b421f94e2ac37184cb0cc52b09a50e66381902080f701ec1cc56178ab61314287561587fa107288fd11f0f35466e1ec919aac271b54339561191e60eac36c9403228609fab07c39b2511466e1cd919aac1b21841db560b80ba568a93dd27b0bbd58261eb83c90ea60f2c0458fad0e061c2c935533b81ee4cea2dfc5bf0b764e2a98cc0612631581e28d842908f9581608581cf031d082e14f829b04161bdab01c11d1441580631c86f8abff22ac44355fd8f324112afdc18925e557e60cc875f079126c63ac819907ae26c2436c51f03e221b2afbc6f309a957d60968f92abe712648ed55f18bfe)) (q (ReplayFast.packedGroup 6 0x3a4c03380d3019e01f408781d50f5e3a6417283b10976166c41a861f0bb2064440592b511261fac25f80e901d61b7474a82d11d4120d63148ea11ce603ac0d68a5e8977022c74980891cc63a641d881d5021e12ec0458e930112398c74c83b1005e006c41a86c1092e29bc51a8e9b0b8e11a241ac08b13fe265c4f289c1106a171c4b8951513c112ee0468e9f0852146c0448e63005e006c0c8880510164b14449847d0976125c26e84671d35400674986df1d493fe62ca84689dc71e247564edd9d9658cc0034ecb811602247424e6d8116022435d87811cda3a9c75696331d0a001a756c24f0d6a1d741c24ea7811602241d080911d0b0f441e543d3811602241e9911a9cdb1aec74293ff1cd93a1673683a307f20242540c96715020a344ea4e6d94de2a2436589fe9c3b387474282ad1d4d39a63c0863f1cd937d6046808b0d763b747568ff911e637d43d187a71282401c54286df0f5e3b8a6fac0891cd2022c7568df50f0240043d78ecb200e0ec43d28a2513b1401e0448e6901163ab4011802f00363b2ca5683b113b140060458ead011a3b7477186af0dbe18fc5424ff99fea3fe44f786bd13f53fe636086c514d53fde53786bd15113fd653389f51fe71b2c53b49f38e0e27ca7f8c03500660cea7f6c7070ce13f962b284b92a5e23b4370491b8bfa116c48d8a709fc357f481d4fdf87c63eaa261c70b061e318c8ca84c324413f5e045808d00e53f5614c83d501b23f3616a80fb015d088631e822114e13f163da87b318f13f063db8c0c9f6f2fac2278bda9f6313b44b2865c9f5f1d1c1a04fab98c6106a7d4c62f1f4f4a9c32a4fa585ba4d127cfccf50f6633da7ccc62f285d3e4609a8ae49f1f1edc68c4af595ea04cc55a4f8d8266306a7c4c78907191d167c484b923ee1d1489a4f89897253ea7c3c31f1ed70a341dd4f678bfa0e627b1c3a729450f161e281bf139529ee1d58a7a9ea71c7437c4f418ece0f8c9094f2f8b5e47b221ec43d0bce136a788d569006d3b3e1ed83ff14f53b361fc841692ab1c3c4aa4ec38dba12e426c91d49cdb1c743574e67803e405a732c0530169395638e88749ca308a438486729c8f14cc29588229c73077cad842198f021c7435840ef8d8a38e205ec0ef05b607cc01e82a7060e02f410c4e3f8f461e940e34e3d8ece17c43d44e2b9f0622fa714c5ef0bf6068240dc7a30f4e0b4a025c04b2b9920662b18631089e195425c953c902b15949d847df8e0a0a641e583c70eba048c51086fc85171f7c14581af2169204e3838678902317fc2cc47df83620a2a3e2c6812c711eee15283ad053519963c3949b2c3e00da2a6c51f0f7514f629987288a6f0bec15144f78a461242213c4490ca90fee29c83fb1f810dde1bb8f02882b097c06043779f8a06b47d7428b9e8206ac79741bb836206bc85f418d94de25ac10a899082af010c15684f70131000e2ca800282a700c40a3409b805e119a04ad569028d00ee9c5829a800700ec0be80e700061054020862102de026c2e2807f0ece18a444f81532b5614e4984940b0062055c0e781ed1026206440187db10e6581404b80950bb213741528f39031a3b142708ec2831b0d6c1ba83770376063476741bb89c23b340c6d2a907de0b64174829b1d25055e7348e651cda019c28b837506ee399c73181d305d24a620a9c17d01ce023c3108e5d1cb239dc28b815303a6073c72a8e47081e104c04481051ca2055c72d84e112521f8c45385490a9a000439a84ff1cc1055e9c0852b0bd642ba0a9c04101ce07b440988030fb6025c26e84e11cb614ac85785d90bd64104723409b82f600ee07380030b8a105431086290b96227c40a809b0076055c0f688130fb6025c44f803b02ae039c31081ed10261f6c04a87c50a7206040a98537074240220abc1cf03a23c44ad586651f35054e15284dd00c2227c073807f0c4207b440988111006233c16c87c52b5614e49848f11281600c4083818d0536063c14581bb0bb23ce209bd025093a406a04dc0e7000610542e286290b96205444f808f2b8618847208e3d0936390c04d8e2903a2054c0f68137084e150457e409b9c82227c71e849b1c86145c03380e700fe56ac29c93091e22502c018801d0066041c0e781ed1026204440187db119e06340ab809b012a1374021853d08cd055e16c82a505161f7a0a9c0e7000610542e286290b96205431080e703a207b4409880302a6390444f8e3d0936390c0ab8137084e13742708e3f0a5642bc2ec85eb031e3c42213c8130fb6109c04b4815811e570c3108ad715ca2054720881b1c5204dc0ad83a1156d206e44f8e3d0a2e039cad593091c56041c0e781ed1026206c40188a7031e15242ec84dd09c238fc79cc52b215d20560738621007605d440a876f039e18243e48ad8902b07b49b288149e6b17640d04f31a71648f2796c1751f393c8e214851b08fd10563148414923b032406e85588fe304840b647c582ea4fa4332c49d1f2d10560738003036217dc2ca889f035a1d9c3328a250f521f14715818108291f160d481df1f3110560d881ad01ce023c03f8faf1f6638ac7d58f110a2e00ec20a840f1f523cc416f81d3263119962ca858d0b8a06c40d681a901ce000c04787670c1218443078665034200943f84665923a079c44f8faf1f6638ac1df93090a7200c4019811f1e3e) (q (ReplayFast.packedGroup 6 0x10c478384ef09a912060818f070902145c28c8f030d563c2a240cef302063c1c071803d0cf6020c7998f030902166c46782e505ce3cac77f4f3d823e5632467c06102ea233c77781cf03a63bc477f837d25c93cce77981031e0e033401e869f1e12129c0ba8b1f1dde170433d820d0f9e1f5495888e71e663bdc355869f1e163c24253872d0da23cdc0754f3383e60b8c9a24f2b8f5e3c2a792c06901fe038278ac1d305be233a787d2571df13b7621a932a949303d40338515010a09e477d8e6314923b6e9638eab83a2073c7778ef11d4b04749844e9f83c6059a524ca491d3309cc77a4a49a5ba292274ad2d30cf61a7ca1a4a4984f6099c5248efd1dee3c2c6428e938f5e3bfa731c2dd1cc53a1e01e8df69cef1a5c3448881254a433a736c2791df5398e1338ef6963f03c403b4a49963e2922724c2a7061138b633e8f0101d6125c97794370da110f6295843c86d3020c1b4404f809e482a70fc015002515364208f090a9a38761398e128a9b03dc175849d0a99229647b88a49c373cbc7824df5839a07440e78eef1de204742f59603250a0f5c0c34a499bea384a420ca490cfa0b8439a85171082223438c4e199df60b8439a851701ee12746fa8f091c3222043ea932f25dd386633e88f70e3137d617080f7093a153477b873504b63bd401e9320963f0b8439a80f704ce09cc77b8ef50d12433c96e931c9513004c7814a6b80461cb43978f071df60bcc47d46978d12108c28f84828d271a5c3494a4586a64a2402c814885170a2c52245ab8b6a16ac3b0411382260a1a279c4f32259299e53382ab054e3c52533cf0f0552412a530d57b21e5297e52f8a9302662a2a52fc12d025e2c7a51ad0ff030205e481e4a29a6d6404a4eac9d5203e138c78349d589ca137c78248a381e2228c4ea49e780b6053a4eac4df2c45274e2188468939b56642698ff10ec127065d08b31042a31ca4c3c123033d25e6080890892e3062c93e496da7420f740a5447b9f1639dc23d8e2d02e639224b3c49d092a3b624a5c56b28b1251e0c593ac926b1dc494b407d828601f2496c5630e2f499c1a343bf849e0a1203ec3e10bfe4d82011c07d010e022435d83bf14d63f5c0118717126a25e44c68987146a1b0c0e08985125a18dc79f8e51051a252a49ac02300fa28a451a8a510d9e279a38bc0230e2e0f4c53389cc8e2f0efc38b896c804724d4011807d07a6275436789c08047008c49ac3bf12e1008e51483bf00fa008c043802f003600b449a8a5f131a251c8bc85fb0f6a298249ac3ad14d63f5c03e802b003606a40a38149126a26e43d989671502274c50749b98e0e26e253bc563025e1612533c07d07ce1e3430486130ba128a61ec960f0c55274e0468087011602240498f5d1e5612e40c589d2877f01f43d983be937317f422d95d4877f0efc04380890252070453343bf80fa28a419e8087011226e4429880f0e2e275498a83e714a2033c062802b003602240a3894703164a3c0f58a610c1a059c90f83be93730e5c4dc4a29872e28a409990b70c1229442b18585116621544dcd2f5278e275407489b894d7297c03e93d914d525c603e898d0d9e25c2533c12d128d297e3d9807c94771c247ca4a3587ce008c043802f0056006c0168149029a17d48bc4835810e022c98f407d80fa20d4532407d80fa00bc015801b005a23cc86244a5894e129480949f585560aa47e849e58e0a250241ac07d01a600bc306848a83f31c2c901407d80fa20d431581f880fb07e435d807d07523cca41cc7590eba1aba03ec6bb00fa01c40fc88390c570f4c315800690730f4c4ec839d0652093caf486b32b7e0a14141896b0e1e18b431f8303041a2a149fc828d2b2220e20fcc6bb03f20e844f2878907fe3ab24f2d44714fa07e406980d115121af45378fd713671ca443a4907812613b20fcc07d288e26444de831d019e00ac00d816507223c944a48147025a4f1c425885709760f94046808701123e2c4d983771e7e4a040fc8413257a07540ba89071f7926ce03889b302e205ec81449b3877e3e824d2c77702b64e5a4b9c565285d0dae35d849f12e507e63ba836b06da1a040fc4997a1663e8a47acf3d215a06bc7dc489381a6033c1f385cb0b8e187a25fc51b134901f603e84bf106b1aeca018a7d15121b144ff407d897e01f435d863727dd1c5e1fc8eca897f12fc168c2d109750dde7a28376897f1c5c03e84bf07f2001a405ce1d101638641538e1e90170aa41558e868e2f01f4043808b1d964f4400346538e521ec225fc08701164f4225dcea71db901f6087807c85a30fe41898006821f031486a40eb9dea194c78040e981160224202945080fb01f473680e91fee1aeca0140e98d76500c53e407d9cda37d4068802d04a60234045807d01d23a4c74f90011d4a146c214867d05ce1c6c53388f5258a29dc365847e81d3033c046802b01161a045338a7d136603a42cd816d1fe6056c7278e5b1cc20b8c28d84290dbe1c6ca2292ee81d31a04533808d005e006c0458a3b0b8e27d423484970d963aac76a8edb05c6146c21486df0e2d01f603e86811fe901f6068802d04a6033c015807d14fa26cc0748a3b02da056c72640e9805e006c2e389f508d2125c74d407d81a200b412980cf005601f40b28e4c80fb03440168253011a3a7c214851b010e386c0448e630116) (ReplayFast.packedGroup 6 0x1a7c781859f0a363c1234fc5c10f9d14c6019811f02420e0408e8ef103ae020401e80c11dee01941f587eb0a2620a41f280311bf614c4781851b1e0a167c33d834b1df21bcc18a459f8e52153637787ab0ec114c66fd86a123410fae012802b0072038c3dd80e10a4e3c1a1c0c025005600e40788f0b023a3bc40eb80c11dee0194040803d07020fac96392c50a62166c2db8f030d1258dc241453187d600cc2478f030a72030477b8689023a3bc4040803d03ae167a1f5c11f023a147c28e8f031e0a48fcb1d438180720e043c3878902d50e0633d8f0b023a3bc40eb83e501823bdc090811f007a00c46fd87610c7e0c5477c836906fb047c08e80330a32147c7838f03247e481a18ac2a321ae0a72060c025005600e406080f181c61eec18a80e0818311ac7818067023a3bc4078837d1dfe075c08f81211bf60e043b0835b010200f42988f0b01823c1c28b92f710e6075c01e803125520fac77c83ad0de214da060c11d1de203c41ad837d1dfe11ac78185311e16009401580390a4e038408180c08a63019c0eb8081007a147c97b887303ae00f41f744818a3e12047098e19093a09843e0867d1e1111ae078811f024237ec1c0876102c200cc352848e879f1a94356876086e71eec18ac5251e0d07ce785851f00ce11bc040885f04ce3bcc77d8f09039e03cc97b8847061903c601c9372807b0b64078803d1e1600c474c81f30e3a094a176d64704c6384a172cf07048b04042ce41f3807a3c2c74c81f31df60b7c77f837d06e6091477741f38072095412f82611dea384c78485310e2a3c1a01ec2e11df600f40788e9905b200c40f9825304c239a20f9c2e11df60bb477f8e9906fa0dcc77783151df900f60788e991bf600f478281f305ca3c2a0f9c0330062283435586ef066a07ca172c02b05b2009401c803d1e0a14a407082e106323bea01ece99007a0b9477f837d06e63bbc77e87af1e160b8477d831584be1532172c33501e23a640198dfb05da0b947858ef90d561bc40f9cf4d0f9d00f625880f11d320b64019801d004a00ac01880391bf6094c506863f10461a7c3568f0b13ee1bfc38187051e120bb4170829b1dfe3bec19b8a6b11f6095412f87611e0e3bd470991ef094e00f4451846b1e0103c674c82d9004a00ac01c81f31e160b9c1708ef91df6084c15b8ef504c20c5412f8f0901c2384c38a8f0701e214bc78141f38a663a6416c8025005600c401c80e1079e0a8c77c82db1df61ca40f986d0879f00ac16c80251d3200cc00e8dfb066e0f3c39486a30d510f3e019802b004a007419b8e99024a1ebc86b8213079d3a6677b82e91dfe0bac7954e9585d637de2998f0a990b3c942ce498383a23bca482cef504b63c22298c03904c23c24011853106324cc2298c53101e23c0a473c68908fd233e17a92e890bf09e412f86b2886f217c4738f09119e09e477d84371e0a021478385151de603cc7558e951d31239e42f84371e0a10bc780802f0a5e3bcc0348039119e3c1c28489d50f76145425092d31d5619ec47380ff26623c9491a8ef705b20da477c48e79e0e3bec39d8ce4919f18a4907481fa54a1f7201ccdf71c2600e478180dd0192487c01087e48f7703d477940398072233a0e6c495120900e601c8f070a2e239c77b8065039a3bcc07a81e503be3bfc77882e906ce020496392dd02ea384c4738ef7019245a47a24245848a3bf2120c6811e12086e13d9646807300e44c18efb1eae3c246fb8e1311ce3bdc064827504d63bf477a8c8503e23bfc0f08eef06c609047ae80eb8042487a01cc9831df637dc7098ef300723bbc13a96468073239c77b81e11dfe0ba40ed8ef11bee384c4c18efb04d63bd40f8882910e2209440f8f571e12073406480db04ea3bf49a4921f06be21bc075801f00720fac77c87bb0435260e06e80c90ab624742fc88e71dee0b747ab8f091bee384c06d9349243e45a40758813003e008401c8ef503e23d749a28825103e086c15282a71df20a74381850f0de61bd478589830e5e377a7aec67b0d0248347814f579bee384c779827b2c8e233a7a2c42d1de93cfe9c582a29e670a8c26d83ad20f1239e77988e71c26098c12f96471dde078420e4e8781ba03242ad4e4981e63bca186c2e1061938b63c685d49bef3bcc473c175119f078c777488d8bee1662420c51f0a3a386c781459d8b3a384a3fbc6ab26fd0c36397830c8fab05d477747cf8a62124a0b6c1e102d91c5601180b905b2040c99888fb0a4e14847818f0b1e0a19f412f8e1304aa3a1c77a46d184aa3bd2078c517007a129c58f87d7114e1f5447387cf111a4abc07885331e161cb433e92ef0a961b44991842309d6225446587150e320b9c80647d183023bca2a6c1791c2513be1308efa89ab3c042118e2c8903097c1338efb10823c22122c1771de5004612f841c801b21cc1f7400b83b2018c1b3800b258e1fd496e80110489002e005800d27e90c2639a80f705b20bf417c8ef71df2153477a834b246e3922149c2d905e20bcc77b8eff03ea0d9c12287f71ead07ce04186ab1e06019c34d8f0901c6033406480cb018a07cc70981011e4a3c1c7798efb0a2e1cec16d82a71d560c2a0f9c1f3041a1aac781869b1e1219ec07180cd007a127c03b8df70f9e1f443ea8f0525c2120440f88471df60b6c153829304360c2436e80eb0e76)))) (q (q (ReplayFast.packedGroup 6 0x484781803301be064404180851df23c1417d85eb09b63c2c37a868921ea0ef20c8c0c11dee01847778063007a4b1c96e81911e160bec787419182423c0c01e8689048503060308eef1de605d41764015801a3bc40908f030bb217ac4818f048027003477880330062020c0428ef91e0a14b437982a3033a136a007cfc7001e120a006c00d00263c2c0308eef005600e417a8c85002637da006c0611dde07cc77b800d06ce0052006cefb001a005677f80131e55003600a8e4900c23bbc0ea808100c600f4060800d25ed03060908f0300c23bbc012802b00720df200ace4900263c2c0f98ef700c23bbc0ea81211e0600f4083803301be0c0417d8eff1df20d9c1d880c107da064428d85d91e0a1c8c26d401383e63bdc0308eef03aa0484781803d0d12147c00980151df639241228367052e3bfa00ac01301be048478181f31dee1a240308eef03aa041c01c82ef05e63be477f829307620d9c2cd88fd048a20943dd88031e0e271c0c8401381e20484781851f03e63bdc34480611dde07540408063007a4bdc3f792a511060914009801502b6120a122c1211e06147c0308eef03aa00f404081f31dee1a2448b40f1804a00ac01c80f083e70094015803903e61eec7248f071df60bc49a041f3848a018477781d501020484781803d05ca3c2c0f982f705fa3be477f83ed06c23bf413282631e12384c33e931283e70b94785808100c23bbc0ea803d031207cc12281211e06041c018803904a60d6c19a84810fea049c783859b0af61494314861e85cb02040308eef03aa00f403181f3048a4bdc439803105fe094c1ad87af07de3bfa122c1211e0601847778025005600e4289851f0a2e3c2c78382ff048a03820f9c18900c23bbc0908f03007a0b9418281f304ca384c0bc8efc85cb0e04783831505fa01847778025005600e429382e48703062418a82fd0702018477781d501020484781803d09023caa1c0c12100c239241f58efb04c20c1218ac3151e120e0472484ee87030184777867b1dfe0c54784869b1e160e0403181211e06147c0ea803d01024bdc47b83ed1df20fc41d6853104050fc60308eef0102075401e8063261d0fb60308eef0102075401e806325ee21cc954438180c23bbc1b082651df90c5677f818902423c0c0308eef004a00ac01c86bb060a0bfc18a837d8a26145c172c2e501c10c56030812103121aec18282ff07d619ec77781d501023c0c031803d004a00ac01c92f70fde21cc44183150a660384172849b08fe10a478292a907e23be41d686f304050c560308eef03aa02040908f03007a0d8477e82632626384a182d5d110721abc3ad8126852f0bcc17c8efb1df239241b4423d80c23bbc012802b00723e0c0818eff26620d9c77b41218a5e00cc3f2400580ee001411e40c1900a4b740fa83670479018601980611e160484060869f1e05030606080611e160bfc77b829705f63be40fa803d05ea3bec9a286811e120c0477f925706be3bf408e8ef10762392413883051de90a5e06080611e160bfc77b8065023a3bc41808eff05f63be41d881f505ea3bec724837d01be020401e81070066209496e92cf10064b1c14b81910a361b7418a41218182018478582ff1dee0bec77c81f505ea3bec72483011dfe037c08e8ef10242047c01e8dfb0cf61a84781859f26064d12030c0c100c23bec17782f11df23bdc1c0882507da19ec1a543ed8702209406080611df60bc477b82ef1df207d454480c1023a047c06f8033247e124a1c0c11d1de203040308efb05e63bfc1778ef907620bc477b81f506fa037c01e810700664b3c401829703221b7436f83158bb2136c782406180c23c0c18a846b1ded018618a8ef70702384c030811d1de2030417e8eff05ee3be41d88e4906fa020401e851f25ee211c7248305061a24121c0c11d1de2030418a8ef705fa3bfc17b8ef90762392418282591de9013e0278f06862b2104724837d023a3bc4040803d0182037c0198039062a3c0c344891706b64dca1bec0c10196047477880250056075c77f84ff0b660fea18ac5c10915030677983ed1e160df408e8ef1039e0c5428e8f0507da3c2c015802500720e0407080e301823bdc0328081007a041c01980310fd64bdc95a88f706d21c6c77c86dd1e650c5618a8f030a3a3c1433d85b72c750c561f68f0b0056009401c838101c2038c18a8eff01823bdc08e8ef1007a1a2428f85208a631b7438d451d87da3c2c015802500720e0407080e3062a3bfc0608ef7023a3bc401e851d0a623c0c34485219de6073c2904531870200cc245811d023e48fa290c081122e0d6c9ba43ed862a3a4a1c0c373023a3bc41c081cf1de50e0628980c11dee019408e8ef1010200f400e92f7258e4a9496285331e160fb429485211e063c1c3448e1f019a23e41c043ed823a3bc4040803d0a26030477b80650a663c2c96392c5019a0074782852f0a4a3c0c783868926460e0690f8e12862b0e042998531256a0e041f5811d1de20f940608ef70242047c0188dfb07da19ec3508f030b3e0c5477c459f83ae00f4083803303ea0ec41b4834b0322146c41285d91e0a4b3c26d86dd052d0c5638e831487db00cc1c083eb023a3bc401e81d701823bdc08f81210b3e14c443883e500621a8c18a8ef907620fb2351c0651bf61b743d587610de2296477c459f9bf6) (q (ReplayFast.packedGroup 6 0x148609f8139057d147602d8eba8a271b5ca014475826a11d227ac49909e900360068517281913fe0e38053038913d64199606897f021425f44ef851a52da273c11b23f9004600892e289ab1b8c8aa83b4897b1c149684493875257a2241c4490d82507c2764481822e0682057c053015d060e096839103061fec9e3447fa55a123a23ed5572916350216ac6fd05aa14b4860404f809e1ee421b86cd0d8e377a21bc7b9086e379a235c74d280d10de32587b911a110b601a829b05420bec0fd4415808a039c0d69351031d0fee2f2867487e31c1414c83d505a904761f9940b023a0fbe1d0838687db19d433c875d0f4a0d5a1f5c44f0ca90f0e22e8158877b0a241da4381911612aa1bec64109121aba1b9d1b5230a0ec487043718e160b3416b87a707aa432c286436987b20ca48cd839b25da105a1b3c43109b50d861098f8886bf00cc0108146862b0c54097813315650c56579812d17d10c365cc8b850a862d7a05cc0b91ed23d441538f5e86132c6c0968c20860b1e9420b42f785ee3e6c843817f1cb90bde17b8e4102f2402217bc17302e23b12178c3d108310bbe0ef951a85db077c94242e584c2107216cc3dd08310a5e31f86390db50a4ea01943104c2105a122c4b909ce2052121c1032431090618f82151f0e0a3449581af068d08f609a93dd0b15086e384867683e71b3432e41ed8e0a0a6437e41d9899643e20eac0ad019603f42ae829c833b03f405641918e1655d20afc75d0eaa0e12090c7090452584a083d02d035a3c5a078c3dd083502e605c917d055644e205cc2ad055244c205bc1dd0381020e1ec960e809f12f451f84f51a5900e626280138e06208a002c0130009003e01f84a3163d001677780050b39003624e8b1e800b001477d826b1dea097c77b8039001a3c240118069001e1eec783800b1e1619fc867882910e202dc05c82751dfa013c79282f31dfe0d7c1f7404f86e6003e0028efb04be3bdc0068f09004600e40078f251d2a003478480230072001477d800f1e4a37dc0068f09004600e40028efb001e3c94289825f1dee01941358ef51de619fc86792dd1db63c2477b867f0e1e02141de8f050a521aca007c0051df6097c77b800d1e123bcc16c82f505e60bbc7858eff1df219fc0e9884106d1001621b800f1e0e0404724800d1e12008c7798069000a00e478180f1020e013c785852701c20bfc17d83011dee3be477f808303ea0d2c0e9919f10524b7428d8817108a3c140f6880103523bd4510826f1de221bc77e404f9e06003c783800d1e121cbc027934909a9013e007804e820f003c7838f031c92003478493491e02125c21181071e160c343f492ee820f188408080c081e304040068f09004601a401c86810cfa3bdc78582ff25d10306293855a801f3bcc0078ef704c6004cb238eee801f003c0098eee801f0b74724800d1e123bcc0e8800f1e06145c24d87c4801f3bcc0e882dd00ca0034784873b1c92003c060937b25ed030628a8e1a801f021470d400d801a3bbc10d8ef2801b1aec060859b001a3c1c139800f1dea3c2c2db93491e06099c7808e771ded00360608ef3000a00e46fd800d03a6073c77f8ef10b82170c7818a491e0a14ac6fa85eb09a64a141e08f288183001401c8166801b39b4060800d1e0503067798a491e0a00140608f0100d20144ad1851700ce1eec01c8dfb04e6059c77a85b90b5a59149c58ef88183145c731800500721254211827302ce059477a859b06b611f444092a50ae6105477b406187ca107201ec6390ced00560b381650b5a16e41b8400f9e12003c13d8e131de6004c3ea400f9dfa003c08087d11c25004e0029308801f149c314855a801b001401c887e8017040c46740059bf600cc0908f03001a3bc40918125000a144c28f851b1e163c142f5854d09b5001600580f1000a030477b81211e060184777803d1de607440ba800f0482384a005c00501823bdc0908f0300c23bbc01e8013020e0054785868900163bfc17982f91df63be4184834b1e0e20b444193890d2e3c149048f00820f037c00280c11dee048478180611dde041c05b87bb1c923c1c77d823d05ea0bbc0af8f0b1df21fe4344881e802b00140608ef700c23bbc01e810706020bec77f8ef903b20d9c99c4013800a030477b800d1de20184777803d020e17ac78280850026005478583011dfe076499440158026003477885eb1e0a176400280c11dee048478180611dde00f4344800b265a3bfc36f82f91df1004e06f800500c23bbc08380b70f7639247838efb047a0bd4177815f1e163be43f9888f002900160608ef702423c0c01c859b000a1eec72480f11e0e3bec06f8629047a0bd4177861f1e163be434487dd14d20052002c0611dde260c0608ef702423c0c0028eff00260bcc17c83011df63be4785808303ea531a009c19100260674785419181823bdc0028eff02423c0c0c880c11dee003477880611dde018c01e803106d2246477c81f107864b0477a937d054a4a7477d41918d123caa002c1211e06018477780c11dee018c01e8367032207547858013258e4b6c96e81f30d0211e4784842d000a387477a41f3807a030448b8ef683ab030477b81211e0600f43448917033b048478180c11dee1a24387800d1de200cc0418085077a3be4782852b0bd6136c37a90f48323030477b800d1de2) (ReplayFast.packedGroup 6 0x45ec16c868b115240ec1f2908110ae04440768423007e28b419193329f73009400c814d04713ebe0008fad8b964bea7d1c32b05293e862f8910a9f2b17642694f8b8e123d027c4c6d713f93e0e1f180ab0e160b5a7b4c22504f93d960a183e1102226ae3af8354933b11e44ca89ab00de01ac0348029003211a44ce844d1da605e48484f5f804a00640a48fbf2ad53d7609492829eaf01ac0348a351cae3d460bb8e789e9f18bc1f54f4d889a53fa7a5c06f00da3d2631f871d21e920fe31786bd0ca9090646988dd10c220fc42a82409e8b15b48f84f338f020a5c38e82c90d713cae3da8d1692cf259c58649718aca25c2794c7771a051ade35b8eeb2be64782793c6f70dfa0bec01d49678f6e2c6a35bc6b712ce3b8278ec7b719a93c5e6618f118f663302787c15b046e0dba48fc70708b617f448f4f0b8eca52347b24997830e18043d2851091eb23d44cb41ab835606bc0d68fc8835700140d58f489e1333543658ca29e0f51dc6f2933f1bdd23d647a81b103563c9a782c83f27f13c0e0498004854f0a9c7a54f0188d2119477fc7071c013bf65e687b317953bee3d98d2497cf200409a8be69df33df48ef84e323a122962f3852b2b311c663da8dcc8a9f153c452851905c21cd438c4ef79f76168646c85a09deb47bc2cc4ef38f6632922e1d3a50b863c7427290a29de30f6c20d454f8a321cd42a749e787b6107a3dec7bd13ce19da777c1ed0a5a42ea76dc6290aa93b564d192a10709352e29695f6927b022c49e4d3183ba0f044c34a0d99c234c42268d4a93eb4c2450686a2900b44bc7a782a9226d1efe980879288431d9c9b6429587f20f441e341f5a3ba463c36f91d683c301a40268f1083af27d400241a796720e44594406587b240240d3850b1dde0a5486f806b25120d641aa9159065e075c8ce8af126fa09547b8918322c601040d781f500ca07842108df883c3042c04087bf100a41440f041d7a5120d541978eef03ae07868d981e102c9075e1aa832f06b24a2480481a70a163bbc14a90df1daa3b6c7b881af03ae460c9bc80db02c93b6e0d380551db602b2777d0091d9b3b348434edba20a402407c8eda834f0f841ac822525864024882817b1d8a069c0258601038a03940b790869db705ec76241a7834e070276bc3df1dab08941ac41a78a1640241f08ecd210e434c0d34ecd82de4412081c1030ab53b261fc80f087370ffc1cd841887d7113c9e983ea9d57143405d850692ef0d7c4bb4e99a48e57fc254421b8452086a74ac6c10c5e109a749c443249539de20595e69cdb153435c4d999b321e6a731c1eb24fd39760ef81a29c9322b49414e25922a4bd270fc71d1045191eabd80370c8e287204dc01b0135387604382cc9c370de41664e198056051a093c161024d384e0c585631bf749ec7194df7826a34fa6fad24513cd36661c78d3fa7ba4a0a642d60d11512bd657a812f025a2faa60fd35924e130767e595ef20891cbe60e90fb0e5e448a60ec73b0e5a43f260bc44d0479080e13082030599304642485989813162c5fad2d70fa92f9e96b834697931d643a9875f1e7d2e069aa8b0e963f1ed43d98d9882db047c0b64a89833e17b253dc7b71ab129ce2a285411a7d29aea55926a8feb18fc3fa48fd8f7223f208ec3350239259e24d896692971d9c4a547df87aa1f7a534c3db14f5260e28c933a898f192c263429181b6260a0ebc1d70521146e28d8a7294cf040c060446b8bf211aa0e6c51703990df63c3837c94b317f4a4a4a5387423b3a10cc63f043129260d5960483b71c0486d41a783b6069a51fc6d9223d28c620395e294430f84ac24a0d866a563a4e3c6cb17011dee3bd8e2493071004a7c4957803a294a49cc3d1294910e621784390b310bbe2f582ee92330164943491788221ea2482ca312381233e31786bf119d240ea9591e891fb031c47dc70b1f5922064408c090f6e307247cc3dd0d4923de29f88d1884e1124a1c48cf903e491a451c83d0569220e8908799220922065e49551183e0eac4409551183e17243cd8bf50b961b6436b8be71822289c60b4881aaa21de460f4873864228b2438c81f1c5d217e125824f0e51211e3c294090662101486348458e163d02420c1292a5920ce12792e2905b1c2c8614829a9be111c457888923c9209610f83fa903f4eac4574817814e53ca401c70907b60c4c9f54801826a162a32bc65727aa1f523fdd109211605d476447f98c2e186407047f58e3a208c37f8705134516b62ca85ac8fe7016c7fc459f8b3e299c78947ef9fe24ab23f4c3ab29451f960f5815b03051f7602d8595248a05323eac31f068d1f46a138a108f9f1b64a0147c5a1e241740ba8e968f8309f417ec2fd04a51b8625c89570dc11eee1ff83688f731c0c7d6403d8e0200f23a5c1bd0df20f941de471587a23b32378c32112011b46a3786568d5f085446a884d1f5e195a355cfdd21de05bc82a46a9aa1e33d42248d348d4b0c6420f46a38b6614e234fc35f0c92496400f8146869f18bc3b9874a83fb0c7c1a741d58c720764383803d133607f402a82bd03a91a5e1ec93828d031afc49c43678a560d9a0cfc1df033d19f676b84e11da9170e9d290928b730f84ab545ad80b649e4234459f811e299c82482ad20d5167604782a922551536956848a8a63007c01881488a532f145dd844f1779))) (q (ReplayFast.packedGroup 6 0x1e8c17387810c7e1c7470f87610f621be490a88391e6243d4132826113cd0b9e4db820b1f3e1b6c0278463133a113c87289af05ce3284696818b15c61ed42fd8d16887f268422790e505cf0ba40c587b70f6634642fd8ae48417082c25882e70ec61de429584d3087e1d8418d88f309d6336c6488ce519ae337c67085630d7a18bc25e8b43103a1ba443a8c3124de177240ec7a927420f745dd8ad30d53085409a865689d714ac269843f004200d43bc8763011a13ac6758c93097a1aa43748875139a0e9c38d47cd8f6e33b2354cb4519de1ea41ee93a115aa02d45de82350cbf024c0c58a5c89d712c432f8d071a1a3424a9b883f11b62274275808f097a2d24049931115b1197e258865f0d0f113c2b187970f9a22a232fc52b09a610fc01080330ef21d8c25e814f0dd2207443a89cc829f2d343d493a107ba2b7432f814f016a3c0a173c9b70416485417386870c7e485438e90f51cd2099404686f90a561c6a343c63f0e3a43d4734826104ca279c4d143b3a9d22262173c20b242a26bc7cf82e70db6013c23185630d0e32846968d251a3e1aa43b6862f21ca463c1d98fa68d0f158c17386db009e118c4ce844f21ca474c8c788cf0766062c34389bb8f66349a343ce0d0c5e3e9c4f186870f521ba48ee48cf889e1bd664e86edaa7e20fa173c6f30dea1bb47cf86db009e118c2b182e71a5a349468f86a9119e18bc3b68e0d1a023e9c18d938c85cf1b6c0278463133a113c70690e523a6477417389a322de1a2464e818b13c61ea2173c44f1c1a48ba105c20b13d60b9c25e84b319b632446728cd71686337c67085630d7a18bc294c9bb0f6e33744f6852913fb0854099865693db33842e48cd90ee6337c31783d9073627b461844b393d612f42598d0719d63434684953713f320fc46d87b7116234142e4924719f112ce4f584b313ae324c67a8cf1168a18bc3db8ced13e3172467485650ee627c45de831f042a55224f8ccf10b9233a43b983d9073630cc4f6c6f102b61ffa4ebc779089e26ec6928797115e2364a0b89dc9377158c3cb88af1152236445a883f193a2d3c3db8d130b9226ec5e38215026630224ddccff07b20e6c9298c3a91cf54fc4ee44b393de2d3468f84b30f6e34441d5880c903b347c4f783a70f6e3444406c60f0e3700043d284b78d4a577a259ccef19361d8c3d493a107ba2f1432f8add0126062c51c8e4910190b9e10589b713d6118c4d7804f0db626747cf86dd0ac6113c8c790e523ae12cc17483b1076647343d786ff23ba18b432282e71f4e565c8e986870e363c8a174c44f194632743da88cf1932183464a420b84160ba43b18779117e4e2c39184bd05350ba64db820b137626bc00b86db009e118c174899d035212dc6498b450316024c87290e71e76137c40e90e8896f158c22791cd21ca062c4ef83ae802f1e0400b42e988c6013c36d899d1f3e268c36e8563089e473487291d722de12cc25b82e9075e278c4eb86eb0f6247743c192cb23a61a24473871ba88a1c6a1d7cca11a5a34941d7876d1f51278e3d983dd15c9277e3d98ca293af38343d449bb936e0f6c38284632ace1d3c37b871d0e42013c36d8e0f1c1a138c26f8dfd1c2203f42ac420b85f2082c3ce87050f5a00ea4dbcce70f6633924d7cd0d13431ecc687499d9a4226563d98d1e84170be44ca87af04152656917874f0f5e1bda4c7c29928c207b24c0c4611d1e16624bac0b5128a015401e496f87ae57e4a8f496d842a29b24b4c4b1282524fe19c832b028d21ee000887a92433e4467b48b9800249d2438c7230f6120963d2896c8d170004412467d8e0e486a239c001027e560a215ce7902fa05dc71d8e57073f04540b3435d9e7a059a162c63f0e0a1bfc4d19376846319f47104155893245b2077c63301dd035e72f8181208901be95c81ca80db05e40bb8e8080d7108c2294069884621b202fc2310e12561a014c7030bf24e82013c3dd083d009609783ea80331d9c2fb87a88003000421587b50f6e0554543400180020e3c00c87b324aa0e544db401980020e3c00c80250b92017c92a93ff1342172c47986d9133a26ba012c001071e49544dd4019804a0064013860d1485009e000838f00da017c2cd815b0052009c23c8f4b14f1009e4b480d700d601a40138a83053a3e8c4eb828d1c9e174c02f80010bee01bc9d0406d80da01a41898f6880df01ac24c849d02fe0d742ca82c51f3500a6000806f00d601a472c8181207d006600085c900be01b403480290032172c2398a15147e11a4519839f089a0d8c0bc8e9a88e700041c793ff00be056c36c839f8b9601bc035806900520064234835d0c5211cc9b484a31cb10d761c78f56864711343178870804b0d6c02f800106460e4400088f30b9201bc0358069004a00644ba898102b639642e5817f029a3e5a191d48f131d08e604982b480bf08e402f89df00020e3c97d89fd0b92278c2b0925527fe26541c8815b0eee3e244b78a3f13e20f644f689f90c5e0c8c1ae87c311a622a4508917b041a24fa191c06d00d601a47268181206d017e000838f1f5a27f41ca925513290006000805f117208e63d989f88223056c18e947c80bf000402f85c925f5017e7d7942b0002278c2b08921075601bc036806b00d2017c01280191f720e7c4ca815b0eee41748418e530b9e08e409481491ebe) (q (ReplayFast.packedGroup 6 0x1b246868a53187e0e4c27582e71bee2b8a275c6c91e5512ce2b183d907360e9461f841907ca12cc7098ae289670f641cd8c3f096e3caa236c3ff29f90ea61d283d910710b1664d86c919410496005899d075204946878d2d0ac60b145e6831f064e2d5410a84eb0966114423644eb8ed61e04693862f2a9111b63d88419071e11b2259c5630966310410a820787ca081c25fc4b71f1d081e572892103161f541038e32896f0004200840307ca183c6fd81891ee912ce10a831f07fe21d4236838f083211461ee8ae51242062c228446d842a54845368d2b0e3a349a193c3db064e3e3c00083db179a27fc68782e715ca248423686110c1e3eaa236c18b0806068c0a58dfe858b34b47c78d2d0ed20f641cd8c41064e2d5419085630bf21ea43818d2b0c620a3423683e50c1a340c3bb82c50f862b94249c8a914ed11b619083b510ca23bc3068f28864f1c2c8fa8f8e824b002c4ce83a9024a1ecc6868bcb0ac60c9c61f83ff075e10641ed83dd16a62b8c10a818b026a11462ef8e750fa90ebe1c795a0864f158c3b88393148e0c963c987bf121a194488a42e781560a3a092c3a90ed20f643d98d0d0ac60e6c61f83211e5647d4381870b1a522d4c318828d024a21941dd83b503160f9457182c5874a0b62147c61114c507a6127821883cf3c1446e414f87b20e6a092c3210ee223ba005c1250016053c66d8c9119ae23cc2b18cdf19c618c44ed8ce519c21af438893fb289a1e6422887b719ba172466c8773058a2b4c0c58a7724fe546445788a903d2079c47188e90f861a34a5b8327064a0a3c25f42c587ba009cab583130e19082e00084190806318c20f414f824a002c173814f19d63434a9b8d0b0f6e34144798d0d1a12172435e8cf90ac251320a7c2e7024a002c0a782c50c620ebc4f08cf50f6e33b41058ad5031611b42b285c919d111b637091f30e1e232445f887510d60f947198c32875f12e434342c585ce04940058cf3288623cc1d7420b8002183c3bc876307ba55ac38695db058a082a1d7cd290dda348a173c1250016053c6838cef1a3a347c3db8d1105ce51a4464886b075e1c3c45f887507ca38cc61c43afa8d2232443588c511d2230c45684b90ac61b843728747051a0edc5a683e507b6183420c8cfd074e48cc5e242e793de1d8c0c4818b15ba0f74ab5820b0e19053e47983ae801726dc7cf8125029e2674227800b1a1a34a469685630c6220643c789d1276a083418d831f24722f2a005c9a100020494231899d089e0b9c0118f070d9212e43db8d190c1e135c39b87390e5647548d291d9123a002a173c44f05ce12e450b846d0e62264a173c7b31a550b160ef955c8417000430785fb245e557c27f8e3f2bba4ae420d414f993e326c64b8ca11946158c3649506824b053c1058763058a0b9c0928ce519ae337c67086bd0c5e4fec24984eb103a12f45a1449399ca02243cc87b7101a3372092c20b0ef23f9c25b87a7029e082c16284b319e233bc3cc849308320494ad244b78416053c16282e7096633d467584bd168a1f346778cf10c5e27c467a44b3829e082c16284b3089e12dc6868d09107e236c45893c3135d12de259844f029e0624a7544b384160b9c68f87b71a22172467e84b327fe0e3c1d393df178912ce0a7820b01121e640ef860f03461c6c1ee956a85cf053c10582c5075e3242162c7790ec618fc23b81df266e1d82105c14f04161c7431f87810f62079423b95a5266e00cc3b096190f3a1bda105c9b71f3e013c4ce820b089e34344738d24841726ec227883f2a7e26820a7c20b0ea21d5c3ad875f05ce22940a7871d1c3e1fd400b89eb058a1c1491e92ad0b7e14bc3bd414f84160b9c2af814f19b613ac66f8ce10c5e339435e8cd7192212f42948b42829f082c3ad82e7114a053c3d186fd01161bdc39084b6829f0b9c1d7820b114a1d44259814f19d633bc25e8589168a1c8c375937905361ea49d0801f07ba2ef405a865f15a9053e173820b0abe053c22785a9097a275c68493b3107d16a60a782e71a1a12f44eb414f84160b9c45284b30ea212f40a78589917e48f42d4843f8062545a0a7c7230dd60a6c00f8031029d0ebe64d86f519250b9e105875f0eb61d5c3a882e70e3a0ba445287f50d724ab42dd8f328753277c65042e99cd2086490a87f485cf26dc7cf820b009e1b6c3ad855f08c60b9c3d1899d089e4394452843f0dee0ebc3d791cc85cf082c02786db05ce157c231899d089e43941748d2d1a4a0ebc3b6862f239a3e9c1ff8321187d0ba64dd90e5107e1ecc46d8d0f1162062c2c489e315ca04a40e242e799360ba4649420b85ce23cc10583a909d733943db862519b90ea6173820b075233bc678849393c2324c67587790f3e1e8c25b87212a3a14ac37d887507ca3cc430d8c33092633a4190886b0aca0d3a249c6fb0dee0a243ae8eaf09262ef21d4c2e709d6113c4678d0d1a4a158c3178797115e22a446c89dd0d764ffca0183a9187e50bc5e548cf85ce13ac22788cf13f234224d7ccf90b92267e3db8d04919f082c17384eb13ae22763d383ab10730c4c20f46f5889e325c37a8ca089d7082c1738c9b09d6341a25bc0010f4e0eac25b44eb9a3e1de427593ff074e2f140998d9889d71e9c3cc841907fe30e43db8d110bf6172456e841f19fa58b40c5827902b6267a173c20b0f3e) (ReplayFast.packedGroup 6 0x449e49a18002577a4cfc0011e15191e00086469233000448c47f980021fe21fdc00107f5139e00084e6857f000415f499580025322290c0010a41264e00092ba92bb000476e49598002582a49bc00114c1130e00084c2926700047ef4921800256522f2c0010bc9239e000933c919f0004715466580021992459c001298920760008c6290330004aee47d3800253023e6c00114411eee00095a28f73000490243f580020fd23cfc0012afd1e76000895c8ef700048ca4739800255ea39bc0012ab91cc60008df8866f000419b46f5800227ca376c00112b11bae00092348da300049a646a980023dd2070c00101c100de00080368d1b00048f7468791d6237a2c4c64529e913ae41687b9098d0ee68f686b88017002c1dc8cf50c121f321dcc00b09d617cc2c483b9076e182434686871a3e2b8c5a986d11a5218c41d593ff0d761bac3548bca8dd717cc1db8b531a520a341ec814f083230fc1f283210c260ed43758d008da3132c30987030c2e387c68089330dea34942b08bcb088618bc3b995808d0f002c2c484eb0c121a341dc86d127fe1aec37687b70d0d1bd638184cb0be652a42ae46878be60edc5a58adb0dea3454343863107b21aa45e146f589961c0c70f89331a262f0c31786a88ddb002c30484508d1b002c304868d0c264d1c68046eb8ac21ddc3e9468d8b12002c27585f3076e0ebc1ee8609077211443db868796963454318828d075610641f283ff186e0c8426a87110dc9197e14684d489d713ac32f87cd19e9197e27585890016184c34383ab27fe1aec346844f0cbe34049e188af11b227744798d248cbf113c3db865f115e236441f86e591e6344a368c3ab0b111a3667287b719b91a1e2288d1e8cbf4f0c3db8cfa8ca334b43048f8e8b1313ac2c485bf9f1e34b22c4c4eb0a6f1ecc79544eb8c12002a25fd43f29a5124e43195fb03890ee60058ca10c12079a1dbc70b25a10b1609a83931a7d08fe151853705f21ec2103c3e3015608fc0e484b12901030e31f95d68017002c0618207192633d467783b9177a33ac1628b450f9a085418f87790b9233a42b2849315aa062c096834710962154430834f1f0e0edc6788cf309670f9400b4493842a0c7c1ee956b075e33cc318828d283a20ec43293f91d5e0c0c49b42c58ec60f6c16243b999d60e9c1ec839b083230cc1f283b9168a1f3419085f90b920e646748cf30aca16fa1dcc3d90ec60b1638591f50f99081e061800b040e0b1468f43af87ba18041cc42c59a1a32841628b530ef20ebc5e5831f026608546cc83470d76212c429865710c222c431686310c5e48cc6948d251a021c0c38e874a875f328468682c516a627ec3bc83a707b21eec20c8c3f07ca0c847098ae30c0213ac1cc85cf097e34a2162c76307b61c2c0fc91f515c6398c68b4207840e002c06183af058a124c2598bc116920c7c0998215068e214446c8a11077112de3818f528967002c0618207075e0b1424984b3096e16241738e6314ee04bc5e18b4b11660c7c10a94108b130f7420c83ff0ac6162432685a98f6e2f0a25bc0010b9212dc2d483ff10ea54743088629083a14eca4e45a98ac616242d4864d82660e4469f45a9954628ac5df458996562e6c10a813317ea510225bc5f927fe1aec2b183dd05b20e641ff84b7187a2cac5cd863113f912ce1d580c28927341c5e2856309262b740c594da89270f741d5841907fe12cc61c42c58016030c10383af09260e9c1ec87790f7610641f28763058a2d2461a83210b12342c38191f5133d1626318828d09aa1c441dcc8f31a110b161d383d90ef21eec20c83e50b120ee416282e6877317e42e4839907720c842b185a91c262b5c57085bf8eee18c414693068b53158c5a88a8f168e18c49c88a7687732cac55b8c3d031629dc1468a23077116261d383d90ef21eec003841907ca18041cc84eb0b9e14a419087b71696345425fc28d076a219425f88ad1eb914a63db8c3689d700041d383d90832100420193ff0b92009c0b582790c1e11ec7ba81392b4912fe00083d90832100c53a93372526186caee4493874e0f643bc841907ca1eec6838c390ac60c842598add03160edc4308492896712dc228c7b71a210ebe64d8c971676158c1d78bab042a04cc1d593ff0d76510445788b311b2215436843af992e1de41d387bb27fe308c35d83af158a0f641d3856314ee1edc45788a9193223642fc85c90732325464f87770c623eec3e1820d0636254a1d7cc9707b21de430087bb18461edc64c85c914063252103c0c30ec6002c1ed870b23ea081c4cf876303f21c2c1ed91f505ce0eac162832787fe1062173c7b715b50b160c587b7186e10641908a7707ca3212103c70b0ec60f6c8fa81e78f6e3262092c1e71f75030e7cf800b024a1aec011804f058a343c6518d2d1a42158c1738c1f018631041938b55042a1144690804f1a5a0b9c60f8781040e1ec420c870f0e3a0e3c6959511051a359a103cd211a5a0b9c60f82150ac6081a193c3271945030e000878107fe21d41d080c285cf158c1ec839b074a310420c83e505ce384c57242e787b20e6c25f8c40858b013c01186bb058a26543648d0d0ac612cc60f82e716a608541d78c3f072624d4a88864d24d90ebe0008d0d0f020ffc43a83af018711b475688332bce1c7491d80c32462078c8ca8f5885cf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f3c8c488728dcb1fa41cd43e78a52002c1cd87d305ce21b437283e70c2e0f641d388798d4a2682372c3a70b8e172c1ec87b7064233ec6828419031615941f28e3310d60d3c372486d8736002c2e58f6303cd0b9e1cd800b0b96003c17347d380160e6c2e584508a63062ca8645298a521f4c1cd800f1a3e2b8c61f8bcb025a0e8c1ff88752806528c20c86bb19420f6c5a982150cae18c43178d290e3a3492294c7fb0fa60e6c007845105ce14a41d183ff10ea500ca5186bb08320f6c29887b719322d2c09682150cae18c431789f31a291fee00585cb07351f4e005839b0b96053c2948c3e88533a4c480439b801e002c2148d2d15c61ed468b85c51a020e6c77e8397025a1f4c61f860913c61f5e2b28d0c8fa72b8c0968d01023a18246508d0d0a034bd42b28453831653ba1cdcd2d0016003c57183d9073630fc1ca954f0b8a34041f283f9194221cc42c88631c66062c215c6091a1910a64ce800f00161edc3d98d1915ca171468184531dfa10ac6208391063a1ddc214884b10aa215c51683e50c12343c2b287c3069e18c469380171a5510ae572812d0b8a340c1ff86091a1e159408e8ca3063e10ac2ef88c3109e0d0c1a3838f2c66276a229c3d92a9e27fc1ec839b1882002c2fb93a10b8a340c0078ae507ca0fe4651842b1c66219442d8873071e2032215c18b0c12343a214cbcd025a4f3c1a48c4114a6276a212c53d0f610bbe46988cb2a490a3e3818420848715ac4ca420b831637ea0fdc35d070503b638e81fb091639a2035c057257101a649e87b0801f003c3f4800f001617fc3b3806909d62672034c00f07f23b2c1ee800b0bfe1d9c3d480690e1a01ac76481cb262204ec0a085950b1e065443d80ed0f0617540f7c60f139903b61fc8ecb0f621d8438e86e925a61f4a03bc61b01c101ae1fc8ecb07ba17fc3b387a91d9203ec95c89c5271e05040ca881111ce1d5c39087b080d3003c1898ec8801f07bc00585ff04160f742e385cb051e1654007931105de14241219264801f002c0f7828f02860f7449385ff04160edc3b381410ef2163c9b385950276171c26e87a90afe029427c850126b64c2455b93ff083e10644d084030f5e14bc130800f00d601dc0bb842b1cf639cc74180691ce101de3e287fb1d823afc0348e8880d705d40bc8a35220643ac88091090f8a1094436400f801e396472d8e611c963934214886c801f28d401f806b10f21f5c007807701da410a147c20b07ba002c2ff87670f520a3c0c3406b88a601ac212909a8417002c0f78a3902860f74493814102761de42ff85c70ece1ea42e5858f151e4c4455b84190802569417787af0c2e082c386803b10f61bfa55bc3ab03dd2a8e0828818951f002c51c81ef02820f742ff87670f524ae493241118aca1ddc1c881109507170c118817906a32a0c1a884e109be3db21a8d1b909ca3dba118c23106a2137c2728e2295073dc48e384e3237529e616d9152947307bc1ee800b0bfe28e423b81c494731de41ee85ff0ece1ea440881cb00ae119c95c843501e2107c1ff83a71fe107be53c800b0bfe4c440f78821027628e45414a8787fe001c40c4a83801607bc410813b14c6175253cc00b03de208409d8a6307ba02940dc80870baa1e0c30e861b0d5220643d882f50835298e1ee85ff0ece1ea44e7931114bb18243089284939f49cc052860f0c22038440c8311139d288628281ca90430f742ff87670f5220840e5850511fd20861ee85ff2b860a3e0e2850508ee16620f7c3dd001617fc3b387a903de0a3c3868a5d02762884410861307ba290c0e348218ad61e0c0a0814302760f742ff87670f52021c05892b910f6184c06580cd01e24e3401d83ff1fe21ebc4104a6187ba11b252ec3dd0baa17fc3b387a90ad6204478f8a47838a28e63098a42851f0a3c3098a2183de1752147c28f14420c4c51c4a438c3a4a1251cc00b027617fc9888a33ab4a03c2510c00b03de0f742ff87670f52021c05182c7083617544f8c61b10310a3e0f78e0703de002c2ff828f13e21662147c00b0bfe0f740e5828f07ba002c3b380a908ce11b4084428f8016050c1ee85ff0396002c0a183dd0bfe1d9c3d482cb204507be1ee800b0bfe1d9c3d4828f14421d5c0f7813b0c1218443d69285139e4c4407d89c494474a1498841ef87ba570c408938f0c1203240f74a2194460f742ff87670f521c34510813b028218242c7861124e621ec1ee87a92bb600ec3b08a391fe24cdc1ff8a32947349cc43d860f0c22208499b87af14674c4495c89ce9447050c510c3dd0c1218440f74a1582523892501c4010e6d0a3e147800a93f3184440e428f87ba17fc3b387a913f2182414749f9a4e60f7405189f893fb184439b49f9858e106c307881893e71c7468949f18ad617524f7c4c1020527b610a81fc93cf042423349e38eee04424f0c71d23f5276e4ed8bcc84ff0a0c13f80511dd11ad635a948713bf3fc42a649dd8eb61d7c73641ef8bfe1d9c3d481ef2b7a07124edc21516a9275e9ad82c7050116fe0ee81c483df17fc2cc8807038a141402b81ef2509002e00587e90b7d14c65e187b717950d5e2988356823b18243c2940b023a18440d049d18f6630fa2dfc1f70a6e16fa4e6cecb13970c6447349bb8f66345a0dfc1bf03420ce44e549b7874a528a4d7c0fb016500060008ef4927b) (ReplayFast.packedGroup 6 0xfb636781230d9a04746f18c811716331c5c0843318264f3c42588611f0e062c3048dba8247188c090812284031e741f641238c4609644ed86bb0c46096431b8c230d9e048c063811d0f6a2e0c63c8d4704022c2c0498ce9a4c2062449c4a43872e2e9a091c62304b2048c4edc02307da281c94a897788b20cb456241238d76188c12c863718461b3c08e878d13b60f743da820115aa25dc10694d70baa17fc31b87670ad64e3430987dd038a048c52149db8d76188c12c863718461b3c08e87b5170631e46eb8d471982080456a8b0b051a4f3c049885124c220f40c4818b056636d4106856d0be25872311c6cd13b5090e3b3824286d70dac3118ed309423b7a64fd5891d8a127c8e0486d81fa4fda303c5f70ada17b4303886c84b3327c09082590f1a07dc3c692aa99c71d9466fc70723e92f1e1468f5a84b3327c12c8cdf186608b43c686bb29ae38043839245178e00841d28ce185b2009c91592b90ba638fc30295a499bf327c12c822d074a1aec700870729ae49141ec835900b6052266cc22d1dfd09663d982590f1a1ed40fb8d1688eb0624047931084b31b3c3c682590f6a07dc605425984b21b3c64f811d0f1a1aec3da879108ea08344bb8c478f1a07da4bbc0c718f22e0c6eb8cc128520a34428884b107a21849fc89771d5d11d6a6b81f708e92f1e7808c4700ae570a23ac443018e558ca8042598d9e327c3da879108ea2acc5938c0b178e08bc12c8bd9016a024c66c4cdd8212119266cc3150296001212cc21f0c1e2c9c44087810c6e1d9435d87071fda32148fa83d1176e0a84146860d0916199c12b82591d52127c8bf4bc7964e2acc35d94d71c021c1c5ec8df5128a024c18a800488eb1aec08e8c9f0d9e1e4431b8cd9041a337418e942910a622c423a8bc7041a111c57581350e2e4a0c69d86131a8111d67f6844308ea1e5c9238b030c262bf266ecac108ea110c2238fed1891336635d94d71c02110c3838df5128a336418e83152829336659b8ac119b2312266dc7971801336604981350009327e00586cf0d9a35fc64f8da10d9e1b3408e8c8100461ed46e6860f2c4e304c1ec83a510f1335e6368135277d327e00586cf0d9a1ed43068dcc93b71ed44ed4c978196093473e4433a62e304a08ec0230d7604743b287850866325c31c870103b6572c23087390ec2516c3464c9b822a3a7a64bc3ff192e1e1435d84250f62032c12582f5074239f264bc11d02bf1d940af4c95999a1b1c6504c938d8e1b0c5a94c918c1e0382642c4571fd910ce2198c638f1a174a61ed60100e61c842694c35aad20522618c81d1de1307e02a80590395199e31b930d085e521a219c11d00461aec2198c35183e118422c8739143a199c6184c398d761c1c46685fd123e572c3099229264e4d3a61ac60d18671e342eb4c3187422b5c1ff81bd10be09fa5a5c7071695307e60f811d0d7619e4338875d0c76008c5de878502c20ffcae94c2388b63fb260fc7a508d9302656e86c326852b765e586c718310fb611683ec923f17fc35d8707123e204c09d8adc97eb15c45de4bc7872e540a5e2c5fb249d2f061898026977f2f6444084b9180110ce3c5876500461aec31c87011056076c5a88e5128b62ef44ac895d08660cc47934bbd845e087c01b43ed80461aec33a83ed177718ec31e8ac495bb1aecae58765004619c43ad875515b92eae09d881096a31d9431c9576969f4fdc1694b4d88c217925a5c0230d7619e422b86f4969317bc3d44b47803a02c25a2c52b07111a7e34f8094871315b42f88a89022e17b21bac37507110d8619883f3018e502c527909906c12d0e3b3856d0ec12cee026859892431d9c346892086eb0ca41ba8167022a0d52562c14515892cae84381751d891ace35986b10a5e57aa570c13d057d2b7648c859895b70794070411d823a27d6366800a82bf0e84127878907fe20cc0af89f495b31ed46e94ad78a6621d256ac39718152b4e3da8b0a823b04743068718823b1c6453087b3161e36840a7811d182618246638397025a14046dd445388a64bd2562c13d006d2ade1d08a8f86321072178c3f305e128e6ad5838c946b14cc49949ff827600024fdc7b3161d1c663d9871893e704541c447178ac204d438b49db9a221b3c6e6452187aa569a273c3a50a160cac91c821d045626743b484e713e62654290863f027a276a4f9c4e728b1278e2ba899493b70cac1e89239074a08ac921850b022e05224bbc30312ed267619583a52bd125de1f280f0836706cc00181b489270c840ad8a2d27322164094849291cf0c4cb18920090470e9476b42078c02081a1dcc3b9104521b64bb94e28ff7024c3e9c18b24c11b9618f85a9851a079a294d38b05410f161fc83d10f0a0f1443a44518c62219443388d7107a23a432d892b09c61b9a1e2c3c5149d0f9e30985d4876304b4712439b851a38d2173c7672be1079e25c856503164afc2f141838f6a344a007c3e510e5002e294800b0736003c0c18ae30ff6345c0f38bcb0fca171c68041e780160e6c0c1800f15c627ec2948f63074e0f6465085c71a0214c4686861710f1060e005839b0b8e003c1f3839b0a521fec17386e508a2060c1c885a88307079c1ad87d307ca14e43db8bc319f60eac09693cf02b63e4c20c885107160f6c41e8183205a2d2c0d683b112551f4e3db8bc319f6)) (q (ReplayFast.packedGroup 6 0x153e6408d7f2c4e3682294cdcd0d7e374a249d62f000911ce3d98ad288bf1c2c215c5fd245d0fb63da8c0a87d31dbc3b88c5e87bf0c74616419b83361d7c71c419b833617b2089c11305090e6e3b8942c83cf1db40f343578eb62eac2f242c583ca1062111cd3103ba05441aa4183840208ac10e818284030f849738359027e1e7a0c1c3e108e61e7c1aa40f781ee153a091c32d06ad017e3c686bb0246060c027805f0246088c0c1878d009e08b435d82c507c2117c1008efb0d864a541d28a07065e561c09f87b519c2345a100c22d00460802162c22302461e3402781830ed21aec16283df0d86324c694839b19ca024c3c89295074a1d7c3ac875d065614a4a7883e907d90e6e3c6839b009d0f7e0918efb0447048c3c6804f03061aec111805f87be0e9402f42238246060c3c6804f045a008c35d842b08be088c10083e1045a1e3494a83a5140e0cbcac3813f19c1117e01186bb0e0e204c22f87cc88571b3c363812317222c4c0c1878d009e37a41cd8d5101261aec94a83a50eba0cac19694f1192a0a843c883e9928a2f1a1cdc22d16960cbc94a423386420e6a0f3c76f0ee231820c1c1230466079c00581830e121d9c77d86c30f6a096468b41838c0e060c675812303ce0fa41198c090c0e060c77d86c3192617fc69485c51a020f740ad87670f5218cc08e800b08560c741c983ed051a124c1f280f10d1a0c64a6189c5031203949d6867f20b1181e11981830cde048c0f382c518120fa41c986cd0d86324c6948ce50c66024c2e28d01279e49844258189285e181c3eb46cd83ce048c77d418383ce060a337c1e7024630241f4800b04661aec383845b184619e4316820d0f6a24d43d98d17187218243eb8d0083cf048c60486c70d9e1b3411981231bbe079c7c586cf0d8e048c3668ddf0f6a374c1ee842b0bfe1d9c2e287a919d619ba0f7c3f91d9206540f7466f8d9e048c08e86c7190e369c0ad83dd17220e4c6f486cd1bbe1aec64a828d09260f9407882d929620c4418c8275298610944e2875501ca19d47279423093e41ba215c45b123d079e09186c70d9e1b346ef82330ece079c38487b51ba609662fb922e83cf1b3c3638123162604746438b91046609646a8809319d21b3c363812304662c4c08e8c871bd21ed46e982591aa217146d38b9101260c7464a828d03ce49846df81890c0d096636786c7023a321c3da8dd30d9a377c35d845b1846204c31685c5041a24d46d385650c1236fa119c1230d7608cc337800b1812096438482290cf2110c3c782c506260f8c384842a8f1f048c1f4831d072614da35acb4f059d19be1198123023a1aec36686cf0d8e377c60c8c871b061d94384822907260c7433c844315b214dc5e28b128a6f04d4a0a442b9f060b5c05495c88467048c604842b0466048c12c853702460fa41c9800b058a3bec3da962b0d86345c4258d2907a21834304893919c649dcaa68d0d031247cc672442b824630241198123085614de62380c688571b3c08e86c7190e0c741c98d830d9a377c5898ad9026a50541e8844719c63542162cadf0d862b8a119c12318120b14119812304b2048c1f6812307d20e4c77d86c3026634fc21543ed992a1b0c64e43e9823a30ec3618c3e858b0b140918c08858b1b1c36786cd0466048c16283e907260c746ef8d8307ba338c6a884472a010fa636386cf02460fa2162c6c70d9e048c1f68393162632546c182c519ae36fc3098da687db1b1c36783e9823a321a12cccf10d8633d2119c2230307048c0c186c31e55088e09186c70d9e2b62091c2230242048c00542238246047400582590ece008c35d83e90bfe0f743d987b50f22345c2e287a90a6e050c1f68233044619bc00045378f661ed468b860f0f021e3477e8ceb1a0230fc1ee800b0c6e328435a849307ca1a321f6c0230d761e74a6b43e984b2048c00589db07d21aec12c81230f1a002c219876707da1ecc77e8d2916a63394571831d0b8a298c3048d01194216a468643ed824614da1f4c123023a2742091c3ed02420fb412c81230d9e1b3408e8c810bee0f6c18983a9072a304c1f48b0f01e20f942e28da109263b2466346238e1610821f4c31d072a4f3c42588570b8a36841f48a2c84ff09fca6b43ed82460fb467582590ece048c53183ed9042048c12c85f70ece0fb41ee953b13b6188a346c2d904ba03c2311c2590ece048c2fb882107da0f74a9d8637023a008c35d87810c1e17143d486b50e36092412b94d708c21164346911d006d0fb612c83ed13b60964367812310420fb431b811d0d761e3c3c88623170222045938bd9176e2acc190828d0b8a2fdc0f38cef8c1230025c0c6230ece0c745c08b1715d61e0430785c50d6a2bf411b815b06de21644608609102a2c0a5c0c767170204b43c0860f0b8a1ad45b8823702b655025c0cb810ece024c09692610312181c3c0860f0b8a1ad411b954102b632d40c58d9097030c743b393cf0f02183c2e2884b0d6a34ec42b8f0e8c47322c59b8ba7189230b4560831f051a171463281e70c1231ba1f6c62307d920860918821170233ae30783f912722736764819513992e0612c812310421d9c531c3d10f020fe449c86090f6206fe0ef81be90431aec12c843302461e3431183ed104204ec531462384b2048c2fb876700460f641d2860f0e361ea2219c6371845) (q (ReplayFast.packedGroup 6 0x30e630789a082931f0420b411b8ed20524197811b24c52be6007838f27452b7e02d805d06b11b7e7768ee50dbe3ac2566c52f1e6d2b26386946b0a11000e0019106958f45a490f814506b1197e64f865e92a31a940564905920a25449e58ec495271654522c45518711a1e22d85548cdf07c496a8fa488431c1c210465f9d8e472424e91c28c871edc63a46418eba1904321850b958a0d52007c5cf001e174a111c7111875003e0078c92820f1504468400f820e0e9c9ff86bb1ec6003c52283d911e628fc101841907ca088c2858d9d16de32cc3198711051a13541908c5e8a1737cc46988cb088a2be454a84ef159111160978a1884470f643bc83a7148a10641f28f6327fe080c9508a3f11e6041c35d800f126a1584222953515be30ac63e8223166511162b0815b0eee41b4222850b12c22b341468a988a1722bc45488e310ae21cc64e44458c6211348408fa706361112083c3a727fe3d8c0078a4507b2041c6268ca9064210641f283a711e6080c6af865f16c1041e00783a7148a24d41d393ff1ec629141ec88f304061064950850b02b641b40838ac7051a2a4a285cc53184a2cbc07782238d0e13ba083cf6307b20e9c20c822327fe1aec20f850b1fc209b433781068cbf18cc388865e943311349e98a18801f003c649ca3f0015003e1d383d91ec6291466b800f15fa319465a841907ca384c3048d90801f0e9c9ff86bb148a3d8c1ec8561001e2b04567815b0eee106419083e506da21644558c9329be2c3c6718aea801f15841d393ff0d7629144b0944b1152215c7b183a707b228fc6638c81001e106266bc3a7148a24d47b183d915e6315c6b18caf02b61064111902d031618246b64cd18a4a3152665c53f1ab13156081841e92a3254424a8ebe987711e499a4b4b8c62113461d450b87b21a5c285841e96130d4c1aa805924392bee17a872895e3056c67049c98a82111c483450b8a160d641118af10515267622695091c5d2036336897712a50d5e2a08356884737bc3db8dd886d30e9c40693ff0d7626742e38369074e171c6d58b170846375c0f589351916056c7f0499d962e108c6eb83a70b9e361ca518cd11cc6184c6e1480d901a108c4ce480d829e20321b4d4030efe0ca48cd83a707b20da41fe825b06e927169698440901b203421183a70b8e24d447987b718ee37446cb815b08f24b2c841499d8f6e3452406c4231019208e4e28358901b23cc51f880d0f6e35d2406c00b101a1edc6e5480d889a1edc5848dd1025e1f369e9883e84070f641898823133a08941018ee6884717242e58a450f9a322c6c38dab1a52108c2b0877702b6161445488b50b4a11e44798de88f9b0e9c2e485cb148a24d451f880d08c6272462a8cf30f9a35f469984492101272651f880d0b96291447983a70b920f645a589b70016160c20c86cb07ca272457d8d3919ae3692406c5cb148a18ac1d383d90ed220348fa49c993920c8c42c88731995338684590870e6a41d2414c54110512d2e6ee8d4d1b3e34745a586c50a8233662238e98948b0e9c1ec919b01060ca43bf8a4528060454a4f4cd7825e331635e8f4e86af111c09784af2bfe162a110c5e50e72287202ac9b908b60d5a000c91b1372116c2fe87072b664d3c02a8001044202b406680fd09b6492264eccc701de3312611c56d184610c42f642ff85fe1ec2103d2830f2e04a41034c958e121d949f146918d220d8c2d24c938c6223544808fbb063654a2642c6311f4d31fe22d8fa098770c847d34c3987860d52611c56d2b2530263848ffa8f733d9403e84590f712f1e48d8a711777050409d85e4975704841148709163d108e0978b16801b108c0064b81a4b24e325a7c61d00ed2d2e6ee84791a392c7e16782d7228658c20c9c169032605aa570ca7113722eec48d42b381260a241594adf990231f463f80ef18bd28c63b88a3087871d7c1e144e787a6139a543c3f9150d13ae30084ea95b30f6caaf46f586f61bd2569c391279d263e1ea898e86f718ec642416d86f605b252cc56f14b10b5616a86f885270e8c1494a758bb23b0a522c329148928c61c995408093036c518404380860122006c49d001913d601f84f48b3b0c0c2ce401187420042079c0f31e2927763828fd4916752ac45940ef8ee603ba3dcc7b90401276e36a843293a346f48e184952391271602d8ee6926b58bc0b4832f14e9247e36a94d691731b5466c48218eae2772101c053009a080c13e48098f0e1d74410879e873b0ea41ce47d78e4a268228ec5612a0d11163b4851d290a3aea1cec44506521e241ce824f07fe0e12222c4450c560f643468c32888b0e9431583d90832100c3ce832f02ca528c95087b30d1a1f5c3da8b1f1706375c63c8cc102b60e5422247d7874a18ac1ec84190f3a0cbca5192a10f661a3430988090fae1ed42398b831bae31e466093e11b6921e62b083210ff90f861f095789043122435c4731958a1cc41ac47d7828617fc03e83e1030600cc52343c3865a2b141e1879e8f9b056c6b0479d8f021e441d28769247229d43b0822b15c11e461d283d90ebe15c42b788b88f1f0c4c143472793e206f2367c3f908491b362fd95c3022e4c42103c443040d1b1e1eb81ca880f101caf346078f02181a361c3211ed51afe60f82c385864a8a346c3a50cff183c43c466f80a63b9a303c7270d61) (ReplayFast.packedGroup 6 0x1e7c24485952b720cac06680dd0fea2d14a5d44cf85fa1072186c24306560e941a6827d028a0a1c315879f0eba003c2aa86d50912093400585952b72107419e89a3028a02d42ca80bd120a0794070861301c6135c36e84cf061a0e5459b87b71661133e75e89992332451c65483538932452a121c13d028a18ac1d2800f07b20d4c94a8243043a121e36d86b6857f1e1c15f86b8885f45b48ba84f522e10f3e2ca95ec877f30740bd8f2c80f701ec72f43a7a27a46844fb437f8a8e404c24c901886eb128c24e91a2847708ec720436393aa28a480842c58c7e252a05ec80b058a128c24e91a3231602f48a242c590163af44cc80bd10090806283913d06d50776019846880fb1ebc404406fa2263b640ba9096801f003c162806f07b20e9c03e85cf06ea0e9c16c92730c02080491592e70ebe1d742dc81dd2622141427c88f3138901f603e8a931ec901be00782c5074e01bc1b180270bf60f641ac86bf2b850d8e007813f058a01bc1d3836306eb4ffc136802686c70e9c16c802724564b9c2dc92b91c7e07760ee8609266d01be00782c50b9e17fc1ec83a702864e847b28adf00de080a162c00f07b21da41d285d524e617ec01385d302863d940e58adf178a2a4c95c40d780fa050c522409b9a5a339c2a18d18801f0e940074083abde397a03dd0a90946425a007c00f07b201ec3528ac680f7003c1ec80d706c6035c278800f045a087403d862b0136020c0148703158901ee03d83d9001e035c10e8375058a0a1456f84f10a1610bc1bf8e690d6d0dfe01983d90ed20ca41bf895c86eb2b7c04684310a150b164db800f09e2035c162862b07b2087456f850b0c8a4df437e86ff0e421c6a162c0d7001e165404140d780f60dd4278800f07b2076c06b919b12a60d6414382830c561d7c196800b028a0c4418c850b04a60b148f684cf099215641b540d780f60f6410e80d7077e053c35b437f86fe105a1dfc07b01ae0a1410e822b09e20dd400783d9077e325c31587910a160b148f68e68858b18fc3b48441079e1ab43fb832b00761bfa06bc4f101ae0f64007821d0456023428584cf00f6076c8f684c90632156466b40d786320c4410e822b00f60dd4278800f07b2053c31587910a16191422082c501ae26dcad742c58c8a11041ec8487058a03822b9c70318690dd6112878e80f713c4007807b06ea15ca2e1c7b7191d15ce1ec85d50b2a00a4503809b0cfd0dd603d800f07b225dc1b1c59506b101ee278800f00f60a5c1b1803d0db60f644a9832d06b205148cd862b0a161d643af922b0b264e84382837504fa56bc57c84410dd21ae21bac261083d0d8e03d822d06ea0f64315868d0ba901ee278800f07b20cf43c688f3147e3d9c4bb919b12a648ac1ac89350c561d7c3ae832d028a164c2e585550a16327c25e902104c256bc06b807b0015035e8f685c280f71104482852302aa1ba464983631952035c03d857292ef09b41014597a3da4dfc4fb44f189e2165c1d4919b07a60f6433f436986d23a5a421c17121051e761b18523aa9631342914597801e165c1d484f100ba17dc1ec859501060d541e9879f15264e8422c870c87a70f4c003459787b20ea4278800f0bee26ac0a28597029e210c116821d0f3a1adc9d0897715911e761ec800f09e217dc4d5814f0c560d343ce4977a3da335a421c14f07b213c41d48769083e1064179822d0c56100c6744597801e13c42e583d90b2e18ac33f4597845a0dd636d825b06e913c61ec800f19c2254c1968359028a0ea48cd922b000e142c27889770b2e1154a9144f187b2003c6708953065a0d640a283a9233648ac003850b0eba1d7c3b485d50b261ea42788a3f12a2327c3868509063213044d04659908630ec0bb85238cb23962278c55518aa13c4291844099c31754670826d27fd338610185d48a171e7c2854ac58b2e11549ce8ac4935726ac2cc4c358bfa143a007c3d90ed20e940078ce112a60d643ac875d009a30d2670c00f074a208e1ec826b083d003e00783a507b2107a007c3a5001e0f6418c8313062233848cd8123104600f4679825305061b6c2e7869719f3183c5434cf391e6174a670c5d304da50023fac24d01c2133c3fa4c9f91e6052257cd1ed0d321bfa506c03d0f7601ca2e1d37f0dfd0da68af849d22c50b8e17d829a84070f641d3841e8237016c23440d785c60bac75a400f801e035c2e983a507b21e6c3ac86a522d20d4a06bc00f07b20e9408d400f8ba6003ca00406d80da035a007c5d307b20e942e786a519e60d6477380530042003c101882319c248e4196919b0c561aec3b4836911e628fc247814904c20c4400586970b06100c4d08ce90a562be40aa83632a96170c5068d4d1a660c8c69c415582aa327a679c3d904da0e9420f4cf18f661ed46eb469d8d3a1532675c7b3189133a6313877b0e19003e00785d299c30f6449a83291611335e1b5800a856f0adca6c437587b20ca43c4838507fa0ca43c4837499672e643db8b8499533a3474884951d15327e7508e9b092a3a720aac155094612748b5415582aa45c264eceb7092a3ae235bc28505fa105a08dc27306b20134773400f801e0e3c08d93fe86d70dac35b4c9382f23134aa54c3b9ea2552a57cc5090c1248a208dc3d9001e0e3c47985cf15f228fc35287950236006c61d4c4d8946126484e4c3b871e)))) (q (q (ReplayFast.packedGroup 6 0x9ec79c89f70e460a6c0188147034a38b41bb81050c221fd21bbc1e70f26244c444890d112e213429a87b311fe24641bb8907122d246657e8b1323ca2b8a48bcd511a7611e467242d587aa0a6416a48238f4e0b5a1f8c9dd00ae0fc206fc7650ebe1d6431c87011e4e30f426980df00751216380803d0c724c6c92288230e46121414d8a0c91ff2c9c54e8e17166d22e683183bb06422e9a43dcca5198232d466691e9194102be12180af01960a8a438d4a108260f1a012c0250e7e12fa437c6bb1056017a411d60113ee0a6c06f90ae8d271a4c3508cd68f3b1e142124435886a1e72406c43f04091cc614687309013062c8564487890e0a82206c78501b6103421248058e3a58023facfd70f211f5e06494928df744f48d086fa8f732434225479f8f66351a1dcc63f07710bbe1778fba8f3b07fc87147918e461c8407046658eee19923c7cc810f6e31ca3b4c7b517051d16a688d2c8e63062c3a2423fa71608fa37fd0b714c91be620095e68dd30eec7ec86bf851201ce25880728d7337543db8dec8d6f1edc6e746ad8f6e30b234bcf1d19851a363c987b3121a32bca1f8ca48ccb4c94a7346598cb2319c3b98c888cb31dd43bb8da8800331fc00046458bee56ca320cb73012634f2315caa30835185653d8d488b731aec0ed805e885b0a449bc42e98e0a10b417445599902056c6d043759d7a0dd464e45478ef64882111c5610642088a285c15b09eb11e484144e781263ec226bc6fd0dee1c8c9bc44cf987a10c403944cd8ad6304217fc57717010bf69f493f284a7094c17e82fe8167506c4d792b7016602d414080cb003e094a260d1fb25421ec2243c29b247a21c2242c021003e1c8c390829b09a61bf2216ce1f0c7e1e0438e8265077243d4244961a88174d3c029819d015a141c06691f887c31e0c2e943d983ae3f3a1e9c7ab2c321bda09fc87b027e00da1e7c7850816092c1c243c38ede1db46ce43bf833a141a1d4c18b0bc50e9674a800a80271c0c3c0871d002647b4061432f8f020cba1cec76d0ee21ecc643437d8e0647d21acc27104ae08621aacd2b19ce12e4687434d84ea386a197c63f2696268c358432da27a484437b4083877e020c721432b93a64882194c7a70f4a14442878e870202264a186d3870a1d0b3e3d387a52c2e1442161c2ab172d0afe322813f885a04fa141c9050f3a0552121cfcd059d08b636b836a84571c0c87c82e30ded08964b5828d13b1026e8f3809a843b1c0c90d420392ae05920c1c0330be21344544414f8d361be20a2c311083904fe26490f8827b4a0c6c2413980da3b1c88381752111048e3db8db6801f0e940074077859a0b5c3828f3e801f003c411807681af425c24a909e80ef0f6420f800f07b2449c1ac400f829e01dc1d282d903ca01dc1d280d7004e0b64179800f24e60f64352860b01c1035e31580d700ee0e941ec8183044a0c4c01a83e10289035e06b8a3f00ee0e9406b87b90bad035e03b83d9074a048c1aa8143001e04f403b83d9074a048c1aa813f0272035c1e9800f04061da436d89e30305048e09180d70406175a0a2cc9f0bad048e195832f00ee003c1ec85ff0286291a06bc12301ae0e94007826d027b175c3be879a81af01dc1d283d90bfe050c7b28adf01ae0b0c0e54137889211345ab4123874a01dc00783d307c2175c18c89f10d2d02f6482807d9926196203bc0770c1a003a03bc3a5001e0f6403e877d0b8e1e6c03b919b065204da03bc00f00fa1a5c2008403040618ac18c807680fb053c2eb807d0246003c2b583a507b21da43158a930b6a23fc09e80bd028a24641a692ac828b0e941ec895315c20cb436d86b706220a0a05ec489061901f609183a507b218ac549807d017a08b410e86db0d6e0c6490c8cd6817b0f641d2862b1526003c2b5895315c21d7419683c300161b6c22086b713de0daa03ec123074a18ac1ec8a9311fe04f40a2800f0ad61da419e88b909ce2654186864100160cb41a68441099213041d4839d054201f405e810304c20daa05ec00b19a2254405e8cb280fb18ac1ec807c826f2c24a4f4123829e048c1d28137001e1df44bb879a82470e9409b800f0b8e0f641ac8ee70036048c64f8319033f186c4d041378bae090c3158319026e003c1ec83a5057e0874115819f0a150afe007813704860c6431583a507b20d644a981450f3e067e24289a0826f175c15f8243062215541d283d906fa0a0c116813706aa002c1e7836a826f0f641d2824306220afc1be8283043a18ac115850b006608b40278255001e15ac18985550ed21d643ae832b069a00ec005836b0cbe25642c8819f099e1bfc3868917090e05fc09b44879d663a8c737886f1da10a0e4a98283065a094a1bec00f06320c4431583d904da1b6c1ac8953101a05143ae803d0f3e56e4a5d84cd0c2a038215fc62b074a003c1ec82bf0912175c186c64112960cbc1968730857f175c3158243074a003c1ec864112960cbc196873100420afc12a826d0cc90afe1ec862b001e0e94320894b065e0cb4398802104860c642aa83590b2a247c005836b04c21f5c15f42438bae0e9400783d904860d64503821d090e0f641ac822b0c560d543cf830d04b60df4267c7af08310c361ec835500fb01f420c4243801e0e94121832d069a09f426784d707520c32278c705245d135e3ae81450c56) (q (ReplayFast.packedGroup 6 0x8437649598c96180a211ccf10845060e2b68182923317c46114415803e105225bc63f096d23c63b394a6904b1e9c41247fd8596275a3eec00f26cd1a2e26e8a74878b0f14a054451842a1142191c6cb06451056016868a871b073c20a425d84ba0e32163c291058e2f123a0c1cb022e5692398c7b318022acc0c58bb68dcf2c945ea8aad11022ecc3988bfc8d9b15843fe46678f66304a25fc7670e0a0962227c44f0e8212fa31ad3d514ad180e224800a86030c0420d45839fe23c622c0c7b306290f261988a39079109fe0b8903e815f014c05742219fae00f45a880de82631d6c5dd881081bf118422c8220801304c406f800910ea0bd413f853c890b17fc0a081ca88e32d1c14843cf8bf60f744da427f87421b54127827e85e30ffc978400981be0bc4004438787e656721bbd5651d3e0e0a178c3a101bd05161ff8875028a14f2148c5fb0d9a288a119c3a10eaa1d741ff83cf084904c611980df0c720a4401e84591fae118439c8a1d02620e841ff878510ea30f41c387d703c624f2119c0df1fae00f431c829108c2116439c823285231e3409885d6841f0f749f141318c7200f47eb80df026211642308739041e08ce3c28b42841f00f41d083ff06ed04c606f8a53026107be1ff8ad7032f1844618413181be0e8417886090909037e00780df02570e543d98a4281bf083c06f812b0cce3f1206fc12b1f8a1ecc107886f001e037c0958233032e17142c18ba7118e30b42258e25121a04a43048130832f037c119820f001e24e40cb847103dd083e0958fc501be1d942fd94050256182406f8233001e21bc10787b30b062e9c4638c2d1c4a112c094890d0c1a04c2107c20f03dd08ce095899f1f8904ae095870901be3d04301412b8256037c2c086350c060f742ff80c70ee2003c43787650b7a1ecc3da8cf11a8e33046da8b8309720a343d482910fba247c6e9863304661b9c478924a8fbb51ec334919685230a4414f463582561e341f3460390de003c09585bd0f1a180c09992aa8b031c0406f876507ba4f8c17389188257037c3b2812b07c63022095c7b3025511c60a0927329463b2413b87dd07f5083e49c94a307f23b240cb831104ee56eca6b86750eaa1092095c60901be267c43787710f26242c45a8857121a23044558863109a003c4ac831d2c6a16042e2812b28ba04c61ee88c110c617ec0e2818903de04c47c38cb9194a12d465a413196ba2de425a8b7082570c74426864b172a29fc6e18dab278e04ac098815b0aca50a469485a51202083c23c84710c6916061ee85fb12d64f1c09481c5031226ac7c381ef1972264c6528caf0b0247ca0f7c3dd0bf607bc0e249ab8266361a4acc3dd118222ac2fd89590b8a252a4accc0117b22fa44ac8880933f037c4cac7650e022f124c9ccb90f2e32ba4bbc3e319291da63d9876892d72e545ae8b6712b22de24afc7b31705257666d8be892b351a4420928292af1ecc5ec49538f662fa24a1c135141241343c949358ac604d4a38962a9227183c70f8609215d228e07f82d68e37228c42846eb8a8252645e140df8f1a1bac2eb86eb01be1c24900837906260484401914304fa0e3c1ed800f10de1d945a487b3062a231c3c9890d109a22ac38d887ba78e0d0c8238c568e372fa49418c008dd7037c384920106f20c4c0908803228609f4007886f0cce1ecc37583ed071e112c18983db1286200c3b28709245e17c41488913111224344318289062604841ed8bc9054618f4a6594a7088621ec20d83e51d5d1bae06f87090eca00f42c8922e8ccf1c243b282588c070c741c986910685037e333800f10de037c1d9c7b307da3f141c9844b121a11cc42683930f1a58ac95540df8f66199c06f800f10de0ecc38d86eb0c12180a375cd3518921bac575471b987e33d457186eb872658ac348d28d0895180e3018c8b18ae2b0459b8c6f088e12e43cb94cf2825180e1c9844b121a213418a93c687672fa45598bd91796111c3048bd918020ecc30146678cce003c4378691065a112a348c66708e6199c486884d001e1baa333c7b301be003c43786670c120a6a333c5c50f66037c007886f0eca1b54b098781123e298c30784c10cce2514003871b071e097422580b9121a213447f429b8b8a231c46f829b1aaa34ec6a08bd91aa231242b283930c6650bc34848df95822c0c57e8b1315662c5c18e85650c660e4c3fe46919216112a14dc5c5118e0a6c225893512a622dc46f8397183230045fb8bcb174e18cc2b284790d21254e2e2839712950a6e2e2890d11820a6c4a5895118de20546324951909a2b4a4a5c8c118022fdc5df91ea85370a6c486493591020e4c2c14603964e2efca09429b909a2204569858281bf0a6c49a80df0c26180c3808765144a121206fc29b0c260a6c01e845908c215ac31c8fd70eca1e0ca53899f01bd24d6306829b85361e3430485d485370a6c48cc485122f0fe41e887010c72528c4af841a853700f43b28701053642e23fac90d109a11cc375c7b50f663f145698c0a8537003c14d838f0dd60cb63da87b31f8a0e4c605429b87a200f441584cf12ea003c437832d0dd60a4414d8031034a11cc2ca828a8dd70f4401e8459099e1c0431c876506ee10042c683d300750dde2678f3913ee1c8420e83190c221baa196c6d507a2118426787010c720cb4221897512be) (ReplayFast.packedGroup 6 0x28b214dc44b121a2354012864b0f6616f45ec943f17d20b9c14d870511022814005429b85ce2e9c5ec890d11aa192c386829b05ce192c38685c517ee2f644858857121a23545db800b10e63a541f2801718310a6e1fc8017074a3062125c3cf08e24a12012c00f0256009410bc64b13e9084638e832e804b003c0f9824b0ece17f4a038211004a085c3d987b51f8a4d8c5c142178b7a0846125821103e61d9c22f421184221ecc14d87b88423092c3b380250dba1e3432585c500161ecc5d3821114c6182449c8bf70c221b6c60c92e5034211e4019815b091e427a108c1f3004a092c2e287b3174e52d431884dd13162c9c5fb8989176e112c77b828d0642243410b8211120223ac2b385690aca1b8c448900c84971e3412584730b7a092e12583d107f252ac33386110c1e30c2125c78d049611cc2de824b864a0094318824b0c1a254c3b887b3176e21e45fb424b8f662e9a012c1f3004a1c2c12587670855092e012824b07861ecc6c38943162d0f0e1ce878d08e60c9630687b3118e0f7c1928943195e0c54712432595e62b3c57e83250d990ec638585f9143648bc3a9874f07e90e761fc87de8497180c2de40258d0200941ce8cf103e617f43b38703144a1da410a87b504950e762de80258d020ec4012839d0f662e52012c1f30bfa1d9c3818a250b8a0e743d98b3f153a00945b843b18d0222043b381f30bfa1c0c51286090b8a52d4225890d10c623043d983c3176e2e9c5fb8c010aca062c37885e3117218b41d846818cce1a043c6847388e6250c95546818cce16f206ac3d10bf24a7c3a687530e060fe45008295292e1ec40ef86f30ef6151c28380d50835199e301839d0f662d9c4a18a9c8c0718243d985a188962fa4600890d0ac622ac18a858487eb0a648428eef25f20fd20f9c64b001e07ca2a7c033034107ce2a781f30ab31ed43cf454f93ea153c0f985590b42000c1068ceb063a1ecc49d8d548ab3153c0f985590b42000c10687b315d6005c30483e507f2350496c8ca48ab3153c0f985590b430e4c675455980060834675831d0d021ecc6a8424184823eea2a7c95703e727d409581f28a530164389814687bf0c7c1ef44bb873a2e421f4ce6729c907ce0058003041a11242d081f287871ecc55943b189620a2437e40af815e57621cec6af0f710096096876f1c49000e0048003004a1c62174c18b0369009600489f50f6a0094529800f00060ba41cb87f508950ba6001800f297100960078003001200943da86c9023a017c35d852918162e0c63c878104321c7410a877107260c74a0c82370f624f34425424b8f663304463832d0f7d00963da802500060e5c225890d0d5e257a012c00f0b7a000e0018a53004a0e3c001919b00120ffc30894a30c1221d455b824b072e1c3c373897f0f21092e1ff8ab70c2218341cb878507fe02cc43a811d04961d9c0fd8425273e1e42125c7b3062a30645ec8f4f17d108ce1308372804b000c1d0811d2336002401283ff0f0a1834a5180b307861ecc6638c1307622c3a012c003074204748cd83ff0f0a183452994a30c123974059802483f70ffc3c280b310ea0e84391824b046607ea012c0090f1a002c36d92cb2282470c01282150f662dc423c8b9081670e8412788332aca3a7a012c6090f1a1b6c39890e08007003c0048003004a17144fa87b30012017c35d878d18262c3c6408559025a28c411b8219009d00963068009004a199c3d9854e804b000c00489f48007002400185c5001e00943d9868307d2245405940258012000c3d9800f004a0f6c18984bf05d2079c4638793121a2354426839d142e180c6248ad315d50e7658b8ad319150ba600781e7118e2e9c3c9890b0b8a215c20d8bf707ca0fe44398bb6804b079c463802529a60a6e0f3884d0d5e23fa012c1e7118e2e9c3c9890b0b8a182445a8bf7274e3002001c00f02561ecc0078009062a009425d800307b60c4c463841b07f23894346400385d20024007802509760c540a5800305363f4c10a800b16ce28645ca429b801e0c540a5829b07a2298c1fc8e0304ee106a174c009001e000c1ce82e913ca157e1ed867e897735fc4a18b0e85d300240078003073a0c4c06c860905d10e761ce844f87f2005a1cec02505370c544638915053500966098be9156600945ec4003801e04ac00141e7872a290a059cb0f18262b4c6404003800602cc25f800f0f660e743c9890d03ce17141ce8793121a2304426860911be04b45698343189231bc64587492761079e2e28609129502ce00780090896243442688ab016628f43d9887b182502ce007844b121a213445587b3062a21ec5f4844f17b1000e001800f0255000e62381e700121e3436d800b01663dcc76d92d30006274214dc8ff069208549b841e78896242c45a890d109a002414d8c470b8a079c3b3800f0f1a1b6c05986090c221a8c3d7860f0f56104c20d83d1133e02e417d803b0abe163c35587b3097608544c944bb97ee49445d3441386320c4416880e085370a6c18c8311082612ec3088c90853700243c6800f0c1a079c2e9829b07ca0fe43048793121a21344b5899f8f6623fa4b5c1e70f26242c42b890d12d61ecc4c9cdbb19022c3c6d08531198d25ae35787b3176e2fdc4398ba6853717dc00787b10c12106c3d2896b0f660a6a4b5c7550eae0f4c37b80350066))) (q (ReplayFast.packedGroup 6 0x5c482140eb8922123c06680ea831b0634247437794ce233a130c35f028e1ce44f9425f92360022112c3a1044a159c3e785d4849f160457a4225874200443c2856710ea0ffc56b800b06ee02cc24880bf04c2097c533865e829b402480184952009051690f8047167503161128a84802305343c481450022093c36a930d018a18341ff8613246220ca062c0d301a2033c0628a2f07fe20ca0a6c14500223f5c06980d1136500460078011028a034c062808d010e00bc015801b12fe0e5c53784890b92171c2ad8a1f029a11a4284813306c6282a244c14500360314008839714de487ca0180d301a2033c1c78a2f09120ffc2624489810e022c354825b04c212244b14145801e0512376c765038506ae0d590bd03564e547d946e78e1200f4aec43878be60eda123c7090452239c1238313100658442eb8803062608a4110838708391b3614494b687e71d8c0fc43358e121d949174145871e3b3c0a24127866a049a172c2730ced0956a0d82868307349c6d48d8529be354a0a2c38f0ace09540c18145137509563da818385ca060c0a28d188307051417294ae828b060c0a286cd15a9060e3da81458d9a0b946ed86cd05ca30840a286130d9a0b940c180111bce0e3c6d78d8b0d5e0fcc70a89bf1bd9060e30986cd05ca00446f3838f0305051617286cd0dce0e3c6e387650f0a0c9ca5186af07e61e943d38cd5163609540a28e630c722d446c588f10ad60ccc4c086ed1e4d1b9e0088de68d5f0f74193425587fe132412a86ae8d9b1ecc3db82e5181a0e3c36683ff15ae18744e5841c8d9b00446e7838f1b36060c6bc856114c20fcc5868dd5251604d49dd41838d9a1e14a518a6107e6060c0a246cd864e0ffc26482550f4a1abe0f195c72c291aae36a863706f6573a1f9c3ff0f0a1b541f94131969a04c20c1c56d0be21c0431c8b430306260439c42e591e60b920a7c63f1346053a0e1c60103850b961ff8875071e051439182e5156e2d3a172d403071e0b9230fc7bb0a1906de92f81b68a8f361409a8b1488e3029c082430d861a155221cc4391ce205e481a41d7800a075c1568fee887305dc0c08e4a831b0d7c21c40118a8e192c00780110112006c01580230c3e2644a0589d90d5649cc4a48147025a06341ed831308e620d4106847115090636043801b005a02240c6823511e91aae2a380110c3e2992354c25b04c211ca30fc01111e6034c06889b300220234015808b071e0cc6a0183ff261257141c183310df915a60968a9e802315a4008447590a2212c41e8861056a11d497945c183164bca1bfc289011e4c7a008c38f00220dfc0a288f30bad0fce4198ee30b8202ca1bfc3ff07e61874355423b86fe08ea1fec3db10710fce2e7801187fe00420fdd3f1142100461fe80110b8e1dfc479876703f50cc6130830485270cc41f983d105250ff61c780110b8e500c172c87507fe1c8c12a8ab70ff1095656b83ff10ea0b9430f416386be2962008c011071e05143c483ff106604e62d980b28023151c1c78a6107ce1aa4357816307fa0f9c0078a5310ea3974ab781e32c2a004413082550d721b346ed86bd02711b363db8cd51636371ca9981eb1011058e1fe883302c61752364cb8503d62a7a357c3ff0d5721d455b87908d530f44423468d8f4a107a2a8d5652611132656b861e898b55b4a5f41fb884a10340fd4489901605e42cf42e585ca55ba22ac703019a13142a88eaa888318fc24484c908aa1102340d191107d148622489031d29045619a81150a41090610a82408ccf18bc32b4603a28a451c24e8ca88137026c6ed8ccb1a590efe2fe83bf1869151e2a380d1003600b4529864b001e08d430192730006199c50d87850c1a0ffc05984248ccf180c2a3864b14a6006c016800f046a49cc00180d1019e0234015808b071e17140b3878510ea0ffc05995c521f214f2301c547001e0e5c9cd45478a8e15a61c78567864e1e842aec60d07fe2b5c3088ab703f603822a3c00f072e16f2290c24f28490676265855d133608ac00f819c89871b6c1b54451851a11447c341278aee049a242c75303f102a6054848489771e3436d447381163872238c6310cad0cbe4268863065d10ae38192210dee43e4052893c88531c742d780c2849309244bd4217801e02ae10b80aa8537192c00540ab825602aa0c3c6db040102ae05587670536009417384eb030e273c30483f58c220a420c3c29b004a0f74055828f030e106c71681bd0c3a0bd429e87250825061e01280ab0ece0a6c2758e2d0ad60b9c201840107ba184c21483f52b4a04ec0c344298c361aa21fac6010a0a51921e7c3f9081228d43d840ab815630ca1d2c4cb2a3d02ae012829b0c020f3c055870b262218a40ef83a529e60ec414843cf804a18243078611082603c45438ec9014a0a421d2c60101564c440ef870b24e6130c2f5895b01e20be42a343258c0202ac38583dd25fe480214dc02508962434485884d10c6215c14d86af0f660c942ac8b5d18920c4c9e3813307490c9646387b50f66112c48686af1216215c431884d11aa00943c6943f064a0c4c1d292ab1f8a17fc173831d0e0a375c3188429142d0e961ee85fb01e23b241f283df065e32bc61685c5145a32d2192c0250c962d9c59b8b8305ce171438683a506490f0e3c88520865f4bd442092f2864b0c745b884bb0966) (q (ReplayFast.packedGroup 6 0x3c60d8b93199e062c15a8029033237ac09e8da905f632240078c1b07220faa0ccc6091b820bec644800f183600a458a8b930336333c0c581990d85066e192813d1b521d940078c1b05f6322451285f703350c963048dc1027a36a417d8c89001e306c18e8b9300522c543d287010e0e37ac6a986110b52333ca51893907f2068420d8031067221c209ec6091b82003c60d8029162a0bec644812d15a6214c45885c502790ad6a398d528337550c6c2419990ca213c5694029876a1ae42fd83dd172629f419e8199064a37841c18851109620f4430819b00521c0cae181c523fe023c052818912560ad414485bf0f224d2a0cdc6b9172637ac1ec819b199d0e0e1928de105f632241c895108333066427b8da9067a3784a6a82fb19120c7435c8b930722056ca88884b10ae28b41f2838305b203c4072826904ee013c82a44f78332378419e94d50d7213dc27f8d850a3e0beca988c888a3f214442988d91162443c32d44ff8b8a1ae227bc5c50aad06666a982fb19120c7435c83dd172626546f584f71b0a0e4427f88651186066c667851f02520d0c4258857033212d62e28da883330bec6448391063a28b41f283830312066425a451f8bf617140e289e91b52062425ac4b51b8113fe17d8c8907221d9418e85fb07ba29f4427885b28524f1c10681292b8617140e2935b1b520394516847b07ca2f1407892b904ee007402b81310ce913de6a982fb191213dc427953089ef15fc35c89951bd62e4c43288c30336333c306860912725124a448dc085f70bec01586b887d72c541f5844308b608f46c243eb962a00f40ea820d1b824bac0c585651096391493b8073851201cc2f142fb80221efc6678deb07fe0fac5298b93051a0bec1d0918715ae1e1442f855125c50fae387887485f70ffc43a878505f610921dac00f18350c961ee8ce283370c7c1468f87076a06241f2838280530f74014828f064a00a460d83dd19c63784a6a81290336333c3ea885111b20a3c6c28d27089a10dc32e419b8052306c1ee8ce31bc253541478d850f7e066c6448dc1063a24b215acc1b05b20e3c07883030bf60f740e59225011e2e4c1f5828f19c636146f094d5056a20ec4278f8d06910fae5c98deb07b2333c1468a4d1f0d0f66a4184c71bc10e0e07882d90bf60f740e28129038e03ec04784ff071e0c0c1ad8b930162338c6f082150e360d221adc31301e106be47b817f07d5063e008839118b1042e0088682810317acb0c4041835e0104085808100ce147c17087eb0fce4ad43ed818f012e176426e84d28617149456d42dd8b2a56ea021c2dd055a01fc03385170616150402140d786b60e0c06b90a88707125c24d909486b7427c84e84a121210cc61ad815b0f320cc40759423091e13dc019816900f50cc6198962f2c7a446480d817b1dc10cc63cc909e860b302c35e8c0483af075c1ec4153803e054a123c72d0a9508ce64780ab190108867eb8225044200ac1d0824684431f3c38086391fae1d9401587bf044a1e2c5a88221177a15d47938fd70e021f3c015822504422ef4876825b07420ffc1c18fd70b660892110c2210bad00ae1ff802a84570f6c41a402b87420b64b19860d0742003c3df8011044a0224016808b003600ac04680cf00463f5c11a816725c6571411586fd00060c14198823313b11efe1e8846c8f731ecc0e1469187ba1bb216ac2d50d221d3e1cb801107223102348c2d5001e3bf2302c7b703850fc63858b1e85ab0a6c36c800a85370e3c9ff41c383860fc43dc41c385362b8c3dd8d2d0386017c00587010eca1ed45e28d168387002c3b287bb05362b8c69683dd0386002416a83f907ba52c216ac7bb1a5a0b5461f877100161d9414d8ae307ba070c004820d001e1efc5e542d585362984571429b8f720b541f887bb1a5a1a443dd83f11a5a06a414d8003041a04b41a442d58f7634b479587bb1a5a06a414d8003041a047461f941910a2226c00586bb00be076c22187010c720b543b38ce50bee48bc5128b5312d2135a16ac7bb1a5a06a414d8003041a0fc467a81350f6a0d2468b8853116238c43cf874f0d76047402f8c3f0016076c221860505a91d3e3dd8d2d07e2250a14dc83910121eec696883919ea0a6c68f86bb023a21bc3a7805e90730a6c68f87bb1a5a116c2dc829b1a3e06a42fe87070eca0fc43dd8d2d118e20e45128001142a328241cc45b007a08342fe87070eca0fc43dd8d2d118e28943dfc7bf19411d3e0ed8c3f041a110c3a7480987e21eec696894319e91fe614687f5a3264bd21f8c7bb1a5a00441c98c3e85ab24d468641d98e1218e4aad8299007a0b540ec83f08f771de43bf800a8d5f0e8c35747b9801e2f2a3cfcd01053633f43d989251a051dfe36c8fe68ed304b40f595e48ea30a34ada92f48e9f0c745f346278c1e184473b80e084bb1d543ae825d2b8914360e581c7022e58fa215c087011a14320f6ca5b0eba07b21d2c3db071e0c4c5d5419b87ae17d438184cb074a066c3a8875b0c4e10aa398c63123e61b8446188c511ae226c32a872d2a251aa610a86a88e27085484746f393be122a378c6cb18811aa60078ba889fb171427e888d29ee11ea34cc5091eb24d7c0e280ac8b031a649bf4567887e07fa2adc8bf0c221e42262c52f0a990ee638e83b883bb00740ee448985e622fa234cfc91cfe) (ReplayFast.packedGroup 6 0x25b203fcc4f001e2f849558779063a35dc0cc8fe70db235c410a839114d9019e2ec84da80c714fc10e40618a124d7c95b400d801a43c2022c22502d500fe2e2879e801b003401f8e97008a41740b789091fc5011601f8e97001a38149844041801e052a01fc07102b9003615a803f21e2010406480f91eaa00340d681b121923f8c4c3804d127d0036006915d05ae458c07c8f5509ca03fc8ab8063146e1f8c453898322ce1ebc07f841c807f00348ae806305ae458c0d482b501fe03e48ab8f5509ca28dc3f188a713060182006c03f1d2e03fc0068041083a05b403f403f80e20ad2006c00d007e16bc8af403f8102457407c8f55008a0b5c8b184e50b36073443e888f0fb6019a006c59b0102457416b91631d2e16bc8af803f001901fe82e804100fe43c2040d0f1008216cc82e807f82de3f8c007811905b9019e07c8f5521e224a47f180e30192025c04281a9035a176424090c8808304348af819b1eaa0574020915d05ae458c07f915700c6019c8b387350385019e03382d722c6145c27282fb21e203fc8ab807f00c60b5c8b180e305be074c079882f0fb21cec0db91648083057487880ff22ae066c7aa807f05ae458c086915f0a2e019c07180cd00a2026426e84e122c210c479c808108ca17648648595039e3f8c5248041256a459c3f5825914f102660ae80ff22ae066c7aa82d722c604348af851700c6038c123912501321f8c45389830a96459c39d832522c9091e0ae80ff22ae018c16b9163001619b41879164843b150c0e1408581c6032449480970a3602120cdc19b00c6070a0cdc0fb22ae0b5c8b1873500c3459c03082fa82bb43c414c8e96821b033470582e1021a3d5407c80fb0509043670580cd05c2459444f915d0b5e018c16b916301c613941b4915701fe43c474b810d0336459c0ae87ab2a15066e28c824682bb457416b916309ca023c8b2806301c6032470586a10d4e08748b085090a2a152431087d727fe1c743d785d90bd2017c1c290c91a7a1fc4625838d02ba4172086d0f111421f6c086819a843b179c452843d043a1f5a1b4c2d722c6382c06682e122ca018c187c73b03850b862d7869d2595096626e84e51a9610c48ae410d80e203243e285b7073d02167f1830f22c1018e16b9163021a018c8b284a1113e4572031c10d00c616bc2c04063a2ce0b5c8b18519021a038c06680c9113e3cbc2d7915d22c2122c251808509be00cc74b80ff01f221fc87891571eaa41740db82e100c60744964410d85ae458c071836922be03fc07c80670a2e125424d91571eaa43c48ae916500fe04343ed832522ce0b8412c87e6864b03fc8ab806705ae458c28b90f101f23d5403f810d0fb203cc17d410d80a206dc26e84e122c210c408684650b2a3f8a0dbc09904e64492086c1b7021a19b4892430f835206b48648117134d0bee3d7915a85af040415ace9721e203243e2817b1fc616cc1cf42998f8a05ec2d98c9b1fc509660e781d121923a9482e41b788ce1fcc26e819b92523f8a0ccc8f31ae506461bd8bbd0de9060e38487650452064440983db0626060a0c8c6d907b6338c21085d680d31b4403441838f52140c16b40dd98da212c93b88611fb21afc83140298d7203740cd8199199e00a41ed85f908d6060c6718623105a21446f083b10ea623a4aa98dea81bb03740cd8199199e00a46a987df1bd61ae40c1884b24ee18243068dc1102a36a20c1c0dd162a003c60d82fb15a6322206ec19b005203741878ef081bb066c0cc8ccf0052060c06e819521ae3a143ac82990ca5060e0c8819b05f632240078c1b063a0664667802914fa24cc06683c31bd610943ac874d0ed626c43c1829511f637046d482890aca38d42ee8631118637844568f8b030506460cd8199199e00a453e84b1131e25bc6f58dc10972354c0c885251265066e0cc83f9199d066601481990e121d9435c82591b0a003c60d82fb191218340cd41998332003c60d81b71b82361417d864d191106660148199097e1ae20dbc02903321c141ed81b71c7a36120dbc3b505f63224309819baa8636a20ccc2fb1bc237ac0cc8d85001e306c0cd81b70cb2183435c419b8ac6066c6e041b78c620bec64495e1109654c20cdc5610c2636a20cccde11bd618c417d8c89064200a41ed8ded001e306c3118d530332370435c85c51b5219647f285650e560ad464241998c121ae209ec12d15a607ac0db40298d7200a458a800f183604f46f094d5033237ac0cd8d8527b61134693419b833237ac007813d1bc22e4c17d8c891836349c2e28da903361ddc2b284370b0d0ad62248d26833306640cdc6091b8106660148b93162a003c60d82fb1912066c6a9809303321f4c667419b8332333c007813d1bc2535417d8c8918360c740148b15033618246e0818b064a0ad42b284b4864b04b458a42b5868e212c4299277101e178c0da81b30962023c2b9419b801e04f46f094d505f6322460d831d005236142a3834710a622c430492831b8106660148a7d033203546a94199801e306c0148b15025a00a45c98b15001e306c17d8c89063a04f46f094d501260f441a3885110a620f4407892b036a0a240c483f9079504f60078c1b00522c545c98765064a06646f58639027a0f445128ce30bee354c4ba8547012600143de8339022e280209ec6091b8200a458a82fb1912))))) (q (q (q (ReplayFast.packedGroup 6 0xe441ca800f181905b6036801102da06ec14d8c7a837700441cb800f174106b60078ba6831f004410b868282db003c14d801102da0e5c2e1416d80220a6c03685bd175105a63da85c280db183403640ad8e9e2f32055c18f17d501ee0088bdb0722312a036c00f02560a6c1c781d307222644036855f165101b60e9812b05360e445fc816d039a01b45158bea80db0a940e9812b05360e445fc815b039e05b40e6838f03aa10cc60a806d184201ec0ec8bcd054a00441c786cb192e06b483e80ab055241cc9bc903307a20a3a03dd2b7050a0924143406d82da0a6c0e9839102562fe40e78433182a056c008838f06323084036946d256e02b427e801d08ba2f340b486cb00f501b614d81d3072204ac61081cf086630540ec829b03a60e440958c21063230545fc815b02da07340088bcd0d9606b40368f9d02fa4112036c90900d906b6072962f03763ed40d68fca83b3074c095829b07222fe40ad8011179a1b2c790963d2c5e389c0bf800483ab0a940e9812b05360e445fc815b039e05b40e6801117b6024c7048c2103b20c444d781d503cd076614d81d3072204ac0b681cd039e2fe40ad8e09071e05b415281d918422f6c049801103ce325c0ea41e7979a2f6c60a84490d963c847bd884902d107661bc825483ab2f6c15280c301260a94ac5829f0d463c4a0e9c12b039e05b414d81cd0022319c5d4812d03a6075464181210866069c0088c4b071e528c0618609185e32343728c7083ab00445d489bd071e528c33f81d5185e0f6c42981a7101e323c0ec8211191a1bc412041d99896182404982e918e107560088ba9137a0e3ca51867f185e0f6c3ea86a9034d074e14d85d28257003c008812a839f003c008812b001e073c0b6829b039a004401486591752319c0e98c5912c222a40ea831f1c1230ba0eac5610e2e1f0c10686330c5e32344158c8283a705b414d81cd001e00440e78ba9025a319c01485f71882063423c81d320361b1464741d3853600a40e78011188258bc0e98c8f0d8a01b20e9c16d0bee003c0c681cf053600446338c41005211e4b178595071e24244bc831901ae10740bb8c8f0f5e1cbc88c41cf85360e541c8800f179a0e441ca829b001e2fe40ad802902da004423c85d30bee06340e781d302fe0c24a59909f2c7a3b820e7c16d0022003c0148bf908f2174c2fb818d2c5e073c84f41d38052003c5fc84792036073ea598c20839b07341c88395001e2ad20e6c01115860e5c0078aa08363128471d4199825e04b45ce416d871e0b6401392730c1e07944e5415da6b61432055d055055a41f2012c0ab02da1c040cc8c010eca00945f4815d115a16f45e28a77156505760ae8bb7015605b41108ba706420664600802517d2066c0c581b11565066e46188650dd1030e3b2871d0df21e04061416d82da066a0dcc3db19c5066e02f815d176e00945f481991802158c055844b121a23042ef85dd03162efc3488ab282bb066c055815d110208a40ec419b8156057444087010eca066c1eb8ffb0b7906c64ca85bc833705b42de8ab3164e05744408199015600944c6819b10de16e4106844312ba22bc41e80d517b20acc267419b833200942d0415d8b7a1b7402f819901561d941e88cdf177e00945f481991802158c2ee88c3121e0732055cc13015605745fb802517d2066c48688ab1c5e070a0cdc76f26b21e4a0aec7b50c1a302a012c5bd004a33ba055c01101550096012819b00062acc2e28bf70aca17dc3b381b9182606c4461890f02ba07360b6844a82bb009435d805f02ba2b720d8c5d903622efc2ee41b18e021ea451281b08373000c10681f3002204742258ef7121a220446a8e55230230620cdc19b18262984055419b8b8a2fdc0128bd9132a220402f816d089624344608814804b066c609802514c2085a012c19b182617f43b38ab3004a00440cc8c01037222043c29407078a2c9c2608bb71cba062c14683a121a106e60e68163037107363da8c0b131a066c609802508ba073460c81cf0142189a0e7c703131a486c2a98626839b066c609862f004a00440cc8c010f6a302c2e28bf70aca231c08e81cc8373066c60980250022066460087b5181617145fb8565118e04740dc8c190c5e07365e584790f2624344858901116a1d0a0dcc98d0336304c01287b518161714381863f124209443c483b883370fb4348819a836f154c948419b8b8a2fdc22d819b03aa30042b2803d1566231c2dc87070ece26340b68793121a23048fa80d503630aec5db84b10751066e0cc88c708b616e40b6819b1a361e4a0cdcc01000204a422d8707156617f43b38163269e023c0da818b144a2eda0ccc6090b7905b600881e682bb1c0448981da821b014c08b81b9028d030e38088050186391c4d1803b0b762082079caff08f22b9204cc563040d025e01a80210469021620283c880ff4aac03f8b65001e2f841ed819906260eac6bb80850db235c419387152ac60264106809714d9026695583ab00fe2d9447983db064e0c4c04c8d750e0a2c7a04cc00f17c24aac1d5807f16ca0c4c04286d91ae21c5465683db064e558c0cc862f19da35dc53483e50e22135414482cd1062023c69785410905025e0078be125560eac03f8b6507b60c9c1c88c4e810b4fec955407fa55601fc3df8cad002235dc0cc800f0f9e2f846b88081863e) (q (ReplayFast.packedGroup 6 0x1b646ca43d386d609dc48243cf80be1e341e4c44b121a21341a483c78f660da21e2c16308150946a8682510bb619921e1c2f509110ee68328689213905c681e8e7902e23f0a0bfc21718f623cc1d58c7518f218bc35e8a1111a62374430885507722cc4534831307ca528c1548c370cae4bac757812d05122aec4ad8c43020f05fc08343b9842e31ec4798c7518f2284446d888b11a6232c35e862f075626a4a5182a9186e13bc32b8c77025a2aec1ee88f9075e2684621861b08920d3462e43b58b8e08921d8c7630bf2501a1d4c8f30b924b2a1d2ca3d08921134573812d179d0e8e18e896c81db22c4aa24039807203b21c6c56b088102a61f180a8870f17e422a43858d8214821c1c5590c290e06018841486d3009461040398e3e00e20dfc1bf1cb90d863aa83d280e301c4649434d8d8a55ca083c6cb020d0c96137834c83071b4ca6b410d8452060c004409998160c9408680991102227425e4099821a02643d98c0d064f0e8c767409981320c963d98c0c8133043404c8c05060b0c4c40182292c2102665d0864b0c62085c6068763064a2fbc1828099064e2f4c29c815b17861bac2aa844911a242a484a80710f3216b417b432788be043204cc30517de0c9c04c8bd2860b192c18288f3180d02665f7807f0ac21ddc086838717f6056c3ff807f021a22ac04c896115550c9e28e807e864b085c60686310c962f0c365832517a61bac2aa8449084e236c44585c700fe118c50c91db095e05fcab0432597861b2c3b1810d070e2fec22f83251785026645588c101310c96a27807e861f0ffca18410d98160c9c60385bd181a25f45e186c5021a1f3c602862f061e0892086cc0b064e301c5e186c50b7a30341d583250db23014317810d061f171c03f844d0caa236c45886132b6d04365e18c05064e301c3178ba118161b145f785cf08f2056c96594a30d46420c08684430b5a19547cb88db02fe0e02086c2a90b7a3034187909108922f4c1d7810d15562fec198ce5d031640c2193c5bd11e63032187c5bd181a23cc60385bd181a0c9c1828c0b11021c446028b230756528c5e182a9051a13bc96688ed089a238403f80ef061d0c9e2de8c0d0db20eac192c5bd27fe3032187c5c717dd030e38e878110ee030a17dc4b903164bd442592770bc1096612c807a85d33fc42c440858f020fe43d887250e3a021449c81df07a20fe4a5589cb27cd02163c083f90f621c941e894ab05f602143c083f90f621c9438e82e9161a108c38781d91d0a43641448c7b02422b4c6b38dce85d3108c1fc87b10e1e0f44a5580c712660f3c0ca861d0c3212147428d9b1b6e18541448a41102902163db80851bce1d943c083f90f621c741e881d9061e2c6c1928939078a06fc1748c8e864b1edc04281211bcd0c3e3db84232906031c4bb8f8b0c2a371c3a292aa810b1edc042821317310bee0ef881d27cd084e18993e6810b1e041fc87b10e3a108c318864b0f6e1c3c1e894a3071e076400782a5042a031c49c818905f60c3c18d831d078e08cc10983610c260212187c34110a2212c47492770f861b8c2ef82891b8e293c3098c8f0eee36ba17dc7b716360854152863107f21ec438783d1071e1d241a0885111d21b8c1448a4f052a323c3a981bf05d3184c3f28dae85c34ee44aa95ac85bf1ecc01242b5a04a128c80a42a99e2e0aa436c82b5075653b215dc79920110ad666082b505521f3c47982ba85533c5c0078bb1197a330416f8b3d042a0aa44798cbf14da1f44ab1812d0d5e2b2a16fc3ab07f90b5e03f844d27910aee0078bb11932171c159c2bb197e30a465881cf05650aee65f8cc10d8a326215ac7b319850ace15a8cb11852056c154853927fe0acc45f42b5aac60aa46148cb102b60f94516885d117a0ad2159cc990b020acc84142b5985232c43bb93ff0b4e3264159c4790dae32fa154c011072230a20ebc31d134a4f1a05cc0b903ae28f436583148537190457f429980161b6c32f4297996e056c617428792ca13b20d3c011034d09fe1a487d5002230ba12cc011072231ea12acc03160a2b4c63840ab81562ce2128d47929cd04f6049813c849304b458641ed831207b2123ca7100110876717918d1d2904364cd856d1f4204347a342078bf220b20f9c77907c107560bd827e839f11e419841818c7619da06ec18b01b902b61fb93e481571aa4641407b801e26441c7807b07b619fca70407b871e528c008800f17520754acd81d9039e01ec0568c151102069c35d8991071e485c33f84c107ba073422280ab0b8a2fe429c815b20720604727827304f24adc2cf41d5801e073c4c8838f03aa00a46108fc1029f1e04a51860d0cfe1e940a783b883cf184420941d9801e53820eac1cf0cf601ec36d417d851a075203dc1d3039e1b54014800f0022069c61086bb17520e3ca518bb900f62204acd81d480f7003c0e786d5002200a4a7080ad175218345fc859702b611e403d817f02fa39ecb1e903e80f7004400781cf015a2ea44c881d30daa00a41c794a329c218345fc815b132a11e42e98597039a0a5c5dc807b057e182422d8a71180605645de818b1f2e045c818407b839a00440d3807b12ea024c2498f1a83ab0c843ba86330e2213bca2b84d482b358bca7b8158832758bc0c941d380220e920e7c1bb02da0e441ca800f297906ee0b6806d0536) (ReplayFast.packedGroup 6 0x172c03882d50b9218bc07180ef17ba2f440838cc481df0c8c0848bce81c72fa45fb821d17b102a603e8391072a01ec04c838f0b9606ec038877505aa1b6435d85c911021824a5180a901de038c5db8be92a9a2d2a077cbaf17da2f741908563089a3212071c07d0eea11e40ad80ef11ca22f42d340a98c661dd45d98c1317e2088c5f14071871e528c03e8391072a01ec04c85c903761b5c5f985cb17ca01c41ee8a2b155d01c60dd807d07220e5403d86d7176a0e3c04c86bb0b922fcc3bb86d9181e0b542e58be5089a15841908c85110230644c280110d4a02445eb84630a8250fc66c888708de12bc29c89a10a4a01c2048c5f9073101f60b680a90dae01f40088c870c8601f4054838f01220b540b686bb002217242e580e30db21b5c6308c7d133a08541fe8b3481c71b5c62940a981220e5c008816d00fa00a436a8233015202441cb807d005205b436a80bd0bee171407181cd01f200444de838f0abd03e60b680110daa320c4de86bb071e10140a794a3191a090461740e382da00441c78bc107ba009c0c980ab04f209b421c40bd83ee175a03ec2d501c6024407c85cb1c1219ec00885c700fa1ab4159407d81c6024407c85c702ca192c2e5807d025a004418f817702aa07ec3db80bd138105de0b2864b0122038c07c85cb0cf600441c7817702fe08344e083db06260fc20bbc0f90bfa038c048816d02ca01f409687630d760044a03862f0f6e555432b416581c603e42e5816d00221b643c740f99c1201f4071809105aa05940b686d901f205b436c838f0352172435d8011034e30ac62f8c510ee611e44b08561115e22a444488b52bc21694316935d02f205dc1fe84ab06ae49fc2218c45033a31aa0d3c38f025a05b435d80110c5e05cc6128657042a0ff45974173889a207cb10416581c60b5403e8e09012205b435d80110db2059403f8c730c5e113440f82d682cb173c30987b7185a315c7318c6e82ab31e46328385189104262248e952a560d3203ec38f2946038c048807d02da00441c786d9021226b455e83dd11f230e2084c16d0db20b5407c85c90b9600443048539021204cc226959f0d0104260b68011071e2ae45e08027165e09e41368215087103e62e48011190231942e58a2718ad01f6008807d15761edc560407d871e0ff403e40bd871e0ff203ec38f01c623e41ee816d05aa1b643bc87630122004400384191342100c297852500fa18043d4841f04f202f408487f3144102f6008838f017a20dc07c407d8022038c1c783dd000e106447c89a10a4a14bc201816d05aa1b6403e40f980220e3c11d833f02e60d4c101852280fb0e3c47c83dd0022107c0b2827900fa11ec2ca846281c702441cb8011071e038c0e98c8f01f2073434888f9294602a408cc2d90c12100c12540f9802202441cb8c8f015202441cb80e303a6069c0088e09185e00441cb860918e2323c0c5811925e60f9407c411983160eb40968397002221944338869109e22b4474880f04fe13bc0da820d191a024c01e8a771896116c62c40f980220e3c20e860f03cd038e33d86db02d902a63db8258812305b400880a9174a02445cd40a991e61b540c7807a812300440b680a90132024436c85c9035a2e8c2e58b9f06462e72054c0110f6e06b2048c3c700f501de90f80f90395016e17e846880af016c220805680b71d9c02b870507b648bc2228415062e016c04f8df080b71d9c5298057012201dc30d870507b638f414784d31c3e1234007922f088a105418b85c70b8a1e0c02d855505a630f41bc800b13ce130a03bc00f05d1016e054805707b61d9c382922f088a10541478e3d0c3602442e385c50f06294c2b584d31c3e12343d787051c3e0c5c065800f13ee002c4f3805b00ee10f407e84c280b70c5c382922f057a016c13793928153015c1ed87670e0a48bc222861b0c3a207420d409180ae1c14173839c80af171c1ed80570c4602a4001822914a6024402b40a994a6015c7c58091842e171438c40578c26024402b83130ece17fca0383350f06003c529856b27ce03c405489e7102204ec5198ad913e1024602b800f07b6249a02dc5550209015e2e283db0c461554529856b0f06084c048801f001e007419d8767047e016c1ed86230ad6038c02b809f0b321e8c18986b481c715ac18982cd1036515202dd38d0f0608fc010801b003e0f6c02d805900a6013437382cd0c920c5c349872681230c4c9f38090812b22cc2a783ca8123294c1fe8313071e0f6c31185c50f06003c2b58767047e184c192880306e6279c048824305a621b413885af06d502463b38a53001e1e0c1ed862307fa15ac11f880313ce0e3c2e2861306e60c940488313054a1e8c2cc85550136051c08c809505fe16bc33d869319ae26641ba87270d2a0b6c0718155060e48dc1a542ff828e046417f4481842e1c62232c5c50aa90d4e3018ca909460d4a22fc34106d111763d1859888ab0d4450787b314251116043808b0626206a220c7051e8110f69ad88a3243d10de1a0809886e7343c5e68ca31a321da457240418b2a010208ac3a1022902260118087011602241b9892f129d10ce1ff83a11dc5109e18c80f0882b1c9c3918b4e881715a45944405831e069a1f6c873065f0cbc42c43eb8c6a54420ccc199157204cc550416581ca20dc0b28b4703810f8627d855487b3))) (q (ReplayFast.packedGroup 6 0x10643a82d7003600e409c878d0f7e0b8c02080890ea61d7456b8021091a21d417a8a6707fe1e1400884250e0643e404592b700a203fc167846c81170a642798cd681130ffc56b8785005a272a020c87505ea0b5c533801b07fe2b5c3c2803902720aac72e82e3084a1c0c15f813f0df61ce401684c91e4a049c0208cd6805b078c1f7401b85ae21d41ff8ad7007204e4155800f005a022c00d808d019e03a411a84c9000616cc044825d21f22bea044c0110742022216bc3ff0f0a00e40d380d1048700ac212403985b200e412187a10aba00e416c860d0c1e04e4017848b0865090e236803980720b6437c82ab05ae1c7416d83d107f229ac308824285b70aac10b82d70e3a017c01c81391cba27843d98b0f1b76331c6f193a917150b5e10b82d90f020aac00787b10c1a0f941fc87b3004a0f7c5878dbb198e25c46d0403985b2183c37c878102720aac1ed8a5305b6183430886b305d227e4070841f04ae000c385803905ae205a174c2172781065e30783f91d96065a16dc21727820f6c16c860f13f24f120b6c00f0f1a112c48687b3109a05b216cc48102720aac1ff8833246210ca09cc4bb0f020b641ff88750d3604e497142d9842e1c643078217001e063c35d86110896104c48693e7109a0b7c9b8812d13f50b5e37c86110ef50b4e007858309b50af61ee80f108323a9c4e542b3801e063a0b9c20d02e505b60b6802482e7003c0b9412f954a04bc5e742ab8f1a0aaa136c26d083905ce196800f02e6112a155c60907cd073e2cd81ce854b18cc37042a388b2060208ec7bf0d560a8c08e890d109a00441528009041a4bac77942a58546004408e890d109a002410692eb054a22ac3d98caf196a537c0e142a5854618dc12382a5023a2434426820d00220d2497587b3025a2b3a152c11d121a21341518637048e0044106943d0bfe18dcad986d52b9d0a8e00782de823b0474008844a851f2d043d98b3e84ff183495542598f060f4449c83f90c26031c024861d04870684a1d8094847f355c5af828d194d088ea4c9558843b0aa43da869680d3183c034407390c249dc0c5807320c5080e3db8c0083f71e6448241d39e7e10fc15141cd8f3246b207cc1930b9202043b1800f00e224945258d8f075623cc2ae8db9259631ac29c850a81df00343cc917281b702044928dba8103074c07780f90c96003c0e68bdf16c6036c4798011052635ac0408caa81b7003c06d8bde839b064c00787b7039a026447985c917fe0c8c5f641cd8326003c0e68071068907360c987b7042a2dd447985c916ee0c8c5b540f981de074c0c9800f180235b45bc844d138e295c46d88dd116221544008b030d5e54c463740ef81de003c600832718de0c740c981d31ada1134038950081df074c07781d30c96294c07c80db81b61fa465540f994a6003c03887b701f231a41d585c92946073462d40f9801e01c40c987b7089a1b2c0e9864b063a14dc07c8b0107e60eac539855508c646ea07cc00f00e2172429c83b108c6551c0ad8af707562f02077c1930d96003c3db83ab11e60c4c04c8bff004e17241d8862f01de03e20e9c1d303ef224c1da41d38756171c2e581d303ee171c35185cb001e01c40c987b718d223cc0ad92cb09ea36ca0fbc7b71b19074e52883b5001e01c42e38d910b9636d40c98c6f0d46056c4e381d303ee155423e8799210d07de2e38d9118de056c35185cb1b6a074c2aa847d2151074e0078c011b6a1f94581831d00e221145bc9521075e370a0c9c19303850736aa193df184d05ce3da890d109a05ca0d7c3d107f252c20d6c011072631ba0d3c60d0449064e3d98192833b032c066873683370dc400141938f76343a0bfc3d72ad505e6895859d055644ca0bbcdc51632334c8538dac82e70264ab1843682db0f7c22f40db9ad2085c6b783ab063e036c4798d6b12da0ff45b140db867a01c2056c3dd01b60fdc0ca80ad038a071cb0493851d0905963048dce812b068c0d0801d01290556189841a829f062cae088ad033504265ed8ab501262ca2083c3d128c5038e3d285051c7e072c08b82dc81531c242d840918c1252ea03ec00f00e101ee00d8e1880e301f41c8839500f60e3ca3f807d07220e5403d838f11e601c40548c13183218bc9ff86bb05aa02445ec8385035e2fdc2e38be8812301f41c8839500f61de416a80a9071e528c5db88f31832304c03886210022038c440810717ee4b2c29c85cf02b611e42fe83b7164e13040484107a7fe1aec2e3861317d2513c60040e380fa0e44054838f072a01eca518bb700e20ebc55980e317ee171c3098be91cc63002071c07100fa0e44054839500f60ebc55981eb05aa23cc60c80110b36056c23c92cb0a7240fa054c7b700e10246146906e80e302a4071807d07220e5403d8099071e172c0dd807105aa1b5c36c85c900220ff404883af070e2094248810717e228f423c815b0a723e5a083c07d07220e5403d809901c602441e885cb00e21dd416a85c90c5e041c5db8be917ee0c847a6410780e218bc0dd807d07220e5403d86d7071e02642e480e3075e0ff41c3849101220f442e582d50d76004407c847902b60c8c5d68aa70c1214e41988bde81f32f740b98aa881c701f41c8839500f602642e581bb00e20b5436c86bb0b92038c6098bf117c620a45ea40e380fa0e441ca807b0132) (q (ReplayFast.packedGroup 6 0x15946958a63127200a40c48711054903763028d1901ba065c65140dd8c0a34641ed80f715ca003c5e682d501ba34ac0058609066a338c68785f719ce0bec09a8cf681bb181468c84bf19ee03dc572800f179a0b54005860901ba343a07bc1c301ee3e3a0b6c12110061b3401440f781ee265400540f794c234ac0078bcd029e328c2fd862103860f7416a8c410016182419a86911a1e2d54673835507ea023c07b885110ce4bd442086c281ef0a3441e889b11d20ac427484ef01ee47da0a7c3f90bf602b4018413f829644ec1d28fd28273053c0018d8103e604fc7f388f30d7604e209fc0031b02144c09f8d7e829f01fc3db8d7e827f35ec0018d810ec6287c00586c50aba04e60018d810b923144005800f00e235ec0018d811aba4b2c29c847902b6073c841412b8c9604ac0058423089a003c44081f31fce1aec03893c92a0222bc3a393aa825701fc3db8d86824f09bc13d8672823b22d442b831d12e6056c1b786850b49044e31786331bc9043640682528217015c12c410383f60daa068d4030d3621d2067c3b92155030600181d8814f319c6d78b730746368a036c2490131017e6f3836919aa54cc3334025a25605e41538f608013003c66e40038006043401280cf00122b5c1ff887510be16cc9714009819e1834060800300120aac0368765014e009402f80cd05a64924348810a80bf03040018009019e029c00382ab004a1a44007805f00da1d9439380d124920eca068c52d05a5030606780a7000e0344060872681a3029c036802500060024348878d01a2049c2eb40d18012000c01282ab0d221e3400780d10206175a068c06d004a000c05386370c7a094c080831900be08343318285071e05b2067c0a7004a000c00486910556033c068805f02e6003c081810a81a3000c067812b0c6e18ec0538007004a002438386910556338c30880d108021044207877b29e648a495b8f590cc2044a068c003019e04ac31b8025001217e431d82ab00da1a4438384252452032c3148eaa819f009403680030eca0ffc08e80cf01a21092095c00900061a4401280a700da318c093c765001e091c000821f2ad2163cab8410b80be003c1d940cf804a0aac06741038e0e091c2fe825f08b60f12067c40d0991029e012800300121a44036876505560f441fc8939037e1ec2012c0030442000c7eb80090d2201b43b282ab004a0f441fc94a301aa10843d881bf14020ce49138190804b009400180a7007a110c31c824700121a4400782ab05be0e4c3d980cf035a0f7c62b8c2d026a053a012c00f0006002434880c3014e21bc31c824702061ecc01283df0006003c01280090d221e4c486884d062a0d0a081c7710eda53341cd8943157d029e001821f00120afc0018fd7014e2fd463180030012029c15f8fd70aee2ef2053c009000618e403687650f1a003c3b0833b2ad2417c053860d0bad029e001800900da1d9431c800f0ec20cecab4905f18c5002603680030eca0aac0078009014e040c08587010c72135c452858303fe121c61e410b8006029c02f810300120834095816c8207000c081860d023a0ffc036876504860346068855c8207040c15580030012029c216806d0eca003c380863909ae30f411085828207029c0018009041a003c038805f001e112c3da890d013242c478840e9922e031a053c003035e0022045c1bf122e24e2036c06d0006029c004808b0eca0aac1ee85fb1ff606bc60f861100364ae43d680f080db000c045800f01d2000c0538009041a022c3c287830eae0aac00781f30bee06bc0818c3d0c2201b43368599025204ac1e7406d834605ac02f8007001208343c6806d079204a4ae88bbc8207000c0538009055656a4380836081d30d7c32281f2814f000c38387550f5a029c338867704e209b2067c02507262b02053c00308b607ca04bc70105ca076a045c7831c59022638682e68037071c57781ca8007000c00d8480805b0f743a093108007000c1ee82ab24e600b401c860f103a4f9c501841a8073100c1ad402d8c22006c001802d055600c41fc824b052203f430687ad11f20334025809d001e1e342e980390ece0b9c36d82650de601067a4870c8073003c2e987670de6279c66b402d80060aac01680318c1e0af2016d27308020fe414880a51921006e530800385561e3401c801b07b600b41fc87df00621e0c001862308d61732001c02d055600e400d83db07f21f7c0188759052a000c15b841a80630124367402d801e063c007801b00620f6c311802d10ea085c01c878d009e1ecc5878025128635fa016c03900360f6c044802d0a7900c6018801a805b006c0168031862600e43c6804f00360f6c20f841b071e0ffc018402d8e42006c3828041005a0f6c04482ab01162074070841f08e2029c137819a81171114215404180360f6c2018154805b006c1ed80890a4e0104308802c81130bd418040418a4e006c01c872914a60104168822a8083006c0168a5300721e34027877b056600c6001820d02d900b600d83db02060bc4240401b805a003c00d821700721e3402787b304662c3c007802508962544486402d8036085c007810a803702fc16b887515ae004401c800b001e299c00d8003012e0fa4135848d07a5006e43a82f505ae006c1ff878500720aac3c68041003e00c401a8333084a00b426486470bad) (ReplayFast.packedGroup 6 0x19bc7ff40a38dae4b2a037d145055a3dda02ec60903be38a452e86c7034100be051802f04de09cc9ff402f8c52172402e92cb0c1e3cdc05480a30b920174965860f02e61de4115875d0242172c007848b24f200bc79b807304ba1b5c0c293ff0362095c134860700de1ff4308810501c101be03985cb001e55ac51e83a5062a1b2c037417387aa097202ec0a30b9601cc02e81f90bf205cc231819a80bb028c30485c90ef2172c12f807302e601740cdc36b0f320ff202ec46300ba07742fc870b0c3d05ce11480a2824317243bc86110465028e189877901460b3409080698c2201a2090c5cb0c12028c15980cb0b920b343bc81e30e0a4f9c0e940d9a352126c8d140a38c4a11cc30485c90b964d6c039822f0242118c31480d90c220adc05183e3259606fc36b860f02e61ff206cc22f0b9617249ad81210c1218a430780d8824318243bc86d90f9e0484086828081b3003c0a5807326b6118c15b92cb23da097436b80d903360a0416087f703ea06c615a84a50362390215ac2b51c8507d651e8315074a2ac436581f4856f1de4081836b071e004436b810d04f909763bc800f2596144c12e42b38f46208a155c1c105da172c0ee42a78c12004a0c8c19105a504360c8810c8013064400442998322160a0e9c19103a50a4e0c8869e850f06444f34285832210d2136c1910fdd09ae0c884c484bf06442b3425d83221bca12cc191058d083e0c8820e84ab06441be4253832211fa126c191253d09260c8957c848f06447fd42438322298a11ac191178908ce0c8835c845f0644a0341e183220782115c1910a9900560c88014844706442d5421783223cc201dc1910075081e0c89576840b0644ab44203832253d20ffc191144907ee0c8820483f306443f641e3832248ba0ecc1910ec1073e561877715fd070e0c884f0837f06443d441b9832223f2055c0ab191e320c3e88ba8835f029c5fc41ad896215ca0cdc1912185064e5fc812d15fd059e1cf81670ae2166207dc0cb1cf903e62f9801281db0644a2a87dc81d31c0c3c18941071a0b1419b8428810306440718bc4802703b404080e9124a004a076c0f9002503a60d68db08103020400940db8ac203b4919402d8d8a01ca009c003032606440748dbd01f6004c6a180db0892371c365854106261edc6db85fb2a7203c47648dc5005a285c047828681f753740078c0301f603a46de8b7b042a064c0098d4301d236f422480db1b8e1b2c2a08fb1011e0fd207dc0db07ae17ec0078c0301d236f45bd82150026350c0c9844900e2371c365854106ca3ec4094808f039503a66e3819101d21c2406d83e30f6e3fec6db40e981d2371c00980db29ba26541fa80fb123a03f412540fb96f632ec6e2828d0026012c06d8d43032615040078c030c22092c06580fb053e009c0788eb121ee0e3c1f2817b0fe903a606d83f901d2036c091c6110061004e0cd8dc70246036c34881911976036c0d78dc7001e01c40fc8b7b0b8a300c18f81931b7a1b2c4b695210052004c6e241af9b8e064406d819b03f22dec0078c0300e235bc65d8193035e1a446de41af889a1b2c4f6419b8322036c27594831b7905662a0807281b7036c0018158830b064410340db81b60a4c0088185035e1f3c039819b19722c0c6b68c171b75066e06d81af01f2173c2cd87cf01021edc0cd41af83ee036a0c2c00f01f2080c04c41599b8e036c091819114aa157206dc193037e036c0ac8dbd035e31c40078c03030a2dec03886cb063a0e8ca889521005221444258dc50f022364430871d14ae1ec422483e507f2350c65d83bd096d06160df80db02b236f40d786cb03860f6c3118d430892048c0e181bf01b605646de800f097e3714a10825482b306bc0df80db0372003c0c28d4304aa214447481c313b6058c0c8802908b617f4038870716f631c40c987b725fa28946db8cbb0c1a13bc6c981591b8a056c23c81db007a09c484141c3801e036c0df825510a622c46018b05025a06bc6b7917b1b261edc3068db6830b06fc06d81af0246036c0df81b916f6036c0df8b05012606bc0078c0318e2064c2a081c31ade17146c9877700e20954096815b10a2212c429889b116a1f2c27681850932169a0e1c19301b606fc582800f035e272444c884f04a906e606d81bf001e06bc0dc8d4303260cd42a08a3b011e09543db88511b6e226c2fb84ed088e35ba0dcc1af01b606fc0dc8122837f1ecc0d7c0db0006371a06dc0f901b506b63db8dba81b71de404080db0efe36c206dc7b701b5066e6c785c91b6106463b187670179063e03f8133013105e624e807282e7093407040f7893e01ca06ec49900e503162268072811703143d98a8080e71eec005403f84460262005c7b9001500663008a7108b608bc10f89ff1779002e16a800f179a03dc57280dd003233dc00587650ca207cc6878df719460f441fc808b0f610066005865102e618e400c8ca30386003c5e680f715ca0b54687817914e20834975884b0f6e01cc68c8565007d05e607b8ae501ba2d54673809302e600646518d0f0316003c5e6822124c231020b9c00f179a0064651831f01ba2d5407b8ae505aa070c695817319ce194468785a90f6e1e7c2e28d1882e700044ed8129005218cc388875080330f443b380dd01ee070c3db800b1a32108430686090032339c3cf8d0f0e02)))) (q (q (ReplayFast.packedGroup 6 0x2940c592f50146212c42985f710c2203c19a9063058606d2052c0030846182404e8b19014a334c0078881150a069c646807115a6028c42585c524ee05da052c003150a069c6468609002600c404e8b19001e22043068dad0aca2b4c4258f990052065c12140a380061824009800f1102027458c8df71b11027621180a300720294348809d071e23e408c409d800602746c4800f1102028c669831f0c1a4ebc6d6409d814a1a4411a80390c12028c05480f10c220a44125809d257102a600180a30b8a36b41ee85fb19a6003c44083e507fe0fb464640a5814600e430482350e1a273c1fa401b8bf61824123801b014a1c32051c14f08450256110831102be1e72048c70708ae060203cc56d002501be7d0801280d317f4a33406187ba1804126405d841e004a021c44700e500ee48c8fa080730c4c07892730c124f9c2018401033a3242018c05d00722c4430083dd037e010c0188d5b139e184400d40398062332400789111b9e059400980391b4617140388060807324440b280130aca00c4664800f182a01c40968452806300e4018805c807324446e7802f007200ec5884061801e30546fb8d8080bb00ec58889111b9e183402e8da28077353c0078c1500c22e340498069190604f49308165002600ec0c58cc880d3379c53787b7034e373a030c0611bce29bc3db81ef1b9d01861ed800f182a04b46a780711bce320c18e8ad310962184189803b19921edc0b2801303160bec93083bb06fe379201dcd4f001e30541fc83d108360c0c1898b8d009200ec588404995a6024c4289261107a06241588289009101760078c1514c2320c02e95431b01017601d8cc914c2320c1ee800f182a17fc48880711b9e0fb41f2812280930fe4742404380ba356a01cc21314c2320c0078c15063a01241ee85fb0c4229bc6648165008600e402b82591b4603c43bb815b07ca0cbc1b6405d8c420592024c38f1781010e1ee81f3048e576c30789fc8063003c60a8de70d6e379c3df8c8307f20f4412a86090c1a379449c80131b46159402180290c22044ca97803111da1b3404a404387a209541fc860f0486184415e403b9bce0fe401d8759081200c435b403ba7ce0fe453794911396184435b40358006362a017c70b0bf2078a010c6090b96172403986290092008401783a906d608b43cc8027021900be017860f0c220044209402f8ef23f9c2e48049004218a403980a3020500863078611021e00841e18f24804301f401a86d900ba010c139879926b6012401086250c2218a403985c90b9600bc3048779001e009403480cb00760534030813f147a0e9418a82152ac215040974061a6b605740e083d7249900ee0a59279244605741eb803a80bb17240514043806a1e64024862900e6172c007804300e20534013814a80874d6c2e5802f001e04a4ae18a5e806b010c9ff826f26b60124010862900e617242e5802f001e4b4c79782c90cf6060c1318035006610ec93c821900ba181c0e0829d0172297c1b180052c5202a2021d3ff04de4d6c02480210c5201cc2e5802f00de010c030813700f246bc8a78f850122055c13181f122ed024602480210c5201cc2e5844709c604e48f181db012101e601085cb005e01cc09b80490c5258a424b8ef9088e024401e813880c3010c039862900924d6c9ff826f00de18840dd80210b92172c01786090026003c8ed914723a258a4030807916422dc45b78b61280604cc362818324d22cd203cc479048a01e47348183171101e65c381db171d018600786cb0c9e2d9c5b88b272806036c59b40438b92172c0178609002601cc314804926b64ffc137806f28a618840dd8061004201e406c80432c521cec24d8f7709c2473c2ee8091118600f473488d717163a545c84043a7fe09bc9ad80731ef645248e980f527fe500c13186a322de035c0e8804280f3128409b84951efe45340e684e502ae07c413180ee80df01e403784a1092a3dfc8a682ad039901be06c806f09363dec156914880f301e405d8497234e451c1568f78817746bc8a782ad1f0901e67be91ab055a452a030c061222e220c24b911080c30184889849b2219018625084952231012601085cb124a118a010c60f0c52172c017853b00f2032c1e180e1004202ec023804924421e943154049804201e406585cb0c5214ec30483670802156a010c0e100f20f0c2e586290c4a183c03985c9005e18243bc800f0242008490d8507256e05cc8f682b680430f0c06580730ef21e9438180491cba01848f684db03220084008921f02050186007814b00e61de403085090d3205cc010848b056d038603c83c30b9618a4312860f00e6172401786090ef2003c07082350f4a1c1c0ae811b0a1205cc15b92d3080e09720b9c25f12f5046e00787a502ba01cc8f684f925fe0ada070c00f0c4a020203cc5cb0c5214ec312860f0c2218243bc800f01c201e4052817301c605fc7a194f30862046c0e082ab266e11dc31c81d88237046c16e8639040905ce0528509132e06dc93c8703245101e62e586290a76184430780e10c4a1724304892527f61e6405186d702e609e4346807882e7003c0a58073021a077474f847a821b003c0a58779020608ec00886a3033204341414079a6b601e4195851082431c1c312862900e600bc33e85b1256e1b641004105842a0d22054cfdd1fd6) (q (ReplayFast.packedGroup 6 0x4f1c49881a701b1020e021858a805700ac18c83130c1e2a1c30680b303cd00ae01586110c1e272a015c31106320c4c06982d1150e00ac3ce40818eea003c05280710aca047200ec0b90a020a3a000c021003a0004007824e80e712cc024401d825217ec1ee81c503be007493983a1004e272c3058224803b003c09485fb07ba071401c95c300020394010801d009618a402d8041026605740ac803480830da40ac814e803b04a411a89cf2b85005e45e85a2800304a400b80010b8a17dcae183dd26b60714ad5847a802f171400b83a10a71005e09486290b8a005c44687570ebe09ac00e805b008205c414182971cf501060bd816f1cae0a5c72c401d8252005c44685c50ebe1d5c135875b0b9618a4007826f26b6570c0ce827b0cea0074001816f04ba425c8548297213d007633a800304ba448488982972231005e094801726b6570c0004017825217145668629001e016c00b8083000200e456685cb0bee0b9c04086690db60994020401785020a4449140018b9604a42e2800f03260a9c0ce85650002066405282250242005c02480bb03c601cc01486110e2218cc0aa801d128e048a00ec5cb00921c4405280bb054e17dc1e883f91272062479a8f45054a00740198599029e22cc221845b005a0a2407941558e220a9c2e585f706360c840918a01052a06247a28289054a16640a7844308b600b4079d2cd000501ce2e580a50176005c2e281930242056c29c807281770a9c2e585f7045e06c2039c2a70b9602940c3812303161be414f81d1205618440d140178b96048405285c503260a9c2b28073030e005c09183e5041501ce2e585c5032604840528199054e01cc06a8531024501ce2e580290bee070c0f185c5032604840ad8777014a0a9c2b2819d029e04a42e285f7031a00b412f81590b4a22dc45d88971112241c14d844303aa53dc44640018b9604a42e2800f03260a9c2b2819d00fa17dc0968191044a592c0e7815b02aa000c19a81e3000218e40618029005a0474079884b110a517c106803d14e2110c09c815900e500062fb83352b66172c0c885c5044a0a9c02480010272096425c82050f02061c260853901760a3483842058b9606442fb800f005218440c680f3008a426a0aac5cb025a17140c882252c960c740e7800f033a0a9c0c9807d045a216451683e502aa078c1d19511005221444258781030e005c474886101760814024415587b60552116c31d0b9617140c9856500fa213448095110c62078c25f80488437003c0288ee90886026410a81fd27ce0aa20f7cf71233a0ab489f41b5825a0facb2541ab835607d208dc10527aa1c4a04fc121024601f415380a5031638cc432886910b6203c43981b502ca1714127400980120a9c0604009853a053c1168123014a06640c580c103621e8c2fb811b03e6158c155888103de0a64014860f033207bc0908775045a048c19081f307b627e420d83e5103238cc43288ef0c5a18bc0018a3b0436027c00442998c1e387c14c8f9485570f6c1168123033251a4464886b0c1e27e420d83e507fe38cc09041b1845a048c0c5814f06d2070c19a8881000606c402b81650aca256439841b1829e046c0d885630e610a7601780c080e712a4039429b895a01ca14bc49500e50a4624d80728507128c039407580ea01ca140c4a700e509a62a2807284bf11e4039425d8d9601ca12cc5d909b1068e2ec81a284af176494241a58bb20692009c5ed0025095626580128497134400942458c2e004a121c579002508fe2bd8012847717d400942338be2004a0cbc5ef002505b6182816c81cf039c3f0417387b205ca085c5c50215061e0cb8232812f18e404b400b830e002a059c789016508ce2278242845b065c060422b87d603ba10cc18b02ed083e10a92eb10a2212c4748861040b0c7c1704201863e0c7406c41f98c26004a05bc14f042a589201dc4dd096212e40098389007500c605b80f08007000c01841cf8006073a055c003015506be00181ae8327000c0c941138006044a02fc00300bd029e00180a682db000c0b6406d800601b20fac00312cd07c6001823e8213000c08441e38006102a042c00301090776001829a83a7000c14b40f3800603ca014c00300510746001959a839b000c36441bb800632ca0dbc0032a6506c60018fb68137000c04d41a180063c220cec0030611066e00195268333000c4c84191800625220c2c0031ac9060e0018dae82ff000c6334177800632da0b9c0031b3505960018bf882bb000c69b41578006312a0a7c00317b505360018d3c827f000c6ac413980062bb209bc003163504be0018a9e8247000c5dc412180062ea208dc00317d504660018c58821b000c5cc410380062e1207ac0031bb503be0018c7a81c3000c65340db8006335206cc003185d035e0018c8e8177000c56840b980062dca054c003165102960018ab48147000c57f409d8006131ca4180308093108c001800f1102027458c8609009201f40968349109649dc05185c502ee000c05280a30bee0cd45cb809d1632003c44083d10f7e24e46718c8d031251cc6ab40a38006003c440809d163201f4024812d0692214c4588d8912c218346d640498006029404e8b19001e22040518cd307a21efc1fc8ce3191a355c9f28303062601245cb40a38006003c440809d163204b403e86090026) (ReplayFast.packedGroup 6 0x1861d083ff012a105a029c05f0f7e088452985c500be118400f80110542018402c8053010e17f43838069061a0e8418c80250375021e2e2801114a6017c029804d003e0a84230855501360e84041c081230616dc9de8a8303e1018602f84610ad601842cc406d80da1edc0ce4081a3763b1406e91c080bf003c02f80618f4e11b202fc5c714a61efc001806102521e2c00885c5018206ec10e820f042a041443a804910a21c7446c8029009e284402f40618b8e0182039d36f009101862e28a5303761714060856b0b32110c001806104ba1714008821506ca07f409681f500820872030c06114a604342e280030022003c1b481f900e61e9c2ff85fd281204dc09f803501b6062c228804880e7000c529800f036e0da408680110ad61664a19844311da21d43df870f01b64ee40fe80490d7607a4027406183f2000c529800f06d204343c580110f7e187406d81a304ae083c2ff83dd099a0934024403581ea04fc0868035026e020401a813701ea04fc086806101b61efc0394061821a000c10a8035026e03d409f92eb10a220f411c8303017e04dc039810c806b018401a800280c30f7403080db063e043410a834110a2212c46c885708da035c041865d0e26196c35d80290c5a1cfc3c0871d0d621ec411b92408107256409f40358e020f7403080db063e0b9c0df8035276e08ea040c22100e704f406b406180821c04015404180e61efc0b480030082020410a80610002084c3df80c728be212c015844f07f24f9ca5187a3015a00a476589cb071e18bc0538973048901ce00082130f7e03bc00180410102085406380f528be214446c8a1100e5018600081b90002000c03089590705018600080bd0bfe003c0388213018e000c02083d7010201840e28129023601ca040c001018101ce227802880c31efc0ca93e70c36104a020c001042606ea015c3d7005608ec0df40398486092c009402b805600e410983d7048e031c258875d0dee1c8417387bf27ce104c30e85d0807310241eb83cd05ce07cc1098247018e0fe443b84270f2100ae01582e703e60fe4a4889cd1d0900ae10982e700560f5c12380c7051203040dd85dd27ce2314181883d055e085448b80028057158c13f819a804f021c046845480370e8456b88750e522bec42f80fa802f02d447c80b0801325641b240018042003c00b80390012008400b80390036009c1d0802b001e01c4000804100e604e49e3884b24ee018402484bf038605740cb85632362114c2ef84b103da0382030c00f00e200049e3885111d204fc0b680030c1a01840a640738042003c038802b004e0e8400d8017008200e4040804900020a9c30693e7097200bc425927700e6178410c80a281030c741ed800f00e2000425f841b07ca4f1c425885310ae22c43068a2d01060612020c0390002592c0208049097e070c08c81970ac60272020c15700020a9c9f382fb01b1007610a93d70209005e00d8027074200ac010800f008200740a780a902420a9c308860d27ce14e40b28123002e056c19080a50212068c2d4818b009225d4786401d8082008401383a10056003c038808f013e003c010801b005601c400082a70c1a4f9c00e80810c1a0a9c007802100e200049e3884b116a009c1d080aa81030a9c00780710002020409c850102990206153800f00e200049e3884b24ee1fec0518081102a00a40618048815705dc0e9856524b9027e000964b054e18340bf8565013b114c9f380d8811f010400d8027074200ac007802100e203c44ca83e50092023c000860d27ce02e43fc8176811f03c41f280710002075c024815700e7000415393e7102a39d401740418042006c01383a10056003c038800100060a9c306804100e617ec078823527ce0f943d78cf90e1a0804017884b10aa49dc047856500c247ac1a780d9096200a43fa828913d5023e425886107ba000c1d0818302fe02e405381771c660854014818908ea0d640e3873d0e6603f48a84073854e01c403980a302fe07740539261031600a40c3817680e70a9c001807100021594030964b0156114c014818701b101861538565063a4f1c3bb884b10ae3e643e18a2d005218c40394041804e0e8430682a70042000c00d802b001e02a409081650eee15940ad8017014a053c4ac8041120e168c45a8894802f056c15385650eee01c407893e707ca048c439801710b9006e0158021011e0f7401c8061013a03c437681e500720f7400d8cf8811f0a9c01085f9004e0e8400780710002023c090964b045e18340bf856508a603641e8818719c602ac014408f8bf208bc1538021004e0e84007860d011e066405281650eee056c3e481890316048c06a8938811f17e40388001278e212c04783d1030e09346718029035e044c4b9408f8002027c00e808f022205da04fc1110145023e00093c710a6203c425886124ee114c0c5819b24c23e1c2f081b3011e06b4024401d803a04ba013c02b004e1072017c2010685009e04f802b004e0084007807100020f940f2802f054e183438a83ff08021ebc0b580070ef602cc10080d3068502ce038836902ca2bc4090409f81760ff4015841d0d4a0f441f280270042003c03882a70c1a0ffc04f82010166034e425885710c2034c51681770b82028a069d64b0b82036204fc109013d02ee1fe802b19f21072059c00125ea))) (q (ReplayFast.packedGroup 6 0x2c36b80030f2a1e642ff83dd0b2a4d842c6800f11f208940238019002e072c071806a8033002c00185ff07ba16549b082250cd21b5c3ca87990b1a003c0768227059612f43119633050e07241e08284802f014c0a4400b8002002c05e4015805a05f2009c039002608fc01b400b80061752004c17910864012003c081000e3afc0bc91b6800f0a5c1418ec0800b03e412a8506800700242e3807d0b8a0014003804f0f0e000c02b808504ba043400783690d7608440d0820f009100262e3807d0b8a0014001800704ba006c007836901ae04fc18e895900ae0da400181b7006a01ca003c0570b8a171c00280070ad61e0c07685ff0bfa026c00b40078b8e0014001801b001214d400785c500ae026c00c801d0bfa00ec10a8071000e080449d80150092110c38184150a2202849ad80e90015005600e8019002a0fac13480d6803b043413481028033026413483688013003c00484650b8e001400180190e1613ec38185c5119a01240dd80c1025201c4318801c803317f42e380050006006c0ff80710032110c2e288cd0252030410e80570f06080401781bb1096083c00e8861009218b4317874b0e3a00a200cc0050b8e01c4001801b0b8a015c1738019018206d40dd4019800a171c00d80188013003c03880088033171402b800300be030431a81ba80130024007801902c6171c00d8027000a000c02b8033037a00ec011914f04ca1b6c15c8f4913c200aa01dc5fd07a2093408540338b8e00242fe800f000a015c3c180270006006c2b5840f07f2085c12680230055006600485c70036000400780050006015c020878305ce1c0c26080190057012489781d1040224ea013d13f0047171c00280030b8a015c00cc1bb042a0302004c00f0011005604c822b0205002600a80570b8e0014001807d002e00642e281bb018200241c14019800a171c02085ff003615ac0948811099a399c19d86db058a022200bc5c7000a000c2e281bb03ea0e0c4ac80c1070608542734015a29e171c00280030036003c00a8033002e25648ed8827215216b4812816f2241005e2e3800f000a005c00140158b8e0014001800f002a476c4ac801780ae02da00ac5ad08ce40940288022800b171c00b85c5211a026c2aa8019004e4d6c137827504c628ec00a80051fb63ff47f48fc9055a4c140d481cc802b15ac00b80150032009c137803b0b8e1714015403b88ba19e2015c00f08c2164403683dd00ed009e00b85c5211a15542e3809b0b66016a011ceeb02f6448200cc5c700fa005400b85c5211a026c2aa91c900320bdc76280f70b6e470200cd35b0b8e01f400b85c5211a026c2aa80652012006c882816f210e03940e0806c802b005c00c856b0b3219a417380170032171c00d80230ad6166433485c5211a155404d8661024e016c0728249023e00540648e6b0355008e2e38017003201f42b585990cda1714846809b0aaa008c9ad8279220a28ec0f781cc80474024762817b220900662e380170b8a423404d8555003219b4139807d04e20bdc2db8080803308cc2ff87a30b8e005c2e2908d01361554151800f0032008c0138591007a28ec024825909720d8c7c0809303c5009e2e380170b8a42341c140238b8e17fc2e281f48033005c84685ff06f2171c00785c5003201b400b85c70b8a423404d85551c82404c06e85af2031006600b85ff211a015c4a24017802e0164011870708b60064013837b03b608a403083be804f005c00c922d0cc623c200cc0230e0e26e42e3801700b2006c0a18055005600647f882028047005c00d80670076050c09d85950b8a009c35d802303b604c4063821f177a0cec10140278b8e16542e2809b0aaa00ec09d814300fa005c00d80692392009c331866b04e62ef401580811fe2088a034c5c70b2a171404d85550ad600ec09d814300ce005c00d827104de0e040ed91db1dd6031c06e86ff0676478409885b503b100ee2ca801700ce506c91685c700fa0164094801b0b8a155404d800f02a6051c1af81170076076c16283a7012e09c4040403b820e00ea033c229002f005c22d8091007a019c92480618a560182033c45b0b8a1c1c2c992190a4a03f4287806180ce07e200bc00100c2165401e85c70036026c007801702a601f4094838b0076399438483db015d00ee0fa804914760304017885103760e0c44d8093007613a2030c595007a042a00bc0170b2a00f200bc5c50276050403085c700fa050c02b930b0036001c2f28bc70aaa026c2ca83fb00d21e0c26088f9002e2424041406980ae006c0038bc7123e1e0c47884c11fe2171c014827704ca09ec04d85550092015c0d4859b00d20ae4299872929c607e406580b1010e01d4118880b2c4901d603a842f01ba46ac9f6914a810f1a2c1c140698c36586c24686df019e05d488880dd222d018602b857c80bf000c0dd80c1042a017c1a387b7063a03ba02fc003036e0da4a0780d680a707ec13e401b8b8e017c029845b011a1e2c529801100020e843df80690d0e026c8c1808b01be081c0af86610035014e029808d001e1e2c2b580870742023c0308599028e01ec130811504b6006a030c06100bd023e02f808f00c31e9c030408f80be014c04781810742021c007856b0b32051c03d816107fe24da047c05f0f4a0182046c22100bd021e1ee806100bd01a676a82090541) (q (ReplayFast.packedGroup 5 0x2c00785c9007e0022006c00b001e172404c800904d2000c3be877f1fce23cc60986bb17d23064062862f103e003c001858b0f2e017418a40098b66002c3be9417001600241ee800f00e217243be8fe70756249c20f8279004e002c4418b2b0f323bac0ba90a88013002c1d5800b001e000c0a580710b921df43cd847b26b609e4346939300324d24080830c8007002c1d583fd001600340049349000616442ca85cb07c21554743939d008a11ea004c017001e0024009801f003a2c9c0968a9c803f002c00b800f0b96000c59b8b7117062c9c3f28a9c8027002c0048013124a002c0068595002e003c2e5800300e2009412e80230a7202645b68b31003e2a5a012cb7d164a2ccc54c87e516dd008e13491c90d460062004c0130011007600580110006003447994230b2a4024802822502f2043c71b401383ee002a004c00b124a002c00780710006003447994230886005c2e580130d76002400e8023156630645fb81eb04be4402011c02319022c3c3f28da080470fac1b2812d1581007604c8c7907d63732004c00b00261e5435d800f00e2000c00688f3284616442ca858d002e172c29c80ed003209a40048099003a05cc6398b07003f056cafa401d84360854744401980163b3415d4013a7fe002a006c00b002e003c2e58003003a1e643ca86d70046043c9ad827904e603ac9c980290f4a0f6c1e8802b044a099c00f807900de05141af815312f201340648a8f03c248f4288829302a21b7400986ef001a01c4012400d805a01c4006801905d600ba016c02d00c605645c1402fa20a437c7b8913f01ce460a016cb2d163a2d6c5ac87e51521007e005801d0f3200a42e58023021e003c0158003044a0f441ed801704f24e4c36b8273005a16642b78571034a1074038935b051600bc01282f9247a0ca400f8555243e03347ca835115d21edc575402f95322a345458a9515360c743178250805b002c01180030b96242406480cd138500ae492800a8053002c00e802304f21e6420f4023801600743cc85cb0006008c01485551d0e17f40b3847a8053002c00e86d70f32003c00192cb00e2001a011c00b0006007436b800f002e0d7c247807b02a61e642e586d907fa08942948023004e01f4003402786ee002a011c7c1083900769fd800a803752a42aa401780160eac00593ff00161e642ff83dd11f2005c9ad814504f2487c48480310f8e528cade4019a37e472c14b91c4802f002c3cc88f90b96486400580190006172c00b87990dae1e5447c807d0bfe0f740078007091e094c13681b908320ff41e089b48033000c4a68224802f002c2ff83dd2042002c1d5800b27fe) (ReplayFast.packedGroup 4 0x160eac005802100060034a51800500fa001c6578001001207e42e740098ed20022003c00b001a002400093ff0d76528c09a8a09000e1d1c3a4831b063e0f7c2c28875061e22bc387823701a2238c3478ccc800f002c0048001026a00349ff85370686031442988b1250645ec36c81f91b41000603e80110006528c0008009001e00345678b0f15e60c5418f8006802351fc005400d8f6e0016007807100161de43bf800d0012008400194a305520c7c000807f001e001458380c5031e5052002c00b0042000c03f80091bee08f422180c500863514381800504aa03e4122801a801b0ff4005802129460aa400093ff001a1b64005800300fe00245838dcd16fa372c09a88f31b921c44319875100220054639400d8016002435d8003004204ac006828d042a090409282ef0e662c2a006c00b000601fc0048a97170604d44798b7f018a1f32003c0c5282900061ee841f0626002c00683dd083e000c000804b01fe2424403827929d90006005800d000223e447983dd0832107c179800f0006249ca7686d908c601c4003400d91f2000c00085cf001e0f743008b69033d001e969830b000d002600480030002173a004c00b0006003c2e48099001209a4006801317d21c1c60980c50e0622043be8fe70d7651342b181f88027)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40183 : (runProg 6 (evenMask 217) (s40183,get4 s40183 0) p40183).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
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
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h96 h100 h108 h111 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u47 := (R u111 Z2401 111)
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
  have good : Claims4 f s40183 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3441,Z7127,(R u1 Z4 1)⟩,⟨(R u65 Z847 65),Z4518,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u127 (R u96 Z1588 96) 127),(R Z5394 u120 120),(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨(R u126 Z2394 126),Z6138,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3649,Z7249,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1019 84),(R Z4712 u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1790,(R Z5496 u120 120),Z1790,Z1790⟩,⟨Z2623,(R Z6791 u80 80),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z367 71),Z3835,(R Z7446 u80 80),(R u71 Z367 71)⟩,⟨(R u71 Z1175 71),Z5029,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1966,(R (R Z5677 u100 100) u120 120),Z1966,Z1966⟩,⟨(R u126 Z2803 126),Z6893,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u12 Z563 12),Z4294,Z7646,(R u12 Z563 12)⟩,⟨Z1387,Z5294,Z1387,Z1387⟩,⟨Z2145,Z5777,Z2145,Z2145⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7022,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3491,Z7161,(R u65 Z23 65)⟩,⟨Z897,Z4570,Z897,Z897⟩,⟨Z1659,(R Z5415 u120 120),Z1659,Z1659⟩,⟨Z2454,Z6723,Z2454,Z2454⟩⟩,⟨⟨Z286,Z3690,Z7277,Z286⟩,⟨Z1074,Z4937,Z1074,Z1074⟩,⟨Z1830,(R (R Z5529 u100 100) u120 120),Z1830,Z1830⟩,⟨Z2651,Z6813,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z428 65),(R Z3927 u100 100),(R Z7481 u80 80),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),Z5199,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2007 71),(R Z5696 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 Z2865 127),Z6915,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z647,Z4334,Z7699,Z647⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5320,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z5804 u120 120),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u126 Z3206 126),(R Z7053 u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3545,(R Z7196 u80 80),(R u1 Z40 1)⟩,⟨(R Z941 u20 20),(R Z4612 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1706,(R Z5452 u100 100),Z1706,Z1706⟩,⟨(R u121 Z2547 121),Z6743,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3735,Z7310,(R u7 Z315 7)⟩,⟨Z1112,(R Z4963 u120 120),Z1112,Z1112⟩,⟨Z1898,(R Z5569 u120 120),Z1898,Z1898⟩,⟨Z2669,Z6841,Z2669,Z2669⟩⟩,⟨⟨Z484,Z4100,Z7529,Z484⟩,⟨(R (R Z1310 u30 30) u58 58),Z5233,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2042,(R Z5729 u120 120),Z2042,Z2042⟩,⟨(R u57 Z2940 57),(R Z6936 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z699 u80 80),(R Z4376 u100 100),Z7749,(R Z699 u80 80)⟩,⟨Z1485,(R Z5355 u100 100),Z1485,Z1485⟩,⟨(R u111 Z2233 111),Z5830,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3322,(R Z7073 u80 80),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3589,Z7220,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1003 84),(R Z4664 u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1758,Z5476,Z1758,Z1758⟩,⟨Z2589,Z6763,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z333 71),Z3787,Z7360,(R u71 Z333 71)⟩,⟨(R u7 Z1139 7),(R Z4998 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1928,(R Z5658 u100 100),Z1928,Z1928⟩,⟨(R (R Z2740 u54 54) u61 61),Z6867,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z535,Z4228,Z7591,Z535⟩,⟨Z1347,Z5268,Z1347,Z1347⟩,⟨(R u57 Z2086 57),Z5757,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6982,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4476 u100 100),Z7825,(R u71 Z748 71)⟩,⟨(R u126 Z1545 126),Z5375,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z5855,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3378,Z7096,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3447,Z7132,(R u1 Z9 1)⟩,⟨(R u65 Z854 65),Z4528,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u127 Z1595 127),Z5399,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 (R u111 Z2430 111) 127),(R Z6326 u80 80),(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3656,Z7255,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,(R Z4724 u120 120),Z1023,Z1023⟩,⟨Z1805,Z5501,Z1805,Z1805⟩,⟨Z2632,Z6796,Z2632,Z2632⟩⟩,⟨⟨(R u1 Z389 1),Z3854,(R Z7452 u80 80),(R u1 Z389 1)⟩,⟨(R Z1205 u20 20),Z5038,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1972,(R Z5682 u100 100),Z1972,Z1972⟩,⟨(R u126 Z2816 126),Z6899,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z599,(R Z4301 u120 120),Z7654,Z599⟩,⟨Z1391,Z5299,Z1391,Z1391⟩,⟨(R (R Z2161 u46 46) u58 58),Z5784,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3059 121),Z7037,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3503,(R Z7173 u80 80),(R u65 Z27 65)⟩,⟨(R u84 Z903 84),(R Z4580 u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u1 Z1672 1),Z5424,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u111 (R u108 Z2485 108) 111),Z6731,(R u111 (R u108 Z2485 108) 111),(R u111 (R u108 Z2485 108) 111)⟩⟩,⟨⟨Z290,Z3707,Z7285,Z290⟩,⟨Z1079,Z4943,Z1079,Z1079⟩,⟨(R Z1839 u44 44),Z5542,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2657,Z6819,Z2657,Z2657⟩⟩,⟨⟨Z440,Z3967,Z7496,Z440⟩,⟨(R u121 Z1265 121),Z5206,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2016 71),(R (R Z5702 u100 100) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2874 u120 120),Z6919,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z652,Z4344,Z7710,Z652⟩,⟨(R u84 Z1435 84),Z5325,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u111 (R u108 Z2216 108) 111),Z5809,(R u111 (R u108 Z2216 108) 111),(R u111 (R u108 Z2216 108) 111)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7057,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3551,Z7203,(R u1 Z45 1)⟩,⟨(R u84 Z947 84),Z4626,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1724,(R Z5461 u120 120),Z1724,Z1724⟩,⟨Z2556,(R Z6749 u80 80),Z2556,Z2556⟩⟩,⟨⟨(R u71 Z320 71),Z3741,Z7322,(R u71 Z320 71)⟩,⟨Z1119,Z4970,Z1119,Z1119⟩,⟨Z1903,Z5575,Z1903,Z1903⟩,⟨Z2677,Z6847,Z2677,Z2677⟩⟩,⟨⟨(R Z488 u76 76),Z4116,Z7544,(R Z488 u76 76)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5250 u100 100),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2052,Z5736,Z2052,Z2052⟩,⟨(R u57 Z2947 57),(R Z6941 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z703,Z4388,Z7761,Z703⟩,⟨(R Z1496 u125 125),(R Z5359 u100 100),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u108 Z2274 108),Z5838,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3331,(R Z7077 u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3595,Z7226,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1007 84),(R Z4682 u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1762 u100 100),Z5481,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2598,Z6772,Z2598,Z2598⟩⟩,⟨⟨(R u7 Z337 7),Z3801,Z7390,(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),Z5005,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5663 u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2748,Z6873,Z2748,Z2748⟩⟩,⟨⟨(R Z543 u76 76),Z4246,Z7599,(R Z543 u76 76)⟩,⟨Z1361,Z5275,Z1361,Z1361⟩,⟨(R u57 Z2099 57),Z5762,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6990,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u12 Z769 12),(R Z4486 u100 100),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1565,(R Z5379 u120 120),Z1565,Z1565⟩,⟨(R u111 Z2334 111),(R Z5863 u120 120),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3385,Z7102,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3469,Z7146,(R u1 Z15 1)⟩,⟨Z871,Z4546,Z871,Z871⟩,⟨(R u96 Z1634 96),Z5404,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u127 (R u111 Z2437 111) 127),Z6682,(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩⟩,⟨⟨Z262,Z3665,Z7265,Z262⟩,⟨Z1044,Z4926,Z1044,Z1044⟩,⟨(R Z1816 u100 100),(R Z5521 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2637,Z6801,Z2637,Z2637⟩⟩,⟨⟨(R u1 Z401 1),Z3861,(R Z7463 u80 80),(R u1 Z401 1)⟩,⟨(R u96 (R u84 Z1213 84) 96),Z5045,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨Z1976,(R Z5687 u100 100),Z1976,Z1976⟩,⟨Z2826,Z6904,Z2826,Z2826⟩⟩,⟨⟨Z625,Z4308,Z7667,Z625⟩,⟨(R u12 Z1397 12),(R Z5304 u120 120),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u108 Z2173 108),(R Z5793 u120 120),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u64 Z3089 64),Z7042,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3519,Z7181,(R u65 Z31 65)⟩,⟨Z908,Z4594,Z908,Z908⟩,⟨(R u65 Z1692 65),(R Z5443 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),Z6735,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z296,Z3713,(R Z7295 u80 80),Z296⟩,⟨(R (R Z1100 u30 30) u54 54),Z4948,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1871,Z5552,Z1871,Z1871⟩,⟨Z2661,Z6824,Z2661,Z2661⟩⟩,⟨⟨(R u12 Z454 12),Z4068,Z7510,(R u12 Z454 12)⟩,⟨(R u121 Z1274 121),Z5215,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2022 71),Z5712,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u64 Z2886 64),Z6923,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z663,Z4351,Z7735,Z663⟩,⟨Z1461,Z5333,Z1461,Z1461⟩,⟨(R u111 (R u108 Z2221 108) 111),Z5817,(R u111 (R u108 Z2221 108) 111),(R u111 (R u108 Z2221 108) 111)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7062,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3568,Z7209,(R u65 Z65 65)⟩,⟨Z958,(R Z4640 u120 120),Z958,Z958⟩,⟨Z1732,Z5467,Z1732,Z1732⟩,⟨Z2570,Z6753,Z2570,Z2570⟩⟩,⟨⟨(R u71 Z325 71),Z3773,Z7333,(R u71 Z325 71)⟩,⟨Z1125,Z4977,Z1125,Z1125⟩,⟨Z1914,(R Z5581 u120 120),Z1914,Z1914⟩,⟨(R Z2689 u20 20),Z6854,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4206 u100 100),Z7560,(R Z492 u76 76)⟩,⟨Z1328,(R Z5254 u100 100),Z1328,Z1328⟩,⟨Z2058,(R Z5744 u120 120),Z2058,Z2058⟩,⟨(R u121 Z2952 121),Z6957,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4403,Z7798,(R u7 Z710 7)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5364,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5843,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3352,Z7084,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,Z3610,Z7232,Z141⟩,⟨(R u84 Z1011 84),Z4695,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1767,Z5486,Z1767,Z1767⟩,⟨Z2607,(R Z6779 u80 80),Z2607,Z2607⟩⟩,⟨⟨(R u7 Z341 7),Z3808,(R Z7413 u80 80),(R u7 Z341 7)⟩,⟨(R u71 Z1161 71),Z5017,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1953,(R Z5667 u100 100),Z1953,Z1953⟩,⟨Z2758,Z6885,Z2758,Z2758⟩⟩,⟨⟨(R u12 Z548 12),(R Z4268 u100 100),Z7613,(R u12 Z548 12)⟩,⟨Z1370,(R Z5282 u120 120),Z1370,Z1370⟩,⟨(R u121 Z2119 121),Z5768,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3022 57),Z6996,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4494 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1579 u63 63),Z5384,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2380 126),Z5958,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3415,Z7108,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3473,Z7153,(R u65 Z19 65)⟩,⟨(R Z885 u20 20),Z4560,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),(R Z5409 u120 120),(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨(R u127 (R u111 Z2443 111) 127),Z6717,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩⟩,⟨⟨Z270,Z3674,Z7271,Z270⟩,⟨Z1058,Z4931,Z1058,Z1058⟩,⟨Z1822,(R Z5525 u100 100),Z1822,Z1822⟩,⟨Z2645,Z6809,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z421 65),Z3868,(R Z7472 u80 80),(R u65 Z421 65)⟩,⟨(R u96 (R u84 Z1225 84) 96),Z5052,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨(R u7 Z1987 7),(R Z5691 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2850 u63 63),Z6909,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z635,Z4326,Z7677,Z635⟩,⟨(R (R Z1416 u20 20) u32 32),(R Z5310 u120 120),(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨Z2187,(R Z5799 u120 120),Z2187,Z2187⟩,⟨(R u108 Z3117 108),Z7047,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨Z35,Z3527,(R Z7190 u80 80),Z35⟩,⟨Z932,Z4603,Z932,Z932⟩,⟨(R u65 Z1700 65),(R Z5448 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2538 121),Z6739,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3719,(R Z7300 u80 80),(R u7 Z305 7)⟩,⟨Z1105,Z4956,Z1105,Z1105⟩,⟨Z1879,(R Z5563 u120 120),Z1879,Z1879⟩,⟨Z2665,Z6832,Z2665,Z2665⟩⟩,⟨⟨Z472,Z4084,Z7520,Z472⟩,⟨(R u121 Z1280 121),Z5220,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2033,Z5721,Z2033,Z2033⟩,⟨(R u64 Z2896 64),Z6927,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z683,(R Z4360 u120 120),Z7742,Z683⟩,⟨(R (R Z1471 u30 30) u61 61),Z5338,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 Z2225 108),Z5823,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3317,(R Z7068 u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3574,Z7215,(R u65 Z69 65)⟩,⟨(R u84 Z999 84),Z4654,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1746,Z5471,Z1746,Z1746⟩,⟨(R Z2584 u58 58),Z6757,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 Z329 71),Z3780,Z7342,(R u71 Z329 71)⟩,⟨Z1129,(R Z4994 u100 100),Z1129,Z1129⟩,⟨Z1922,(R Z5654 u100 100),Z1922,Z1922⟩,⟨(R u84 Z2707 84),Z6861,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u12 Z499 12),Z4218,Z7582,(R u12 Z499 12)⟩,⟨Z1340,Z5259,Z1340,Z1340⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5750 u120 120),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u121 Z2957 121),Z6965,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4416,Z7807,(R u7 Z722 7)⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z5370 u120 120),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2295,Z5848,Z2295,Z2295⟩,⟨Z3372,Z7089,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3641,Z7242,(R u84 Z179 84)⟩,⟨(R u84 Z1015 84),Z4702,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1773,(R Z5491 u120 120),Z1773,Z1773⟩,⟨Z2612,(R Z6785 u80 80),Z2612,Z2612⟩⟩,⟨⟨(R u71 Z361 71),Z3824,(R Z7438 u80 80),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),Z5024,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1960,(R Z5672 u100 100),Z1960,Z1960⟩,⟨(R Z2767 u125 125),Z6889,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u12 Z554 12),Z4284,Z7633,(R u12 Z554 12)⟩,⟨Z1377,(R Z5289 u120 120),Z1377,Z1377⟩,⟨(R u121 Z2126 121),Z5772,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7011,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4502 u100 100) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u127 (R u96 Z1583 96) 127),Z5388,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨(R u126 Z2388 126),Z6010,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3428,Z7121,Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3443,Z7129,(R u1 Z5 1)⟩,⟨(R u65 Z849 65),Z4520,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u127 (R u96 Z1589 96) 127),Z5395,(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨Z2396,Z6162,Z2396,Z2396⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3651,Z7250,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1020 84),Z4714,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1791,Z5497,Z1791,Z1791⟩,⟨Z2626,(R Z6792 u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u71 Z370 71),Z3837,(R Z7447 u80 80),(R u71 Z370 71)⟩,⟨Z1182,(R Z5033 u120 120),Z1182,Z1182⟩,⟨Z1968,(R Z5678 u100 100),Z1968,Z1968⟩,⟨(R u126 Z2806 126),Z6894,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R (R u12 Z569 12) u44 44),Z4295,Z7647,(R (R u12 Z569 12) u44 44)⟩,⟨Z1388,(R Z5295 u120 120),Z1388,Z1388⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5780 u120 120),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7025,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3498,Z7162,(R u65 Z24 65)⟩,⟨Z899,Z4571,Z899,Z899⟩,⟨(R u1 Z1663 1),(R Z5419 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2476 u44 44) u46 46) u47 47),Z6725,(R (R (R Z2476 u44 44) u46 46) u47 47),(R (R (R Z2476 u44 44) u46 46) u47 47)⟩⟩,⟨⟨Z287,Z3691,Z7278,Z287⟩,⟨Z1075,(R Z4940 u100 100),Z1075,Z1075⟩,⟨Z1831,(R Z5530 u100 100),Z1831,Z1831⟩,⟨Z2652,Z6816,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z430 65),Z3939,(R Z7482 u80 80),(R u65 Z430 65)⟩,⟨(R u57 Z1251 57),Z5201,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u71 Z2010 71),(R Z5698 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 Z2866 127),Z6916,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z649,Z4338,Z7705,Z649⟩,⟨(R u96 Z1427 96),Z5321,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2212 u44 44) u47 47),Z5805,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u126 Z3207 126),Z7054,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3546,(R Z7197 u80 80),(R u1 Z41 1)⟩,⟨(R Z942 u20 20),Z4614,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1712,Z5457,Z1712,Z1712⟩,⟨(R u121 Z2548 121),Z6746,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3737,Z7314,(R u7 Z317 7)⟩,⟨Z1114,Z4964,Z1114,Z1114⟩,⟨Z1899,Z5570,Z1899,Z1899⟩,⟨Z2671,Z6842,Z2671,Z2671⟩⟩,⟨⟨Z485,Z4102,Z7533,Z485⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5247 u100 100),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2044,Z5730,Z2044,Z2044⟩,⟨(R u57 Z2941 57),(R Z6937 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z700 u80 80),Z4378,Z7752,(R Z700 u80 80)⟩,⟨Z1487,(R Z5356 u100 100),Z1487,Z1487⟩,⟨(R u111 Z2234 111),(R Z5832 u120 120),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3325,(R Z7074 u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3591,Z7221,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1004 84),Z4666,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1759 u100 100),Z5477,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2590,Z6766,Z2590,Z2590⟩⟩,⟨⟨Z334,Z3789,Z7364,Z334⟩,⟨(R u7 Z1141 7),(R (R Z4999 u100 100) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1931,(R Z5659 u100 100),Z1931,Z1931⟩,⟨(R (R Z2741 u54 54) u61 61),Z6868,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z538,Z4232,Z7592,Z538⟩,⟨Z1349,Z5269,Z1349,Z1349⟩,⟨(R u57 Z2089 57),(R Z5758 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6985,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z4478 u100 100),Z7835,(R u111 (R u71 Z749 71) 111)⟩,⟨(R u126 Z1546 126),Z5376,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5857 u120 120),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3380,Z7097,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3449,Z7136,(R u1 Z12 1)⟩,⟨(R u65 Z856 65),Z4532,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u127 Z1597 127),(R Z5400 u120 120),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u111 Z2432 111),Z6410,(R u111 Z2432 111),(R u111 Z2432 111)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3658,Z7256,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1025,Z4921,Z1025,Z1025⟩,⟨(R Z1813 u100 100),(R Z5503 u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2633,Z6798,Z2633,Z2633⟩⟩,⟨⟨(R u1 Z392 1),Z3858,(R Z7455 u80 80),(R u1 Z392 1)⟩,⟨(R Z1206 u32 32),(R Z5039 u120 120),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z1973,(R Z5683 u100 100),Z1973,Z1973⟩,⟨(R u126 Z2818 126),Z6900,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z609,(R Z4303 u120 120),Z7660,Z609⟩,⟨Z1392,(R Z5300 u120 120),Z1392,Z1392⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5786 u120 120),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3060 121),(R Z7038 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3505,Z7176,(R u65 Z28 65)⟩,⟨(R u84 Z904 84),Z4582,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u1 Z1674 1),Z5425,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u108 Z2491 108),Z6732,(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨Z293,Z3708,Z7286,Z293⟩,⟨Z1082,Z4945,Z1082,Z1082⟩,⟨(R Z1842 u44 44),Z5543,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2658,Z6821,Z2658,Z2658⟩⟩,⟨⟨(R u12 Z443 12),Z4056,Z7502,(R u12 Z443 12)⟩,⟨(R u121 Z1268 121),(R Z5210 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z5703 u100 100),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u64 Z2883 64),Z6920,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨Z653,Z4346,Z7713,Z653⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z5328 u100 100),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u108 Z2217 108),(R Z5811 u120 120),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 (R u111 Z3254 111) 127),Z7058,(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3563,Z7204,(R u65 Z62 65)⟩,⟨(R u84 Z948 84),Z4628,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1725,Z5462,Z1725,Z1725⟩,⟨Z2560,Z6750,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z321 71),Z3756,Z7325,(R u71 Z321 71)⟩,⟨Z1121,Z4972,Z1121,Z1121⟩,⟨Z1905,Z5577,Z1905,Z1905⟩,⟨Z2678,Z6849,Z2678,Z2678⟩⟩,⟨⟨(R Z489 u76 76),Z4192,Z7547,(R Z489 u76 76)⟩,⟨Z1317,(R Z5251 u100 100),Z1317,Z1317⟩,⟨Z2053,Z5738,Z2053,Z2053⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6949,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z704 u80 80),Z4390,Z7762,(R Z704 u80 80)⟩,⟨(R Z1497 u125 125),(R (R Z5360 u100 100) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u108 Z2280 108),Z5839,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3337,(R Z7080 u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3596,Z7227,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1008 84),(R Z4684 u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1763,Z5482,Z1763,Z1763⟩,⟨Z2599,Z6773,Z2599,Z2599⟩⟩,⟨⟨(R u7 Z338 7),Z3803,(R Z7401 u80 80),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),(R Z5009 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5664 u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2749,Z6876,Z2749,Z2749⟩⟩,⟨⟨(R Z544 u76 76),Z4248,Z7605,(R Z544 u76 76)⟩,⟨Z1363,Z5277,Z1363,Z1363⟩,⟨(R u121 Z2112 121),Z5763,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3018,Z6991,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z771 12),(R Z4488 u100 100),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1574 u32 32),Z5380,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u111 Z2336 111),Z5864,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3386,Z7105,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3470,Z7147,(R u1 Z16 1)⟩,⟨Z881,Z4548,Z881,Z881⟩,⟨(R u96 Z1637 96),(R Z5405 u120 120),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u127 (R u111 Z2439 111) 127),Z6713,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩⟩,⟨⟨Z267,Z3670,Z7266,Z267⟩,⟨Z1046,Z4927,Z1046,Z1046⟩,⟨Z1817,(R Z5522 u100 100),Z1817,Z1817⟩,⟨Z2640,Z6806,Z2640,Z2640⟩⟩,⟨⟨(R u1 Z402 1),Z3862,(R Z7466 u80 80),(R u1 Z402 1)⟩,⟨(R u96 (R u84 Z1219 84) 96),(R Z5048 u120 120),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z1977,(R Z5688 u100 100),Z1977,Z1977⟩,⟨Z2831,Z6905,Z2831,Z2831⟩⟩,⟨⟨Z626,Z4316,Z7668,Z626⟩,⟨Z1398,Z5305,Z1398,Z1398⟩,⟨(R u108 Z2175 108),Z5794,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R Z3095 u44 44) u58 58),Z7043,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3521,Z7182,(R u65 Z32 65)⟩,⟨Z910,Z4598,Z910,Z910⟩,⟨(R u65 Z1694 65),(R Z5444 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),Z6736,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z297,Z3715,(R Z7296 u80 80),Z297⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4949 u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1873,Z5553,Z1873,Z1873⟩,⟨Z2662,Z6827,Z2662,Z2662⟩⟩,⟨⟨(R u12 Z456 12),(R Z4074 u100 100),Z7512,(R u12 Z456 12)⟩,⟨(R u121 Z1276 121),Z5216,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z5713,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u64 Z2887 64),Z6924,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4352,Z7736,(R (R Z675 u30 30) u46 46)⟩,⟨Z1464,Z5334,Z1464,Z1464⟩,⟨(R u111 (R u108 Z2222 108) 111),Z5818,(R u111 (R u108 Z2222 108) 111),(R u111 (R u108 Z2222 108) 111)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7063,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3569,Z7210,(R u65 Z66 65)⟩,⟨Z969,Z4642,Z969,Z969⟩,⟨Z1734,Z5468,Z1734,Z1734⟩,⟨Z2576,Z6754,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z326 71),Z3775,Z7334,(R u71 Z326 71)⟩,⟨Z1126,(R Z4991 u100 100),Z1126,Z1126⟩,⟨Z1919,Z5582,Z1919,Z1919⟩,⟨Z2694,Z6856,Z2694,Z2694⟩⟩,⟨⟨Z493,(R Z4208 u100 100),Z7568,Z493⟩,⟨Z1336,(R (R Z5255 u100 100) u120 120),Z1336,Z1336⟩,⟨Z2071,Z5745,Z2071,Z2071⟩,⟨(R u121 Z2953 121),Z6960,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4408,Z7801,(R u7 Z713 7)⟩,⟨(R u126 Z1533 126),Z5366,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z5844 u120 120),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3353,Z7085,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3611,Z7236,(R u12 Z152 12)⟩,⟨(R u84 Z1012 84),(R Z4698 u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1768,Z5488,Z1768,Z1768⟩,⟨Z2608,(R Z6780 u80 80),Z2608,Z2608⟩⟩,⟨⟨(R u7 Z342 7),Z3818,(R Z7417 u80 80),(R u7 Z342 7)⟩,⟨(R u71 Z1163 71),(R Z5018 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1955,(R Z5668 u100 100),Z1955,Z1955⟩,⟨Z2761,(R Z6886 u80 80),Z2761,Z2761⟩⟩,⟨⟨(R u12 Z549 12),Z4270,Z7616,(R u12 Z549 12)⟩,⟨Z1372,Z5283,Z1372,Z1372⟩,⟨(R u121 Z2121 121),Z5769,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3032 57),Z6999,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4495 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u96 Z1580 96),Z5385,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u126 Z2382 126),Z5962,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3424,Z7112,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3475,Z7156,(R u65 Z20 65)⟩,⟨(R Z887 u20 20),Z4562,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z5410,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨(R u127 (R u111 Z2444 111) 127),Z6718,(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩⟩,⟨⟨Z271,Z3675,Z7272,Z271⟩,⟨Z1070,Z4932,Z1070,Z1070⟩,⟨Z1824,(R Z5526 u100 100),Z1824,Z1824⟩,⟨Z2646,Z6810,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z422 65),Z3875,(R Z7474 u80 80),(R u65 Z422 65)⟩,⟨Z1235,(R Z5054 u120 120),Z1235,Z1235⟩,⟨(R u7 Z1990 7),(R Z5693 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2851 u63 63),Z6910,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z641,Z4328,Z7691,Z641⟩,⟨(R u96 Z1421 96),(R Z5315 u100 100),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2189,Z5800,Z2189,Z2189⟩,⟨(R Z3119 u128 128),Z7048,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3530,(R Z7192 u80 80),(R u1 Z36 1)⟩,⟨Z935,Z4604,Z935,Z935⟩,⟨(R u65 Z1701 65),(R Z5449 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2541 121),Z6740,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3721,(R Z7301 u80 80),(R u7 Z306 7)⟩,⟨Z1107,Z4959,Z1107,Z1107⟩,⟨Z1893,Z5564,Z1893,Z1893⟩,⟨Z2666,Z6833,Z2666,Z2666⟩⟩,⟨⟨Z473,Z4088,Z7523,Z473⟩,⟨Z1282,(R Z5223 u100 100),Z1282,Z1282⟩,⟨Z2036,(R Z5722 u120 120),Z2036,Z2036⟩,⟨Z2897,Z6930,Z2897,Z2897⟩⟩,⟨⟨Z686,Z4362,Z7743,Z686⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5352 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u111 Z2226 111),(R Z5825 u120 120),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3318,(R Z7070 u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,Z7216,(R u65 Z70 65)⟩,⟨(R u84 Z1000 84),Z4655,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1755,Z5473,Z1755,Z1755⟩,⟨(R (R Z2585 u54 54) u58 58),Z6758,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z330 71),Z3782,Z7347,(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R Z4995 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1923,(R Z5655 u100 100),Z1923,Z1923⟩,⟨(R (R Z2713 u100 100) u120 120),Z6862,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u12 Z503 12),Z4220,Z7588,(R u12 Z503 12)⟩,⟨Z1341,Z5261,Z1341,Z1341⟩,⟨(R (R Z2081 u100 100) u120 120),Z5754,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u121 Z2961 121),Z6972,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4469 u100 100),Z7810,(R u71 Z742 71)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5371,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2313,(R Z5850 u120 120),Z2313,Z2313⟩,⟨Z3373,Z7090,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3642,Z7243,(R (R Z189 u76 76) u100 100)⟩,⟨(R u84 Z1016 84),Z4703,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1776,Z5492,Z1776,Z1776⟩,⟨Z2613,(R Z6786 u80 80),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z363 71),Z3825,(R Z7439 u80 80),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),Z5025,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1962,(R Z5673 u100 100),Z1962,Z1962⟩,⟨(R Z2769 u125 125),Z6890,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u12 Z557 12),Z4286,Z7637,(R u12 Z557 12)⟩,⟨Z1379,Z5290,Z1379,Z1379⟩,⟨(R u121 Z2128 121),Z5774,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3046 121),Z7014,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4504 u100 100) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1584 96),Z5390,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u126 Z2390 126),Z6030,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3433,Z7122,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3445,Z7130,(R u1 Z6 1)⟩,⟨(R u65 Z851 65),Z4524,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u127 Z1592 127),Z5397,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u111 Z2428 111),Z6210,(R u111 Z2428 111),(R u111 Z2428 111)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3652,Z7251,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1021 84),Z4716,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1802,Z5499,Z1802,Z1802⟩,⟨Z2629,Z6794,Z2629,Z2629⟩⟩,⟨⟨(R Z386 u80 80),Z3840,(R Z7448 u80 80),(R Z386 u80 80)⟩,⟨Z1198,Z5034,Z1198,Z1198⟩,⟨Z1969,(R Z5680 u100 100),Z1969,Z1969⟩,⟨(R u126 Z2807 126),Z6895,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R (R u12 Z570 12) u44 44),Z4296,Z7650,(R (R u12 Z570 12) u44 44)⟩,⟨Z1389,Z5296,Z1389,Z1389⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5781,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7029,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3500,Z7165,(R u65 Z25 65)⟩,⟨(R u84 Z901 84),Z4576,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u1 Z1666 1),Z5421,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u111 (R u108 Z2481 108) 111),Z6726,(R u111 (R u108 Z2481 108) 111),(R u111 (R u108 Z2481 108) 111)⟩⟩,⟨⟨Z288,Z3694,Z7281,Z288⟩,⟨Z1076,Z4941,Z1076,Z1076⟩,⟨Z1834,(R Z5539 u120 120),Z1834,Z1834⟩,⟨Z2655,Z6817,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z431 65),Z3947,Z7491,(R u65 Z431 65)⟩,⟨(R u57 Z1253 57),Z5202,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u111 (R u71 Z2012 71) 111),(R (R Z5699 u100 100) u120 120),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u127 Z2868 127),(R Z6917 u80 80),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z650,Z4340,Z7706,Z650⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5322,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R Z2213 u44 44),Z5807,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3208 126),Z7055,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3547,(R Z7200 u80 80),(R u1 Z42 1)⟩,⟨Z943,Z4616,Z943,Z943⟩,⟨Z1720,Z5458,Z1720,Z1720⟩,⟨(R u121 Z2550 121),Z6747,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3738,Z7318,(R u71 Z318 71)⟩,⟨Z1116,(R Z4967 u100 100),Z1116,Z1116⟩,⟨Z1900,Z5572,Z1900,Z1900⟩,⟨Z2672,Z6843,Z2672,Z2672⟩⟩,⟨⟨Z486,Z4108,Z7539,Z486⟩,⟨(R Z1312 u58 58),(R Z5248 u100 100),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2047,Z5732,Z2047,Z2047⟩,⟨(R u57 Z2945 57),(R Z6939 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z701 u80 80),Z4384,Z7753,(R Z701 u80 80)⟩,⟨Z1490,(R Z5357 u100 100),Z1490,Z1490⟩,⟨(R u108 Z2269 108),Z5833,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3326,(R Z7075 u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3593,Z7222,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1005 84),Z4668,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z1760 u100 100),(R Z5478 u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2592,Z6769,Z2592,Z2592⟩⟩,⟨⟨(R u7 Z335 7),Z3791,Z7375,(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),(R Z5000 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1937,(R (R Z5660 u100 100) u120 120),Z1937,Z1937⟩,⟨(R (R Z2743 u54 54) u61 61),Z6869,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z540 u76 76),Z4240,Z7595,(R Z540 u76 76)⟩,⟨Z1355,Z5270,Z1355,Z1355⟩,⟨(R u57 Z2095 57),Z5759,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6986,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z4480 u100 100),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1553,Z5377,Z1553,Z1553⟩,⟨(R (R Z2321 u47 47) u61 61),Z5858,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3382,Z7100,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3454,Z7139,(R u1 Z13 1)⟩,⟨Z864,Z4535,Z864,Z864⟩,⟨(R u127 Z1598 127),Z5401,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 (R u111 Z2433 111) 127),Z6622,(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3661,Z7257,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1032,Z4922,Z1032,Z1032⟩,⟨(R Z1814 u100 100),Z5504,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2634,Z6799,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z396 1),Z3859,(R Z7461 u80 80),(R u1 Z396 1)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5040,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z1974,(R (R Z5684 u100 100) u120 120),Z1974,Z1974⟩,⟨(R Z2821 u120 120),Z6901,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z620,(R Z4304 u120 120),Z7662,Z620⟩,⟨Z1393,Z5301,Z1393,Z1393⟩,⟨(R u108 Z2164 108),Z5789,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3071,Z7040,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3506,Z7178,(R u65 Z29 65)⟩,⟨(R u84 Z905 84),Z4584,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u1 Z1675 1),(R Z5428 u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2507,(R Z6733 u80 80),Z2507,Z2507⟩⟩,⟨⟨Z294,Z3710,(R Z7293 u80 80),Z294⟩,⟨Z1088,Z4946,Z1088,Z1088⟩,⟨(R Z1843 u44 44),Z5544,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2659,Z6822,Z2659,Z2659⟩⟩,⟨⟨(R u12 Z452 12),Z4060,Z7506,(R u12 Z452 12)⟩,⟨(R u121 Z1270 121),Z5211,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2019 71),(R (R Z5705 u100 100) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2884,Z6921,Z2884,Z2884⟩⟩,⟨⟨Z654,Z4348,Z7716,Z654⟩,⟨Z1447,Z5330,Z1447,Z1447⟩,⟨(R u108 Z2219 108),Z5812,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 (R u111 Z3256 111) 127),Z7059,(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3564,Z7205,(R u65 Z63 65)⟩,⟨(R u84 Z950 84),Z4631,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1726,Z5464,Z1726,Z1726⟩,⟨Z2563,Z6751,Z2563,Z2563⟩⟩,⟨⟨(R u71 Z322 71),Z3760,Z7326,(R u71 Z322 71)⟩,⟨Z1123,Z4973,Z1123,Z1123⟩,⟨Z1908,(R Z5578 u120 120),Z1908,Z1908⟩,⟨Z2680,Z6850,Z2680,Z2680⟩⟩,⟨⟨(R Z490 u76 76),Z4196,Z7550,(R Z490 u76 76)⟩,⟨Z1322,(R Z5252 u100 100),Z1322,Z1322⟩,⟨Z2054,Z5739,Z2054,Z2054⟩,⟨(R u121 Z2949 121),Z6953,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z705,Z4392,Z7774,Z705⟩,⟨(R Z1498 u125 125),(R Z5361 u100 100),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z5840 u120 120),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3341,(R Z7081 u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3608,Z7228,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1009 84),Z4686,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1764 u100 100),Z5484,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2602,Z6774,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z339 7),Z3805,(R Z7405 u80 80),(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),Z5010,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5665 u100 100),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2755,Z6877,Z2755,Z2755⟩⟩,⟨⟨Z545,Z4260,Z7607,Z545⟩,⟨Z1364,Z5278,Z1364,Z1364⟩,⟨(R u121 Z2115 121),(R Z5765 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3020 57),Z6993,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z782 u32 32),(R Z4490 u100 100),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R (R Z1577 u32 32) u63 63),Z5382,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R Z2346 u125 125),(R Z5866 u120 120),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3388,Z7106,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3471,Z7150,(R u1 Z17 1)⟩,⟨Z882,Z4554,Z882,Z882⟩,⟨(R u96 Z1643 96),Z5406,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u111 Z2440 111),Z6714,(R u111 Z2440 111),(R u111 Z2440 111)⟩⟩,⟨⟨Z268,Z3671,Z7267,Z268⟩,⟨Z1047,Z4928,Z1047,Z1047⟩,⟨Z1819,(R Z5523 u100 100),Z1819,Z1819⟩,⟨Z2643,Z6807,Z2643,Z2643⟩⟩,⟨⟨(R u65 Z415 65),Z3864,(R Z7468 u80 80),(R u65 Z415 65)⟩,⟨(R u84 Z1220 84),Z5049,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1981 7),(R Z5689 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2846 u63 63),Z6906,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨Z628,(R Z4322 u100 100),Z7673,Z628⟩,⟨(R u12 Z1404 12),(R Z5307 u120 120),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u108 Z2177 108),Z5796,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u108 Z3105 108),Z7045,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3522,(R Z7188 u80 80),(R u65 Z33 65)⟩,⟨Z915,Z4600,Z915,Z915⟩,⟨(R u65 Z1695 65),(R Z5446 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2530,Z6737,Z2530,Z2530⟩⟩,⟨⟨Z298,Z3716,(R Z7297 u80 80),Z298⟩,⟨(R (R Z1102 u30 30) u54 54),Z4950,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1874,(R Z5556 u120 120),Z1874,Z1874⟩,⟨Z2663,Z6828,Z2663,Z2663⟩⟩,⟨⟨Z459,(R Z4076 u100 100),Z7516,Z459⟩,⟨(R u121 Z1277 121),Z5217,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2030,(R Z5714 u120 120),Z2030,Z2030⟩,⟨Z2888,Z6925,Z2888,Z2888⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4356,Z7739,(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5335,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 Z2223 108),(R Z5820 u120 120),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7066,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3570,Z7213,(R u65 Z67 65)⟩,⟨(R u84 Z997 84),Z4644,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1743,Z5469,Z1743,Z1743⟩,⟨(R (R Z2581 u54 54) u58 58),Z6755,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z327 71),Z3776,Z7337,(R u71 Z327 71)⟩,⟨Z1127,(R Z4992 u100 100),Z1127,Z1127⟩,⟨Z1920,(R Z5584 u120 120),Z1920,Z1920⟩,⟨(R u84 Z2696 84),Z6857,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u12 Z496 12),Z4212,Z7572,(R u12 Z496 12)⟩,⟨Z1337,(R Z5256 u100 100),Z1337,Z1337⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z5747 u120 120),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u121 Z2955 121),Z6961,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4412 u120 120),Z7803,(R u7 Z716 7)⟩,⟨(R u126 Z1535 126),Z5367,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z5845,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3357,Z7086,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3613,Z7238,(R u12 Z159 12)⟩,⟨(R u84 Z1013 84),(R Z4699 u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1770,Z5489,Z1770,Z1770⟩,⟨Z2610,(R Z6782 u80 80),Z2610,Z2610⟩⟩,⟨⟨(R u7 Z343 7),Z3821,(R Z7428 u80 80),(R u7 Z343 7)⟩,⟨(R u71 Z1165 71),Z5019,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1956,(R (R Z5669 u100 100) u120 120),Z1956,Z1956⟩,⟨Z2764,Z6887,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z551 12),Z4278,Z7618,(R u12 Z551 12)⟩,⟨Z1373,Z5285,Z1373,Z1373⟩,⟨(R u121 Z2123 121),Z5770,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3033 57),Z7003,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4496 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u96 Z1581 96),Z5386,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u126 Z2384 126),Z6002,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3425,Z7113,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,Z7157,(R u65 Z21 65)⟩,⟨(R u84 Z892 84),Z4564,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z5412 u120 120),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R u127 (R u111 Z2446 111) 127),Z6719,(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩⟩,⟨⟨Z284,Z3677,Z7273,Z284⟩,⟨Z1072,(R Z4934 u120 120),Z1072,Z1072⟩,⟨Z1825,(R Z5527 u100 100),Z1825,Z1825⟩,⟨Z2647,Z6811,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z424 65),Z3881,(R Z7477 u80 80),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),Z5197,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1993 7),(R Z5694 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z2862 127),Z6911,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z644,Z4330,Z7692,Z644⟩,⟨(R u84 Z1422 84),Z5317,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2204,Z5802,Z2204,Z2204⟩,⟨(R u126 Z3204 126),Z7051,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3531,(R Z7194 u80 80),(R u1 Z38 1)⟩,⟨(R Z938 u20 20),Z4608,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1703 65),(R Z5450 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),Z6741,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z310 7),Z3722,(R Z7302 u80 80),(R u7 Z310 7)⟩,⟨Z1108,Z4960,Z1108,Z1108⟩,⟨Z1894,Z5566,Z1894,Z1894⟩,⟨Z2667,Z6834,Z2667,Z2667⟩⟩,⟨⟨Z476,Z4094,Z7525,Z476⟩,⟨Z1288,Z5228,Z1288,Z1288⟩,⟨Z2038,Z5723,Z2038,Z2038⟩,⟨(R u64 Z2898 64),(R Z6932 u80 80),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z695,Z4364,Z7746,Z695⟩,⟨(R Z1473 u61 61),(R Z5353 u100 100),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u111 Z2228 111),Z5826,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3319,(R Z7071 u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3578,Z7217,(R u65 Z71 65)⟩,⟨(R u84 Z1001 84),Z4660,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1756,Z5474,Z1756,Z1756⟩,⟨(R (R Z2586 u54 54) u58 58),Z6759,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z331 71),Z3783,Z7356,(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),(R Z4996 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1924,(R Z5656 u100 100),Z1924,Z1924⟩,⟨Z2719,Z6863,Z2719,Z2719⟩⟩,⟨⟨Z509,Z4224,Z7589,Z509⟩,⟨Z1343,(R Z5265 u120 120),Z1343,Z1343⟩,⟨(R (R Z2082 u100 100) u120 120),Z5755,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u121 Z2962 121),Z6976,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4470 u100 100),Z7817,(R u71 Z745 71)⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5373,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z5853,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3375,Z7093,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z194,Z3644,Z7246,Z194⟩,⟨(R u84 Z1017 84),Z4704,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1787,Z5494,Z1787,Z1787⟩,⟨Z2619,(R Z6787 u80 80),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z364 71),Z3830,(R Z7443 u80 80),(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),(R Z5026 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1963,(R Z5674 u100 100),Z1963,Z1963⟩,⟨(R Z2770 u125 125),Z6891,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u12 Z558 12),Z4288,Z7641,(R u12 Z558 12)⟩,⟨Z1384,Z5292,Z1384,Z1384⟩,⟨Z2131,Z5775,Z2131,Z2131⟩,⟨(R u121 Z3047 121),Z7017,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4506 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1585 96),Z5391,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u126 Z2391 126),Z6094,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3434,Z7123,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3446,Z7131,(R u1 Z7 1)⟩,⟨(R u65 Z853 65),Z4526,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u127 Z1594 127),Z5398,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u111 Z2429 111),Z6246,(R u111 Z2429 111),(R u111 Z2429 111)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3653,Z7252,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1022 84),(R Z4722 u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1803,(R Z5500 u120 120),Z1803,Z1803⟩,⟨Z2630,Z6795,Z2630,Z2630⟩⟩,⟨⟨Z387,Z3841,(R Z7451 u80 80),Z387⟩,⟨(R (R Z1203 u20 20) u32 32),Z5036,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z1971,(R Z5681 u100 100),Z1971,Z1971⟩,⟨(R u126 Z2815 126),Z6896,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R u12 Z572 12) u44 44),Z4300,Z7651,(R (R u12 Z572 12) u44 44)⟩,⟨Z1390,Z5298,Z1390,Z1390⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5783 u120 120),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u121 Z3058 121),Z7030,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3501,Z7166,(R u65 Z26 65)⟩,⟨(R u84 Z902 84),(R Z4578 u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u1 Z1668 1),Z5423,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u111 Z2482 111),Z6729,(R u111 Z2482 111),(R u111 Z2482 111)⟩⟩,⟨⟨Z289,Z3696,Z7282,Z289⟩,⟨Z1077,Z4942,Z1077,Z1077⟩,⟨Z1837,Z5540,Z1837,Z1837⟩,⟨Z2656,Z6818,Z2656,Z2656⟩⟩,⟨⟨Z436,Z3966,Z7495,Z436⟩,⟨(R u57 Z1254 57),(R Z5205 u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u71 Z2013 71),(R Z5700 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 Z2869 127),Z6918,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z651,Z4342,Z7707,Z651⟩,⟨(R u96 Z1433 96),(R Z5324 u120 120),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z5808 u120 120),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u126 Z3209 126),Z7056,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3550,(R Z7201 u80 80),(R u1 Z43 1)⟩,⟨(R u84 Z945 84),Z4624,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1723,Z5460,Z1723,Z1723⟩,⟨(R u121 Z2551 121),Z6748,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3739,Z7320,(R u71 Z319 71)⟩,⟨Z1118,Z4969,Z1118,Z1118⟩,⟨Z1902,(R Z5574 u120 120),Z1902,Z1902⟩,⟨Z2674,Z6846,Z2674,Z2674⟩⟩,⟨⟨(R Z487 u76 76),(R Z4112 u120 120),Z7541,(R Z487 u76 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5249 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2050,(R Z5735 u120 120),Z2050,Z2050⟩,⟨(R u57 Z2946 57),(R Z6940 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z702 u80 80),Z4386,Z7754,(R Z702 u80 80)⟩,⟨(R Z1495 u125 125),(R Z5358 u100 100),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u108 Z2271 108),(R Z5835 u120 120),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3328,(R Z7076 u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3594,Z7225,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1006 84),Z4676,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1761 u100 100),Z5479,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2596,Z6770,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z336 7),Z3799,Z7386,(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),Z5002,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5661 u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6872,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4244 u120 120),Z7596,(R Z541 u76 76)⟩,⟨Z1358,(R Z5274 u120 120),Z1358,Z1358⟩,⟨(R u57 Z2097 57),Z5761,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6987,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u12 Z759 12),(R Z4484 u100 100),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1564,Z5378,Z1564,Z1564⟩,⟨(R u111 Z2332 111),(R Z5860 u120 120),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3384,Z7101,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3456,Z7145,(R u1 Z14 1)⟩,⟨Z869,(R Z4544 u120 120),Z869,Z869⟩,⟨(R u96 Z1633 96),Z5403,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u127 (R u111 Z2435 111) 127),Z6666,(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩⟩,⟨⟨Z247,Z3663,Z7259,Z247⟩,⟨Z1038,(R Z4925 u100 100),Z1038,Z1038⟩,⟨(R Z1815 u100 100),(R Z5506 u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2635,Z6800,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z398 1),Z3860,(R Z7462 u80 80),(R u1 Z398 1)⟩,⟨(R u96 Z1210 96),(R Z5044 u120 120),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1975,(R Z5685 u100 100),Z1975,Z1975⟩,⟨Z2825,Z6903,Z2825,Z2825⟩⟩,⟨⟨Z621,Z4306,Z7665,Z621⟩,⟨Z1394,Z5303,Z1394,Z1394⟩,⟨(R u108 Z2166 108),Z5790,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u64 Z3076 64),Z7041,(R u64 Z3076 64),(R u64 Z3076 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3517,Z7179,(R u65 Z30 65)⟩,⟨(R u84 Z906 84),Z4592,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1689 65),Z5429,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),Z6734,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z295,Z3712,(R Z7294 u80 80),Z295⟩,⟨(R (R Z1098 u30 30) u54 54),Z4947,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1844 u44 44),(R Z5548 u120 120),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2660,Z6823,Z2660,Z2660⟩⟩,⟨⟨(R u12 Z453 12),Z4064,Z7507,(R u12 Z453 12)⟩,⟨(R u121 Z1271 121),Z5212,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z5710,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨Z2885,Z6922,Z2885,Z2885⟩⟩,⟨⟨Z657,Z4350,Z7725,Z657⟩,⟨Z1459,Z5331,Z1459,Z1459⟩,⟨(R u111 (R u108 Z2220 108) 111),(R Z5814 u120 120),(R u111 (R u108 Z2220 108) 111),(R u111 (R u108 Z2220 108) 111)⟩,⟨(R u127 (R u111 Z3257 111) 127),Z7061,(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3566,Z7208,(R u65 Z64 65)⟩,⟨(R u84 Z952 84),Z4636,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1729,Z5466,Z1729,Z1729⟩,⟨Z2564,Z6752,Z2564,Z2564⟩⟩,⟨⟨(R u71 Z324 71),Z3763,Z7332,(R u71 Z324 71)⟩,⟨Z1124,(R Z4976 u120 120),Z1124,Z1124⟩,⟨Z1909,Z5579,Z1909,Z1909⟩,⟨Z2683,Z6851,Z2683,Z2683⟩⟩,⟨⟨Z491,Z4200,Z7559,Z491⟩,⟨Z1326,(R Z5253 u100 100),Z1326,Z1326⟩,⟨Z2055,Z5741,Z2055,Z2055⟩,⟨(R u121 Z2951 121),Z6954,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4396,Z7797,(R u7 Z707 7)⟩,⟨(R Z1499 u125 125),Z5363,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z5841,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3351,Z7083,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3609,Z7231,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1010 84),Z4688,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1765,(R Z5485 u120 120),Z1765,Z1765⟩,⟨Z2605,Z6777,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z340 7),Z3806,(R Z7409 u80 80),(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),Z5015,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1951,(R Z5666 u100 100),Z1951,Z1951⟩,⟨Z2757,Z6884,Z2757,Z2757⟩⟩,⟨⟨(R u12 Z547 12),(R Z4266 u100 100),Z7610,(R u12 Z547 12)⟩,⟨Z1365,Z5279,Z1365,Z1365⟩,⟨(R u121 Z2117 121),Z5766,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3021 57),Z6995,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z811,(R Z4492 u100 100),Z811,Z811⟩,⟨(R (R Z1578 u32 32) u63 63),Z5383,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R u126 Z2377 126),(R Z5869 u120 120),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3390,Z7107,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3472,Z7152,(R u1 Z18 1)⟩,⟨Z883,Z4556,Z883,Z883⟩,⟨(R (R u96 Z1654 96) u128 128),Z5408,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u127 (R u111 Z2441 111) 127),(R Z6716 u80 80),(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩⟩,⟨⟨Z269,Z3672,Z7270,Z269⟩,⟨Z1049,Z4930,Z1049,Z1049⟩,⟨Z1821,(R Z5524 u100 100),Z1821,Z1821⟩,⟨Z2644,Z6808,Z2644,Z2644⟩⟩,⟨⟨(R u65 Z418 65),Z3866,(R Z7469 u80 80),(R u65 Z418 65)⟩,⟨(R u96 Z1222 96),(R Z5051 u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u7 Z1984 7),(R (R Z5690 u100 100) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2848,Z6907,Z2848,Z2848⟩⟩,⟨⟨Z631,(R Z4324 u100 100),Z7676,Z631⟩,⟨(R u12 Z1410 12),Z5308,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2180,Z5798,Z2180,Z2180⟩,⟨(R u108 Z3107 108),Z7046,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3524,(R Z7189 u80 80),(R u65 Z34 65)⟩,⟨Z917,Z4602,Z917,Z917⟩,⟨(R u65 Z1698 65),(R Z5447 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2535 121),Z6738,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3718,(R Z7298 u80 80),(R u7 Z304 7)⟩,⟨Z1103,(R Z4954 u100 100),Z1103,Z1103⟩,⟨Z1876,Z5557,Z1876,Z1876⟩,⟨Z2664,Z6831,Z2664,Z2664⟩⟩,⟨⟨Z465,Z4078,Z7517,Z465⟩,⟨(R u121 Z1279 121),(R Z5219 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2031,Z5715,Z2031,Z2031⟩,⟨(R u64 Z2895 64),Z6926,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4358 u120 120),Z7741,(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5337 u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 Z2224 108),Z5821,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7067,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,Z7214,(R u65 Z68 65)⟩,⟨(R u84 Z998 84),Z4650,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1744,(R Z5470 u120 120),Z1744,Z1744⟩,⟨(R (R Z2582 u54 54) u58 58),Z6756,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z328 71),Z3778,Z7341,(R u71 Z328 71)⟩,⟨Z1128,(R Z4993 u100 100),Z1128,Z1128⟩,⟨Z1921,(R Z5653 u100 100),Z1921,Z1921⟩,⟨(R u84 Z2701 84),Z6858,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u12 Z497 12),Z4216,Z7578,(R u12 Z497 12)⟩,⟨Z1339,Z5258,Z1339,Z1339⟩,⟨(R Z2078 u100 100),Z5748,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2956 121),Z6963,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4414,Z7806,(R u7 Z719 7)⟩,⟨(R u126 Z1536 126),Z5368,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z5847 u120 120),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3359,Z7088,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3620,Z7241,(R Z164 u20 20)⟩,⟨(R u84 Z1014 84),(R Z4700 u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1771,Z5490,Z1771,Z1771⟩,⟨Z2611,(R Z6783 u80 80),Z2611,Z2611⟩⟩,⟨⟨(R u7 Z344 7),Z3823,(R Z7429 u80 80),(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),Z5021,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1957,(R Z5670 u100 100),Z1957,Z1957⟩,⟨(R Z2766 u125 125),Z6888,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u12 Z552 12),Z4282,Z7625,(R u12 Z552 12)⟩,⟨Z1375,Z5287,Z1375,Z1375⟩,⟨(R u121 Z2125 121),(R Z5771 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3034 57),Z7009,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4498 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u96 Z1582 96),(R Z5387 u120 120),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u126 Z2386 126),Z6006,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3427,Z7118,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,Z7158,(R u65 Z22 65)⟩,⟨(R u84 Z894 84),Z4568,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5413,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u111 Z2449 111),Z6720,(R u111 Z2449 111),(R u111 Z2449 111)⟩⟩,⟨⟨Z285,Z3689,Z7276,Z285⟩,⟨Z1073,Z4935,Z1073,Z1073⟩,⟨Z1828,(R Z5528 u100 100),Z1828,Z1828⟩,⟨Z2649,Z6812,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z427 65),Z3899,(R Z7478 u80 80),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),Z5198,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1996 7),(R (R Z5695 u100 100) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2863,Z6912,Z2863,Z2863⟩⟩,⟨⟨Z646,Z4332,Z7695,Z646⟩,⟨Z1424,Z5318,Z1424,Z1424⟩,⟨Z2209,Z5803,Z2209,Z2209⟩,⟨(R u126 Z3205 126),Z7052,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3534,(R Z7195 u80 80),(R u1 Z39 1)⟩,⟨(R Z940 u20 20),(R Z4610 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1704 65),(R (R Z5451 u100 100) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2544 121),Z6742,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3733,(R Z7305 u80 80),(R u7 Z314 7)⟩,⟨Z1110,Z4961,Z1110,Z1110⟩,⟨Z1897,Z5567,Z1897,Z1897⟩,⟨Z2668,Z6840,Z2668,Z2668⟩⟩,⟨⟨Z483,Z4096,Z7526,Z483⟩,⟨Z1302,(R Z5232 u120 120),Z1302,Z1302⟩,⟨Z2041,Z5725,Z2041,Z2041⟩,⟨(R u57 Z2939 57),(R Z6934 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z696,(R Z4374 u100 100),Z7747,Z696⟩,⟨Z1481,(R Z5354 u100 100),Z1481,Z1481⟩,⟨(R u111 Z2232 111),(R Z5829 u120 120),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3321,(R Z7072 u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3585,Z7219,Z88⟩,⟨(R u84 Z1002 84),(R Z4662 u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1757,Z5475,Z1757,Z1757⟩,⟨Z2587,Z6762,Z2587,Z2587⟩⟩,⟨⟨(R u71 Z332 71),Z3786,Z7357,(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R Z4997 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1925,(R Z5657 u100 100),Z1925,Z1925⟩,⟨Z2735,Z6864,Z2735,Z2735⟩⟩,⟨⟨Z519,Z4226,Z7590,Z519⟩,⟨Z1346,Z5266,Z1346,Z1346⟩,⟨Z2083,Z5756,Z2083,Z2083⟩,⟨(R u121 Z2963 121),Z6980,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z4474 u100 100),Z7818,(R u111 (R u71 Z746 71) 111)⟩,⟨(R u126 Z1544 126),Z5374,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z5854 u120 120),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3376,Z7094,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3645,Z7247,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1018 84),(R Z4711 u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1788,Z5495,Z1788,Z1788⟩,⟨Z2620,(R Z6788 u80 80),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z366 71),Z3833,(R Z7445 u80 80),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),Z5027,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1965,(R Z5675 u100 100),Z1965,Z1965⟩,⟨(R Z2771 u125 125),Z6892,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u12 Z560 12),Z4292,Z7645,(R u12 Z560 12)⟩,⟨Z1385,Z5293,Z1385,Z1385⟩,⟨Z2136,(R Z5776 u120 120),Z2136,Z2136⟩,⟨(R u121 Z3048 121),Z7020,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4508 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u127 (R u96 Z1586 96) 127),Z5392,(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨(R u126 Z2393 126),Z6106,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3437,Z7126,Z3437,Z3437⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40183 ok40183)
