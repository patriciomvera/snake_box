import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s25671 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125351036977163) (lf 155653) (lf 155653)) (node (lf 102266125508770) (lf 1008908579568877626) (lf 102266125508770) (lf 102266125508770)) (node (lf 8707854109071898132620) (lf 134705073340504) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1666396739890462770) (lf 7010483408616565243930) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1140957193) (lf 8043735265026314502172) (lf 1140957193) (lf 1140957193)) (node (lf 103915996881045) (lf 9150539933640156676168) (lf 103915996881045) (lf 103915996881045)) (node (lf 47834326425623) (lf 7674728314962298044424) (lf 47834326425623) (lf 47834326425623)) (node (lf 925761) (lf 8191120070829955956772) (lf 925761) (lf 925761))) (node (node (lf 3825475593) (lf 1008900882987483180) (lf 3825475593) (lf 3825475593)) (node (lf 1564735) (lf 981902374967394390) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 765688908372852748) (lf 1826911) (lf 1826911)) (node (lf 3506485) (lf 8191291218610912624696) (lf 3506485) (lf 3506485))) (node (node (lf 2886000675) (lf 7896044233139708969014) (lf 2886000675) (lf 2886000675)) (node (lf 127008023060679) (lf 1103490770289606676) (lf 127008023060679) (lf 127008023060679)) (node (lf 1108016365720846502) (lf 7231979442191768993812) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3178857))) (node (node (node (lf 872488965) (lf 1026943867054456843) (lf 872488965) (lf 872488965)) (node (lf 97318390243469) (lf 981896874993221696) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553310987325458780586000) (lf 6789068426640514777096) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023543) (lf 7305766421785276301338) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 9150593952646429409308) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 9150620998433449492552) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 1071931485487693832) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260685) (lf 1071946878650351652) (lf 3260685) (lf 3260685))) (node (node (lf 14698111123) (lf 9150422829054728552500) (lf 14698111123) (lf 14698111123)) (node (lf 4765294659) (lf 8486511200076538052698) (lf 4765294659) (lf 4765294659)) (node (lf 6510338129) (lf 936825694213242892) (lf 6510338129) (lf 6510338129)) (node (lf 3547567) (lf 936853182003937342) (lf 3547567) (lf 3547567))) (node (node (lf 10773132750418740527108) (lf 100064014368822) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933166964745) (lf 1103486373048336416) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282196226605860044872) (lf 936830093333495828) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3424633))) (node (node (node (lf 13221666949) (lf 8043591149838238384156) (lf 13221666949) (lf 13221666949)) (node (lf 11216124835161333678124) (lf 1080981565829988416) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 5839151123) (lf 6789095448238279049224) (lf 5839151123) (lf 5839151123)) (node (lf 16577650871) (lf 765699903489130528) (lf 16577650871) (lf 16577650871))) (node (node (lf 117110136348821) (lf 8486322023603420708908) (lf 117110136348821) (lf 117110136348821)) (node (lf 66524816023607) (lf 8486529206778466173004) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901717) (lf 666609717644263436) (lf 8120901717) (lf 8120901717)) (node (lf 3244315) (lf 792726998811541546) (lf 3244315) (lf 3244315))) (node (node (lf 103914386186381) (lf 8412616116499787612212) (lf 103914386186381) (lf 103914386186381)) (node (lf 55531042086981) (lf 1035953267077333092) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789603) (lf 7305604288900155785236) (lf 15369789603) (lf 15369789603)) (node (lf 3211601) (lf 909835982286176326) (lf 3211601) (lf 3211601))) (node (node (lf 8412526040113556504708) (lf 981884782781349942) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912455598217) (lf 1103512761730449446) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941709) (lf 738672808166719510) (lf 1941709) (lf 1941709)) (lf 85770362912779))) (node (node (node (lf 42334217805837) (lf 981870486714056732) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550824099) (lf 1117018059967332416) (lf 12550824099) (lf 12550824099)) (node (lf 1531270608053633044) (lf 7305703361494888349704) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1941693) (lf 7674737335355692335136) (lf 1941693) (lf 1941693))) (node (node (lf 2214780949) (lf 94566456229932) (lf 2214780949) (lf 2214780949)) (node (lf 105016045559979) (lf 8855446078252865290324) (lf 105016045559979) (lf 105016045559979)) (node (lf 120410684874907) (lf 8781343810401557757964) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195179) (lf 8191246178216592326704) (lf 3195179) (lf 3195179))) (node (node (lf 1269911) (lf 9150566944242804670516) (lf 1269911) (lf 1269911)) (node (lf 125908377182341) (lf 1103489669972656136) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074083391570215076) (lf 6789140490831622602772) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490139) (lf 114356189331536) (lf 3490139) (lf 3490139))) (node (node (lf 12416589989) (lf 981886979388473402) (lf 12416589989) (lf 12416589989)) (node (lf 42336231399437) (lf 1103489673596534846) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974385) (lf 882787996242837526) (lf 1974385) (lf 1974385)) (lf 1008906378532012043)))) (node (node (node (node (lf 548875) (lf 136347495432203) (lf 548875) (lf 548875)) (node (lf 24741897609229) (lf 918844280247222336) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 134706147213416) (lf 6376005711) (lf 6376005711)) (node (lf 2007219) (lf 720660608680460314) (lf 2007219) (lf 2007219))) (node (node (lf 2214731785) (lf 9150539909450900865052) (lf 2214731785) (lf 2214731785)) (node (lf 9002857884217955877012) (lf 9150548940839411433544) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511405016791359471638) (lf 7674737322161552801800) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227907) (lf 828752497295687716) (lf 3227907) (lf 3227907))) (node (node (lf 10330573028833030750228) (lf 1035922480751755308) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 34638576148527) (lf 1008923972731666518) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701903) (lf 792710507210866700) (lf 69825498701903) (lf 69825498701903)) (node (lf 3424567) (lf 1071957873766629432) (lf 3424567) (lf 3424567))) (node (node (lf 15235063971) (lf 9150422830154240180278) (lf 15235063971) (lf 15235063971)) (node (lf 1035945575462789314) (lf 1103478675795738646) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 62129454243941) (lf 7453367392674450538516) (lf 62129454243941) (lf 62129454243941)) (lf 3342697))) (node (node (node (lf 1409392645) (lf 131949851967499) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488486540) (lf 963886874261880896) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 132505178579145) (lf 666607517547266056) (lf 132505178579145) (lf 132505178579145)) (node (lf 8121147447) (lf 891797395594592282) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 9150611967044938924060) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 1117002667207360584) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401685) (lf 6051198665889813790732) (lf 5973401685) (lf 5973401685)) (node (lf 3244303) (lf 855775194571587622) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236565) (lf 954862082686713908) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161584323) (lf 1026940570264436826) (lf 14161584323) (lf 14161584323)) (node (lf 123710025113761) (lf 5682272796012252938260) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260743) (lf 104460584681534) (lf 3260743) (lf 3260743))) (node (node (lf 99517413499043) (lf 8855337975369133785142) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535120437257) (lf 134700912672800) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906463915) (lf 1071938082557329428) (lf 15906463915) (lf 15906463915)) (lf 3187075))) (node (node (node (lf 319495) (lf 810733703289798684) (lf 319495) (lf 319495)) (node (lf 16107577516) (lf 1026940568519524416) (lf 16107577516) (lf 16107577516)) (node (lf 14295916691) (lf 7010483398720960593928) (lf 14295916691) (lf 14295916691)) (node (lf 8121032761) (lf 792721501253402656) (lf 8121032761) (lf 8121032761))) (node (node (lf 954862087519248530) (lf 9150422824656682041388) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8120639541) (lf 9150666036628746534988) (lf 8120639541) (lf 8120639541)) (node (lf 8120901705) (lf 7305586270103599759372) (lf 8120901705) (lf 8120901705)) (node (lf 3440925) (lf 8191183124523274141738) (lf 3440925) (lf 3440925))) (node (node (lf 103914386137229) (lf 8412634130898297126964) (lf 103914386137229) (lf 103914386137229)) (node (lf 117111747289283) (lf 9150666050922397696102) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859779) (lf 6051252713483388846100) (lf 1859779) (lf 1859779)) (node (lf 3391829) (lf 936857581124190278) (lf 3391829) (lf 3391829))) (node (node (lf 10847144912192639614982) (lf 8855464076158700388406) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114362699792520) (lf 1103489672657010736) (lf 114362699792520) (lf 114362699792520)) (node (lf 16175177901) (lf 747680008495218710) (lf 16175177901) (lf 16175177901)) (lf 1080958476085461003))) (node (node (node (lf 95118293049477) (lf 1080949679992602652) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339638464533) (lf 126452293746752) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330671253) (lf 7305739390291907379208) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523735103) (lf 8781541979780278698016) (lf 8523735103) (lf 8523735103))) (node (node (lf 2214780937) (lf 9150503889449974857772) (lf 2214780937) (lf 2214780937)) (node (lf 102816351084699) (lf 8855464092651374805076) (lf 102816351084699) (lf 102816351084699)) (node (lf 990912328639266970) (lf 7231844329804901122060) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3440941) (lf 999895880608448560) (lf 3440941) (lf 3440941))) (node (node (lf 1826967) (lf 8486529193584326639668) (lf 1826967) (lf 1826967)) (node (lf 8412670170696942895236) (lf 134699302060040) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273482279) (lf 7674593213570546450452) (lf 57731273482279) (lf 57731273482279)) (lf 3342687)) (node (node (lf 101166882275492) (lf 1080966172667019322) (lf 101166882275492) (lf 101166882275492)) (node (lf 1495237412451287052) (lf 1103496271069052996) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129454063665) (lf 891795196571336726) (lf 62129454063665) (lf 62129454063665)) (lf 102258876825611)))) (node (node (node (node (lf 1204357) (lf 1080976068271767563) (lf 1204357) (lf 1204357)) (node (lf 1351104630041640972) (lf 1008916274136809536) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449731143) (lf 6789032397843495747592) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 7305649328194964455450) (lf 1859795) (lf 1859795))) (node (node (lf 5436088337) (lf 9150548916650155622428) (lf 5436088337) (lf 5436088337)) (node (lf 34638441930775) (lf 981894678385999944) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804653068487) (lf 8781541966586139164680) (lf 135804653068487) (lf 135804653068487)) (node (lf 3547567) (lf 7453376408669798318116) (lf 3547567) (lf 3547567))) (node (node (lf 10404224881745549475850) (lf 7822239241346715402292) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 11732696719070832541742) (lf 1026938371241181270) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 123710025195735) (lf 855760900920426508) (lf 123710025195735) (lf 123710025195735)) (node (lf 3440955) (lf 882809987549134910) (lf 3440955) (lf 3440955))) (node (node (lf 12013887651) (lf 954863182198341686) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 1103490770423824406) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129454243913) (lf 7674737328758622568468) (lf 62129454243913) (lf 62129454243913)) (lf 3482023))) (node (node (node (lf 9463472261) (lf 774704902110019612) (lf 9463472261) (lf 9463472261)) (node (lf 4228259887) (lf 1035944469373550656) (lf 4228259887) (lf 4228259887)) (node (lf 123159329734856) (lf 6493929528659879837704) (lf 123159329734856) (lf 123159329734856)) (node (lf 7986798679) (lf 7231862355198526914592) (lf 7986798679) (lf 7986798679))) (node (node (lf 5704491029) (lf 9150666010240467468316) (lf 5704491029) (lf 5704491029)) (node (lf 9076626847213796245654) (lf 8855392030659290234956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426882121) (lf 6789068428839538032652) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227927) (lf 891803991590617126) (lf 3227927) (lf 3227927))) (node (node (lf 10477894764999764770828) (lf 1026919677798383668) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15235342531) (lf 9150612004428334268512) (lf 15235342531) (lf 15235342531)) (node (lf 1013431976714698912) (lf 7010438369321756573716) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195211) (lf 891820484265033796) (lf 3195211) (lf 3195211))) (node (node (lf 11611185285) (lf 9150503894947532996662) (lf 11611185285) (lf 11611185285)) (node (lf 57730333810761) (lf 1103496268921569316) (lf 57730333810761) (lf 57730333810761)) (node (lf 15235375275) (lf 6493974572352735019030) (lf 15235375275) (lf 15235375275)) (lf 3383707))) (node (node (node (lf 9740205138888510980100) (lf 8486322014807327686684) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3959873587) (lf 119855223881792) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 720650714149552136) (lf 14698569923) (lf 14698569923)) (node (lf 136905708437688) (lf 828750298272432160) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1237015) (lf 954857684640202796) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 8486466160781729382484) (lf 16711622839) (lf 16711622839)) (node (lf 1558297154224275530) (lf 6125012663782550487052) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227941) (lf 909820589123387434) (lf 3227941) (lf 3227941))) (node (node (lf 8117414157133615939732) (lf 8043735278220454035508) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125907840344261) (lf 1103458883646619656) (lf 125907840344261) (lf 125907840344261)) (node (lf 1603338648727339076) (lf 7231844334202947633172) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3539285) (lf 999907975907491910) (lf 3539285) (lf 3539285))) (node (node (lf 15503646887) (lf 9150620988537844842550) (lf 15503646887) (lf 15503646887)) (node (lf 12175202411205714526218) (lf 1103486374658949176) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1957999) (lf 8191147084731138834454) (lf 1957999) (lf 1957999)) (lf 900818886352863243))) (node (node (node (lf 112160656171140) (lf 7896107269240841109532) (lf 112160656171140) (lf 112160656171140)) (node (lf 1387139475112755220) (lf 8486421118188385828936) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 9003002017000365523092) (lf 8191183105831576469512) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1040505) (lf 999887084515426336) (lf 1040505) (lf 1040505))) (node (node (lf 5972877321) (lf 9150539918246993887276) (lf 5972877321) (lf 5972877321)) (node (lf 855786745484361882) (lf 9150621005030519259220) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832853149) (lf 8191075021639542636556) (lf 14832853149) (lf 14832853149)) (node (lf 3178801) (lf 7305766438277950718008) (lf 3178801) (lf 3178801))) (node (node (lf 4362346525) (lf 8855473082258443518004) (lf 4362346525) (lf 4362346525)) (node (lf 56630151028807) (lf 1103496267310956556) (lf 56630151028807) (lf 56630151028807)) (node (lf 61029808136231) (lf 7674638249566820237332) (lf 61029808136231) (lf 61029808136231)) (lf 3424613)) (node (node (lf 101166882259080) (lf 7896107285733515526202) (lf 101166882259080) (lf 101166882259080)) (node (lf 112713566560397) (lf 1103496271203270726) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507124990128) (lf 936831191771381782) (lf 132507124990128) (lf 132507124990128)) (lf 1080966172666970123)))) (node (node (node (node (lf 1597587) (lf 117656200593419) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 1117002666804314176) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750395977) (lf 630578721601978376) (lf 53331750395977) (lf 53331750395977)) (node (lf 2040053) (lf 765696604954247194) (lf 2040053) (lf 2040053))) (node (node (lf 1812111379) (lf 981870489130188828) (lf 1812111379) (lf 1812111379)) (node (lf 93696104703966975552176150) (lf 8855464086054305038408) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 999917328870719638) (lf 936823496263729160) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3293449) (lf 909817290588504100) (lf 3293449) (lf 3293449))) (node (node (lf 102814874558611) (lf 9150404814656219037748) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356162593) (lf 9150666042126304673878) (lf 35738356162593) (lf 35738356162593)) (node (lf 123160269373654) (lf 8191246158425383026700) (lf 123160269373654) (lf 123160269373654)) (node (lf 3309887) (lf 891817186803892286) (lf 3309887) (lf 3309887))) (node (node (lf 55528894275619) (lf 1026920777310011446) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933703852103) (lf 1103489671180615706) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500738633) (lf 909808494495481876) (lf 66527500738633) (lf 66527500738633)) (lf 3506547))) (node (node (node (lf 10000375941) (lf 6715425576528734748700) (lf 10000375941) (lf 10000375941)) (node (lf 7449468967) (lf 981902372551442496) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 7674521149379438624776) (lf 5839167571) (lf 5839167571)) (node (lf 16712130775) (lf 7305658338692754096160) (lf 16712130775) (lf 16712130775))) (node (node (lf 117108525670547) (lf 810742499382820908) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953558581) (lf 963882478899740748) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526963769429) (lf 7453151215494289850380) (lf 66526963769429) (lf 66526963769429)) (node (lf 3408153) (lf 91266445148198) (lf 3408153) (lf 3408153))) (node (node (lf 1279039888305586188) (lf 98964502741044) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 55530236715075) (lf 1080987064327864416) (lf 55530236715075) (lf 55530236715075)) (node (lf 6778806339) (lf 6125012668180596998164) (lf 6778806339) (lf 6778806339)) (node (lf 3539277) (lf 936856481612562500) (lf 3539277) (lf 3539277))) (node (node (lf 15369281669) (lf 954863185017077814) (lf 15369281669) (lf 15369281669)) (node (lf 99135754527527676485877828) (lf 1103490771497566246) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 129757540335786) (lf 7674566193072293806102) (lf 129757540335786) (lf 129757540335786)) (lf 85766202163211))) (node (node (node (lf 221195) (lf 837755301054070812) (lf 221195) (lf 221195)) (node (lf 12148170899) (lf 1117015860944044096) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 747672310840082440) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007277) (lf 8191210140623480274976) (lf 2007277) (lf 2007277))) (node (node (lf 14429642899) (lf 1026915279751872556) (lf 14429642899) (lf 14429642899)) (node (lf 34638576050203) (lf 9150566961834990714964) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765570287405265141786) (lf 7305604284502109274124) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260711) (lf 828759094365454384) (lf 3260711) (lf 3260711))) (node (node (lf 1319067) (lf 9150539922645040398388) (lf 1319067) (lf 1319067)) (node (lf 125907571875973) (lf 1103472077786349576) (lf 125907571875973) (lf 125907571875973)) (node (lf 125909316706469) (lf 720657310145576980) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490135) (lf 999910174259609674) (lf 3490135) (lf 3490135))) (node (node (lf 11208532105) (lf 900822184887844922) (lf 11208532105) (lf 11208532105)) (node (lf 119860459299010) (lf 134702523154488) (lf 119860459299010) (lf 119860459299010)) (node (lf 13503521126143398363182) (lf 7305766419586253045782) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 1080962874132037643))) (node (node (node (lf 385041) (lf 900805695837372444) (lf 385041) (lf 385041)) (node (lf 99517816152213) (lf 7896161336625625464904) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106587159) (lf 7674701293364533772296) (lf 48934106587159) (lf 48934106587159)) (node (lf 991345) (lf 1071944679627227168) (lf 991345) (lf 991345))) (node (node (lf 5972959253) (lf 963864886713696300) (lf 5972959253) (lf 5972959253)) (node (lf 12685058221) (lf 1117009264277127252) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 738667311682322444) (lf 14832804045) (lf 14832804045)) (node (lf 3375413) (lf 891813888269008952) (lf 3375413) (lf 3375413))) (node (node (lf 15033704604) (lf 1116991672091082804) (lf 15033704604) (lf 15033704604)) (node (lf 98531217785703672605851654) (lf 1103473178103300116) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526599) (lf 7453313349478921994260) (lf 131407143526599) (lf 131407143526599)) (lf 3359079)) (node (node (lf 10994520702000933650442) (lf 9150539925943575281722) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121509793800333) (lf 1103512763877933126) (lf 121509793800333) (lf 121509793800333)) (node (lf 974899) (lf 999881587628425238) (lf 974899) (lf 974899)) (lf 117653516058635))))) (node (node (node (node (node (lf 286725) (lf 126450682822667) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 1026922978078392378) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 16442523736) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023669) (lf 7231844337501482516506) (lf 2023669) (lf 2023669))) (node (node (lf 2214731789) (lf 8265096193911231774748) (lf 2214731789) (lf 2214731789)) (node (lf 9002857885867424759972) (lf 954873080621727816) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232641372183) (lf 882780299661443080) (lf 52232641372183) (lf 52232641372183)) (node (lf 794689) (lf 765702103586127908) (lf 794689) (lf 794689))) (node (node (lf 5972959241) (lf 8486529189186280128556) (lf 5972959241) (lf 5972959241)) (node (lf 35738356244535) (lf 8412724221582542372950) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690034775) (lf 8191120057635816423436) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522869) (lf 936849884542795832) (lf 3522869) (lf 3522869))) (node (node (lf 11208532131) (lf 8264979114614571089974) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044291) (lf 134700107235348) (lf 127008023044291) (lf 127008023044291)) (node (lf 1071983720075411622) (lf 7674701299961603538964) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3211625))) (node (node (node (lf 1409359877) (lf 123153758814219) (lf 1409359877) (lf 1409359877)) (node (lf 6936768500368374268044) (lf 1035940071326974016) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 101553901283135817486237712) (lf 7010429355525432049672) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523817079) (lf 855768597501820954) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161191059) (lf 1008892086894460956) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 1035937873914544200) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348821) (lf 5534689831825006821388) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293453) (lf 792724799788285990) (lf 3293453) (lf 3293453))) (node (node (lf 14698373275) (lf 837768495193604148) (lf 14698373275) (lf 14698373275)) (node (lf 5033730115) (lf 9150593986731289870426) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 999876089399148556) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195205) (lf 8191291221909447508030) (lf 3195205) (lf 3195205))) (node (node (lf 10773348923200854310916) (lf 7822320307239519846454) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259986953) (lf 1103489671583268896) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196226605860028488) (lf 8781587009179482718228) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3449251))) (node (node (node (lf 13221798021) (lf 8412526031313100505116) (lf 13221798021) (lf 13221798021)) (node (lf 11216124826914795126800) (lf 1117010363385823296) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430150867) (lf 693629115311538184) (lf 14430150867) (lf 14430150867)) (node (lf 1117028512710705334) (lf 8191120068630932701216) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 117110136283269) (lf 9150404810258172526636) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120639543) (lf 8855464088253328293964) (lf 8120639543) (lf 8120639543)) (node (lf 66526963769417) (lf 8781316788803793485836) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277083) (lf 792726999885283370) (lf 3277083) (lf 3277083))) (node (node (lf 88521223348365) (lf 9150485879449511854132) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926681079912863791333380) (lf 9150666049822886068324) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892579) (lf 693635712381304852) (lf 1892579) (lf 1892579)) (node (lf 3244369) (lf 8191264204709729747014) (lf 3244369) (lf 3244369))) (node (node (lf 1368103) (lf 9150593966940080570422) (lf 1368103) (lf 1368103)) (node (lf 114362699792580) (lf 1103489672254357546) (lf 114362699792580) (lf 114362699792580)) (node (lf 1941677) (lf 7305658333195195957270) (lf 1941677) (lf 1941677)) (lf 810742494416699403))) (node (node (node (lf 80999653353768227677749252) (lf 1008892084880932892) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550824083) (lf 125352782102592) (lf 12550824083) (lf 12550824083)) (node (lf 1531272257522401300) (lf 792708307113869320) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1810621) (lf 891800693055733792) (lf 1810621) (lf 1810621))) (node (node (lf 1543675913) (lf 7822320301741961707564) (lf 1543675913) (lf 1543675913)) (node (lf 103916399648939) (lf 9150593983432754987092) (lf 103916399648939) (lf 103916399648939)) (node (lf 999920078253867210) (lf 6051252709085342334988) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244331) (lf 891809490222497840) (lf 3244331) (lf 3244331))) (node (node (lf 1564827) (lf 981883683269722164) (lf 1564827) (lf 1564827)) (node (lf 8412670172896167502018) (lf 1103490769484300296) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1099008066820014244) (lf 7674584206371291693076) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3539291) (lf 1071971067906162768) (lf 3539291) (lf 3539291))) (node (node (lf 11879620745) (lf 1008908577555349562) (lf 11879620745) (lf 11879620745)) (node (lf 44535388872717) (lf 134702925807678) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856913457) (lf 7453376400973216923670) (lf 62129856913457) (lf 62129856913457)) (lf 1026920777309929483)))) (node (node (node (node (lf 286739) (lf 8456241159) (lf 286739) (lf 286739)) (node (lf 26941055082509) (lf 954873077803057216) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 5460866824533992112136) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 8191075029336124031002) (lf 2023651) (lf 2023651))) (node (node (lf 3288473609) (lf 954848891365916700) (lf 3288473609) (lf 3288473609)) (node (lf 9002857885867424645268) (lf 963880279876485192) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038389123694614) (lf 891787498916200456) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3252619) (lf 7453340379872779288612) (lf 3252619) (lf 3252619))) (node (node (lf 10330573028832359645192) (lf 9150666019036560490540) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 69823216705591) (lf 8486529212276024311894) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451415) (lf 828739303156154380) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473719) (lf 7305793463174249873470) (lf 3473719) (lf 3473719))) (node (node (lf 11476983971) (lf 837769594705231926) (lf 11476983971) (lf 11476983971)) (node (lf 126458200129735) (lf 1103483073842315286) (lf 126458200129735) (lf 126458200129735)) (node (lf 66527500755045) (lf 7674728321559367811092) (lf 66527500755045) (lf 66527500755045)) (lf 3285391))) (node (node (node (lf 2483134469) (lf 136347898544135) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488437388) (lf 981901273039798336) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132506252353741) (lf 666607518621007880) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523800679) (lf 936833390794637338) (lf 8523800679) (lf 8523800679))) (node (node (lf 1220629) (lf 8855473069064303984668) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 7896161338824648720460) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348809) (lf 6124985642184786214924) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260687) (lf 855775195645329446) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236557) (lf 963869282075672628) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235326147) (lf 1035947769519194202) (lf 15235326147) (lf 15235326147)) (node (lf 123709890896033) (lf 5903633724897170210836) (lf 123709890896033) (lf 123709890896033)) (node (lf 3293511) (lf 999903577860980798) (lf 3293511) (lf 3293511))) (node (node (lf 125905692565667) (lf 9150485880549023481910) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745221) (lf 1103478676735262756) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040878283) (lf 999880488116797460) (lf 16040878283) (lf 16040878283)) (lf 3219847))) (node (node (node (lf 581639) (lf 6863008536317934354460) (lf 581639) (lf 581639)) (node (lf 1466419) (lf 1035947767908483136) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 7674566185375712411656) (lf 14698602707) (lf 14698602707)) (node (lf 66527500640313) (lf 8191147090228696973344) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 954862087049461892) (lf 837764097147093036) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8120705081) (lf 1117004866230616140) (lf 8120705081) (lf 8120705081)) (node (lf 1794139) (lf 675616915825278988) (lf 1794139) (lf 1794139)) (node (lf 3490077) (lf 855777393594843178) (lf 3490077) (lf 3490077))) (node (node (lf 121506572181645) (lf 9150503893848021368884) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907840311491) (lf 1080990362862747750) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859747) (lf 6125039689778361270292) (lf 1859747) (lf 1859747)) (node (lf 3424597) (lf 999907975236354118) (lf 3424597) (lf 3424597))) (node (node (lf 10847144912193109417990) (lf 9150611981338590085174) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114362699776136) (lf 134701986283568) (lf 114362699776136) (lf 114362699776136)) (node (lf 15906676941) (lf 765694405930991638) (lf 15906676941) (lf 15906676941)) (lf 819754091852234763))) (node (node (node (lf 112710479093893) (lf 1116978477548437532) (lf 112710479093893) (lf 112710479093893)) (node (lf 1387139475112869924) (lf 1117024657037197376) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1098999269653364932) (lf 7453313342881852227592) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8523604031) (lf 909815091565248544) (lf 8523604031) (lf 8523604031))) (node (node (lf 3825475607) (lf 918828890439909420) (lf 3825475607) (lf 3825475607)) (node (lf 855787295844221098) (lf 9150611997831264501844) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101305051) (lf 7305631306099873546252) (lf 15101305051) (lf 15101305051)) (node (lf 3457325) (lf 96764003287088) (lf 3457325) (lf 3457325))) (node (node (lf 1827007) (lf 8855464075059188760628) (lf 1827007) (lf 1827007)) (node (lf 8412670172895966150788) (lf 1103483073171226636) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029942616135) (lf 747678907909849108) (lf 61029942616135) (lf 61029942616135)) (lf 3514795)) (node (node (lf 96768164659336) (lf 1116994970222854202) (lf 96768164659336) (lf 96768164659336)) (node (lf 114912724082885) (lf 134703328460868) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507191877809) (lf 8781541974282720559126) (lf 132507191877809) (lf 132507191877809)) (lf 900822184887795723)))) (node (node (node (node (lf 1335429) (lf 963886874261880843) (lf 1335429) (lf 1335429)) (node (lf 1351106279510409228) (lf 1026930672914726976) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449862223) (lf 7305541231908302716936) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 7453223280784909303834) (lf 1859763) (lf 1859763))) (node (node (lf 5436219409) (lf 963856090620674076) (lf 5436219409) (lf 5436219409)) (node (lf 34638307581975) (lf 9150593976835685220424) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976533143) (lf 909801897425715208) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178761) (lf 891802892078989348) (lf 3178761) (lf 3178761))) (node (node (lf 10404368996933625331722) (lf 7896026217641687826484) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 12819325111) (lf 8855473100950141190230) (lf 12819325111) (lf 12819325111)) (node (lf 15101321435) (lf 7305793435686459179020) (lf 15101321435) (lf 15101321435)) (node (lf 3506491) (lf 7674737351848366751806) (lf 3506491) (lf 3506491))) (node (node (lf 15235113123) (lf 963870381587300406) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 134700241453078) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500755017) (lf 891794095985967124) (lf 66527500755017) (lf 66527500755017)) (lf 3359091))) (node (node (node (lf 10000343173) (lf 7822194192156302082076) (lf 10000343173) (lf 10000343173)) (node (lf 3154468903) (lf 1080980466318344256) (lf 3154468903) (lf 3154468903)) (node (lf 131955422757064) (lf 6789077433839769534472) (lf 131955422757064) (lf 131955422757064)) (node (lf 7986798647) (lf 7305649331493499338784) (lf 7986798647) (lf 7986798647))) (node (node (lf 5704687637) (lf 1116978477951549468) (lf 5704687637) (lf 5704687637)) (node (lf 9076653869361651826838) (lf 9150539935839179931724) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401673) (lf 7010429357724455305228) (lf 5973401673) (lf 5973401673)) (node (lf 3277079) (lf 8191246172719034187814) (lf 3277079) (lf 3277079))) (node (node (lf 1279039888305635348) (lf 1035926877187342388) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14161633475) (lf 1026943868799320160) (lf 14161633475) (lf 14161633475)) (node (lf 123709957996704) (lf 7674521155976508391444) (lf 123709957996704) (lf 123709957996704)) (node (lf 3440973) (lf 8191246189211708604484) (lf 3440973) (lf 3440973))) (node (node (lf 15369347237) (lf 918834387998048310) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852041) (lf 134701180977188) (lf 48933703852041) (lf 48933703852041)) (node (lf 130857723248842) (lf 6789122477532624715798) (lf 130857723248842) (lf 130857723248842)) (lf 774704900767711243))) (node (node (node (lf 13490004101) (lf 9150404801462079504412) (lf 13490004101) (lf 13490004101)) (node (lf 12282405043) (lf 1026943867054456896) (lf 12282405043) (lf 12282405043)) (node (lf 14698569875) (lf 6789140484234552836104) (lf 14698569875) (lf 14698569875)) (node (lf 136905708437688) (lf 828750299346173984) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5838921751) (lf 963864884029161516) (lf 5838921751) (lf 5838921751)) (node (lf 16711622837) (lf 8855401042256591503444) (lf 16711622837) (lf 16711622837)) (node (lf 1558297154224275482) (lf 6272586616372495335436) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162407) (lf 936842186887659562) (lf 3162407) (lf 3162407))) (node (node (lf 8117414157133615939724) (lf 8265096207105371308084) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 112713432342661) (lf 1103463281693196296) (lf 112713432342661) (lf 112713432342661)) (node (lf 1603338648727339044) (lf 7305631310497920057364) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3359063) (lf 8781650087062056714310) (lf 3359063) (lf 3359063))) (node (node (lf 126456052375714) (lf 1035927978309894198) (lf 126456052375714) (lf 126456052375714)) (node (lf 13758980291) (lf 1103489673193881656) (lf 13758980291) (lf 13758980291)) (node (lf 69826572574823) (lf 792716004769005590) (lf 69826572574823) (lf 69826572574823)) (lf 918833285130780683))) (node (node (node (lf 112161729912964) (lf 8265042150715703230492) (lf 112161729912964) (lf 112161729912964)) (node (lf 101716973740181) (lf 8855355999663247949896) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269653250196) (lf 828737105206640648) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1040497) (lf 87967910264864) (lf 1040497) (lf 1040497))) (node (node (lf 5973155863) (lf 954857687458938924) (lf 5973155863) (lf 5973155863)) (node (lf 12685107381) (lf 1035944470984310868) (lf 12685107381) (lf 12685107381)) (node (lf 15101305045) (lf 720652913172807692) (lf 15101305045) (lf 15101305045)) (node (lf 3211569) (lf 855785090176237624) (lf 3211569) (lf 3211569))) (node (node (lf 6509830173) (lf 9150620987438333214772) (lf 6509830173) (lf 6509830173)) (node (lf 56630687899719) (lf 134699570495500) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798918) (lf 792714904183635988) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457381)) (node (node (lf 1400875) (lf 9150485882748046737466) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 134703462678598) (lf 121510062301381) (lf 121510062301381)) (node (lf 1085498367919390896) (lf 999881586957287446) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 102263037575179)))) (node (node (node (node (lf 1597603) (lf 1008926169741606923) (lf 1597603) (lf 1597603)) (node (lf 103915460059301) (lf 109959619084352) (lf 103915460059301) (lf 103915460059301)) (node (lf 62127843418185) (lf 5534689829625983565832) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007269) (lf 792718202718519322) (lf 2007269) (lf 2007269))) (node (node (lf 1812127763) (lf 8412724189696705167388) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957911) (lf 9150611991234194735176) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553951382) (lf 999873890375893000) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326217) (lf 8781559996377811468324) (lf 3326217) (lf 3326217))) (node (node (lf 120407060603027) (lf 819754096684089396) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362592305) (lf 1080981566769725526) (lf 4362592305) (lf 4362592305)) (node (lf 1843297) (lf 891789699013197836) (lf 1843297) (lf 1843297)) (node (lf 3326271) (lf 8781541996272953114686) (lf 3326271) (lf 3326271))) (node (node (lf 29140078338053) (lf 1035927976698970166) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729796874311) (lf 134700510019610) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642313) (lf 909808495569223700) (lf 66528037642313) (lf 66528037642313)) (lf 3252619))) (node (node (node (lf 11074117765) (lf 810733699129049116) (lf 11074117765) (lf 11074117765)) (node (lf 7449600047) (lf 1008923970718318656) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 675614716802023432) (lf 6107603027) (lf 6107603027)) (node (lf 16712130743) (lf 7674593220167616217120) (lf 16712130743) (lf 16712130743))) (node (node (lf 117110136283283) (lf 6863008545114027376684) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825655861) (lf 9150566957436944203852) (lf 3825655861) (lf 3825655861)) (node (lf 6510288981) (lf 7674512144379207122956) (lf 6510288981) (lf 6510288981)) (node (lf 3522841) (lf 1071947978161979430) (lf 3522841) (lf 3522841))) (node (node (lf 88521223397525) (lf 7527172400960118521908) (lf 88521223397525) (lf 88521223397525)) (node (lf 46734412161093) (lf 1117015861346893920) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504023779) (lf 6789095454835348815892) (lf 15504023779) (lf 15504023779)) (node (lf 3440975) (lf 107759119564868) (lf 3440975) (lf 3440975))) (node (node (lf 99517413499013) (lf 8412679167994082541622) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455614661) (lf 1103496269055787046) (lf 114912455614661) (lf 114912455614661)) (node (lf 130857051963562) (lf 720658409657204758) (lf 130857051963562) (lf 130857051963562)) (lf 1008892084880637963))) (node (node (node (lf 352267) (lf 900805692213428252) (lf 352267) (lf 352267)) (node (lf 12550856883) (lf 123153758814272) (lf 12550856883) (lf 12550856883)) (node (lf 1531272257522516036) (lf 747672311913824264) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007261) (lf 855771897110446112) (lf 2007261) (lf 2007261))) (node (node (lf 118209782145171) (lf 1035922479140831276) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414164371814629418) (lf 981901275455766612) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610379350219) (lf 7453178237092054122508) (lf 122610379350219) (lf 122610379350219)) (node (lf 3309863) (lf 855780692129726512) (lf 3309863) (lf 3309863))) (node (node (lf 1319063) (lf 954862085505450036) (lf 1319063) (lf 1319063)) (node (lf 125908377247941) (lf 1103478674856214536) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099008066820260036) (lf 8191075026037589147668) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3359067) (lf 111057654448202) (lf 3359067) (lf 3359067))) (node (node (lf 12416589991) (lf 918836583665762362) (lf 12416589991) (lf 12416589991)) (node (lf 1679437) (lf 1103503966845255736) (lf 1679437) (lf 1679437)) (node (lf 13503584177088541343790) (lf 855766398478565398) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 98964502642699))) (node (node (node (lf 647185) (lf 8412634117704157593628) (lf 647185) (lf 647185)) (node (lf 103916265447589) (lf 8265096218100487585864) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232775721031) (lf 855758701897170952) (lf 52232775721031) (lf 52232775721031)) (node (lf 991329) (lf 747687705076613156) (lf 991329) (lf 991329))) (node (node (lf 3825377289) (lf 9150566939844758159404) (lf 3825377289) (lf 3825377289)) (node (lf 12685058205) (lf 8412697199984778100822) (lf 12685058205) (lf 12685058205)) (node (lf 14832803997) (lf 747674509863337996) (lf 14832803997) (lf 14832803997)) (node (lf 3391797) (lf 7674755362948341383224) (lf 3391797) (lf 3391797))) (node (node (lf 1335331) (lf 837769590544482358) (lf 1335331) (lf 1335331)) (node (lf 98531217821732469624815622) (lf 1103478675661520916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805726941383) (lf 828743701202665492) (lf 135805726941383) (lf 135805726941383)) (lf 3408231)) (node (node (lf 11611234467) (lf 954865384040333370) (lf 11611234467) (lf 11611234467)) (node (lf 8707854109071898132676) (lf 134703731114058) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811091) (lf 6051252716781923729434) (lf 811091) (lf 811091)) (lf 119852807749643))))) (node (node (node (node (node (lf 548869) (lf 131948912050183) (lf 548869) (lf 548869)) (node (lf 26941055131685) (lf 1035930177333149754) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898083468) (lf 134706147213400) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007267) (lf 7305631313796454940698) (lf 2007267) (lf 2007267))) (node (node (lf 3288473613) (lf 8412670146501176623132) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424759956) (lf 8043744296414825070664) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151174) (lf 882780300735184904) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3187075) (lf 792723700276658212) (lf 3187075) (lf 3187075))) (node (node (lf 5973155873) (lf 9150611975841031946284) (lf 5973155873) (lf 5973155873)) (node (lf 69823350956091) (lf 8486511197877514797142) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701915) (lf 765688909446594572) (lf 69825498701915) (lf 69825498701915)) (node (lf 3359031) (lf 999900278654959672) (lf 3359031) (lf 3359031))) (node (node (lf 11476967587) (lf 8412553067204515938358) (lf 11476967587) (lf 11476967587)) (node (lf 117661167575234) (lf 134700107366420) (lf 117661167575234) (lf 117661167575234)) (node (lf 1108012517094375590) (lf 855765298966937620) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3228009))) (node (node (node (lf 2483101701) (lf 1080989262411497483) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488486564) (lf 1117004865827602496) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 101553901350691461298454544) (lf 7305577260705321746440) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121147495) (lf 855768598575562778) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 8486529180390187106332) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669463) (lf 9150666034429723279432) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106603593) (lf 5682263784414951669772) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162383) (lf 828753596807315494) (lf 3162383) (lf 3162383))) (node (node (lf 981886983818403986) (lf 900818886352961588) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 13356277955) (lf 1008926171754922074) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 76972793987084) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162439) (lf 936853183077679166) (lf 3162439) (lf 3162439))) (node (node (lf 12148056227) (lf 7896107283534492270646) (lf 12148056227) (lf 12148056227)) (node (lf 48933703852101) (lf 134700912541728) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040960203) (lf 999880487445659668) (lf 16040960203) (lf 16040960203)) (lf 3506553))) (node (node (node (lf 73735) (lf 8486313007608072929308) (lf 73735) (lf 73735)) (node (lf 11216124835161333678096) (lf 117656200593472) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14698586323) (lf 693629116385280008) (lf 14698586323) (lf 14698586323)) (node (lf 2039929) (lf 7305703374689027883040) (lf 2039929) (lf 2039929))) (node (node (lf 810733704834072708) (lf 819749698637578284) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362543157) (lf 9150611993433217990732) (lf 4362543157) (lf 4362543157)) (node (lf 6510288969) (lf 5903633720499123699724) (lf 6510288969) (lf 6510288969)) (node (lf 3293467) (lf 7674674290458467172394) (lf 3293467) (lf 3293467))) (node (node (lf 103914654638229) (lf 900818889976905780) (lf 103914654638229) (lf 103914654638229)) (node (lf 117111478853827) (lf 1080989263351119972) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007363) (lf 693635713455046676) (lf 15504007363) (lf 15504007363)) (node (lf 3342673) (lf 909835983359918150) (lf 3342673) (lf 3342673))) (node (node (lf 10846928735012479320070) (lf 1008906380545622070) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 936859236700815496) (lf 134701583761450) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175177957) (lf 747680007421476886) (lf 16175177957) (lf 16175177957)) (lf 819749693805658123))) (node (node (node (lf 81000833945388945089052676) (lf 1026906483658850332) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1482805) (lf 1080990361923141696) (lf 1482805) (lf 1482805)) (node (lf 121510330785941) (lf 792708308187611144) (lf 121510330785941) (lf 121510330785941)) (node (lf 134156258083004) (lf 8191246169420499304480) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 3825393685) (lf 9150485875051465343020) (lf 3825393685) (lf 3825393685)) (node (lf 103916399583387) (lf 1008922873220038740) (lf 103916399583387) (lf 103916399583387)) (node (lf 999920078253867162) (lf 6125039685380314759180) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3309867) (lf 909823887658270768) (lf 3309867) (lf 3309867))) (node (node (lf 1826971) (lf 9150593965840568942644) (lf 1826971) (lf 1826971)) (node (lf 7822338331541218279556) (lf 1103496267042521096) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 738671708655091732) (lf 1892455) (lf 1892455)) (node (lf 3277151) (lf 122052770775128) (lf 3277151) (lf 3277151))) (node (node (lf 12416491657) (lf 1026922976333267002) (lf 12416491657) (lf 12416491657)) (node (lf 1495239061920104516) (lf 1103503967247908926) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856716849) (lf 891795195497594902) (lf 62129856716849) (lf 62129856716849)) (lf 1080963973643681803)))) (node (node (node (node (lf 548899) (lf 8456241163) (lf 548899) (lf 548899)) (node (lf 11068262641749675245580) (lf 963880277192015936) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6375989323) (lf 5682227753418909384712) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 720660609754202138) (lf 2023635) (lf 2023635))) (node (node (lf 5435957257) (lf 8043744272225569259548) (lf 5435957257) (lf 5435957257)) (node (lf 1499191) (lf 8265123239698251857992) (lf 1499191) (lf 1499191)) (node (lf 122609976631495) (lf 8191246156226359771144) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293443) (lf 855774095059959844) (lf 3293443) (lf 3293443))) (node (node (lf 1269787) (lf 1116987274044571692) (lf 1269787) (lf 1269787)) (node (lf 69823216672815) (lf 8855464093750886432854) (lf 69823216672815) (lf 69823216672815)) (node (lf 12913153249393756520526) (lf 828739304229896204) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3522871) (lf 7674728344649111994430) (lf 3522871) (lf 3522871))) (node (node (lf 12013854883) (lf 900819985864589366) (lf 12013854883) (lf 12013854883)) (node (lf 126458200121538) (lf 1103486372377247766) (lf 126458200121538) (lf 126458200121538)) (node (lf 57731273498697) (lf 882786896731209748) (lf 57731273498697) (lf 57731273498697)) (lf 3309935))) (node (node (node (lf 2483200005) (lf 136347898544139) (lf 2483200005) (lf 2483200005)) (node (lf 3288719403) (lf 1008922871206674496) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353737) (lf 5682272789415183171592) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523800663) (lf 999883785980543002) (lf 8523800663) (lf 8523800663))) (node (node (lf 3556941843) (lf 9150620974244193681436) (lf 3556941843) (lf 3556941843)) (node (lf 9076653869361651925158) (lf 8265096220299510841420) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769431) (lf 6272559594774731063308) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293455) (lf 8781505954281794551846) (lf 3293455) (lf 3293455))) (node (node (lf 15944730714125) (lf 981883680853590068) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 1080983765792981082) (lf 13624729795) (lf 13624729795)) (node (lf 123709958095056) (lf 6051207677487115059220) (lf 123709958095056) (lf 123709958095056)) (node (lf 3342663) (lf 1071961172301643838) (lf 3342663) (lf 3342663))) (node (node (lf 125906229436579) (lf 900819989488533558) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933166948361) (lf 1103489671851704356) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040878251) (lf 693636811892932630) (lf 16040878251) (lf 16040878251)) (lf 3416479))) (node (node (node (lf 1122313) (lf 819740898383806492) (lf 1122313) (lf 1122313)) (node (lf 3691421747) (lf 1080983764853276736) (lf 3691421747) (lf 3691421747)) (node (lf 14430134467) (lf 720650713075810312) (lf 14430134467) (lf 14430134467)) (node (lf 13872496543862660726840) (lf 792721502327144480) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 7822230220957683957892) (lf 900814488306450476) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416639157) (lf 8265105231896812109908) (lf 12416639157) (lf 12416639157)) (node (lf 52232909840411) (lf 8191029985643268849676) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522845) (lf 882798991359115306) (lf 3522845) (lf 3522845))) (node (node (lf 6936696433977169445004) (lf 918833288486420532) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 125908377182403) (lf 1117019159881777254) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876069) (lf 6789122476433113088020) (lf 1876069) (lf 1876069)) (node (lf 3473749) (lf 108858631192646) (lf 3473749) (lf 3473749))) (node (node (lf 88859811120685952352403462) (lf 1026920779055136822) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 1103503966308384816) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 7305703369191469744150) (lf 15906676909) (lf 15906676909)) (lf 837768490630152203))) (node (node (node (lf 112711552966797) (lf 85770363207708) (lf 112711552966797) (lf 112711552966797)) (node (lf 1387139475112869908) (lf 131949851967552) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1098999269653364884) (lf 7674674271766769500168) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69826438225983) (lf 936836689329520672) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5972959255) (lf 7896161321232462676012) (lf 5972959255) (lf 5972959255)) (node (lf 855787295844221082) (lf 1026937271729553492) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832853205) (lf 7674566187574735667212) (lf 14832853205) (lf 14832853205)) (node (lf 3506477) (lf 1071953475720118320) (lf 3506477) (lf 3506477))) (node (node (lf 999903581619568790) (lf 9150611980239078457396) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 8412670172896167501956) (lf 1103489670241091596) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61029942616103) (lf 765693306419363860) (lf 61029942616103) (lf 61029942616103)) (lf 3375461)) (node (node (lf 101166211170440) (lf 102263037624378) (lf 101166211170440) (lf 101166211170440)) (node (lf 114912724082829) (lf 1103503967650562116) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057660081) (lf 909809594007109654) (lf 132507057660081) (lf 132507057660081)) (lf 954865381221548043)))) (node (node (node (node (lf 1597573) (lf 1008922871206674443) (lf 1597573) (lf 1597573)) (node (lf 97318390292645) (lf 1035937872303685696) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929465414) (lf 630578720528236552) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1728691) (lf 7010510430214329516058) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 8265123215508996046876) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 1008916276150272072) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 909801898499457032) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211529) (lf 8191246171619522560036) (lf 3211529) (lf 3211529))) (node (node (lf 10404369013426299748362) (lf 8264961099116549947444) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12819316918) (lf 9150621006130030886998) (lf 12819316918) (lf 12819316918)) (node (lf 15101321431) (lf 882782498684698636) (lf 15101321431) (lf 15101321431)) (node (lf 3522875) (lf 891817185730150462) (lf 3522875) (lf 3522875))) (node (node (lf 1351717) (lf 981884780365217846) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 1103503964563554326) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642341) (lf 891794097059708948) (lf 66528037642341) (lf 66528037642341)) (lf 3391859))) (node (node (node (lf 11074084997) (lf 8264916049926136627228) (lf 11074084997) (lf 11074084997)) (node (lf 4228243499) (lf 1117009263874179136) (lf 4228243499) (lf 4228243499)) (node (lf 131956429430984) (lf 7010438362724686807048) (lf 131956429430984) (lf 131956429430984)) (node (lf 7986667575) (lf 7674584212968361459744) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801187861) (lf 7822230229749414133804) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 8265105227498765598796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901719) (lf 7231790286609372577804) (lf 8120901719) (lf 8120901719)) (node (lf 3293463) (lf 936839987864404006) (lf 3293463) (lf 3293463))) (node (node (lf 1279039888305635340) (lf 1080962874132135988) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15235375299) (lf 1035951068054077536) (lf 15235375299) (lf 15235375299)) (node (lf 123709823778976) (lf 675621313871790100) (lf 123709823778976) (lf 123709823778976)) (node (lf 3457357) (lf 891820485338775620) (lf 3457357) (lf 3457357))) (node (node (lf 12148056197) (lf 8265096208204882935862) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874249) (lf 134701181108260) (lf 57729796874249) (lf 57729796874249)) (node (lf 130857723248810) (lf 7010483406417541988374) (lf 130857723248810) (lf 130857723248810)) (lf 810733698323546123))) (node (node (node (lf 13422895236) (lf 819740902544556060) (lf 13422895236) (lf 13422895236)) (node (lf 12550840499) (lf 1035951066443415616) (lf 12550840499) (lf 12550840499)) (node (lf 48933972369429) (lf 738665111585325064) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905708437688) (lf 7674701306558673305632) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10256777044238822162438) (lf 981879282807078956) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 136351858475188) (lf 9150548947436481200212) (lf 136351858475188) (lf 136351858475188)) (node (lf 1558297154224209946) (lf 7010456379322219577356) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211559) (lf 93465468403754) (lf 3211559) (lf 3211559))) (node (node (lf 8117414155484147122316) (lf 8412670159695316156468) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125908377215173) (lf 1103464381204840456) (lf 125908377215173) (lf 125908377215173)) (node (lf 1603336999258325028) (lf 7453205263087864905748) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408215) (lf 936859779073704010) (lf 3408215) (lf 3408215))) (node (node (lf 11879637157) (lf 1080963974583681078) (lf 11879637157) (lf 11879637157)) (node (lf 14698520779) (lf 1103490772705525816) (lf 14698520779) (lf 14698520779)) (node (lf 69826438291535) (lf 828744800714293270) (lf 69826438291535) (lf 69826438291535)) (lf 963869282075574283))) (node (node (node (lf 112161730035853) (lf 8412616103305648078876) (lf 112161730035853) (lf 112161730035853)) (node (lf 103915996995749) (lf 9150503904843137646664) (lf 103915996995749) (lf 103915996995749)) (node (lf 1761367) (lf 7231979435594699227144) (lf 1761367) (lf 1761367)) (node (lf 1040481) (lf 1071944679627096096) (lf 1040481) (lf 1040481))) (node (node (lf 2214764553) (lf 8265105209906579554348) (lf 2214764553) (lf 2214764553)) (node (lf 12685107373) (lf 9150666041026793046100) (lf 12685107373) (lf 12685107373)) (node (lf 15101305037) (lf 7231862344203410636812) (lf 15101305037) (lf 15101305037)) (node (lf 3244337) (lf 855785091249979448) (lf 3244337) (lf 3244337))) (node (node (lf 6510092321) (lf 9150666023434607001652) (lf 6510092321) (lf 6510092321)) (node (lf 56630687948871) (lf 1103464382010146836) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214755541699262988326) (lf 7010591491709087449108) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3506533)) (node (node (lf 90067113590792198824411146) (lf 900822188511789114) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724033677) (lf 1103503967784779846) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506990543024) (lf 82470352125974) (lf 132506990543024) (lf 132506990543024)) (lf 112155286831115)))) (node (node (node (node (lf 106663500726404) (lf 1080983764853276683) (lf 106663500726404) (lf 106663500726404)) (node (lf 103915460059277) (lf 954875276826345536) (lf 103915460059277) (lf 103915460059277)) (node (lf 62128917192781) (lf 5682263782215928414216) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007253) (lf 7674674281662374150170) (lf 2007253) (lf 2007253))) (node (node (lf 10134659219) (lf 8486511165991677591580) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 1026930674659786824) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108003719927611542) (lf 74773770731528) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178765) (lf 936838888352776228) (lf 3178765) (lf 3178765))) (node (node (lf 120409073885339) (lf 837768491032854580) (lf 120409073885339) (lf 120409073885339)) (node (lf 11806208975238511067168) (lf 1117010363788755030) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 53332690018385) (lf 909804096448970764) (lf 53332690018385) (lf 53332690018385)) (node (lf 3350935) (lf 909831584239665214) (lf 3350935) (lf 3350935))) (node (node (lf 55528894341157) (lf 1080963973643763766) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453641) (lf 1103478676466827296) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282160193960349040712) (lf 936830092259754004) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3375481))) (node (node (node (lf 13221601413) (lf 7379508363183486566428) (lf 13221601413) (lf 13221601413)) (node (lf 1450033) (lf 1026938369496236096) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 675614717875765256) (lf 6107619411) (lf 6107619411)) (node (lf 16577781975) (lf 747685506053357600) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339626117) (lf 819749694476828716) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524279136309) (lf 9150593979034708475980) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426865737) (lf 666609716570521612) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162395) (lf 999890383721447462) (lf 3162395) (lf 3162395))) (node (node (lf 88521223397517) (lf 7822320306140008218676) (lf 88521223397517) (lf 88521223397517)) (node (lf 55530505183301) (lf 8855473108646722584676) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876195) (lf 7010456383720266088468) (lf 1876195) (lf 1876195)) (node (lf 3457359) (lf 1071964470836396100) (lf 3457359) (lf 3457359))) (node (node (lf 125906229502117) (lf 9150548930943806783542) (lf 125906229502117) (lf 125906229502117)) (node (lf 110514274869385) (lf 134701315194918) (lf 110514274869385) (lf 110514274869385)) (node (lf 1974509) (lf 8191075027137100775446) (lf 1974509) (lf 1974509)) (lf 1026906483658555403))) (node (node (node (lf 614411) (lf 954848888547180572) (lf 614411) (lf 614411)) (node (lf 12282388643) (lf 1035953265466703936) (lf 12282388643) (lf 12282388643)) (node (lf 1531272257522515988) (lf 8781397851398063046664) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007229) (lf 882793494874718240) (lf 2007229) (lf 2007229))) (node (node (lf 14429905047) (lf 1080958476085624876) (lf 14429905047) (lf 14429905047)) (node (lf 1414164371814629402) (lf 8412724220483030745172) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610245066955) (lf 693631314334793740) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326247) (lf 882802289893998640) (lf 3326247) (lf 3326247))) (node (node (lf 1564833) (lf 9150548929844295155764) (lf 1564833) (lf 1564833)) (node (lf 117111747289221) (lf 1103483072902791176) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099008066820260004) (lf 720657311219318804) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3440987) (lf 1071967769371279434) (lf 3440987) (lf 3440987))) (node (node (lf 11879637129) (lf 954865381221597242) (lf 11879637129) (lf 11879637129)) (node (lf 44535388921925) (lf 134702523285560) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194343) (lf 8191210135125922136086) (lf 16175194343) (lf 16175194343)) (lf 100059853537291))) (node (node (node (lf 647215) (lf 9150503880653881835548) (lf 647215) (lf 647215)) (node (lf 103916265447573) (lf 8412670170690432434248) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232775720983) (lf 855758702970912776) (lf 52232775720983) (lf 52232775720983)) (node (lf 991297) (lf 7453250307880231714852) (lf 991297) (lf 991297))) (node (node (lf 5972860937) (lf 981879285223211052) (lf 5972860937) (lf 5972860937)) (node (lf 12684992669) (lf 8486484176279750525014) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 6789167508031340363788) (lf 14832738461) (lf 14832738461)) (node (lf 3424565) (lf 909828285704781880) (lf 3424565) (lf 3424565))) (node (node (lf 2617548835) (lf 7379535399074901999670) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 1103483073708097556) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143297191) (lf 8191183112428646236180) (lf 131407143297191) (lf 131407143297191)) (lf 3457383)) (node (node (lf 12550774955) (lf 9150548933142830039098) (lf 12550774955) (lf 12550774955)) (node (lf 8117504253868195217548) (lf 134704133767248) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811059) (lf 6125039693076896153626) (lf 811059) (lf 811059)) (lf 123151745286155))))) (node (node (node (node (node (lf 286731) (lf 131948912050187) (lf 286731) (lf 286731)) (node (lf 26941055131661) (lf 1116994970625966138) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 134705073422430) (lf 5436465223) (lf 5436465223)) (node (lf 2007251) (lf 7453205266386399789082) (lf 2007251) (lf 2007251))) (node (node (lf 5435957261) (lf 8486457122796149047324) (lf 5435957261) (lf 5435957261)) (node (lf 9002839869819446395028) (lf 8265105225299742343240) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151126) (lf 7453376393276635529224) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195139) (lf 792723701350400036) (lf 3195139) (lf 3195139))) (node (node (lf 5973155849) (lf 9150620983040286703660) (lf 5973155849) (lf 5973155849)) (node (lf 69823350956087) (lf 9150593984532266614870) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701911) (lf 792710506137124876) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408183) (lf 101162049798200) (lf 3408183) (lf 3408183))) (node (node (lf 12013838499) (lf 8486340043499488362550) (lf 12013838499) (lf 12013838499)) (node (lf 126457260597442) (lf 1103512760522489876) (lf 126457260597442) (lf 126457260597442)) (node (lf 1108016365720617126) (lf 855765300040679444) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3309929))) (node (node (node (lf 4630585349) (lf 126452293746699) (lf 4630585349) (lf 4630585349)) (node (lf 8707655931444491223180) (lf 112158642372672) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085556937) (lf 7674512142180183867400) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147479) (lf 891797394520850458) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 8855464061865049227292) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 1080973870188331080) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882133) (lf 5903624713299868942348) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211535) (lf 7305766428382346068006) (lf 3211535) (lf 3211535))) (node (node (lf 1286173) (lf 918833285130879028) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 9150612001129799385178) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212113) (lf 1071933684510818316) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227975) (lf 999903577189843006) (lf 3227975) (lf 3227975))) (node (node (lf 15369281699) (lf 8265042165009354391606) (lf 15369281699) (lf 15369281699)) (node (lf 57729796874309) (lf 1103503965234642976) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960171) (lf 81370840498196) (lf 16040960171) (lf 16040960171)) (lf 3539321))) (node (node (node (lf 188423) (lf 9150395794262824747036) (lf 188423) (lf 188423)) (node (lf 16174686381) (lf 1008926169741606976) (lf 16174686381) (lf 16174686381)) (node (lf 14295916739) (lf 6789122469836043321352) (lf 14295916739) (lf 14295916739)) (node (lf 8121032793) (lf 7674638256163890004000) (lf 8121032793) (lf 8121032793))) (node (node (lf 954848892909928580) (lf 837764092986343468) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524816023605) (lf 1035940072937799756) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120967257) (lf 6493929530858903093260) (lf 8120967257) (lf 8120967257)) (node (lf 3375389) (lf 828755795830571050) (lf 3375389) (lf 3375389))) (node (node (lf 103914654638221) (lf 7822338320538517733428) (lf 103914654638221) (lf 103914654638221)) (node (lf 125907571876035) (lf 1117018060370149476) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007331) (lf 8781343814799604269076) (lf 15504007331) (lf 15504007331)) (node (lf 3375445) (lf 936857580050448454) (lf 3375445) (lf 3375445))) (node (node (lf 10847144907794593103878) (lf 8486529194683838267446) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 110514207752328) (lf 1103483075587145776) (lf 110514207752328) (lf 110514207752328)) (node (lf 16175177933) (lf 8191102048734865047574) (lf 16175177933) (lf 16175177933)) (lf 1008900880973791243))) (node (node (node (lf 81000834017446539126980612) (lf 1035913683047809052) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339638579237) (lf 1117019159478976576) (lf 31339638579237) (lf 31339638579237)) (node (lf 117112149942421) (lf 7010591485112017682440) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523735135) (lf 891800694129475616) (lf 8523735135) (lf 8523735135))) (node (node (lf 5972877333) (lf 900814491930394668) (lf 5972877333) (lf 5972877333)) (node (lf 105015911211163) (lf 8486529211176512684116) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253801626) (lf 7010483400919983849484) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3375405) (lf 936845485422542896) (lf 3375405) (lf 3375405))) (node (node (lf 1564823) (lf 1008905281033994292) (lf 1564823) (lf 1564823)) (node (lf 8412634141899923931268) (lf 134699301928968) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029942616163) (lf 6789149498030877360148) (lf 61029942616163) (lf 61029942616163)) (node (lf 3318163) (lf 1071978764487688286) (lf 3318163) (lf 3318163))) (node (node (lf 12416589961) (lf 1035930175722225722) (lf 12416589961) (lf 12416589961)) (node (lf 1495239061920104460) (lf 1103490773510832196) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7584161841) (lf 8191246163922941165590) (lf 7584161841) (lf 7584161841)) (lf 100064014286859)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026930672914726923) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351106279510458404) (lf 981894675969933376) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6375989319) (lf 5903588682303826657288) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 6272631660065350516762) (lf 2023603) (lf 2023603))) (node (node (lf 3288604689) (lf 8265105201110486532124) (lf 3288604689) (lf 3288604689)) (node (lf 34638441930791) (lf 9150566955237920948296) (lf 34638441930791) (lf 34638441930791)) (node (lf 118211661586583) (lf 891787499989942280) (lf 118211661586583) (lf 118211661586583)) (node (lf 3318163) (lf 7305793448880598712356) (lf 3318163) (lf 3318163))) (node (node (lf 50031738724379) (lf 819754092523339828) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732417495893935570990) (lf 9150611998930776129622) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 12913288357932669026390) (lf 7453340366678639755276) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3359035) (lf 882809986475393086) (lf 3359035) (lf 3359035))) (node (node (lf 15235080355) (lf 918834384642506806) (lf 15235080355) (lf 15235080355)) (node (lf 1646665) (lf 1103489670912180246) (lf 1646665) (lf 1646665)) (node (lf 66528037642343) (lf 882786897804951572) (lf 66528037642343) (lf 66528037642343)) (lf 3342703))) (node (node (node (lf 4630814725) (lf 6641602571436743295004) (lf 4630814725) (lf 4630814725)) (node (lf 3288719399) (lf 1026937269984591936) (lf 3288719399) (lf 3288719399)) (node (lf 1080987069898653896) (lf 5903633718300100444168) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 8523800631) (lf 84669375381530) (lf 8523800631) (lf 8523800631))) (node (node (lf 3557007381) (lf 1035913684658733084) (lf 3557007381) (lf 3557007381)) (node (lf 9076653869361651925142) (lf 8486457149184428113996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288983) (lf 6493920523659648335884) (lf 6510288983) (lf 6510288983)) (node (lf 3326223) (lf 882796792335859750) (lf 3326223) (lf 3326223))) (node (node (lf 18143888187405) (lf 1008905279020466228) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 1117012562812010586) (lf 14161600707) (lf 14161600707)) (node (lf 123709958095008) (lf 6789077440436839301140) (lf 123709958095008) (lf 123709958095008)) (node (lf 3490121) (lf 7674737355146901635140) (lf 3490121) (lf 3490121))) (node (node (lf 12148121765) (lf 7896125297933001785398) (lf 12148121765) (lf 12148121765)) (node (lf 57729259970569) (lf 1103492970386636836) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040681643) (lf 6272613643467817746454) (lf 16040681643) (lf 16040681643)) (lf 3359103))) (node (node (node (lf 4899086345) (lf 7896026204447548293148) (lf 4899086345) (lf 4899086345)) (node (lf 3959857203) (lf 1117012562409111616) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 8191075019440519381000) (lf 14430134419) (lf 14430134419)) (node (lf 16712122612) (lf 7674674284960909033504) (lf 16712122612) (lf 16712122612))) (node (node (lf 954862087519248516) (lf 918828887084367916) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 136901614297269) (lf 8412679184486756958292) (lf 136901614297269) (lf 136901614297269)) (node (lf 50033349713947) (lf 5903651734897633214476) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195173) (lf 891806190613872682) (lf 3195173) (lf 3195173))) (node (node (lf 8117288054694580748428) (lf 7896161325630509187124) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 117111747322053) (lf 1117024657439916144) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731139018789) (lf 7010483405318030360596) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490133) (lf 1071965570348023878) (lf 3490133) (lf 3490133))) (node (node (lf 12282290339) (lf 8855473083357955145782) (lf 12282290339) (lf 12282290339)) (node (lf 50033081294923) (lf 134701986414640) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906480301) (lf 792716003695263766) (lf 15906480301) (lf 15906480301)) (lf 98960341893131))) (node (node (node (lf 94568470126724) (lf 7822320292945868685340) (lf 94568470126724) (lf 94568470126724)) (node (lf 1387137825643986964) (lf 136347898544192) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1098995421161226388) (lf 828737104132898824) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 14093884494345342271550) (lf 936836690403262496) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 3825393673) (lf 8265096202707324796972) (lf 3825393673) (lf 3825393673)) (node (lf 846779546229620890) (lf 8855473099850629562452) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14832853197) (lf 720652912099065868) (lf 14832853197) (lf 14832853197)) (node (lf 3522861) (lf 7231979461982978293816) (lf 3522861) (lf 3522861))) (node (node (lf 1318945) (lf 1026919679543509044) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 1103490769752735756) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 6789194534027151147028) (lf 57731273252903) (lf 57731273252903)) (lf 3391845)) (node (node (lf 101166882275464) (lf 7822320309438543102010) (lf 101166882275464) (lf 101166882275464)) (node (lf 121509793849541) (lf 134703328591940) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507124990160) (lf 8191264178321450680342) (lf 132507124990160) (lf 132507124990160)) (lf 963872580610506763)))) (node (node (node (node (lf 1335443) (lf 116556688949259) (lf 1335443) (lf 1335443)) (node (lf 103915728511147) (lf 1080973869248479296) (lf 103915728511147) (lf 103915728511147)) (node (lf 1712209) (lf 8190984947447971807240) (lf 1712209) (lf 1712209)) (node (lf 1108019663920054450) (lf 7453250302382673575962) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1543675923) (lf 9150566931048665137180) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 8486529204579442917448) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951430) (lf 936823495189987336) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3227913) (lf 891802893152731172) (lf 3227913) (lf 3227913))) (node (node (lf 14698127515) (lf 8486322028001467220020) (lf 14698127515) (lf 14698127515)) (node (lf 35738356228145) (lf 1035945570495938646) (lf 35738356228145) (lf 35738356228145)) (node (lf 14967070935) (lf 891789697939456012) (lf 14967070935) (lf 14967070935)) (node (lf 3244351) (lf 8191246185913173721150) (lf 3244351) (lf 3244351))) (node (node (lf 29140078338083) (lf 1008906378532094006) (lf 29140078338083) (lf 29140078338083)) (node (lf 40136939708425) (lf 134700241584150) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454227529) (lf 7674755343157132083220) (lf 62129454227529) (lf 62129454227529)) (lf 3424627))) (node (node (node (lf 13221568645) (lf 9150359765465805717532) (lf 13221568645) (lf 13221568645)) (node (lf 4228243495) (lf 116556688949312) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 7305586267904576503816) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 738678305724858400) (lf 16712130791) (lf 16712130791))) (node (node (lf 99516339626131) (lf 9150395803058917769260) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515577) (lf 9150548943038434689100) (lf 1515577) (lf 1515577)) (node (lf 53332287332425) (lf 7305577262904345001996) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326231) (lf 999890383050309670) (lf 3326231) (lf 3326231))) (node (node (lf 1279038238836817932) (lf 1116991671687970868) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1613893) (lf 9150666047623862812768) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 675621314945531924) (lf 6913040483) (lf 6913040483)) (node (lf 3490125) (lf 936856480538820676) (lf 3490125) (lf 3490125))) (node (node (lf 15369412773) (lf 9150539923744552026166) (lf 15369412773) (lf 15369412773)) (node (lf 57730333745161) (lf 1103489671985922086) (lf 57730333745161) (lf 57730333745161)) (node (lf 130857723052202) (lf 7305631311597431685142) (lf 130857723052202) (lf 130857723052202)) (lf 819740897712504843))) (node (node (node (lf 106507) (lf 837755296893321244) (lf 106507) (lf 106507)) (node (lf 12148170915) (lf 1080987063388209216) (lf 12148170915) (lf 12148170915)) (node (lf 46734814781461) (lf 7305658325498614562824) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712106168) (lf 855771896036704288) (lf 16712106168) (lf 16712106168))) (node (node (lf 12282159251) (lf 1008900880973955116) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 963886876946251860) (lf 1531963) (lf 1531963)) (node (lf 1558295504352788506) (lf 7231817308207136849932) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227943) (lf 1071950177185234986) (lf 3227943) (lf 3227943))) (node (node (lf 8117414157133615890572) (lf 8486457135990288580660) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 117111478853765) (lf 1103469878763061256) (lf 117111478853765) (lf 117111478853765)) (node (lf 1603338648727093284) (lf 7674566191972782178324) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3424599) (lf 8191291228506517274698) (lf 3424599) (lf 3424599))) (node (node (lf 12416508069) (lf 1116992771602710582) (lf 12416508069) (lf 12416508069)) (node (lf 14698504387) (lf 1103496270263746616) (lf 14698504387) (lf 14698504387)) (node (lf 69826438291503) (lf 828744801788035094) (lf 69826438291503) (lf 69826438291503)) (lf 1026919677798285323))) (node (node (node (lf 918828892453707908) (lf 9150485866255372320796) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 103915996995733) (lf 918844283602698312) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106587207) (lf 7305766411889671651336) (lf 48934106587207) (lf 48934106587207)) (node (lf 1040449) (lf 999887085186564128) (lf 1040449) (lf 1040449))) (node (node (lf 3825475605) (lf 9150548925446248644652) (lf 3825475605) (lf 3825475605)) (node (lf 12685107357) (lf 1080980467258097748) (lf 12685107357) (lf 12685107357)) (node (lf 15101304989) (lf 738667310608580620) (lf 15101304989) (lf 15101304989)) (node (lf 3309873) (lf 891813887195267128) (lf 3309873) (lf 3309873))) (node (node (lf 15100813469) (lf 1080962875072053300) (lf 15100813469) (lf 15100813469)) (node (lf 98530627489893313900199942) (lf 1103472078591655956) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563297027211302) (lf 7305739396888977145876) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3539301)) (node (node (lf 10994466657705893576714) (lf 9150503897146556252218) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121510062301325) (lf 134703462809670) (lf 121510062301325) (lf 121510062301325)) (node (lf 974931) (lf 1071939182068957206) (lf 974931) (lf 974931)) (lf 116553870213131)))) (node (node (node (node (lf 1089541) (lf 119855223881739) (lf 1089541) (lf 1089541)) (node (lf 103915728511141) (lf 963882476215304256) (lf 103915728511141) (lf 103915728511141)) (node (lf 62128917192777) (lf 5903624711100845686792) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007221) (lf 828746999737548826) (lf 2007221) (lf 2007221))) (node (node (lf 10403094675) (lf 8855446047466539712540) (lf 10403094675) (lf 10403094675)) (node (lf 135802505339063) (lf 8855473093253559795784) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108007568553853078) (lf 999873891047030792) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3195149) (lf 999889283538681892) (lf 3195149) (lf 3195149))) (node (node (lf 12550627475) (lf 7822257255745224917044) (lf 12550627475) (lf 12550627475)) (node (lf 1597507) (lf 8412724223781565628506) (lf 1597507) (lf 1597507)) (node (lf 53332690018337) (lf 8781559983183671934988) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522881) (lf 909831585313407038) (lf 3522881) (lf 3522881))) (node (node (lf 55528894275589) (lf 1116992771199598646) (lf 55528894275589) (lf 55528894275589)) (node (lf 57730333745223) (lf 1103483074513403936) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282196222757368004680) (lf 8191291198819703324692) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3408249))) (node (node (node (lf 11074183301) (lf 7822230220953321111580) (lf 11074183301) (lf 11074183301)) (node (lf 62126769446957) (lf 1035945568885194816) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839151171) (lf 5903651732698609958920) (lf 5839151171) (lf 5839151171)) (node (lf 16577781943) (lf 7305676353091263610912) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670533) (lf 7896026213243641315372) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362543159) (lf 1008918475173527628) (lf 4362543159) (lf 4362543159)) (node (lf 5973385289) (lf 8191020978444014092300) (lf 5973385289) (lf 5973385289)) (node (lf 3195163) (lf 8781650069469870669862) (lf 3195163) (lf 3195163))) (node (node (lf 103914386186389) (lf 8265042163909842763828) (lf 103914386186389) (lf 103914386186389)) (node (lf 55531042054213) (lf 9150621013826612281444) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789635) (lf 7231817312605183361044) (lf 15369789635) (lf 15369789635)) (node (lf 3178833) (lf 7674755370644922777670) (lf 3178833) (lf 3178833))) (node (node (lf 125906229436549) (lf 963870384271835190) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912455614601) (lf 134701315325990) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941733) (lf 720658410730946582) (lf 1941733) (lf 1941733)) (lf 1080949679992307723))) (node (node (node (lf 1155085) (lf 963856087936139292) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 1080989262411497536) (lf 12282388627) (lf 12282388627)) (node (lf 12544182333624451366932) (lf 6789167505832317108232) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1941725) (lf 7453376406470775062560) (lf 1941725) (lf 1941725))) (node (node (lf 117659959222418) (lf 1116987273641459756) (lf 117659959222418) (lf 117659959222418)) (node (lf 1414162721943142426) (lf 8486511196778003169364) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245001371) (lf 693631315408535564) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162411) (lf 891809489148756016) (lf 3162411) (lf 3162411))) (node (node (lf 1826977) (lf 963869284760207412) (lf 1826977) (lf 1826977)) (node (lf 125907840311429) (lf 1103486371437723656) (lf 125907840311429) (lf 125907840311429)) (node (lf 1099004218327990436) (lf 8781370836397368541204) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3473755) (lf 999913472794493008) (lf 3473755) (lf 3473755))) (node (node (lf 12416508041) (lf 963872580610555962) (lf 12416508041) (lf 12416508041)) (node (lf 44535388921869) (lf 1103512762938409016) (lf 44535388921869) (lf 44535388921869)) (node (lf 16108085478) (lf 855766399552307222) (lf 16108085478) (lf 16108085478)) (lf 954863182198259723))) (node (node (node (lf 9961593105863934033926) (lf 7896161312436369653788) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 101716973625493) (lf 8855392028460266979400) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 7305793433487435923464) (lf 48934106488855) (lf 48934106488855)) (node (lf 925793) (lf 765702102512386084) (lf 925793) (lf 925793))) (node (node (lf 5973155861) (lf 9150593961442522431532) (lf 5973155861) (lf 5973155861)) (node (lf 851282596235411612) (lf 9150566962934502342742) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 8265136760400524181660) (lf 7453250294686092181516) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3473717) (lf 936849883469054008) (lf 3473717) (lf 3473717))) (node (node (lf 2885984291) (lf 7822257256844736544822) (lf 2885984291) (lf 2885984291)) (node (lf 118210990497987) (lf 1103489670777962516) (lf 118210990497987) (lf 118210990497987)) (node (lf 1108016365720846534) (lf 828743702276407316) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3539303)) (node (node (lf 12550758563) (lf 963872583295090746) (lf 12550758563) (lf 12550758563)) (node (lf 8707800064226900869260) (lf 134704133898320) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 679987) (lf 6493974574551758274586) (lf 679987) (lf 679987)) (lf 125351036977159))))))
set_option maxRecDepth 524288 in
private def p25671 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5fc13481f703421b4437142ab8556183c159479b83961e667f983788f2f015c42b479380921eb2345c22f0d151a16025868483eb016c0fa47918462406a3c7c2371fd51e3630c8f908f170ecc7ce4789807e3e2a028c04500a1044602c8110838b01240e2406780ae019a0fbc05b03ed044e02c8112822b016408a437b80960dea1bcc04b06f1018e02b806287a301741e8437780960dda1bec04b06f9072602481c8839b01240e641cb8092072a06ac04701a9019602b806483f3016c0fc464f8c32193a3c2c7a30f2d1d5e3d187568e131e8c38447718f461dc2344c79b0d111dae3cd87848da31e6c36847218f523fea38fc7210e3d1c5639087148e071c8438146ef8e421bba366c7210d991aee39086ba8ec31dac3b047598ed61d623a7c76b0e9d1cde3b587368e5f1dac39746cb8ed61b2a20ac79108291df63c8877c8e6b1e4439a47738f221dca39dc7b10e751de63d887788e3b1c743c747878e3a1e223b4c71d0ed11d1638e87448ecf1d9c3c647658ece1e1a39ec78b0ec91a1e3d586868e471eac39146cf8f561b3a300c7990c011cee3c98600882b1cf420a468d8e761052007c68d001d1a26344800e8d0f1a1c007472780921c9a1fac03d07e9194e31c86528cab186432a455d8c361572143c61f050d0a2630f828888db1874236455b8c36156a2b1c61b0ac5157e30d855e8ac3186c2b044738c3a11ca237c61d08dd11ae30e846a88e3187423842858c3e0a12145c61f05150a0e30f8282a06f18dc7df4f978c3e3e5a81ac32d070940ce2a4801ca0631704332502384221bae37f86e18f221baa0a7c5bd0be905360a786630299193e31c864e838f012437181c70dc11c663b387188e2f08dc024871720451bce21483fa8d7b1ea435e46d790c219dc44c41c78f361eac36886d70de6068c0e38589048540be00c836aa05b027c00e502b964a19dc523502987021272805c15b09353fa600980549eef00dc7bb46ab8092071a03fc6ab00fd215e7f480669097212c18388568e2f402c38b4fdb885a17d2392c7250d251cc62b987950ef51c9e1198fda8d531eac39846a5808a01fc35287a90d26014400187ac800b01fc35286a90f521e6c3498727000a0dda813c42b0be93fae02c8fea800b00140284feb81360a4c7f5431b8dea0c6a345c08b081e15bc345431b86360912357c6af00fd0c463368310a04b01fc35287a90d2601427eec03d00dd1a2e1d180450d151eb67ee81c68f2b1eb43ca8600a0470b6418750218d2e1bd21fac3f500e1407e1928384a03b15f41c5501b86320912353c00f00fe1a9c34346e58ece1b92396c71d0e59406633888789fd33fa403f449f80fe109424f86a4a02f19c45a241f585b207d2269c43d0a06134a80ac5031665404e02d81f4a02305640ab46a38dca1d9c3514ff984423fe23d0c7a30f411ab6356807e8e931eb43a4500f849e09b2806c24f05b9402e3cd86d71fb54026127826aa00f0fd4039500591f6142c47b500382ce0ac236fc7a90dbd400633e88e09fff1e6c36b46978f361a5a7f5c04700fe3fac06a470f8f621c3a7f6c6e11fda090a7fec03300a91a7e3d5869e9fb33f641214ffb8d4a01fa7f0c6011fc21db27fcc03b00dd3fc60248ff09fd31a943d4869c8db7021410582428da700c4037468f806200cc0aa46858da61b6c342868f0d261cac7f44ff78d5201fa345c07f0d4a1aa4342868b0d261c9c7f4cfe900a13fd63cd87269fe71b6c3b3872a9fe306040e34fef8d3e3fb63d586f28d631e6c3584feb8d621e6c35446f78d1e1bda7f4c00506f13f9e0a18fd68d871e2c3614fe39fc61b4a7f2c7a90da51afe3d586be8e4b1ea439246d980fe1afc353c7ab0d4d1ace359878b0db13f8e3d486929fc31ec43c94fdf8d1e1b6a7eec6db00fe1a3c3564fdb830207127ecc07f0de21ea43524fd7807201ba386c61d069e13e423546918d221c327e5cfcb0e1d194e30e86529fab06340c786169fa7043c09946fb8f5a1bea7e7c61f1f9d3f46318837309093f3e12982849f9b3e5400e47058f621c127e5c7b10df13f2621d845c9f8f034c14b47978f2e18027e2c6c90e971e8c3a5475b8eb61ec436346518c3219427e1c4d305ba1d843b587129f831ec43ad4fbf8c32193a7dec0d31bc93eee24287470ea71ec43a94fb98d921bf63d186fc9f6f18d4257848781a6121a7dac60b0c0a193a7d9c5c109de0f541fd4fb18c36156c32f846a9f5f12947d6c43908b53eae008801906c9061e0c3818505dd3ea60c2821b04013e9e19683d89f4b02740624fa39f46325c1cd8c8a9f473e7464c839f19113e8612186d30f521bc27cfc2f505dd3e761d88399191d3e6e1c3863d07093e663c586b29f2f0bcc12a82829f2b061c0c486169f2718e428c4f918c9e18dc31c838c9f1f13d42004f8d8c16184424d46558c6e19527c5c27f019d3e2604e80c69f0f13d42024f8591be0bd44f546578c32195a24fc7a90e7d126624f860d09313e0e29386649f03187c0db85629eff126c24c863d1ef906fe19381be9efb0eec7bdc325070d3de61df83869eef0f0402a41bf87d60f620d6c1bf035a00727bac4fd05fa19927b9c4fd0cc93dc60c582009edf1e7c3b7c7ad0edd3db627a86648f5f1ec43d74f6b888e112400e4f698316074a20fc503087a134220dc41b083e2af21dcc3730771) (q (ReplayFast.packedGroup 6 0xe5c1d183a11e7545ce0ce827122e344242ab516f87420e8c1ce8f60a2db15b489f4ff184663fc28b5c20b1fb145a664783931909459e2e48664a2cb322c64183951939458e5b3839f16c5458613e8664a2bf457c1d983b51e99457e7a383b71e9145761cf8c2aa2b7193439d879ca2b314ec2ae4f738c22182c24e45878c3e3dca2c1c5870c16160a702c4f9212d336666c8e05025a33aa66cc12f025233622fcc5ff0bf212128abc0e91a69303e6068c1f181604ac60e4c0d981a303c0968c3e981b04bc0948c0c8e4b06742ab4003801a000c39251558b8a156a8a9c5370aa140863a780b308c53ade85790c8848740841214dc79d6e11fc6e35151985e03cc623514f81d6306a7b3c0e1186535366a6810101d203d46974d4d9ece35340778d2a9ecf038c07d8db2987330e40708c269d7f3d4c75e8eb30ad63afa7a9cf671ea215b47a94f678ade15c47b3514d8df609b28a5c0e901ea34ca8a4c2f30cc93dce17d8f72a28f13c433251458166403c380874f21fd450e29d8584a28316bc2d8857e8d0b1a14355513f82fa44f611c86aa8f63032c06286e589f611aa351c4210f621d0a350c03100a907d600a801b02273dac2374063864e0f62005c099025a044a000c2d9040e018c088800100161a8a031c6c50d861b9435081f50006018a89dc2f71ee544e62668114862308ec18846a3845a1a8a06ac09b01a944de02386aca26b0cd430b513380820f241b34843908602bc05988849087210c05889548eb71d6c09a511780c2445a898c443225f190430b512d871a0f1a895c63b05a2194287ec641093517de2fb85f921f944a627b8530a24f054c0a89125807201ca891cfa91fe5448629d855aa23f1cdc3ba50b38aba156c02190b2a23b190424b511b85fa173c0368228a2330d1c1ac801ca22f04e47e28460a05f004481750afa15e1dda88ac0b121fd444e21385348c0318043a7845aa2231714332510f89fa1002886c5dd0be1442e2a991098ee61bfa883c24d015e09b2882c24d04d940a631e9028a20713cc84b4d299a52328c0958d2aa20318d47e350ff887212a422e50fd88ba380613687030ea1353e22284e899ab335487e8d4f025a339a66accd51c0134f634887a699ab34f40978cd4a1fb04a40958cb2a1f704b467750f98c72194287bc03d00e506460c881930c2d43d603982fd00e13fde11b8ff6a1e702140478c0ea1e3123c197838ca1df0854876c185040143ae01a8054a1d319c433e8a68953f16642ca8a9e9533163c2c9858b1531439e33c8671154d439687190e50ce619dc53550e5969e1a0453750e38cf24386338867d14d9437e1bf801ca1bb0f7c1ee8cb4a1b7273c340899aa1b332f40788ca28b7716ec2e083d89bd737a46f5856d1b85404e10290128d47081c35150d7807e032a351c0630d46404a86ac57d03a5433601590cca1a717042da4097812e026c65250d180860072867c64f05a907de116817f040a07da866c3df0416019c7f78242a197094c17d8284859f18ec1678650a19314dc2a950c78ef21db2862c0f518f5430e2798664a18313cc23550bf8c761942067c44b09c903260678011019142f6308855aa177111423550b98b7a199285bc32d070d42d613785fd0aa90db62e285f486c70d8c00a836ca1670c9c1b250b19f7e182c2ae50af8e0609aa856c4330a5942ae3af873507d142a6276844508d9429e3a4876f0aa217ec22d50a586820fa226cc50b09b1428e08e8154a1431904157509f888611ba84ec35508e5426e0af852ca13310b429a43298c2215742ad804306520d9284bc44308d942561298286a1270d6c2b050919f96403a847c74b0e21423629e85b2a11713bc1ea84e29f630d547d850898a820072843c75d0e961172842c0bf08e1420e2a0853f0039420617a8664a0ff0304144507d816a04da39cc7390dde0842363c70f0d8d41ee0fe85b4a0f314f42ae48278e6a1d7a16fc24f05bd200e4018677104d41de21d84d68e5701243958ff51fbe3fdc00386aaa0eb13bc2745073807a01c2392c3790e4a0142838c02701160ebc028506f8a8616ca836c4f702ad41ae0188070a0d3173c2015067864a124c1c24ff38b7e3fca832c20502fe1e8a831c47d01a940ce01280509eaf152c8194f3f9eae10242078f3e9eaf3d5c2038f42a097060411982d903f21b8c7ff904aa0c319842f7505f89f6199282ec331065e185a82dc2fb0505416627a83faa0af0acc1b25055888611aa1bec5eb0bbd07261be81c8a0a7094c1415051807e027413f80c4a09f17042dc504d8a7a156a825c2930e4d17b62f68664a09314dc2aa504785b208d435e86df208e002c0fc504785b20442822c0c7019e028414150438bbe150c2dc504188861c320d0c029034140fe0218364834308240d04ff38a7a16e21becff306f940f62de85b89eb33d742098f58a077093c16d503989f211b21fbc1490cc9052e0a583f700e1406e19283649ff7006c1b34fed8c3219927d0c22f0ada178c7d086aa9fd7120c06a4fe3802e07027cec5b90a7a152c0e04f91864a0e327c5c4f90cc9215e0288fe30e4d1ec634b80508f5b187c30c82d4844f1cec37c4223844e198411147ab81461c323d4c4290be91e8e1168fed03ed051e0a3806e8eb31d6430046d1864a0d9a195c32506d10ace19583290c2d09a638286f88343) (ReplayFast.packedGroup 6 0x43fa917c42b0a611aee06987510d760422916c4290bdd48ae12682b904d548a612682b9033a09aa88fc341215f067429b824d057242bc2aa43e987d2447c2aa5227882e17442f95225807601da911c6451cf948862758feca26b0ccc89a50018ce2400290fc4a709722c0a90ec06107d1486e21685eea433067490bc06104214856381826ea427093413751b38c7e46ca687c67b1a1d09a614a82692209484605a9207a40e473e33e91cea41b1dd43bb87030e9e4834137520f807601c2906c5ff08c1482e3a78462a413189c5225207916619dc4355205944a19dc5654d5f916619d44504d479a8e357c0958cc2a407091c2fa52019662128c5874f9f9f3e058c17551ff8d0619d440651fd848e17ca8fdcf6b08d611b419391f9817200728fbc50b09a147d60b98864a05b11ac236832720592bee2838afaa3e70c9c235508589f20d7484251f1857a27228f7c09f018947b60ac852e9d173a2c33b8671149d3a2e528867d165d2bde57b86730ce22bd257bcaf70cf22be273ece8b0cee39f2745ca370cfa2be268fce8b1a3d19fe33f86810cfa1a0c59b467f8cfe19ec33c8a568cff29ac33f8a58a2f313d48bc51e9a3d247ae33d867d0ce2296a8f4d1e90cee1a0c59d51e994de19d452c51e7a25627128f1d1e323cb19f441251e392f219dc49b4d03a3c619ec68151e392ca1a0c49b51e18032005406551df889a00728eec4f51fd9476e3a78774866b0cd4193855a8327064c0c2855ca3b30d4489051d78f3e1bec3a4826d0bfe11728eac1e70455474e25684c314f1474600e82631543113c30b478b95421e2a582c50b1609473e338886ca39b186487251cba39619dc3418b32a397298c8e4c67514a5471e33b867d140d47164f6867513c528ce8e28a370ce628ca8e2c6770d022bda8e0d1c1238719dc3418ae4a38328b433a8a36a37f28a433b8ad6a37b19dc4944b39a37a1a043418b38a37b46f433a867314ad46f6536867f14b5384e52286751475259e70989670cee24ba7d7c33f1f5d46ee213852ca3730adc32851b7857244128d5c043080945e6215852ca2eb45d43398681127145d64bb8677126944c60ac8530a1e719c433c8976a11b25e43398974a0f3091c3d44b39967219dc52b4ff7896e12e454d4e9ba2fa118a745c6831d0328dc73ec6711469385e3388a629c271a0c33a89389c1f1a0c5364d6f896e12e42518a889a3f2b8c3388ae49a1f19c44514d038ce2259a67fc4b70972250a54fc937104b19c449c48218b123ada351c08d0d4500061188000903b01247fb48118b8635ba3b4c02b0ed11abe02486ae8d0f012434347f1a2ea45e23e4c61d22611f1e2c58a9e89b310f426c47a98b8e1ea2376c08f0f211b9e04590f28a43162486444d58b8a41e21f3c25523550b9e2df908c829700e40a54187a35a016402e805700b646c42de85c30b7e1f24412819d04221b9c38791b50fe2061c26a8cff19b6169c1738d1f07ce343a26ac1870b7a46c42df8825235a204402b805d00b6170c3e4819d04221b9c38791b50fe23f041ed80590a42385c73e8e810076140403b84d5023a2072290c1870b7a46c42df8825235a015c02e805b0b861f240ce82110dce1c3c8da87f100b2169c0ff91b71d36384c1738e8b07cf19a441441878b7a46c42df8825235a204402b805d00b6170c3e4819d04221bb439b83e70dce3f0402c85a9030e334c290850109be135440e4521882e015c02d88211a0614843e341878b5216f48d885bf104a46b402b805d00b6170c3e4819d04221b9c38791b50fe23f0433080591d02140426a881d09be383c0c391b780760702740c05d00ae204402d87c904221bb439b83e7082e1b9c38791b50fe21b2c7e083db00b220843e38e81236e207429084d49d03016402b805b0f7e01dc09a803b0a463a028dbc6610cbe0474272861505dd46d602c805b05bd208632f852c903700ec039481580ae017402c816519b51f1e408865f00ba015c02d85c30b7e1f1c410819d04221b9c3768fc10e6e0fa419b8341102a11ac02c805d086e111426b881aa36319cc340880c902346c42e085bd102146c634091b0a367096c15650ff816643fa8d8c5c10fe946b62de91ad0fb146be3068fbea35b19cc3ed51ab85e60baa702c3691c0a0d9a8d4c6130b09469e29e85bf0ab916ee2dd85b4a31b1854158468584aa0bcc176400380061a1287dd18d21f638228d2c4f308d945be31886270c5a2d327d1c0ff18352cfe320863f0711166e2cb85910b362cfa550caa11f45457e16582c912491e2e5508c990f163272550d16f22bd2a662c485970b2a2a8254bca9b15322a5a8d1c0331f11468622284e4a33f185c15985470039459e27b82fd22cd0a9e15482a71faa185c19a801ca33b060c0e94d6f83fa08926b0cd6f1842078c6b0449f8462024c2f4849ea33730a40778d34a33312a425784b515c544f62b8913ca32f0e7c61e519589f211c222dc43b08b5464e36a86aaa3233f7c355518f8bba160a170c2e11f514636097812919b9462e3068615056946268548364a30f07842ae5185875e2f9a8c1c4ef08014606117807e8d0f016c0c086868d5f015c11780850d5d1da610580668d6f1da435b517f82fa07128bec7510e0609c28bdc39f075631fa8bcd1791e620edc79a5179875a0ebc7a65177a2ea2fcc1d68be6a2eb))) (q (q (ReplayFast.packedGroup 6 0x33de67b82050416340267bccf7040e39fa45dc307060a22ea9a2d329225d4d0e181891aa5f3160c97c9034a62b046c98a512f889644ba947d2f9251d4d06021855aa67f1714886519b84aa0a128abd19b01f6039461d471d864e007238dd33f1ab2455c61445db8bb61c7438d525fa4be0f6299fcf3f187603d46dd4f3f81c2038c62649b5881a3cfa199c33307b126ae4da84c313554cf67398c9d01d237d299dca070606275a99cc53d0b8a16e40c2932ea66f094c8974e5798f6395c0748dda822f045c27249ab9346269c25c89aaa66b0bdc9775321a642361293cc98924f125f6182897c9cb3131c72c53339db63a341028eca93f328d418289f89d133b6474482051d8d4cc63208aa0a65f08042dc40b7816e0072996c25704b20072994c25d2651401e01e9006896f239447f84b711e14cae48088fd0a0623e2994c25f00394c0e61e8483191d4a2e26084c714f549e64f5830b133d2bfe2838afea0074a2c93c8ae2855b400c1565301a6064c02993c641089e097c30b532589f63dac00e80b908d94c8e2268386a5df199427b91e8a21f01b488752c7a6464bbc9638978a64729bc1648938a5df0b1c9774981860a0c1c4c049c3938626da4a9c953143228d425b8a5892a7254c25e84b914214c866ed80e318f529e625d8a78a63f01041b280cb04a60aca4eec9dd061626424c4c307060a262298ec4f1022e13a298dca4f0a0a296298cc4f71fd9028605080a30c2d4c5e2e18664a0d313f4834531588a61392250c51501ba128248ec90f06162472989c5c305fa4c4627b8664a61f257c2598944a61b2c042598a90a6134c3425f9308a61b2b5c2598a82a6174c3425f930aa61b28a42598a0aa6034c0451a530389824c0a985c4a914194c262548a8aa60f286c2588a44a60b44ac8725303896a28a297bd2f7097e12a45444b1995ea12a458c53018952290a97fc42b02ee14d2497c92f0c8a0af448848e38982132447148ed898212d447652fd941612c451452fb897e2aa297cc63d0b014bde56a84b315014bd647884a911ed45c68b8826aa5e712740b48496a5e30e5c08549718b1616544b852ef859624e2976c2cb0586243a975c60d08d54ba68d791a4a5cf19dc4bc52e5864a0e2248cd283123107a60f790eb03d1246649b82bf12312d262c68b48a5c73dac8d244878a16121a970c79f0c994b7e0698dd4a5bb4b1414152db8cfa19e446e52d9887610e451c4487887a121a967c341259d285e5538677142d4b5e554867315494b5646f867712194b4e55492d18cee2862958c2d121f146ee693820b1d41084e9588212a22713dc8dd815f22254b3e19f8a74a59b13ec23652cb895a2b3a379c5c7069e1bca47ac50b11e94b261a48470a58f0b1453752b98ee21bf4138826b015617f495c8470a58b06940da801ca587171c20252c18b8e44ea539c341067e29ca95fc24d057648c295ec07f0e7a14327f1c03f1fc54aee1698650a5730cdc2aa52b78b8e3fb295ac19d04221bac13852b3833a1c9410892b18dde1dda957c6fb0d714ab62c690c89a9f13ec08e8d4e8eaf067491b44d3887a140c3ab84d2a55717d4954c1e30789476e8ed8556a47748ec32b52a7886217d2952c15102a64a8e01c80ca94f313142578a78a54312fc2548a86a4f3131454040a7814e037a20fd279083d4a7e22686168e971d2c22d4fb7887a140c7db529d8c1e1942918c0b324614a5e31e9296a53717148ac52998b8a158a94bc3810b094a56009801b06c94a4e01b81eaa51b06e42b1492f858e264248ac92f05822452945c4bb097e2a4a572c4c715c9270e4e184b7135533fe0ad8f7e92a74a2c516493f927e250c4b284b712b124fe49f8cff098624f249fc93f097a254a945c4c3141526d64da84bd134d4a068af894324fb0b1450c491192b224a41608910a3a749f49404d6fa51a35bc8e9928aa5234a1c175528da5264a449465293959a2b8c2588a7aa523129c25e8a86a51f0e142c1528385920b14941528d95261294583528b95aa12ac54052898c4618a431289d29e474a1c1764e59896a13245434e559caa3c8c2928e589cab147c28e8e548a47395c79085231e4d4a1e130826300394a1671b83191d09189e314862713254a0e15d899ea503270c15c8a58a223186c888527f8a760e1a93ec2bd058e265a93dc3850b0947662e591d8a3ef10f48fb475d8da60f123abc75d0eae3eda93cc7570eb949de2e4908095f7141457d50bb89da42ea93ac35b08d5151e31f85470c2d49ce2858505160d47ee27d91faa4e30ec41d5839f1e5d2c0e2858b02a4df184c1754f6f9ede1932936c4ed088a11ac854926b864e49a60208366a4cf15040d3855ca24317148905265944e018447052638c7a185a930c0ab2151497e2e28334a4bb17142f7525b848e08aa92cd2412409495e33a8862a4ab2aa433a8a92a4a72d1c33b8a60a4a3010c1b4524f8682429a8d9c1d12365493629691e8a497018409c52498c0618142bf52478cfa23445178a31132206742c5824d057a3ada922c2b70cad490e5768677145d3806216853288c7380423152418cfa289a91fc0b32417482c3ba523d929a19c44a5523b83c217d2113c24d044e46da91cc24d0c661cea844c5630aba0d7c8445237849a09aa91ad10904e1357e12d863f0561343e6878d5ea46719d44cb52319c02) (ReplayFast.packedGroup 6 0x4f9e9f093e702ee22c632d93b283874fb49ee88b103864fe29eec4c10c3618749f493e10aee162c56fc4c715b915de2638ade8387060c0e7836f0386186c30c861d0cb2187c9ee895915d626dc578824d0a6e162431980ff01ce03f414c8af50e164f843be93fd0aee153c2e88b59077e17ba9eec61b0c32187c22c93dd27fa4f84059896d0b1225d29fec1cf0c32196430f93f127f60eec1de85f503b6246407e8b5ca7f7186430f82d512322f4a9fcd3ed0c06181c0e980dd093614549fa53f78c32187430f8959015e22229fac61923d14fc630d86190c3a4fbc30c861f016612ec4b253e78c36186430e861f10864fc49f393f3911202cc42353f189824fa29f7caeb15ea162457853ed8c06181c1c092f2a7d3186c30e93e927d7163c2ca8ae6a7d3186c30e8aef95d2162c57753e78c32187430f93e70b122bd405a8974a7cf186430e861f15e202d44b948b18c0e180c97948ad915a162445853e58c32191c521861927c719dc58e53e18cb64f7e216909b21314f7630c861f016625ca82fc61d05fa417a9edd07527b305942714ffb80263fea03bc03900ed4f5e0d985cd0ab949d627c9274a6db4db400e53d588960cca9e9c045008e012c61b426385ee0bbc1398263019522764578675113922962ca88a4a7a318742768664a72b13ec9ca53cf806201ca9e6d10309e64f2e020846a9f773eb421c8fbaa7930c2c12882daa0d3150c83453c78b96158a892c3ed224941be04f80a309c9416627d8470a0a70b348294e03885641626acc5dd20dd354e1478d52825f04bc0948cd0962b2c542548af09aa708dc0e5479b8ade08dc3cd4d4b94d2279c185899a9a8f02040284d4189f211ca674c33d0aa1335e66b812d025233a266bccd7025e380a3ccc799196d34e669c8caa8823351c2088d3f997a350c0958d5888234f1c69c817d0f32104469f812b1aa11e666a9812b1a81104620887989a7334e40958d4aa78f32d46558cb7082205f43ccc32107261e629e2c39308b221ba9e1ce5d1ce60e4c73353c1a7824f0c07680eb18dd4f0e9e08c33020a30ea9e0c103020203a46ea4c319862040c0748dce986330c40768c6286e3012c1b88720a77f005c06253bd89e614ba8cbd197186d36b61db83a11bd106460c88200985b30b462180e91b594eee9dd83a1073e31129ddcc43074638ba001c56f00054ee61dd901e985b040c0768c2c94ef239c0308a76a76b00449da42dd84a20b728a7c0f7229d4ede37b86eca29f05bc6a6914f188d1a1e1198686a76b00641b3504b9966328c6528cab209632b29d9c5150a5d4ec67bb8534a75f0bf42e193189cab22740ba88668a47395429153ad8066032a3c9c0df00220152395c32d071916762b6913f0dba1e1c2ce43798e560de4004800d0f254eae0ba817310bd4e269c48a5b02e621b29c4c17502e2228a8c9c5bf27111a1e3439192a75319842fa53a787aa41d29d2c09d01bd4536059914c91d7022c121805091d323ac47453a382d212729d0c2f3051115162a283830b094e7e21683caa73b030486548eb8ce223aa9cdc6150c1e126a47fc8f1097623fa477c4c7098223ba97ac8ed25e949ce2ad932f07d649ca9ccc63f272f150c2c053959ed611aa9c9c66308d94e461eb84e2a71f113c24e538d80861c72504ca770cee28224e8c9d114ce0ae44b95025808a4092725ce4b1c8a120c6d8538b8b8614f40d9855ca71314f42da538789da46827dcc34f21ed04ce7dc8132a70b183c30684e50cc60bb29c1c35522a94d3e07180e118a14c56127873aa4df11ec6e2519ba0f607f4937507b8b8641ea4dac501136941a62de934e80db01b483446f389f21bca849c5cb2125204617a88108ed302143b44f6789d63d9a89ec4f126290ffe179919a838f08bc0e343fd87fe197c1fe47998ae21e6489e5381848e06bc0f8537f89e614d29bec0411f56031a9bdc2f9035e0a0a9bcc55b24ce44629bbc2f90cc94dd60208364a6e73f4c7dc900e9f8b10ec058845d1f8a3f4a97fd1571af631bc0718dd49387270c27e92ff23d145963f89164a6e3036c1c3849ca6df3d947a583a319354db69949330853f0a7c30b5365a6ca268415e8938a0af183430780a886bf17141af928c8d631b0435880d493871714933861b13860bf40d982470ac6157411586130c1614fc01e932520ad4dae31f81d124f54da64eb8a6f057225e29b3c53f069a156a976cb1d1552129457c44a18c8212824d5c671258d00060428000922b474c48a4953927e254c15c89aa92332464941d28325d94d9616082c7123524be4978910a6c717141b0928ca6c30aac0ea855d26bf184c30582aea6bb01540f649c39386171429e855b0aba0d341b081a72649270e4e19272a5ef4bdc3389308a6af10ec230534ba6ae39f2939c5c50a7a42cc9a551598b8a456429d81d124e606e480d535b82ca13a2939c63f0b09270e30d85c5266926ae4d589c2964701040654affa4e62bfc591533ba67629ba9acc15d02993c8e00e81191e454a7e320929ea6af28642528a42a5fb4bf425384bd14193d9e28880ce988f35346238f6718414d5617b9310a6a70dcc58e47a78e061e9c3265351869a111c238534f8bba16d2550c63d15414d367b892f8a6974ce426a53498b8a15729a3cec71db2081c6854e7f82ca05ac1764cf799ee3b0468382091d09)) (q (ReplayFast.packedGroup 6 0x83e30c89ef0b7a083c7c189f11f7d210e05980b1109120e634189c4841f083c7df47af8876421c26846e1860a0c1c4c1441183b617c21b8c19d11c1083e10789ef0b7a1834307860b0c6e18ec31c89f127fa10ac294865702d205ac0b2851306e216e4178806307b2006400a90f5082209f43d84411829a015437087991a7e015498488af13461fc48ae437193de27c432b860b0a2605940b48529085618dc9fe86390c76183410785bd1ed220e41b885eb042e16cc03183d905a6079c0f0801b0032005410087b105ee1b8469f87af115e1042370c87f0e350dc64f789f1085620e431d86371ed205940b581690cae14a49fe8639041e16f42f885af06e205344338195234e236c43f836305a61b8448488511086221443d833b1b1921462a7858d1d5e3784787829310a124266d393c301c237d243fc90910fe12fc4384909896612a443748db9a7e1e6466a836311b603e40588cd701ce0e4c6df854f14f9236e6948d3901da11fc1498d55194e35441f089ae90cf27bc4f8816506e214a4215883902d218dc9fe8639041e219c3d748af81fa30323d7d1a706c61ebc6e08d6501c238da3d7c7af01da03e46964867a1d61c6c430d3090cee4c2a41cd0f5043a004c10082f700e91ebe0a68e311c66352467193c48dc3353443c466f860e25f2243c9b913f60c0c51b441593fe26fc1818a4486e3195c107827d06e20bf406443718b7a083c4f789f10cae17c431d86371ed2182c30c827d0b5e16f406493551f524cbc7f481ea841f16f47df89a513de27c430585130a5210ac31b93fd0c7218ec310860d0cc614042de85e108d606fc2d985b90ba217ac331846b08da010432b827d041e417c10d91a704230d9c00c80c4841f3da40f9866308d611b413e93a501560adc20b8f7703d606547d482f7041e2824108830d928a19dc492421184e21bfc370830d10f2239c53b8210861b19dc466921710b5083e1078371061a09c448b890f107212cc1b981711cc50c3637f86f90dc21d4c20a89c1061a274a20ac6ff0dc219dc45e898f242e21321b8c9930cee26fa107d3d3041e0dc420a86771255105606984b31bea30ec1d18de486e34c3c4af89391092034c0b88dba841f09c437f86f90dc21ebc3a9820f06e210541b9830d261a3ef220ac8af1212485c563430d861a0dc655c8893242e23e2186c43d09663f42107c6770cde0c34243820f11b6234c46a84b306e610f4242420f8dc208441078057010a0914378872110ce0dc420a8061079e2182243ca21143e12cc2434867944601844334d4d8cee216a4f8c60d1f2610c40b293a693df16f42fa8fbf0cae18340af8d4d134a198c29a8f9302ca13a49d3926d03c2469a4d2c6190cca4f442798f92934734fc66a89ef0616269425489a293df27c425489ee9a9b18642de8d4d0cca17d42f785dd0cae3efc0ed86390c76183c9ff93fd0a0205ac8a784eb2632059473f8fc30cee2a8c4d689f510f22a44181810f1bf638927e1ca1b131a282c4ec885b141e0c2c12892d9021e3f0a8a7d3ff280135360af93ff0cc614d4a004c47a58a0a1a072cd4d188e453c60f80e5185d5006a008a1b0d062a52a00c6770cea28429ffc5bd0bde17749fe85f50cae079c3c553fd871612447df53fb874e3d1a9fcd0b306c50fbe1f784db00c5498e2219262a1f7018405a813888bb10ec058845c9a7f43ec69f522d86aa42f4860509d89e64272821c5c724593dd62e78f748cab0b4c32a4e218042168c6a387870d35385682185b69bf738842b78e1499cb10f491c4ce399c637ec0968d48992315bc6484cd9825a33923ccccd90f314fde2e285f0a7e3077c2c251a98c1e46a29f6c7870db94fa6654854f196942262e59088a7cf172c2ad508d848e17248864fed8b923fb25afc16305dd2d5e17c81af04492bde338894492d32da44b48bfe93f3186430e861f12ea02cc57a49718cb217d24b4c39d17ed220e4b889690b1e25aa323c67114890dfe2fe826a827b04f405986190c3e12ec260837f12ca4f84846413d8c3a04f430c8d1e827b2bdc44186470156182432e86190c3a03fc07380f901fa4f9c57c93ed0d422d745ab8b5527d204f414e82ed13f22d7a9f3c61d27cd4fb632d865d02ae056c5cb53e98c32187c16a8b5ca7cf132498dc67115052bde9f086190c3a2bda441c6190c3a4c6c9fb84c9098e4f9c057886f11064f8457b53e78c3e18648f153e59fc2154298dc6190c3e130405980b1108d3fde0be822f0d551a8e20486a2925f14dc91c43df87be1a8a488c92f122226dc15c8a34927f19642f844b78c3e186430e893f0c3612dc0ce8aeb1fee2cc2323d3e50386191c30c861d200622c680588b0a54b00dc1954bd18c36187419549898a2a14b21bfc6190c3e12fc4a141c3a7ca4fb49ee865b0c06182432e86190c3a187c30381c327ce4fc4979900b06fe005c9f4849b01ba059c0b082ed254a033c16a8919173e2f6c5e8938913124c6a9f4c6030c12186430f849302d60ad416a891901ce2e2a1bfd00b0c06181c979837f0156196c304865d0c3a187c9fc849302ca145c73f816b01524a9415a93e8a7f3402c301860725e60dfc32d86090cba187430f849b01ba059c0b080d905da4a9406793e9803a4fdc22c93e907764fea9f4c0530c0a19641e585f506a6091c7d3932ea017180c303815f2015) (ReplayFast.packedGroup 6 0x32dc190838686f3016c02e84251959072e0e58ca302ce32cc0828cbb080e08e20e5ccbd020a32ec203830f195611fc0768ca7000e05640ae8c0b194a32cc046878e820b072c65780971816079c65e809718160024653810519610c8600a80548397330404b8c0b0012329c1878cab045e023c24f838f077e0f0465e8cb7196a15bc19083790396103c36e8cbf0e5a05a41bd847f1945127e24f8435086613d41878cab045e330404b8c0b1eee015487593e9278e005400f8ca902fa147435586d50d9e068c1028cad0b82100c2d785b119864a3c2f18b3c8a3b15942b7859c893f025c6058009194e023c1878cab045e330402485e121d632a424f817d1eee01549f49299002a203c28e86f50de23ffc39086ab039615942cecf79196d1476653808f061e32ac11786ed048a32cc0b88163029a21d224fccc1012e302c24f851d253632f47be839f196d147601b8cbd073e32dc80f83251c09127e6608cb5075632f2006c2930ade0e8c241879b001a0722119c2330b5e32b20e5c07d061e32ac2b7840f039632fc0b4816b19460a4c65944258b5e32e2187c30f194e00240ad90d918150c5e32f85f4861f025c60581df1962041465e428f87d610c2120cca70012302a11cccbd012e302c0048ca701da04146518cb102c2077c0f38ca51956330465780590092023c1bb86f10bce1bb204bccbd21b2040c0ad8ca680f315f41c6400982b6328c00381df196203cc65e4007800e32ac04b815b02ba05648254007800e32f401b8cc100aa3ddc1de8cbb001232da003ccc11956330c2b68239196a0a3c65e83ab0482078c0f28caf1962192c2d087811fca354c3558079000e32ca147ccb5198232ac2b685e3195e079c0f18cb119524fa489f86dd0f0e32f41d5864b0b3d090665493e90b39025e0ae8cb302b608dc0af8159194632fc1498097051e1ad438c86f71fbe45fc65481e5030a32c40f18caf062e072c187856505ae177c10085e104060902147d063197901e60478ca700f2072c355817d19520794658828f02ba32ca0e6c1810526073435980d486ef08c4390429185664342004c8b5080e012c148800902b6328c0af815d197e32cc28e849f195e079c0798cb0852322d4203829106ee11fc0ad8ca2852322d420387291fea3e643a18291195e1ab4212429183ce057c0ae8cb102b632fc65981591946025c1488fea884b024c2f484248d5b14740af8cbe8bb315bc35540078bc615b4003816b197e104c11780490d5a1d9c2ec48b5873232f2419c16b0a5920be4178c83073a3cda417c391072e325a3cbd00309924a2a014c57d00520e3439589ee80531e5c014816b02ba193c70091e88f2f15f485b89ef070d014e02983ca8e8b0a0c7e7803f018d1a8e35182c9058a2892351c9270596252a34dca3713da29447e2886c8b0f130456f44918b92091c5ab448d86323902211cd4b140a0c0c4e943e7939a298c1818a0286a70d4c4cc830b13c90d4e1838305130906866a58307060a261a0c7c18f117a231c18588e0831f22ec4628303119500a62be818f216e1cac327802920823e9c85d84ed0a2e3df492640818102313472880ef1b7502068a880f1020e36ca014c57d031e1cac01480810026074c16680dd04a64282040c57d031e0cb439585bd0b5600a41f3932d010243548ce80170342416c0638286844749e499d41c3932e0c2c4f141a18afa063c39585bd216e193c4d1416d81e203f40818d2a81030cb4996861f01ba4cdc9a29331091a4f542c3917902f204940b6406785ea3e7a014c57d031e1cac23a90b70c9e0cb401481690a2e12342488fa708521ea40ed81dd07960d4c04090d51232005c7ea8b2316fa06845ec4029831e15f439585bd216e193c03380291305063651a886b016a24da043c8ef11fd00a62be818f0e56076c01480dd27364282014c1dd031e15f485b85eb0796076c0ea872b0b56193c86a8013002e06344be83db07e211d41c789190196070c01490f1092a185a014c029184203c46974029810e33f47628ec918be00a428e86a2810f03f46368c6718a630cc6088c71046a00b40238209010e10243cb41c396fa06860e18bdc80cf063c196857d0e5642dc32785e104463e9c21487a903aa076c0ee83db071e0f2c1f8835300ce074c06e8081a6524282033c017039e2c8c48c8d0b1d8e35ec014806718de315463d82350341019e0408d470d2a1a6c34f874500ce082474e8e9f0812108a111c18f0afa1cac225908b022e20bc12389f121aa46740098071044520be2be818f0e56112c08b908b0b7a42dc2f0807513f617d41df89f121aa46740098017019a33dc4178d6d185235946b98cbd01024192417c8b5106602cc41748b5815e02c445a49fb8afa063c395844b211642dc2f581d503ba27ec86a801312fa0f2a4fdc44b13e3037487e411789e2045a0c7c57d031e0e344f7c331207926fe27e83fa87c743746c543dd87ba365c1f08cba87bb0f8c1ee8cb8934b07741e5418f8b7a15f42dc86130662063c1c381d30c9e037485089a383b6260e7ed91e892fb006c0c7934906d525a66048bf70ae22efa492c04306d5242602080cc91b711fc23d8b94915f058c0544887910e15b42b78bf8910f2f042b58bb8910b00f45e8487f92d20e6c1da8b6290f70c9c1b4486782461a12428c5dd272d211644380b31089)))) (q (q (ReplayFast.packedGroup 6 0x12649cd8f8d1096193c66086b7021e02c442a8641253e0ad40e8838690ab246416a8d3a909b198c296864f149e12f46608a0e909713043278f848d6f21ac25e885a8d633e1433889ec8d3719dc504466b934219c44cf450f839a212a286c059099a103495e4001825a00020e6c855039a21b211acfab12110736185884c81ab0bf417c80d5220607343318ca3018a02744c4815f19f1073633193b281ab145417c82fd01aa33f466182f519c603240e68d43015e02c48de41cd8cc614bc0ad849902ba14b40648475039a043c2868d850cd636920e6c2351b0a34d40e6809b13c2045418386b0846b02bc058891e839b369469a866d099a36a46cc85af1f4e0f4c6b68427070e08d42b2857d039a35aa06accfd0a36330c23a82fd05f20bd433189230a2a338c296852f02de056c0ae80af19f2032434d8d431b0a34d46d28d050606043c06a86b70a1d342622190c09a0b19f43278a0699ff0e3c02849238a2a33f466182f905ea198c671852f02de056c0ae939b1f1a24e44b189231f8a043c4ad8e230f9232f267ec2fd0c9e481a67cc4431efe4302165c2cb1241338e33191ec99af4fcc05880af12b1330e3318511197d330621690e4997f193c8f44cbda686248a65dc30305b92156182830310a932e68e286770d06280265bcd5d269e36fa423cb3709762bd241dccb7108e0b2c41d4cb785920b14435487383be0ad21f3c85b02ea21ca1a9c35307cd14467b3851123d932d644084e8996732941c64cb1887a142c2424caf95fe2cba024c237009132b630e92628e5b181439641bb85f206ea655c4f9259132a62e38e028a8b18f42a2473f82861cfa653c5bf209932962de8d589947110c9e64c8989e611ca63fcfab263d31b617b8f2298bf16f49974c55810a4332629c0e71e7d313630f9336988f14fc93f454784ba151a546c325065e11c2542ca851522141c5464c33877610c2610c03f1f99304606280c9008242ea606c3bf1ff9302e11785d897f313d429a4bd1807e007406290d703820d349ca4bc1810a45aa417c60d2319101e203882f07420e641c98c80880f101c5e083ad074a32225e0cf2f076631fa203c4071e612ee6279852c8e5b182c309872c96af13d42e5842706a20fea5a4ce0d1c5e040c6224b3d8b92417a590c4fd09d205048c142bf857e0c0c5584afd8b960d6c9b391550c22150482c908523f12b7e19f8fba959b0f2c7c883c8958f0bf47f64ab184a2440254cc5cf21012a5e25a92de92cb25948604a7f80ea001a53ed159224129ee30e90c294f313d49174a7786c63cf2539c5370b1a15ca511c341087202c488b4407880e3d1a510c28101912826597810f116528169b29368940718f424e49ff946e02d443649fb8a7a270c4f7c35122a927962608ad69347177c2d9498594f24a8453d84b3159925f627c846a92cb14b467f852e92af034c14c495181a61cf2290d2350a411a1e0c086868d8f043c0b883031fa61b1c16e4651a53a0a0a232c6190c1a11948b08650929714dc35249418b8244ea49dc5bf0ac524de128879486ff06743b786fb06fe154a144c2890c224e9a48acf57207923fe5398a7f067a2ac2477c61304be097488c915490bb02bc059885c9197093c8b848c786a24f1a45dc58b1d6d22d687e911d01b6437a440d3d9024921d60098017018d211600b801b252a42241b448419282203e49d834112791f1e13f90d68f37211405880af12ad1e0686780de8ecf0c0c1858a1a8e87028c8ef47418c2a111c2248c468e7f00e4038473d815e0aec08492af22091cb682e83888e53114c22881ac8e33187c99686168dd726044c946dd922a1baa2cdcaff167507160e2859b0dba16642c98b3c8dbb166c36e8b428dd7474c4b241178a26045a36ec54d0b362d2236cc01b0401084e10985528d6b13e495b46b38b8e3db226ac5bd09aa010c82641b18b9206c492d46ad8886111c9b546ab8b7a35648348fa722811aa69bc92672106446494646a586821542325c35d2329167e2ee90428b3b0bf40a8457783a20ab2292c2f9035e414a28ec019002a0312286c50d110202bc4a8450d816202cc4204425a332109426084c71599127e2608576847308e46848cf9040a3412212d199160e466425d8ad488432bf42838b2081e74bfc07984211a5e03f4619442181e2039c6104407905e0ea46454081a7820202106c20d0dd609aa1f8c61f26ed0f461a78d4086f7182c3068fb086f30bec83f430f8b8607f42dc428987aa413a0ddc1bb01860a22120c5cf221d03ce8ab80f3020e3e8a11cc2391d86082474342398416081c741423382c64d620e5c5eb0491071654b87c715322a92082c3ed00e9025e1f890f6811b09549d0407f8b8608aa024c2930389002689c840d0db1001e04b8c0b000e0e3c0828cbb00aa00dc65a83a71981001e65e81051976001c2048cbf02d2328c0af80ed194d001e0038ca7047232cc0b38ca301da32f2003c10519760124004830f1956001c0ac815d181632946598059046e1a92024c08d01220902004c565039632dc0828cbb061e32ac04b8c0b0012329c1bd83bd198232d465e856d0a4a330c1bc81cb196e041465d830f195601241e8872b08ea08cc03f87210e7a1cfc21083db1f4e132c28b850d197d08ce187823319550f460828cbb19720f7419184210e821aa41e8437b8396) (q (ReplayFast.packedGroup 6 0x27b2826c0c90ce219f48268843908628da832d2a92531409e2e286a90c7e4a6c0e881e1204d418e17d9310a09b001c7f7c67d24ca473a53ecf9f23d629f42e293671fde14ec9b5904b888627c2813c0d7056129f68f58f9f1fde18fc890853b03a229f41a5927b1fa614ec2e2842b0652409c1c184a09c5b0e341e24ab58c3614f499344b98972129c55a412b9a4638b40958e709ef305847bc503f8c824dc2816c1711ca9409e2e29155207e157280bc43106d940466378d7b01ea3942801c35b217a49d27f7c6710cfa3fba7fac53f12113fbe534859314352c7e2cc8b1e9fd719f42c58fea9fdb12d42608ace9f3f3e7c70bc67d1c2d2b4626084b515a13e7e33e858b1f3e3fae3388a689fd310a42e384f90de60d3c83c8fe18e561d74202411581320452408c24710213f7e2758664963f19c454e859316812c0e5818b1e9fbb11142768fd5996a027c2744fd38b7a17742f741a9837606a256ed2cb15b93f4633085f09f9b00e41154fcb9f8a40b27c1c0c31f053f169e5846c9f8745e40af8bf89f7b328c1b38d089f77010c9494d53848e354a4f2c4b513c93ec627b817721313e8e2168bb902be37627cfd0e31f33074431f88509f2719f45324f8b8cc20bb27c2c72b07893e0e05d801c9eff19e480b496f92de0b1c5314f79813a34fa7b6c2f523353d7e32f846a998333042364f3f93b24b4a763c5c7204d259622184f312c91aae31e86aa97f310ac5fc4d3d9a7a1932543ca850a0a142c54349d98ce219f450d487189ea3b1a3b3d0e725ad1d2e438886e8cdf19bc4c6866f0ece2762337c74b060619bc4d6473d82e21cf2797c24d11753b8630e84fb1dc11d6e3ad84d692a305cc2578950982341bc6084155a0220552796cc9d01de37d20d4c1a91ed530c66188e489e47071478346ad8c221ab2438c877094e21c278dc17112a1378e30f8de29e2f13dc770c2f721713b2687f82c522f93b1e2e783f08c0310e431885370c013b1630f82fb21713b0e92792e09d6f495433e867b14211176087845d211e0b720a3c03d028d20860ce88209d5f2a049678a9a9d5b34ac9c8801c9d3f0bdc8514e879eae185a67cc4ef20612a260d292c50a9234b23d5ccf915111cfe2e38f8682871cfc0a180c50f56032205bc0bd016d3a0e61e81011b7d39e607780eb18a106f60de822a86f303041bc861508d92abe0748aae8d4b130405886a49cc718548d24e4189960f6271bc073029938c60db91a6801b103c0064e239e5a3ab42b78f1a9c1b03044aa4ddd82a243d40a64d439a863772702c3372175380e2e7822a9c0302cc8db4dfb8b920fc26f7c4831bed376e6a18dda9bcf14dc2c485509bc70bcc3594dd989e64262174c1ff05dd064630b82e9032136ee2ef85b492ab13ec23949498c3a02842338c20912b2254447850b114521064208955067625226d8d3d5206935b603080069ad700dc02a4d65872a4fea6accf3b1e9a0e447b04d559e963d7c1cd8f6481274bf452184a514690246049809099b7015c02e8cda89bb137419940918122391244bc8b3112e142c4484d538b923f6a6a8cf6b08e1353621691e89a970c2c4f44d49a53e4db26a3c47f08fa3b826a1cd43090611f478a4d439e2e11fc7934d419b7e377c18c8dd2998f331c6d880851989331e0478083198d34ee69d8de3081a379a69dc40f081637ba698c5c90be134b630b8d2b88a6114400e418d8ce20632560c67716352abe73c8e670ae238f2538d09b0a690fe61fc907290b34c0c64f450f94e22abc19f8ac08487022c1219070839b143c0e6885896072c0c5994d298a0a140c5454d058c3a3e2a67ec0071ada081c6b94b3b969a2d3c2c48b4692172be425d8b3a853f4ca414f4907920e242c2c4890499f311d472c84af1525338e0ce88ba998713d42158a72998318542238449258a0de2352c34124161a92544ce59151213145834c1b88f611f46ec4a7388023f741fd49f58ef214dc7f047798b1a14dc674472fa4ea184484943b98b1a0dcc31886610eda1dd43bc872f14e6489c1dc40d58c9e03548f4497ba36e3f2c65d47a78f4e403a3b4c7691fde1b6a3a5c66f13e91a6e388833f0e950b7e994801d0a961f2206ac2fd05f2035432782df0cfa02ac88191e30cee2be405a88b285bf25ec06a82df060609443278cc305fa0be460d92e7057209b437c870f0d360b7260dc67d01a925ee06a897b0c9e19dc33e89d693e314544f8497b92f6198c28a852f0c82056c0ae939b03a20ad24bdc0dd109a190428a897b0931282661180f11a6126260768c1a92f7198c296849b085a4c8a426c64f21c9212e421888b015e256a16fc64f05bd1ac6309861101b602a216fc2f5238e0352165c2c50595035616f884b0cba0be417e80d50c9e440c651898912310b7e17a80d5109a212c4bd865d0cc60be417e8cc30c9e440c0558d0919461984101826d0df21c3c35882df10d6282452742df84da1c0436586f90e1e19c44368a511fa6043c0b782df0a6a07cc0df85b892f7092c126824f0f9225ea504ca6f021e403493c8989a64e0312491c1f320d1247e17e92069097212c06a4909870e3dca425d10319460bf417c8fa50c16110c425484d85f2193c54f484b8a2a126a06ac64f01a91ade0ad852e81ab39f406a85150cc614bc2968cc305fa0be432e8203109a0324671815b02ba) (ReplayFast.packedGroup 6 0x398c54a8e830cae3cfc7318a9504f2056c0af8aa1070a1fc2550c61f154109e6872827901012a869cd8f8d09324b74550838684f3398c43a8f8904f239e2328c65121c9398e8b28ff51cc60a127fad16509e6187c05d910f08d63fd48bd815f217242b28bdd16509e602ec887846b1fea187c85c84330a69443e30a910e9feb0d247fa5169a17243927eed26d1fb90e0e3078382a2cb195c8f450cd834216341a9504fa0d2150c65285dd2699406e00c8549018e0a141ff860f18be0cb48665015803213b465ac3d719693e4e0b0816705d939e6100906918b92d067c9858f0b2a2d02739d0151651375e1008dba9b132cbc4eb8d8915f1041e08181071ca5288e58e8acb168e2be451188b29b1322cc22e8a0687a70f4c82745a98b520bba657ce7918e6394c0748dd6884310845958503162d2bfe2108b348b372bfc2cd8caf0a062c72075cdf51e0e03ac7394ae9a1d60154019828a95872b0c5744ae180322b8269bcd09064a3ef265bc15b093932b643b8a751502421c4724c95899a3252642ccb701ea03a469b4c818f16406c1d4cc8507520edc1d583b119011fc68b287f122f645a2000ceeb1c5e3b547948da7000234921f1c3dd07c6362264cc543195932161d48c85075a0e9464c4c85990a0ecc79c48e391c612fc4784cc180320da264bc46b0cbe1582080cc9d020234a40ad8e729907466c66083628753320c64b83a70752327264bcc97075e3d8220ecaa514ea1074549519b89f613f41b15199a69e30f28c6c1610555332623e8cc8a08b2adc565850b157540160af8bb8960f401448649a9935226b23d5cb070f5539663d58a850a323d92564d32d15912c1e72c8b069f3f13e42014c9187163d3262ec1d303d9315e6488c570ad6317279dcf570b69320e79d8f37076a320a796c0411f3d3a0e02083689a1f34fc6874c918ada324273cce791d0534a67968f06952b006400a80c6950f411414549a98ce626a2542ca87150a34a454a5183804600840034731887a1cc28b4c7f122d145f625988f6a2c3111c2354b07898a12cc5834ff59fea4b72564cf830509106620c8ac88e630dcc3984f8985060a1401f8f889f5f0cfc8ed8fae9fcf45841454aad885629c2163c2c713252aae06a93d08e7f2fe47f3873e895b2ab42568aaaa17b026434343fda17a0ff28b8c645250545ae6a990e4a27f05cc46b510782e221a26fdc4eb1bf543663388a26a04f409c244483d816202cc41e50638b8a3e02813d2f108bd1e4e6fa93a50f26056c7fccda7193a03d47394e3782c24e940ad8e3694a7187c831489f89e637ea434c86902ea227a432c86502e247d4529432f87120cbc2354ff58c2a44fa57ecafd1ff13a7e29d8ff48a2313ac2884cb18c5a32c215dc2bb220d1cfe215873e99b713c474f437989f60de2655c53f204d2c8602c8cda962b111c655404b8b8a49ca002c04b00091d161298744838f05f40e34ad18cc22c82001c3a300052116009884486ef023c1bb49d195a22c5244dd0d913a114e633e867914be0dfc96d4339867214e42a8486590ca05d444d5161808241128aec4c10992282a8acc5c914f5455e159915180820daa589cb1321810b0e4ec86450cfa19c473e8e172126289c25e862905863b0a8a7c4f514e1450e26489d89edf0b0c7b74bc180ae2f028a0d1411516129c5415141896212f456b4cc1818233021c1c383219944fe12b8f830c964cb289cc5350849445e1858ab0a21f111c96e4b1386ae0d147c192e2952f056c54b4937926e1e7a08dc11b1ecd2c361108072952f0b0c54b4ad381be4e9422491a4914f2c342c58b12914b229c2c788a4915712d42608ad2914f22ac2c588a6939f17344e4858b139d3e4e7c9858b1689439e22390c09a63091c69850e18b16068286fc5c924052c0e30f933495f72bec58150dda2ce47a27f0d21b23d134e66a991e899b30bf403481b08847354c8f541a18342108a582c1e3079504be3cc856f1a7204bc66c8dfc95bb487c56e442188421414582449f893e162c2c346f38cbe29c21a7c5c70852410427c834f1fc21bca3aec72b0eb9436686c82bd058224ca86cc99b058e245a0f7c1f1233a07ba868c357068a4cb2867c44325e502f64d08a45156227b205bc0bd036a069405b444d889a4bca866c61525e502f617d905b051602f499640b785f602dc9968284a18705ac0b38498a17b005403750a38c8a426e7d191e8a13313cc53850938cfa19c44d0508780c2421a801c5cb20053fe62e2842b06b63b1c7c38ff9253135b605a84628a1f0cec2874d0580ea35b20d6c4fb01824d441bc846d089206b22e7c5cf1a0929f629d8a7ca11f0e7c63b50898a2a2592843c0b1000d41d635991e8845334ac0909074844b0bd42e48067044a08a43049167241d269e33a89a6a0ff048c7b34ac386762b0a839c67714bd25ae8f8896aa0cb0064896504d8cfa27a2813c34b27cd3e7e05080c69ebf00ec01f81569d9714ec8a1832524f51236765848d1d812b86227903e94fb0d6c9f3455f86aa43042af84470892158a324c1b720a5173633c864921c1131e26084c715c1158e0dc81a7003906f62e681bc8abf157c2b186111ebd19268f58a7d1aa63e7c7188f9f0b8a47ac53e8fdb085a1aa400c88ef204e2ad41c6906506a243dc916861b0c9241349aa867d0ce228dc49c8a45228a))) (q (q (ReplayFast.packedGroup 6 0x9f40878e8b07aa29ca087c6c7021e02c416e8e7d0e22440c3848ab116390dbe27b8ec485b719dc05e42518cfa02f64bf80711156014c16980bd14c2267c4f5825106de12446fd889f1aa607cc5278a351e7e0b6c25f869a86df25fc45585bd14a602f402982d310d6298403889eb133e22ac4bf82b70b7a2b14533853706de3a2c22e87110e122ac42888a4288bb13ac4f58a6f133e29849e482dd03e604347b382891486289455887070ede1de49ef8f3e86df0944537862f056e043c16e87110e121e14558843b148639f453d827d220502f64bf80711156014c16982b70b7a294c3388a6313da268443680bd1bf6227c6a98a51146e457422e40bd934218a443689ed158a29a42c5836f0e220b74086810f1d163d9c52280bd096a34f21b7c58b134218a43d087710e1219348a980bd09820cdc0e1cd091cf906be4c086e1038502365508a2302ea2282038c05305a60dbc03888ab0c3e4372038c36f035e023417988ab0b92091c115803912fe378c038436f86de014c17988ab05a6187c2de92ee86df38c402982d3115616f4179836f082329ec8f4436f915616f402982d306de104404681e113051046455836f0b7a014c54a897f1bc63f6c21681e722a20f2a1b7c05305a62c5412a88ab0ba2104430f897f1bc60d8c5af808d032a07949128b1f195a494c3f8836f070e41743108b3b0b1a277a5afc8ab05e6187c4bf85bd1fbe378c02982d3082209547c980ab152a39fc1c38b1916be494c73e8e8b16764b3c7e4874d0ee6454c2c692d296bf22ac4bf84111bc62c7e4ec8b1f05852c6624c92f6962b014c16988ab162a16f47f04b159c62014c4558b1508220bcc16985bd12fe378c53d85f106c607840468a95070e1fc479f4b1583ca3ff40464a23954221aa379c42d0de51b4627990c11f8a1b424bfc05305a647a2208c8ab00a60b4c2de85dd1fc222ac2a185dd194a16f4029841125f122ae02982d321c921ee4f6825113411b4e369810301da30d2369cc4901e236d2175cb5f05d5195611184b5082911964558b18870722cc4868a6f02e2288a159c0e91bbd09de6429199185509d60e58383078903fe2c6915280a725fc02982b30cae19544bf827708ca09d407f805305f20bec33091e908562c54369803710f63e3a58ac97f04ee119413a91e90856014c17982f90caa03fc3308bf9028e3e3c1938369002606d473c46558cae03fc4bf827704ea0d7458a865500a60be417d86610c3e47a4881842b0c861d0499686170bde16ac6614465836e4d24309828684eb25fc13a865708c909d607f86551ad609d41b19295036e317213ac65701fe014c330897f0caa36046b58ffb18ba187c9da8275052209dc8f491030c8536060db93631e2103fe32b897f01fe1196753805287071cac1c6801b0662317a07fc97f20c6195c23282770caa25fc02982f3062a3cfc8f48f3101fe10ac65490b7070503fe79f8f31062a361c2878eef1b0203fc7874d87862a3ca46c380ff1de92c4e85b83870b27006c375450f84b22c4c2c9850e9e6343342438353067e3c92232c27700a6198c239427780a625fc13b82b38cae3a9a13bc65700a60bec23286610caa0a040208f111e1a014c330897f0caa0a0423280411e2247a413b866305662ab47fd42b38176010430f90890c860acc00e4f258342088c1a99153251213247b790929e23499c02a8c5c9e1b2a54741446580a625fc331916527be3ff4029828105f6119443a865518b9359633a867714a91196029828112fe195433180c322ca4f7c2328d091e7e015462e801b07121fc232ac97f00a6198c6b293df0ca93a9e3318e63a7be47a26b2c05312fe0bcc17c904e9ab33ddc5384aff942e19cc3408a1a88cb198423290c088e31d04238422987aa08a2561c367276a1c742a489a280a7187c029916509ee42e44bf4a0180e60552228c11d09e211441eb84e891ff23fc56149df8a6e15cc86385528ca315b42b58ea6870719441c18f0b074e3c4a328cf190ca23c9205bc32d016d1b6605b854907a71b641e949819402296c18189c48dd7152462f4415882a1bac185898113bd10862108afe95d32ba468a4b418b1a494a59dca670cee2d32589c5930b322b9a582c67125a1106e582927108363ce41cc8f34960b35646b28f3707363cc220dc3a507263d2212cc25908362baa577ce1724a52ba6903867711be01845124ac58b7a413c543c5dd2435284e339907293bb2bbc57a497f8cae4392243c48713ba0c14183897e883b19dc509441b86760cfc5624259867a0cfc559425788361072029c25922ca195c8b590e522ca095c12c8053036e096412b916521ca014c543842d1fa6053c0f18acc950f096412b916521ca014c0da81a5085a187c80d814f0d660dac5824053885a3f9c0298a86954f2d0459d46558caa47a2550c17302e2296212bc25904ae06940da9165135f3dac589428386a6438411142578506095c30a825916260a0c30792bb23d1096657482588ca30e44788438387360e54786428b8d0219dc5534279957226bc1838a1e84b3195c12c825507fe3e4c7cb81b504f2031c04f82ed050b05740404279a2ca187c279916884b309640d793810ca1096613c828b050a06d499681a51cc60e0c079828504b2406c06f438381e6096406f8249070607ba13cce6304f206dc7f3893a84f3) (ReplayFast.packedGroup 6 0x375a238c10f00a614947188fcf212a198433181a5036a11c441a8ac28db31924330861f18fe3e021b5d14b18710d2646f886b144a421c51a42ef95d612ec598406f80de149403842df803a1d0c04e849a85b719149a490e4855310cc538406f9c6201ba153ccef182a03a4665406f821e438c0378f9900a509d63a083488473412c8f441e98ce219f416d40eb9a560dba06bc6d9036a069406b82811142031a06bc61f036a094c0d28d490c2202dc589911d02d23dca037c06f0c8a438c7e191e8816f10a40da81a504a63f3c9d481d507a6035c41788af055501be0388253021e03ac03782f306264634176406f80de06940da80b700e2043c87185bd03d220d411c828114f647aa0f4d0e3214602de087807100de03ac07d85cd04a6191405b82f303d24bdc13a8f8921d634a213ac645021e01c403780eb01f602dc87185bd160507a6087807100de03ac07d80b707fe438c2de8645130606060d285bd03c606048a8902f271a15242d985eb159906060f185bd078e0f2c896872b066204060e585b281f706d40d282530c3e19046a482b10a92036c96240b7a1c601bc0d281b505be03ac03885cd021e191407d810103d206942de85e11fb602dc21293cf21da0602080c1e30dd6078c1e3836b225903ee871806f034a06d416f80eb00e2173408786452196489407d81e90b7a17847ed84250402060207dc1e302024bdc6d38c9d01f63c1a080d0ef03c616f413a90651e7503ae03781b5034a438c2de80710b9a094c087861f03b203ac9ce8f6b02020bcc53d8ac902f2152430b82a9195d040603780eb00e2043c2e6810121c508e67e786631aa104067b881d903aa06d40d282a70202198c1408d5106ce4ed411c41018b7a3f3c53d8100854f3dac2de8fdb069204069ce81791ed6187c05d8915054e32ba075c06f03b2075403881b5034a438c2de85cd04a6043c322861f0f420bcc1ff81011a923d5c04f82ef0b5a03aa080c6eb1fb6109408047a180de075403881b5034a438c129861f0f42352430888ab2752227c58984a1086122ae30f806f036a01c412981a50f4235240878f5711433f3c30f82531a921524169489f80de075487185bd0c8a260a3a2cfcf04a60b4c3a247a1a1c601bc0d281b505be07643c283c70f411bae97b810182023c1a05bd12d078e1bac05b8a9490cf378c8f4483586ce4ed438e86ea8f470c4c43347a18fe227623c2c38d06d71cac37541819d72349476a8eeb010a060410387a285bf40bc1b58239a71a1baa075c1d50be101be871807104a6043c30f909520a6416c11c80eb0c821dc406180bb00de0b7a3b8c25320b63e5c82990950c3e21d410087850ee221d432086630f4216ac6a48f2d00724b0a3c2c5bd0b6a41842148b1301ba3dca075c23900e2094c087905b1f2e425487180eb018602ec7f483d30d4b073c9ae40eb847201c4829866304a6043c82d8f97212a438c2e6864510ea080435286c70c16434c3b881ed1fae468c96182ab1ab2057421280ea8d4b198c35287850b561dc43d0c6630b7a3f5c20047858c8a129c83046a590ea080486986a50ee310a47fe84908d4b1a9478687a903ba2b32352cfd7258508e6038810f212a094c11c86a5018602ec7ab87c88d4b01c411c864120a6094c087905b1f2e42548718875152a080436386a50dc216dc3088875040200a601480dd214100a60b58029223916de2de83d90b6d1b8662693d518bd1b1e12982ac8d4b198c22586450d370dbc85081611ece47a232ad09520a6198c129905b1f2e111480a8f83039e1a6a11cc071021e425411c80c304a6414c33190e30c8a195400d81cf055a18342358e6306cd1a6e1b782ab02d219e60b093868cab01c40879095047202ec0618f5720a6438c3318f971ed6117600e91f318bd08e603890530cc6094c087905b1f2e425487185bd10ea2a541009151047200cc0f6845d092216d42db83d90c4318441b7935f02c205a4272445d871a12d420389d88473043c03890951f2e094c82d887504022a5403b905321c616f42e680c7013a188422e83d918be16dc9af81cb02ba08e447680ea88bb198c22e462180e2043c84a825320b6031c829866320de144c8f544b5878a07740a744a7885647a21e9cf5707a60072248c1cb03e1117653891ea86df058c0b584e486934e4c7e742dd948a129c51b42db898228da169c0110146036c81f88b502d64282161c1a51a5632d496240bd82ea02f2037c661069244d40378f9e850719e4826427d9392163c4e34251807a2802087c2cd00e102f60b8883480e338c408780bd00e222ac4bf805305a6088c1a9889f1aa621c479f85990585043e05e807100a60b4c111867d00a601c405e82d304460d4c455897f0b7a294c5628283034219c429b81cd021e289c3528e7d09e64f7c79f833d1e49043e4d0807113da21ec05e8353115625fc02982d304462b140d0853705064a242de8a53056e187c359827d021e29441ea8cc2821f088c0878e7d2206195420a864d087a24da087c4c10876456a05ec97f00e222ac02982d3017a09440878dfb113e354c1b786771b124bec57c410f84a202f4455897f05b60dbc02982d3116624344eb8071140e22ac15b861f0b7a0b745658061021e3a2c7ef827d14fe02c48548e7c821f1b1c055810e85bb16f445989d7056e187c21584f50d66)) (q (ReplayFast.packedGroup 6 0xb1e49c88e1146e210c1a09172858347ac16990e2857b0b0415e82c6858324ac160891285a71914014928305a616647f581b713b10b4e1ff82d2880f19c492043ff902219c41ff81b70a8632942ee92f907ae01d40ed8fef1a190ffe338881100520d3a1b8ca6919c623821a7c6450cfa424c8f18a69069e2382169c67124820b4c1238d5313b20dc41ebc5bd22190dc601491e525120ffc33e824f14d21de44fa8777086e1c0c80780ab234a27fa169c5bd00520bfc53d83d707fe0b4c33e837087ff19148e389ec87af00a48f2427d8b9a09f21c1c19d00c233d2108c46d1f8a0844235437b81663b220dec2f903790dbe1bd8fbe828700e40a14093871e024a1acc4ed182242a215ac1db05690d3e0ce8f2e85a7093c46588bb05a60d040db8af286930f6418742dba2121c92169c341067a2a0a167c3410aad0b36424806112990b0e29e82da856314f42df80630b710ab632289aa84eb19148f18e7d04ea473a143ce9f2691055627d80bf02a90a168818ca30886147481f80c485030d641a38c6c84eb02d42fb91d70c99095620a866f06e60682129c1ff05ca02a400e4251897a116a114c4eb09c907b6559806111e106de2de8a86836b17147ed40c38c6a030a0d2c03b1619043e19b93e4816f02dc55e40d7a4022baa061c7591f6d02ee0308ab6816f128c55b407195c60d0455e406f84a20552014c10f005201c4129863f0aed00a6038912b21ca00a4433802900de43948f485c714a501be038806f0176439416685250052035c3b8406fa1ca00a430f806f016e0a0483a40b7817643948d3807120a6198c0378525005247a49ef8f0d0e7d01be05d802921ca01c4166852500de42540d281b5016e0f4c7e1822902f24bdc28c859b1b4a3c1407b8e70817701c429290e500520d3c16682750176030c1e981a50d49060633b8373148503ee9a98aa881cb35ac0f540538eaa1222014c10f005201dc029402980520bec087861f09ee42e4063805280ef44ac8f44029821e00a403b87a300a5031e85f90e480ef00a4087805304aa01dc7cb81a5036a187c6a48f5701b60c4c8504077821e031c03b80fb09fe197c072802904aa043c1ff8f9726f606dc87281811fb503ee072810f00523e5c0d281b505590396014810f1f2e09549bd9225036e01bc072807709e647a2072c2a906c64bdc574838280ef187c01482f322d100a608780530052031c03b80e501f6198c2768875152a1d1207dc10f00a600a4063807704a6112c34d40c7a256014a03bc02900ee13ac8f4407781f6187c143861f01f6043c02982530a4a38c401480c703da455c03b90530d8e19847b882b10c2216e439582848563094c30f86210c2d07b607d861f03da0a1e140916883db03ec0878029018e014c2928e310c1a3f541eb91510e56182c03b90530cc20a1c14282ab234607b2142c2850dd50a1e306836e81f7043c0299095036e00a407d806f0a4a0d2207dc44508b901de0878053225601da075c677112501de08780530a4a00a403b844b21ca47a458984a081cb014c7e78663212a06d40d2864104a6187c54480db01d64282063c0bb0186031a03bc06f021e014c29280e525ee03ec1b182a907060a1c03b8ae8850f039408780530a4a01bc07d838305520d8c97b9095244a2ba207dc0e5021e014c12981b70c920a1c330937d0ac2182c36c40e5805209d47188fdc818f13b402982c30ca900a608780532256043c02980e50562031c43a8a9500520a043a24029821e014c29280c70c820ac407282cf1ee22a5443a861f04a603ec8ab802920a6439437085b705a612448d183bf1ee50b4e4d293a881f70394014810f00a6031c12981b70c9219842ae92670d5214fc16940e5821e014c84a81b5034a031c129861f01f635240ec8f5701b61ac40ac80e4859f1b1c0294029818e043c87c810f00a61494063864105620b3c8728a9510ea094c36382010b6e21d454a82010e82184401442cf821e031c87c810f00a6149484a9225018e0ac4167836300de439407d8b13195a07643f842cf821e014c0638641056206dc12986d9050d0ac6063810f0ca6043c0298239018d0ab64d791e88553096475740c7821e014c89590e5021e014c15685251c62031c2088875152a45443a0860b0d8e1e14142cd4d0969031e08780532256043c02985251c620ab406390e508222c4c03780530a4a0a040d2836304a62a547c48383050a07643f88b04850b0ac43058740818f043c029852508220ab4718806f20a6031c009801500660804167838706c60aa42db8491080e4b4a063c10f00a60b3c08782ad082211c4029852510ea2a54063809d0e824d7c02a82848e830f6462f4471821e014c82982a98cc60aa433f441180de043c0298525212a44ac1568e31069348941a4867707050ab6087805304a6187c20882750176030c7ab82ad0c76426c08780530c3e094c13a80c301763d5c156863b21c909d6087827500a511768d291e88823043c02982530c3e11c405d80c31eae1d042de912b055a11741408410855b0ab430b81cf1ed51176087805320a6198c2928e310e8211c406180bb1eae183422e8ffb08d51d0623880c3021e014c05d8f571c62094c037861f0e8206941c58f6b0c2e18ec0e287430b36146421787ab1aaa39623a1c4f305511d06029852520a619849ae86eb839e) (ReplayFast.packedGroup 6 0x464337803500861a949cf86a5023219bc01f803b21da005466d8035008647a432783d9194a44b208cc61b0b8a04649aa90ec82331a9430d854d071e049c0c28ca70a7a0d1c88c80950dc2206c1dd83c121da0b5c140811902ce057418990c3046605ac050913d07b21abc2f582e68d5f17841eb8643233a191437586c30b461e0c3c386bf022230b46fe8e07199e37fc705840d0d5d1b0e59093d316920444361871b1ba6372469d8cc723011c6e07680f118a11bae37585a326791bae3c186bf022230b470446e18b8a17d40f091648db3031c48c46a58d4a13dc87682f7222219bc0bb8f5e8d4b1a948f446d3870e1fc2358c0c711351a9635290ed0b8a186496093550d611b1e4e282b914b51ac632b81e1202d1a96337803f007643b417b86a502ee41b2352c6a50c324b0421846a5829e1a6e0f086568cdf061401481c08cab0674824443581aa08ac2f684348ca745049764003811608bc001462195f639ca2e7cee90b97351c6e8847b1b9905b638d816d0b96314c07c8c2e8b9705b44c48c1e8b6f1b4c72b45a99836350a2afc66f01cf4c8450480fd01ce30d2237c0111981101e8d7846e87cf355c62580e31b710ab61f3817302e22842063c029018d07d62828406822f14740fa40c7818e4e2c2af8117225619c4156455f818e4e2c89581170983298433b82ad92de2d1a063c2ad018d109e213914e818f130431083b9018d130631080c70b8a01dc260912b056e157c7ed842d0b5205dc894816b02d24d822d4c5cb0589157e31080c7098201dc89589c31f860b1635182c51076032466b8d048983188403b82b70abe42fc06385a90b8a13042e7855f15fa4a042db8373058a4a0425986a3138620ec03a80611a2d031e15b80c68c43045c89592528b9747642138b570b960d443ae8f8687731714933861b0a7a0ee431046498b8a499c1af8cab003918862e29267234e2ad499c938d194d16a631f85a92241012e29e804a8b530744765459f99ae032467e45778ce225ba260c72d25ca156a208c4530ac50ee612d83b887ff05c444743b98ab615740218d4885971c7420042afa47e454a144c6771611099e28e8a8c84270cfc4a34117822e18ec8dc4117a3d212d408b821321ca190415b8f9904ce10b428a80dd0a664e6c0ae82ae84cf00a42db859f2502163419f91e322a61dd425f9020842700a496384b507fe16dc29b90e50b9e045c2cf91e9042616a428582671aa60b148f18677033a4c0487f80b30e9a1ebc3b983cd0aaa0cdc1a08ca90d45099e318928125ee0dcc56f4213805212d42e783ff0b6e18c429b90e5022e167c21c91e923c643fc3a687470ee61cec13384c10aaa10b419b83411f661a8a08bd1e92096045c25a91e90aee439401484f30c3a49dc2e785bd21724d547d1883b082200a42db92810b1a0b1429b86a3077201848f1823d0425045e8f484b507fe00a42e785b70c620b2c08b85a9087a43947d192810512104435142898c4227d208bc0290b6e13cc30e844521ca16f485c811707720a2435141178052091c08b82fe877300a47ed92810ef20cf425983b88c43093c8f1428988560f541448ad105fd0b1646f82c5116d0b2e16589ea8b9f25741628a428b6f299c16289728b5325841628a4e8b3f28d416289588aef0adc8d981d102ce357a292c9750b1225ca27ec2471d8d130659d84ff09fa130458244ffa7c6290a27ecaa9163a2d34260c58d1f5d12e6473819d1289117e3a7845e880740d480f8402883315244844213833a084a12bc257166e106455240fb81f62d32256c4b9095912d601482ac82ab188c904406980d205521a7c33f067a2872120d0e30c8a129c1a790e304ea091c88d85c1048216bc2f7434fa1c60d3c21591ea869f438c014834e89433e144df406b89fa01ac8d54471838206147ce445d89e244f4756445b89822b92228c45d18d90476854811d08a2353c05f92870b5109d613a86710c8a00a45024275805209d2161cf190ae23aaa13ac64521ca09d42c58599058619c433e89d90b3e29a213ad0e30c8a47a422d82c30b82191427a828905d611c494482750b9e03547d189d90922174474586710cfa29a443d8a450a6e1cc2248c42b23f909d622d86710cfa09d2238c42b0b8217748fe42eb85ea07f493b860905d5112e4b1867712590a2621584f50b820f542258fb3080200f410e82890242245222dc64508b647a222ec1ff2521116e161842b069f19c47e9834e889713bc1ea8cf90c0e4f6a208c4f91559101e283888c858700a41614251867e0942161c67d22e219c44128283032a191484991e921ca093445d8a6907ae06dc65285dd0a86075497c428385860a0c70b43ff8c7e074442890e4850719c414183718c8a00a496342c786821182141c40700520a0a160d261026d0a0e16082830b9a191433882c70c3a479433e90e523d2473c279927711c23fbc1b891730e4a4acc055877503e61cdc8d2921d0c220f3481e43718c8a0cf416989d8858f0b042e686710cfa09d416342838cfa0a0a169d09b21c90a0e14185c305a619c432290e523d229ec6a9824701aa42344ec9307148a29a419e83b90ef10b4e16082830b9a19c413ac645146e43948f482751aa612f44ec42838ce20bfc16982830c8a24e4127837121ca2b148f442838cf60a0c4f185bd14f50b4e16085cd0ce2))))) (q (q (q (ReplayFast.packedGroup 6 0x70224cc8830931131e8ce81d7018e342a159cc7d0566396a20dd1c314590f8e294843086ef1bb41bb86f087bf0bf498b43cb864e46247d343c9899606fa065c09d0066032a1e1d35b0a31028e06480c5014611aa19dc4c7108d032e01480ca862f2e1433242c9833a154c8849008858f20f443780af12790aa606480f2847b25248d34229818e09c20e4c22304820d4a09cc23d045245e429684f702720a0c32f81c90bea0aa429684f71772457c06481e11af50aa609c8bb903d107b611e82290a6645e429684f702720a0c907865f039207b432284eb1772146c11a804300c60d9419282a902b62c62154c0071b4a36746148d99136a460c1ef423d8a5a197c0e484f722f204e414181ed177208f40218c80847b45e4296865f09ee04e414181ed075108a65dc852d039204e457b931b09ee02d480c4139847a04e4296865f247507b60f185f4827308f40ca81c90a5a13ac27b8bb922f204e42a682a923c607b443e8abb156610ec05a84610ea21c0c351827083db478c5dc9179039204e42a682a9047a065429684f7078607b411482c70bf648342aa4229950208a43bb870304e209bc063824d136d08a63bc85dd15e107b63a687510ee61c0c85a4139a3c62ee411e8195039214b427584f722f20c5c0f681391cfa02d443e833b10ed04e611e81950a5a13dc5dc91790a6605bc09c91790a5a072411e819509ee14cc0b7822914ea21dc16482710e021b2c87d81b311c908a68bc8bb90a5a13ac0e481ed079208f427b853304521d4425f8fc887932b6455d833b151d07b629684eb03da293c33b8b2e83db2ee411e852d09ee45e429981ed0787484473e41ed832a13dc0b782290ea24d5c09cc889070609c438086cb027206cc0f64383818e2442114c19502de1b34381827104de031c12681b304510c5e15488a9164e2bac21d80b508c21d44381827104de031c12689ca858b16a46ed423da34e072429684f70cc62ee48bc853306c60b1411e912b1f7e195c0ad80c90c1e079c1d4815902ba0bb42af423d8a5a13dc8bc82c5048e01d40e48bb906c613ac154823d1f4e032466b8d8f1b1a362c1f183b114e90b1618b852c847b106c94c8943153629d443b88e505520e0a0e4c52d09ee45e426f828309d6197c5dc8533019207247ed8d5307860f2c03a815902b63e9c0ee81e702ba195c1558cd7058a21541f18d791afa133455d41c98a5a13dc5dc80c922f2137c141838f0cbe14cc7ed8d53047a056c0ae84e1079201340ee81e70cae0b1466b8d771ac2359c6bd8d7d1afe35d4697847f081e05f42b7829303911386299852d09ee197c7ed815d02b62ee40648325077a1e3407982d503b6462c87e81b71599137e29684f7177214cc26f80c903c607840ad80f289bf14b432f8fda857b031c15e895d137a0ae452144dd871e0e2a26dcfb526911266292896c88bb00a48f1445380264efa208c6450b9a0b52188c0c712d62d0a178c4cb0a3108ee11d8413062219b42ed42c9859249f2166c0af02e64dca15aca8b0cee283213dc47b090637d2129c677133906965098b4481b32aa450c830513e500062e2833507b200041b68253034a171419a80d884a7171400093490b5617ba0d3c60b0c260ad49af41a58b8a14f42ae853d0b8a0cd40d38663034a1044272422990a6230c92589b0843f116c48541ab859a22e20d3c0010b8a3f4c9e890b30242078c65f8acc834b137c26d91a70b8a000488885ef0b56087c2d79155064e010c014851702d2055c834815f034a186c17f856303c205349b080a10cae190a0abd28705e1048600085c50bde16ac8aa855d00c6010c09084eb09be44c2090c5130452069c69540018b8a14f465391a702ae018c1938001085a4fe49c380d98242158a000cca7234e018c0ab827b08ba03641298000816f02dc5594001994e469c021861b064e14f49a288ef27063efc24c86171a5a114c2708183030a06ac8c591930bd6056c86b8425029a000469f85cd0b3e20da24cc7290e31036606c8fbf23d1117602190f7241e06ac22e43139d5231ec78a8f271e521a2c76d40d984f614f49c18ca7234e055c2a684dd034e0eec8c783c1071e010c031938d08ba0fd409093850932056c06c86430c8a02742f08313090e10540e684a91ef10c4e1898e5b1892388467344998932415c32187890cad13760ea8183267e074a13dc5c5194e14f48d3806327f211140ab938709da09ea251c5cb1dbd0fbe758847d1b8509ee0d38fca82af329c03184df234e010c0ca83ef064e0cdc29e84dd0c3615340af81690a26145c21883c12706055c9fb85dd0b5e444487a85ed0cde3efc32b860f04f60bc435285b7082a121c25181ae8d4b0adc322838f0bc24cf415386a5029a02ac35f8e2118f51afe24381af0cea3a6c357ccbd12711a96064816c8cdf010c3218f95271a02846ee84251a1d17b630d88ef0c2e094e31d91e882af329c8d380430a7a171430d85eb0bda16d410d8fa9006a4a1c510825282a7055c0a9809f27591886331865f23a90d1e72a902d02e62952189c313218a3612189c0f90206308a140c86902e6441c52b406f89f601bc4aa418b8a861774652906905024be40c58313209e33648fd43138b7a18743229334850306dc8f5423398e21334620406b8d4a00d42e3842900d619bc29e89ee8233188457d8b10806b) (q (ReplayFast.packedGroup 6 0x162c2c7827d01ef034c45340e181560714014849901660aac2e680af114a05340708029096a10446d940e18052126405982ab015e0714055816f01f2038407b80f5039e22942e6814d1baa173413c414d89f6425c0a641cf838a2cec17081cf056105360b080a7029a16747dc9058856313ec84b92cd12aa029c16a41cf967607140b781cf0562255416acc3b1baa077c16a42b1838a13ec0b783d1056205840a6859d279d0b8645688a885632cec63782a1011a3164966856f088e110c1c68c8a839f13cc84b91a519120d5c7b582b10b9a073c59d82d502d214cc7c885df1eee315a16acc3b1b8a0ef42b78de4856313cc56993b118750aae4ee93eb27dd055e0e283d102ae27749f780eb0b1e2b9a154c595167502f605e913f10610a9e05d8e4b040e38fc72184831b5d06d60da899682534034094900e845b08b40bf901284d3093413440a3807e028a151cfdb085a195c81b81e7159909e601482d48147028c239424b8cee212a034c2fd00d104962a1841881d7191409240a5814a03aa01ac625006909161c7850e846f031c4a942358b0e0bba10ac38f11c507be0de81ef22561d9c001912b1d6d07be4d489ad037a000c4d341bd883a2a720d9c1b309b506d633b89c48323193c0c888c68327031c36e419186a2476421484de8303162459d416396d22fdc1cb8bee82af17349f74139883e3eda092c4e50481048627a8a9881e70d54279909d007e028a075c29b01bd02ee6788ceb0906331204dd3410ab9024e23e8f50810b3bcc77883a118cd00d631586311639003629f85608007000c215836d048e003400184f50c3614f42159031005245541af925d02ee0d2c2ed82ff02ba056401a400d8a7a000c4f7861b09ea40c42158a79001a00a4123915506be49741a5820f02d627ec0b285db05fe00d62d78156801b000c215836c800713540014009830203ea001c0350b8a17d429e855b066e469c0da933f03de0e2c001866309ee13ac279852b0a4e0fe4031836500120adc0eb81e5010a2c8404d80bb02da059c07580f305da092c12d800d19aa0c4c3a58237076e0e8478c400d8bde194c0068c0f0f320e84582400d8e96024c183800d10a503ce29e91a727ae4ce2075c1bd0d0a164a05dc27f0469026e5908029046a21847df863b0c1e34fc0b6816705da07341894085a34e07942e2853d0ab60584014823502d9002601a81b50b8a14f42ad800309e63eac19484eb0562018c27b91a7267e07bc30d8657001205840928163061e064432182ab03b200a411a80f28013171401a85f5000614f40da86570ab613dc29584f303de0024063805526fa4bdc8084009806a171429e855b000613ac03185f509ee0fe459081b50cae13cc1588527267e07bc1c58f6900110036258884e8013139402a92f71d4a3c147838ef71db21a2c6374003806a171429e91a7036a4cfc0f7838b0c36153485c90f5024216e4891819304360b8416b935505c60b9410a8617017604e48958f692256191459081b50a9a178428d86570d6e07940018009001a02140788dac810b4f4c04d80eb046e465c2598084846f423c63e4085810a09e2075cc65073e3182042c231010a44dc7ec86f700c203ac122409b81360e7c2078c9e813732342068c86801b153415a85cb058a08c4042800d10b2168c3b5831a801b00840788d3b2049002600682b50012305c0788ccc801b003468d83a1183100361cf83b71825002623d8cc880072c8418982a70006332c0068d228007000c1a48c9a80074f4c11b8009081e120c6e28c3b0006373a004cedf1bca3d047138231010a026c0044237856a08dc76f8f410816389a11bd3bb074631646498c63046e0f3a09cc1390716178428d8643018e14bc0ad805527a60ee415482a3098e3c1477b8ef31db23bf470f8dd50906102e11883cf810a14321dcd14325a612cc27f42a996420c4c15385cd0552326c6918349a6de3882154cb07112e41140308ccb001b305468b800d19f50a9e7178eeb1eb6349475c8df51e9a3d94042840b04f61e3a05dc61b0a7a42e42e281210b72469c89182e3006a06d499f8193042a185c2f885f505ca04e410d85a921ea2c849aa82e1082e17442ad819503de0e2c2f085010a52083c0b48643055211b49d880ab27a60a9c8a1834925a612cc05d8a430e36350205dc39f076e45f425980bb18250d2643b84b311210a9e063933d054e395c2e68b3b18621b9c1189207240a018445b88fb11ee23947ec827106e60f3c37e868c855308d415481e502d90aa69d880f2842b3dac19441398a26139a090c0350b8a14f42ad81b502424fe4031816b02c6468201ac53d006a04e48aa842d0002018c0ae84eb02d614c209cc0350a7a17148d3855b02424fe42798a7b05c2464c2f58832806b0b9c2e2853d234e16e410a81e30bd600a48c391a7006a04e4538816909e60aa20f7c02903de0d2417385eb0a2a04e21a4c5fb20fe497a0f7d33f06921714014864f0a7a0db42ad8f7705aa07ba1a4c61b0bf614f412d929f225e0d241dc45fb8a7a455429e93490a2214f415893d721d917be90391e31ada39f22f6c8c9121a0c1446f45db8b8e29ca2d4c61f2291167e9d280a72329157e34185258cea268228bd24509cb00a436c44e18d42054a041c083010a393226fc36d03c617148aa92ab066238b20e0c01b002a) (ReplayFast.packedGroup 6 0x193c3eb87d50546034c3e884b3206e200c2c68792828305040b687b7225605220b6c14100521ed43dc805d0f66015c02d816d030e408c9154187847e1efc0ce87bd00060b320b6c14100ba1ecc3dc80290f6a0ae4126805700b608340ca819d234e1ef202ec16d0282016402e8057030e207c3e0880d037e205c21d81710eb506fe8ff8187104605043e0816d103e016402e8057024a206421e84d70eb61d8c0b786cd026e02ac0df4187a3fe061c33b87fc830f061c00186772362201a0c3c16d030e47fc16d82e10cee016402e805710020afc16042e18292186402c805d00ae13643af873505c24c5c2798677100242943fb42e180b2017426c87630e2a0be417a86770f9e46d43f442db8b86052402c805d0cee1fd48ee82f501aa0b6c3fc87130ec21362160c7f7024a1fe20c3c6770ff505b6170816d05c2061c3ed8dfb236220a20c3c2e102da0b0417087f305ea09940a4818724410b06170814105821f02166c6830f750b0617082c10292186417184ed215202ac16687db05f24c5a166c059059a25ec06387e685c70b8402c8057102e0b9438986cb20fa0b8a172c2e1236a0b8e01487da8583050402c80570f7200a416042e1a3fe170c0a486190282016402b86770f721ff4275908107e21fa4160c7cf236a1c4c365907d05821fda16dc7e90fea1ff48da88710f9d06fe279937f19120fd40df88150a5d05060a08149901219dc41641418282052216ac0b3083501ce1f68072829347fc0a442bfa0ee0d04855416da3fe208a0a4c7fd0cee208a0a0d3af0052061c0a084f7263205dc297816509ee14bc17b9037057e05249e7816902d90afe401805900ae016c6698b211ee216bc6688ce10ada337a0a0d11302821f3c8d687d126320bdc3e682d50fa63f0c15f42d580b20b543eb903710061de43b6870f225632ec3e542d580060afe34087d882830b5417b82db0c9e0bdc28b82bf05c205043f784b30fd50506170903705ee1fac3f7805900ae200c1c583731a2e050471342e1859a02ac97442db85b61f3c33b87da85b7145c05982cd0fd219dc3f942bf8fee204c3f691b50e221c2415f912b0fbd0b560c39318859b42448da41358d9604d2034c449088a111c04780690039064e32280290cf6064a158c2bb22121de2148cad309ba37920a6c14d12cd097e192926884b715dc26041fb81aa13ec30e931683630dac1f341258c9e044e06a8cbf22b24392047c01b0b86152c0fd82d4807b02240478c64807300e401e825f0b8600a4089905f018900e608985c30c3a010401f80391946049482084f9086a1012092d2b1022600e406a81b1007a170c3098291002a110c12d83d90b6604941c085de824b1904092425b818e00a401e825b0226010401f80bf05220a0c6518033059a10bc1d441138b8603549e882b10226110c32591031f4e427c1ab8f7b194a193c33f42d587b216e2158c64108860492148c5c3155509762e1905e822700f412e8113007a097412f801d0c82110c192812581ba127206dc26b12cd00f615891030f9215242a58c990c820354221861d259a427c81c812501b60a44141801d06ae00f40d881790a7a10bc895808d038a0b52092c2b10886427c3e486410c3a049403b83571d0d0b5612b8e6e8563190401480770562091c95890e485630354221861d1d0e02fc15842cd951e250c4f98a93059a21da158c5c30a3a30847e680c485570ef49c7407780ee113c4f8421da67a1c6c10e413988ea22542838138814b029c052861684cf36dc0818c36843b30f40818dbe842f0b6c3ab41ed842e07b210dc36306d200f470142178a3a0e1a0f6d0cf019107263c592e507510366492912c810b034c1b984b309ba37949d28d92808f00a44bb40098cc2417c0bc866301aa0fc4023800901b202147fe815f0fe20724001835b21590726331866107e2417c06a80470fe2010406290990a3a18741b3842b1c2a07247da85b28393177c2d6863701410366331866107e2417c06a8179008e00240af8a7106b206fc8d790c0810b198482f866301aa0fc402380090cc2417c9748178808f099c1c240098cc2417c0bc866307e202148728009195210ac248815f03d90026330905f02f2426404290e50392198482f82f502ba32940bc80030bc2198c1f880d50a5217ac108815b0c2240f410d821d0506002415a80d90589002659d800916823d447718f191bd23d1468d8e97081a08c40238bc08393198482f81790006198c1f885b30c220842042c66120be05e404281a780064392042c4e505ea0ac40ae82d505c2021415881c9055605740ad81a7042d0b867fe864b00a90aae330905f02f20aac16ac66120be198c1f882108563072422283330c22198482f8179042e0aae76390e4842f198410b82471b75072687285dd20d2085c7e8408584f23cfc0e4808484fb2c4433b8a3c839f2c5c33b8a3e82af42640bc414da01e32e209cc5031131038605581c50052126405780b30556038417084fb027219fc0ab8c8906ae37740b093b102d904e60148499015e03840a640c389a604e426780c2829b0b840bb867e81c300a424c80b3055602bc05588a509f6425c07b80e1029a273c2ca827c829b13ec84b814d039e229c2c78b0a839f173413c8a96829b00a42ca8411152e229a07bc14d0b2a03dc4e7414d829a09f40698b0a829b))) (q (q (ReplayFast.packedGroup 6 0x294403280a5138240dc5958fbf25d2183405590c1220a0cdc37f87731bce19545968d5311f901e603c8ada814b01f48958b2e812f06ec7b5407d8c8a3a2a03dce8b0c9e2c0403e8a510052258c56d80b30872145c03d912b1382093431a80d31c02453438086b90eaa1d3c813407d94a200ec327903722562c04595837300f62704069829080f713242598b2f0c9e2c0203cce8b0052258c327912b16024afc4e04065818e0ae44e0403b8d062c92010c32d07760fac04b825f188e08f200fc13d16f9002e101802100fa04c400f81cb081a002c77282030076019468e820b1d3206140ad8e6b005203d46cc809d17a101962d38bfb02b639ac07a8d9902960fdc7eb403b84063fcc7688207040a347474c803b103617040148470809b0634421400b8b4a16ac2d7840f081a05b4026850100ca056c196800b1d8233dc9a38e4901ea33f404e8167007e3b6c00e81831d46058470d8717051a04da032c32d040604141f680651f4e058427880cf00f207aa005c501268e002c692807b07d63454838869302b633bc052816119b902966808cf701ea33f40b390511a22049c823407b9a02349467b82031f4e05849c380dd1a2a329c83880a50d26045467e400b80f614041038ed5025a3e9c0b0800b270e03761dd93f8803f04c403e840d081e104c03d85011eb2301406e8f4f1dda3c240a4801f013a03d46d4401f81be0a34150829b054a3aec00f86110b0243c200fc6171d0e150c2d8801f216e3b5c1c7885681bf0cb4101827901be18e424780f51b52449461091ba81bb104c2078f4f082604c4280840d1eb23c24196878d03b609e49cc80dd0e5504c62098df7081a37b42078de500fa080c0a0837d0262373a0a0c07d00f614042b2857b0afa05040118df51b8a05fc0bd838f075e36c41f58de082ff126c81a838f02f701443498fe51fe205ea0a0c2031a6a449466581411b9e081c0bdc5af1b95050610181ca814b1f1c13f8fe2812f0fac9ba407d804210246f8840d081e10242098eff1ec63d547a3832d00fa123c24a80971b3a056c07a8e6c812f2ff4101809d18423a742d5861704e616bc76982091a423f5c95180970dc901f620784091e8e10347aa832d08263d8c77f872b02ce01e42bd85791e423ad45fe8161014a38ac14687170b5e3b4a010c409082600847b18021081a103c20981411eba3c247a7807d065a42dc7cd9035091e05ec6028203013a44946108d271d42082c77681db10a2092203ec40f08263d3c784840d1eba01ec03e8203071e0eec79e802700a21a4c7f2817f013a449469381811d42082c776802903b63aec8bf828d0f010606196827f21ae2f4485d8185031216ea0bfc41302f736a407a814982b639d20a0c021082637da010c40d040605040a480211b9e37b4098c5af1b96081c1028ccb00ca3702010c1490282103401082031dfa16bc9a38e8900cb00ec03940218292050420680211dca059c78e831902b639aa010c40f081a05b403d807d040606047758021200e01cc1f6881b02ce3b7400985af1d0a4ccc1d78ec1206605fc34981ef02623a8a010c181081e10340b682030a02341c01085af1d8233dc0df8127030e01ec03e809d02ce09fc5e887c71db605ec0c18ea303de1a7403283db0cf23e9a0f7c6df1fca07e41818726837f41440c3cd7302b603d47244181881e10340b68181065a061c1f681ee830f0cb42d78187040a06fc0f7c1ef1a220c640ad8cee83df0a7409b41158d7a132c0b0816719ba344416c8114837f080c40d81672666056c942418782ce056c2464181881e10340b6832d0b5e01ec02f820719ee3b542d585a5025a3e9c00583bb00864fe47cd89490795002e02f8cf7040e3b3485d90710d261af40058cfd013a1f1a005c4cb0016058470c412d80be33dc103802107b60fac76690710d2a1a7c032812702c2414470c812d19f905b67a08edf02da345c10385af1d9d05b61018073007616bc74982051d9d05260a084091be23b9c0ad8e6d0632059c79041418406072c2048df11ec2080c0e584091dfe14040ad85331cda05042e6802903c20b4474e817512ce06748d38b308283102410181cb081e3d1c2068f551dfe0cb409bc78d04f104c615090d481e70cec24f81810469028e62d8c8f0ae23282050c6112079020e12d833f070501767f68b0e80b713cc108405984fe0324234855908a6016401f80c5013e1874828851d0142016c33f83550ab20d6c0f287ab0a9a3dac30e827902f20a3414f8b3f043a00042e684e903de166c28c936e80b70d5431e8ae104f1016613f80c901e60174041805b00b1020e13f80c909e6028a02cc27f0192000c07981e506b6017402c827f0192000c079876680bb09fc064800301e629f4219827f2132032202dc27f01920a1413c40598866072201ec03d010633ca02bc0570cfa015c338880c80af016c01487cf0282052402b86c90dfa0aec89587dc80af016c01487cf00ae05040578059026d016e02e805b026200a43e1413180b601740a0814900b2015c0b880af02621b2437e82bb22561f1202dc05b0052259c0a0817100b6052402c8057015e04c436486fd05761a0c89587e080b705b40a0814900b2015c02d81710a2e02bc34092b502621b2437e82bb030e44ac00187e2830f44ac3f2416d829244ac01491ad02921f2c34087d90006) (ReplayFast.packedGroup 6 0xe240b14073840604bc080818700e606449dc81ef16c2059402d81f996d207d61d58b6683df05940978191277207ae02d81cb8396075e1db83ad17dd072e5f581bf875e300a0dec027004a2eb20c8c07302ca016c0c8900702c7058c0ddc1b9230a2d8a0dcc39507462d820c8cb7316de0e8c5a8407382ca186c30286030c3207740f381b90b0a06440398b7316d6071430c861f0bd6221c3584073806201ca0c8c6030c0a16140b2861b0c3219640c881c50bd616ca0c8c16500b62dcc5fb9007032106e60ee8165025e1814301838b039616020c3c10104060594097865b0cb2061c0de81bb03ba079c9e78bd703722eec5ff86050c06186430f8bf10b0a15bc35841bb837a04040c3816500b606ec5b28bf107422ff20dec101030e080c0b2805b036621fc0ddc16500b622141d441b382ca04bc32d8659279e06cc0dcd035110a0fea0d9c1e703ba059402d861b0c0a180c30c861f0b0a06cc5fb8bd50d62163412d41b382ca016c1cd8399180506361b986b0830f059402d812f0cb6186c30e865916e2061c5b68363080610045b78327073a0da401b8b50830f059402d83a716e5040630d861d02ca196c097865900be080c0c3818d02020624201836300b606cc1d583a717f906ce5f483b117d5062602d865b0c36187432c8bf1074e0ed45f3818916c504060b2805b036604045f383ab17e506360c3805f031a2fdc0d9c165025e196c32c8403206a0e2c6528432831b061c02f816500b604bc32d861b0c3a19645ff8bf708060d8c5f783a51805061e0b2805b030e0e8c1cb839d07422ff40808bee830f017c0b2805b030e0634080819197de0e4c601418d82ca016c32d861b0c3a19645ff8b69072206245f7418780be059402d865b0c36187432c83950736061c5f48b6503130d8c2378845006e0b2a0c3c16500b60e7c1ca8beb0203059430d86050c3a19641b183eb0201035e56e80d682db187c2084165a7ea4f848e641418c3247ac2cd413987d60d8a097c619116247a208fc04106550446316830b1f8d016e02d90371e7d016e08f805b0221047e79f90371546016e79f805b00022bfa02dc029037a0c3409786730cee285c02d85371e7e44ac327898d0a2e0ad491b92bf0dfe1be40b6877319ca15547028a0e80b704bc3398a170cee0c34a00811f037a14dc79f8619033a2334895864f22ce263415a885b05764afc37c816d00b648e2097c30d2802047c0de85371e7e186450d828b025e12e4895864f22ce26b415a88790c664afc05782271506016e21b805a825f06f429b8f3f2256193c4d682b524564afc37f86f915061dcc67285551c0a00ea08fd401023e286c7e1828a823f19cc7e18a16822319dc50a410584c20ba206cc4bd028102ee0e080d8816f12b405b403d9eb63d942668e2e8023494410d4001805202ec01e816b02d205942e2926700060dbc32781910d52146400080111a564c7406490571f7d02ee107803c8147315c051409588f637ba035c6831611012e16281cf0306388a01ec03d0b8a1a6c858403d8b8a17d47df860b22aa06cc85881b924ce00a4001803d00962f4400c809500d5012e01e85c50006012c04ad003254d012e01e85c500064a9c04a86570b8a42c40f285f5206e3efc30591551efa000c01e864f130a4dbc93381b30096401c30681d70c361924845913b0842047c0bc8ff9025e02a609c889503ea224a04ac03d1f7e182c8aa860d0b8a193c93380290bea06cc001809508620fcc93a92b72116012c17b8a8502f20b1c1568d5a812b00f42e285f5206e3efc30591551efa06cc80390b10372195c0f2864f2256499c0148645000615342f093a517a2027c00c806b264a4e1c54280ba80d706cc30d836500962504064403d8b8a42c40dc8657225600a40d9838f0f520dbc3548187023e00f4064806b04c500f616b80950b8a17d481b8fbf0c1645547be81b3200e195c307860d216206e40eb81e50c9e44ac0148645000615342f080a902ce056c71b8105181e062408886c10d8a1dac37b85a318ca314463e803d0f21062661f8c4301f23072082c1051c42001c3cd884b025e19dc92b41059ff2040c082418783660c540009338830b19cc53441838ca20b0a0c0c2f708a105fe0b68a3282f73cac28f8e5a82db470473e861902f6000c517816d146200a46a984fd22ce24a45058363069e032442e858d1b1d05ee28b8003145e23440148929033a05ec51a816d146214dc89589910c9e1d5c51486ff0df233943b98a2b255a13ac9ef8a0a82f700a4517816d1462162c32288d112520e0c1bf92470f3e00e20b6d0371d0105561a6800c817705e415a82ad189e39dc71080ba82971e7c0a4c53921e50506261841a807319c433e867b14b6438c2e680c7007219f43388a4502aa19340a482dc8073438c33e8671028207a40018a630b9a031c01c91031a122384055833722e600a449c4141a09619f42e680c70ce219343228141146d05262588fa313b1050601491e3016617da02bc05706ed001602b8004826f015c353413180ae4092096c0571039049e02b8720801f015c007411580ae1a2200fc01f17b1041607e8d5c81bf352c53640dd901e0cf410940cf84a62752052c673007501f601d807b8cea40aa03cc19d221648aa032c19d06f500ee528803b00fa2cbc03d8a9100f20dbc594802912c6)) (q (ReplayFast.packedGroup 6 0x196c29740118a2e00440118bd917ba001402f861b0c06186430e861f0c0e109423a801f275a027424e9029077e25c4079402397ba016c022805b00a2008c5e94051800a186c30e92a480232f745ec801100be2f1c30c861d1162179c232404597aa0e7c5ec402387562f62008c61b0c3218740b1842d0856016c5ee836317a61774122400b80be24fa002c165000a473421693f4800b0114008800500b6002c1d083b3239a008c2158bf0808b001402d800b076e473403981628023001430e86190f2d002e0028165001606245aa400b80b6034400581f916c1002e0b28005239a186c30186190c3a181c1b1842b1ade03bc24e811f16a500165b380050c361874005801117d60c948338e831726038c5c14011837e016a005c05b0c36187400580108047016c30d861d00230d8c8bb400b80b645dc5f9805b073a00148e6865b0c06181c5fe842b07d64e8c1e14005a39a196c30d86030c3a181c0b2818d000a016c0058011092e45dc1b183eb0856138c0a04011800a016c0c68165239a186c30e801108560d8c0e54011800a016c0c681cb000a06340b2805f0c36197430e832527723a0c9288011004603645c180f520162e92011cbb301de2dda005cc01000a016c0c683b7180d00168e681650c0e180c0058497030e01b40058165239a10a41c7818d008a178402f861b0c3a187c6008bcb17c62fcc0458231081e049c34983c7205e014400280570046120c5d28b23027101b60c6816702ba02dc00591cd02ca181c3018497030d002e0c68165239a0eec005806d023205743038603093601c405bcb9301d22e92038c61d085a10a430d861901ae02dc1a08d1e80db180c303800b093605941dd91cd085210b40c6861b0c3218740368071171a2f8405d8be280e3002c0b283bb031a01c408ccb8f01e22faa038c18d001601c460180f1172d01c68e68165031a002c03686030c0e126c214842d00be186c30c861d00e22e245e580bb88fa035c05b834123d62b52038c18d004e47340b2800b00da180c303849b00be19642f88429085a0e3c2f0865b0c36187430f808b0462090c0988203081a177405d872b175e138c2a7811880db2e540788c008017473402f8165077606342f0816700162f345f68c0717ca41c434c86f70dda056c5d3400ba39a17840b2818d0322002c0ad8ba0801747342f08165031a01b402f819101a20e3c15b81b3004e01c45e5808b046223ac005813080e301c40ad8ba880e306348e6805f0cb205942f88429085a0e3c038815b173901c601385e1011608c483881310d321d942ee861b0c32187410f849f0a1201c42d141b38776056c5d14191877606440818bea8323017c0818bcb180641c40b38699276e2f8a036c18d0a2e01b45cf810317b101b60ad806c81df186430e8d6f08ea04f2036c6030c0e126c0778c0101de2f6c0c68165239a06445fa93b900da2fb20c8c8db036503be0c68165239a186430f80ef171606440dc8b9111b60af20dccb8b27722e3c036c3ad00b610a40364191972603be0c6819108fa03bc5ec4191831a03c40c841b38c32187c15e41918c32187c15e8bd8831b05948e686030c0e06345b3849b030d06360b28b670313017c5ad91cd0cba186430e86590c3e061c23a813d16a6027495190d716a208ac5ac820b010e0854216805a830f186430e8425085a4bda0b2d1cd02c7017c4b8413982b62dd2097c67702fd04062c482a881b3016c30e80d9096d01ce32d865d0cb2016c0eb901f00e611d4020813d062d03364438968813315bc59d4083970215bc5bc40738c3618741dd832a80db186c30c861d0c3e096c1c183410d45017e0b2812f00be020c02d807300da407c0fa8b60810704bc0b2806d06420e12036c09900e601b402f81650c36181430186190b0a071412385eb01062d8c5f881e303660622041c06d02ca186c30c8073038a17ac02f805b0736020c5b281e717ad0266039806d00be059402d812f203a07748b1407380e6017c0ee8b6880e7017c0b2812f00e60e2c5b48bf703ce2f74041c16500b604bc30c861f031a0af2039c05f02ca016c097861b0c0a180c30c861d0c3e161493d8b69064a079c5f7808317b901b6036805f02ca016c30e807303aa07740ed819116d22d740dd80c7108a3172039c06d02ca04bc1c5806d00e6059402d861b0c3202640e28887048e2cec2cc8902813302640f3806d0c32187c5fb8c09177e2f742b886b08133017c30286590b662da402f812f02ca40d45b1805b0c3618741cd81b902722d92036c1912491017e0b2812f0c0a180c080838b00be01b40ed858080db059402d8099075a058a02fc16500b602641d78101025e196481a865b030e100c44283850032181c02f806d0c1208640338881044206f430e80150c3e033418f838b0aca19742be8bbf062e2e6c85e8bc4813304040b2812f0cb240d432d8187080622141c280190c0e017c03686090432019c4408221037a187400a861f019a0c7c1c5856503822f0c5bf8b990afa02643438bb680bf04040b2812f0cb240d432d8187080622141fd805f03dd0706080819182ca04bc32c90350c0a16ca0c3c61b0c3a05941b181ea82c718642728bd88203059402d810117ee0e84601410182ca016c1db83a317e501ce0b2805b025e186c30286030c3a187c10180730382078c92881d524f6) (ReplayFast.packedGroup 6 0x27b449c879f0f3a2914126833d0f4e232c3b787052202034c19c9153005a02b40cc830905324644007407383f6328c08d807a80bf0bdc08e93d0807712d402d8e1702fe12f4018859904823b0c86c40318c4618a44d0402380b6385c2cc8011004605fc25e82510e9e1e943388371134218a432640239c2e47ac02d859904ea191401880c1017e02e413c84e501d600ec264807b0c4e4e94326879f0ede1bec011877919d217f403e807308ce097c02f407d800a191427286270c9a1e7438291eb04ea062c78b81cf13360684880407b800a342469b8fbd089a3fec38e85490c7a3c8c78b8c5e80bf385c32284e504f2016c2cc8f231406189c02f407384ea191427280c123d6166468486270992017e0a5864c8077001470b8275262647aa018c029000a016c70b91eb04ea4c4c2cc91eb2206189c32284e5099219343cf86fb0ede03ac13a80230ef205240c590e88047263c4938757119d004601180a5149a001402f8023132a00a4496824d007600c428b8073147200440bf8675229a291c3838f1702222782039c64f1d15004602f8023132a28e4069801100b612cc745807b206e0a441b98a4a80db3b84217405fa2563a2a008ce8b00be004401d405f9d16195c01485171d1601f4011892d206e00c427b805f05a2265412693df0046292c7458031149a20849d788d480bf008c524405d8b22016a02bc4c500b5015681b81ce80a30cf47d1805a808b0cfc02d403180763a2c011803114920046000801080631b5c0148023125a02bc02288d50062016c03e8e8b206e292c28b819d0a4209c452687010c9e1d3c51c91151f4605fa022c03100b601f401d8d53002100c674586d7004600c405790371496193c8958a39010a2652018c0290895008e33b803a803f001409040118ce619dc526400b877a4b92002c6070cb2187430c865d0c06196c0028011008a002c0b283bf2492007c005800502ca00441df924900be19642f88517008a186430e846513a203340ef8bdf178e178c5ee401f88ea127409e80cb170e2e0418b93dd0061002e002801f00163ddc0118011000a186c30286030c32014402a81c480a3008c0028ffd00b60114008865b0c0a180c32e865917de0c5c1c9813d17ee11d402a838a803f008c00880050c0a180c028801f00ab077c2c040518022017c32c85f300b6011430d8619249207145fb839917fd008e011805b008a186430e861f046e0e0c25288b105790116008805f0cb217c40228011000a186c30286030c321874601851701962f645c181df0b020382022c011000a017c30d86050c06186430f8c05179601140058c03038a178c2bf858100a207640ef8beb17662f642a783108017004400540458022017c32c85f117260044602861b0c0618643038c03008a2fcc24e92490ad603dc59d4045800a300c30d83bd077e2fac28b8bd903ca2ecc02b854f1efd00c62b58b3a803f014402d801100be19642f9865b0c36186430e81c5216e30245e78bff17de0fec2f288fe8023001400881e50062015409e8475008a007c30c861d0c3e335c21280f902ee2ea202acc03008b007c0088005008a01740ef805480bb011400880050c0a180c9f8805d006204f423a861b0c32061c070405d80620114008805f0c36181430186190cb217d402e858501c101760ef8004808b00c4022801f000a0efc1de805700da017c32c85f50c32187422c805d15ea2eac2f48bb080db017c32c85f5003e2f245f485e913f1017630d86190c3a11642a78aea80af017c32c85f50c3618645e58057176500c6022801f0022001402f861b0c32196401881df17962ecc6018055077e0ef42fa805797fa2fac2f4854f168501565de8c030c0a180c30c8bf30b0a0262018c0050cb6197430c861d0c3e00c402a80c902a6015c0bb842480af001432d865d0c3e1874064900b02a5015632c805f0cba00c41158045003e0044002865b0c36181430c861d062e015404392f503be3f6c94b89068063186400f80450022001402f861b0c0a187432c81df00da01cc041803116ee153c575823509523f6c02e92970bbd00c60028031008a196c30186190c3a187c8f08143275a032c00b805705be14bc2124083800a011432d865d0c3a196430f83170286032c5d480ed172d01b600280450cb6180c32e86190c3a196430f8f7700da0c5c0a193ad01960aac89c4073800a011430e861f16fe050c0658ba301da2e3a036c0050022077c022801f00be196c30d86050c06186430e86590c3e3ddc1de85f50b0a03cc59d85350286020a02ac05f16ee2dec1058006808b015400f8011000a017c32d865d0c32187430f81e50d42138466b804503be03940364055803e0044002865b0cba186430e861f03ca3ff402a86a1006e01b466b81590d1d01b632c805f0cba08ac32d861b0c320c5c5bb8b7b16fe001c2a7820b1209007e008800500be196c32e861d0cb2187c0f2867102da007c7fe86a104562dcc5e78bb5062e082c036401f8ce2007c0398c030c3a196c296845a80e7187400286030c0e0efc601849713c9007e0af801e80db23cc05988b8803f187432d865d0c3e007c03680ab0ce2212c0a8816100ad01c6117876880db007c00280110cb6197430e865900ae1eb42e680cb062d015e00880050c0618240b588730f59007e00f91ea808b187430f80c8803f)))) (q (q (q (ReplayFast.packedGroup 6 0x440c22181cb0102124c01080ed18d6058411941cb8a522592083c51703963ddc6398f07037a041c77c852912ca4ee20e5c5171e0635ac639818d1e0d07261c78342823f0e3c08f405b8722016a0e2c39b00b5070e1cc805a83830e5c02d41bf873a016a0dec3a100b5013e027805a83770ed402d41b98746016a0d9c3ad00b506b61d8805a83530e7c02d4193897e016a0c8c39300b506361d9805a82e70edc02d416b8966016a095c37300b5048e255805a81cb165c02d401189d20042066c3d5002102a60918010813f144c008409389e20042038c4ed002101be0d6806e8013002402d4033818e1b1a00cc01903ce195a00ccf7708ea44ac01480011f7e195c20390bb0c1a183c0f281df181a00cc9d287b112fa11ac86086e500ea005c00c809f07b2198c28c817900e20c041768201039a06bc0c78173054d01c60bc84750a3201c4049816b08420d1c095847f1b79024e23a85190022128c04980a9019a03947488e95099a3842072c1790416153c4328cea815305e428c80bd01ca3992038c4750a32178405485cf113a05ac7a18e951d663ccc68c83e100e1062e4e686771331061e794847f1bbd05ae0c3856f04f637e423f8f6481273c647a68de902d6024a0c3cdc7090649ba04ac0950316061c6f5418b8ad609ea04ac0951bd611f47a741898d062cd20c3c3ef08fa15b47a641478cee2c4207ac0f5247a23a429b82c8824b279c4a589da82270cf402d40ff800a2bba05dc1c900b5020e34180ca807344b401c4063923e4562002d0e500c647a4288800480c747a4092805b066e0cfc0e14005800a47a4092805b017639f40318fc301fd018e8f49103015616f453d81131a120044002876d0eee3f04377870300c610ac8bc8bf90a02051c7c783cd09a217fc137845c80c747a408981630b7a29ec6518d09024a15340a580631f7a4ed42c9891505e6020c0f991e32432481a05dc011000a00a48f180b3017505268e3813881ff4ab4355816c817748349ab80998aaa1d442fe9214800b47a4092805b0a9a43942de813302c6035408980050176026473e92070022052422e813302c602d49ab824707ae1d340b6877301fd04968f4802921ca061c8f181911f8606240928d09031a058c19b816d0caa1ddc381827104de4b1c2ff8677031506460559103016639f20c6cdd908860e0431e8cb6831714dc32a876d0eee48e438182290cd5062673e814b068248342aa81b70a6e05b20c3d0e51a72058c099c19d08b9007e8f48247003e07f4112408d823219d4099400f801e02320bbc00f0bd905b60078b3a81f7003c07d4165801e4d2a0b1c00f25a9054e00784fe82a3003c12b414b801e48120a4c00f04b1050e00782228283003c415413d801e27f209cc00f13d504ce0078a588263003c5354127801e2892090c00f1241047e00785a0823b003c46f411b801e243208cc00f14dd04460078b4e81f3003c58e40f7801e275a07ac00f13ed03ce007897881df003c43540db801e22ca05bc2bb015e04ca04bc58d00b5003e8f590e30006003a047ce251e56133478f4069888a004201cc6d300b5003e70b800f0072031c07781928073003c32280f3016e036c30a80f50b9a00e43cf876f0df601a414181950aae154c19b85fd011e025c7b5803f04d632246814069816e036c0798069001d03d605b80db01e6003c0348274811f42ec04740db816e03cc06d828309f602fc00740db801e02dc12e8195016e09d42e680390f3e1dbc2ab8337218209d42e680390f3e1dbc2a985fd0df600a406d40b7801e02dc8f580ef800a09d205bd0e30c8a39f42e680390f3e1dbc05b8195059e19f407990d8816f00e43cf874901de016c05b80f5002102de00780f305060bf405b40f38c8a03cc87240f584a2488a079c00f048e3b1c8f540ef8846003a076c4e3002103ae9c38010801f438c0759001005203cc00780c70b9a0dfc8f2400f81e603b42a68645001e47ac2de81b709ca294c8f280ef200103ce2a686450f3e00e400791eb036e13947d181e900724a247f5864c81df1bec1bf819d0eae17342c59009130d03b68f580eb05ee13dc04590e281d7400413a85cd0c8a139401c879f06fe1172072c0112656141447a40e3860206041a940e1894a016a06cc0a521c9030633b92c6816302c488a84a90d7501be17d80c11c1a0de4966806f190643440d440b78b9202da06bc45f0e0103460ce8270819b3a3c1058d128197145c52280cd019629048958993005224ac06885c701ae28f433a8a3b054613f402d88d3033a1d5c37f8773255a0152068ce13143e03440658a4101ae28f406680d911a603840e7912b014a354c4c9885f0562016a070d03701990366066903701ae28f406681cf0a6e44ac4c987570dfe1be43b992390caa10dc19b8341218205fa06bc0cd0002032c52040d1805224aa066c6471485032e3398a44800b001498940bf800a0f7a05dc0051fbd02de0029146815b001478b40a5800a459a04cc0050d65022e00290b8810f00148e84085800a3dd2041c00526a901f6002854680f700148cf4073800a1992016c02d235e1c3202fc315009610540d781a10a063afa01dc63512ad00c60028940805b109c8f4402389de0042007c67d1c2e47ac02d859904ea19140118031007609e427280eb00be00a426486710c9a01cc40589a1144e) (ReplayFast.packedGroup 6 0x3848e3807d810a13940708139049e0464001800d019600b40268aef023a0674135816b0dfe1be43b987050ea6445c658866b00d242140328337232a02e404e807d07a5027605b8aee80cb04e4127811d033a09ac37f87730caa02740b6404d809a019412e800280cb0134070814900060b4c8728003001a019407d804d01c2413a032c67700c902de0b68081219101960b1807b08ba2bbc0ce84e5009a0384001800d019604ac0b6809d022643940328126813b232c072904f026101ee1698002809b139402690e50006003403d80cb23d2091c6a9812b07ae05b203dc04d21ca000c00691e90cee091c6a983d701f5013603d90e5009a027201bc11b006e2bba04ec0db02364964577800323d20144099800d01323e8c07d409980c2329483483cd03e61ce490e404da1ca01ec5778003001a058c8f48153240e04cc0a58051009a02640b68ca5079a47dc413921c8133000c7d1812a809b018400191e900a213cc034804d079a00440868ca502da14dc09585551bb21dd40b78134809b000c8f480510cee4874399804d00522a7a01bc19d006d01ee001802d001a43948f48153025601640b6406b805203cc54f8305024101968f4805988563f4a026c07100d24ae200ac4f9001a01a406683c3019a0016034807a8007439400a80590052478c8f48e7d0cee013400192c70ea22bbc3818005238e007c070816300d60342002c005228a054a00ac059005205fc08c8a9f002a04e4002815323d210e4316800315de01343a38fc10e1e4c5429b816d0bba32940db9069079a05940f991f7207603343348a76809b00140a984a91f5900560bf801f002a032c21c811d00522a7c02c91e900062bbc070819d009a483404c846080b301640bf91e900062bbc1a08fc3024d01668f48e7d00062bbc02c802923c6058c002806502a5016673e91e900062bbc6a98044807f248c0b6401f803e439201bc02901e500568728005800a02dc8f4400d8c9e003407f400f984e36740b98da0801b193c0068185001a427c00691030312193c0a889c304f2003a006c1890c9e0544221800d006e21344e1800308d60164007c51702f2003c7298e51002a06b401f4037909a00dc0c48286807f139413c8179001e393a01bc64f006e038401b809d02c2059c34280c506c224ea01bc72f007e19840aa81a5005203540c4864f02c205a428b908901d6390401b89c305fd06960a8864f04f100fe01f835b001a0d840ad816100523e940fd9126807f4154006c1890886197c27d8469007e325c006860b0a8214ec7c181ec807f069404e84690cbe00fc841855a834b062474f81a50c9e13cc33f41a588d245520c4c64f05a50616881867e82a344ac11c4107834e47a2070c0e123d103b6059814681c302b48724037885e054401b8efa819f366c6d584cd1a8902de0018aee816b067488580d080ef0384022860080d703cc05a80da8087327c64a8c44806f3c042668e1c8043005481b8046802b439402380ed002a4ee405b806b00ee00dc0218d4d019e076c01040cf84f207c2035c0ed06ba033a00ac0ed06ba0054023806b088601c47e240ed81da000c0238d4d094e3fec9da871d194903b625380cf9a9a10c203dc07101d901de0238d4d0d5a033c25381d10c7e01dc9dc8ecb23524ed403d407783a215141b3929b00ee158a067c1d10d5a0d741b080b70da230ca05bc5830bd63eea035ce411949011e035804723d101ae0238337030a033c8d78657034a01ac05b8675056e19dc52a802912ce06244318b3d259a041c46b4189849a14dc14680af0576051c37c88d70e0a3394880807105d606ba05bc06b034a06240678429235e193c0c28047082e0cdc0da8a5b166a2afc29b802912ce42bc4808b3d2712228c15d80b70dfe1be4086873519ca03ac1f28071079a0f0a0dac06b034a033c32b82b7235e061419b868314d200a449c895110da2cf4966810711c101ae3278047019601ac3278677019506960678001008e472a0c4c0cf0002011c8e580971aca06245344185a256011c2af81b4820f02ac0a340cf808e2ce204fc06900e211b2023cf7d020e0f041aa80cf013e011c0c28681005224c20c2c5890d0204060148932808f10b402380291269011e2168677008d027e21681010c9e027c0d292e90156195c15b81850396193c3398705049a0a349748657274a0adc58881b90ad200ea0c2c68114b9027e04f86810b12061204fd2e901560a3432b93a5056e027c53280cb0a6e06e40e5c6f9220906e6069824d0e0a339401d81cb0ade099c6f2409fa5d219dc58d8b4b0a6e02ac8db86f909e633940e5809f0a5d04065778101026219dc553414781a2442432a40cf820e10b41aa9305085a436c0678a131399033e2c480ce820f3df408392e91ffa193c7df863b274a46bc01484f3039a000c2158211276a3fec5638bd10006051c0dc816b03aa245c4e388c1015a067418a81a11d19075604b818a8373073c04b89ba828f06e406581cf012e051a0e6c1070c9e4ba47df863b274a3ff47be81cd039e075433b81b913a507564cd81b982d6034c6f281b91875073602e809708660d6c0d241cb8a5206a60ac80ea820f0204001835b086502060b6809715dd008628b8f77020e008463781b91dee4ee40e5808109264ef2010c5171eee041c2798173035231a419293b91f36)) (q (ReplayFast.packedGroup 6 0x76c01b40dd83c200da05fc51704d902760f28036811f145c085404b8a2e09aa021c5170529010628b82968047145c14c40118022057c0d4401180120d140168e41001200b41a280c700820cdc00691330042057c05b81590c1e182c05a80290022145c05580190132051405f9325020a0c5404781a101c602540a3818e802300a40ac815b013205e4229808502ba177c0e989a31f16012a004c00900020d6c7fe800d013210cc05d4009801a02647fe80bb00123ff423383eb0042057c0ac803d004500267fe802908ce006493582110276004400483e3004200f601e8043037a0272004c00d1ffa0022005c00b01ba07140dd8c2481bb30ac0df8d9480a3027c02880ea81b700841e340cf81964eac1ff409d9e8a3d442668e288127024c067404b862a012a00dc09d003606340e18c76813b31e478981bd1e41025604e86ae803731ec0df8f148027006c00981808097012c0d08415012a3afa00bc01700263d5c0ff85b48067140c285803281b30064006838d1f224582001c67313390006000800281ab1e3400140d1880e000a067cac7000503369748002818f0dbc00140c5841e000a060d1af000502de7df8002816b18ec00140558c72000a024c637000500be001864f1599003e001864f00a9002e001864f000600dc00781df1b4235a481b8d9d001636442b781cf08fe11ec69981691b3d002e001800f016a40dc01b81df1ad207946b1817d1b421cac0058d971b16153c191802f00921b5439186cf0392068c1ed83dd04064f3a024c003001e40dc01b81df1ad207946b18da1009245b46d1814f0bbd02d601b81df1ad207946b1817d009235c41178da10d42001c0578ff7181615941c58d90815f00ac10586d51ffe1b3c37a81a301ca1b6a007c003001e40dc5664049806e079c61380af006e076c6b481e11ac602d43498fe502fa079c69980491b0605740d840b5816a00dc0f38c270112355c0ad8d3301e2367205ac03703c2358c0f38c27004a33fc00740af9b3a056c08180fd1aad029e046883e80cb000c038806908d60d143c64057801a0084004403380062ce40008b330066025c81b8b348067000c59c8001166600cc0898abf066e01940068b090052259c52d8057225627142cf80d30e7a1ad445182f7035e0c546ef403380060194006802912ce2ce402b91e700060034584803300022ccc52d821701a6240439e85c920be228a032c00316720004599841b008a00a44b3803322562714126841b12ce01940c984628143006400692e5065d015e0b580571611027633b891c813340dc001408d82fe470c519812f0052256c04089b900fa11d40bf808502d63c6a042c0030de60a8a040d12b000501f68df807b8c9e000a036c24f049a262a035c0dd1081019616a896680c74fb408f4031806201b2030c2f505ee02f2011c0230021016602c806118ee06cc78a40618322070463d40599e1e31d40de8f0a80a304ec0bc404d803200e69d280a708d900d625784a9083500662798b390006195c006865f003217d401a81e7001100d6001865f003217d432b81e700a1006627d84f302f2003403882f1003211a40264019800600a401a8fbf0c6e13ec279800d022e00e400c80cb0d060a2201ac00309f63efc306803480a3000c7df8637001a2b3201fc4af0a0639c201ac03509e605e42348071001a0bc401f804d9eee0f24010821d1ff2058406780fd008500fe86f8b38806b000c006846b0dca25f40148037022e00d47df8637007241ac31040378cae000a01ac00303ca3efc31b8038803f000c1b78001085d00260018fbf0c6e02ea001c10700f647a400190e5006a018c279808b003e00dc0a1803f009a00347cc8081071605c40048e66806b007c01b8143018e0a34035803f010a00a487285e100b201345778177033a05ac827816d0102027401a80f506fe1ddc08987550e06232c135823b0bf100de01491e321ca0144272801f007e0164577814b0cee044c030803711962b14040406181b20182028c01f00a1018600f8029007e478c8e38029007e030400f802921ca000c279806105fe022a030c03f21ca19dc0a08aef00b2052c0899207000600340a9824f048e0f5c0b6808122de14dc465915327ca06640cf876d0eee110421f870f0e3e1c0c08a812920761b8c0fb831c80a3471c01f401f8052478c01f80c115de007c0ce80e100b2439401f80510296044c33b80db01ee42bc04c816c80a32bbc00f819d0006038402c84f3240e052c0308113014207cc90c92b30dd2020435692b8803f007c0b1403fa1ca00a4272803f15de01640938051003e019408980ef02722a7c12780af04da1bfc3b9908d00f9019687291e91aa600fa028c03f01b2023201fd1e9007e038402c812715de13940148a9f00a2044c0324051a1ca3e8c001403f80520164577812723d2047454f800301de01848728051007d028657790e5000601440ce906902da14dc0a383e901560f3405091a4807f139405792b5028e00fa02cc05923d10216001800d01f20c1409e4059a1ca13f40148058806b01345778003001a05b4040803513bd01f60b6808122a501660b191e300fa0164872407d95de139403e8003005a05b40408537016a02bc903407d88ba47a403e8003005a139406c8085016e00dc80486ff0ee6027402c8681022102de33b807c810b) (ReplayFast.packedGroup 6 0x64002800d0a360bc4034846b066e007406383530132068433a8537013e02ac04a810300da063c05f86ff0ee615446f3802121be383a00ec01b001a010c008851b000a0bc404f93a5062a012c00c8069003a11aa00dc00d01060042002c011062a006c01f8043003200b404c80c70022146c00684150a0601a404f80eb000a11ac0558fcb066e0124037813f020601cc0c785c91671012604f802908a500fe18a8011001a00fc04f93a50036105425780491ce100fe0218011062a0034026803f0a4600bc2db403f801a01340088415095e00fc024cdf302ea034c292401b8a46006405b801b0c1a0084235402f80320f040174043801a006405b860d009211b40218ffd0175010e05b804901420064306846b0022146c18a800d009e008400d841504aa048c7a6401b82f63ca2008c011035e006c9bf8043001a03347fe93a5016e1834860804780420872021c011035e006c9bf800d016e033430693a5218200841e0821c803700440d784f30036004c017c0c108d5006e04c8011035e028405b80cd0c1a00248604011862a0044017801b09e6056c02184731ad6039a021c09901420024021402f80220c54023801b019a00bc0218ffd004231f479481bd1e31011e9bf801b801a006c14480ca8023003400d80cb002200e49bf82888073004c0204011862a006400680b70c1a11b423593a5002200841e082b280370c54006801b008e006401c804b803202dc306846b07760084025404780360c54023404f851e0f0a023c00d003202dc306804908d611b40508021008d012e0c38f18808f3c649d2818680873ff402c402f801a4ee487380d4803700bc802802f062a02640ad80430026028400d404380320264006846b00d20bc406c82c4805f0c54006937f167200bc00c8099008602dc02083450c1a11b49d282c50e5632ca021c099001a028402682c4805f2ce418a800d05e201a4038809908d603642de802f003735ac00d402f813217d4071802e803b16dc257809d01c600dc1de801c802f19dc00b4041816e0064975402381b2036a00bc0170ba61744011808100520104487899d0b7a000469885f1133222f406e80e1012e067473d85711d2d008e0118041802e174c2e88081133a16f490d92328047005c2e985650ba202044ce85bd009d005e0148677002e174c2e889350b7a008c90d8966804719dc00b85d3126a000449885bd0aca174404b80c50be2013c07180e11d7e19b40c1815d02ce087200bc677004615c42b680170a6e0934146862b0aca0104336829300861e543aa848b010d010e033800d0196019421e838b00c637a2020c677004615c42b6824d051a18ac2b280430e0e010403d80cb008e11e40328c90808f19dc00b80230ada15c4021862b049a01ec06587550a6e24bc37c80fb01564f9419b8667090a1164068817e808719dc011856d0096005c2e985d10c56093429b8795086e1bec07d80ab008605fc8d2867511ae34c452b40438df6093431585370f2a03ec22b8455214d008e33b8017049a010c011817f00ee021a011c0170086025c29b824d0c56159400680cb025615d43bd877f0f2a1a4401184791921010e02580170a6e093414685d30c561744023804306020c2c02f807b20860194497876d013605fc05b860d0115026e2b2894b024a3db4467408b8032043c2354065819610f421c817f013e01949d2808b1e9a11e46f4408b890211dc6fa4043851a18ac02187070e161e543be857500f6032c240843d087211dc0bf8df500c74e9404f40478096005c29b824d0c56174403180430e0e1bec3ca8437008e019e0bf8439010d011e1328565003211ac2368675008e004c055853501fe019c46b4063802e012c29b824d0ba618ac2b285d100be018c0bf8019016e1834235804720c2022a031c07b019610e43ca87070075017e18088dd1eda037a025c017049a18ac079819d0dfe1be43b98705219215b43348042802f174c2b285d10cee005c52f85bd0be2038c070804b0ada15c404d80c5009e028c7a8866d0306059c0ae8aaf1bd5013e85b8387066216ca025c0170cee17442e98a5f0b7a17c407080e30c56012c62d804f0cda3af40af81691c7a03a46e4404f81fa3aac055816702ba09da025c0170cee174403185d314be16f42f880e101c6017c2ea85d70ace012c0cd81970136021c126862b0aca11d401d838b0e0e028c3ca804f087e110409b409b94be16f490d91c88097093402586f90e0a00ec043c07b0195005e33b85d3000217442df919303e602e437c870f279227a400b87050a7a0b9c1268335013603e40658055010d03e62b285d108ea03d4069803b0e5619b42b685711bd205a47a940b981f206548d34067a0f607f4309806680c7174c2e8867700c6297c69888d880c700049c588dc80bf201400087fe803b3aa47908f291d1a3b6c78a856f1fee17a4031401380220064060846c80230d140068099071a0d14006815b00320d5c04c8011078200dc0408159020a055c0a280b902be2ee400e815d0026017c04585de820706841a98103012904160af80ea8207145c0a340ed8a2e03b2058c517016100ee28b803a81ff145c0a640fd8a2e09a207dc517220903e628b923681ef145c23140f58a2e4402079c5170ead03c628b914c81df145c91840e58a2e042201bc1df006d038e0f3803681c3))) (q (q (ReplayFast.packedGroup 5 0x2600480030016080c86f8017085a064a00bc005000602dc02a80191309002e00480b700aa00040768081095222fa004c003010215940008009001641e400e833701da005c462401d80061ea407184290b8e41e403d84a1078a38b439583fc80170204000801d01da0d04005401d8006002400cc017010223144d08d531071005e0018677010222f46a99232801b0204005c9b30cee263a004c001008a025c1574007808a03da000c967000a005c00c80010192002403a824b002e001c33b81aa8013001400080c9003201ec001801f002e10ac27a8ec70bb6038c81a824b001500060018fc3000602b400280030002007c006836300f600240408095062a3c3a00cc003014a001403d8081002e029c00c891b12be21240b880b0803319dc00bc01f003a020448789390c5e006c498807b0196006429b8097002e04ac2a890c70ae5007e4b3807b010a000a00ec00512ce006c498817f0682249c7e180028037000400140198132040200ac005011a222a001c029000a45d400180b31465004e002817f0952032a004c005032605ac4a7400380060022006c00500d5002601491748007020400680130012000a009c67700190046002812e801b0024006808113410036004868101022752004c24d001200140bf80ef010d00260028a33236e1c043a790ff00f61a0456040058132002400280b7016a003406693a526fe030486080211eee0872002c0150022004c0718004802703047fe8f77232a10c2002c011002a0274350800d0716004c002801b019e0d1c00c812b1d2e346c771820b017a018403f401b8022005404e86a1001a0e2c004801d003e38d47238e6119da00dc00d401f8022005404e86a1001a0e2c004800505ae07146758e331c8a0244015820b0bd200dc71c81c7045e05f41168c551f4238fc72f85af1cd100760088015001a0e2c0048e6f1cce016c6b58e5c803738ec117817d015e176200cc05d012e0a040008864802b0044071802f029e2ce2009c0051dc22ce2008c015001a00a400880c1000a00647e2846d01760bc4009803123dd004e00a80190142005400880c1001a11ac05d8057002600f200ac00d159a002400c80c108da003405b80b5274a011c2354011800a004405480ea80270fac00f926a802300240068169002a004456680230439004600684310175002604c80c1001a0064235846d00264b9400440058102001401c8005001a057c0ad801101320c541c582c5003500460208011001a105425780050132146c7c8815f0026014412a80331e950016008851b001a010c0168019000a0bc4034809f08d60d1400e806f00923e0a00ec0110086) (ReplayFast.packedGroup 3 0x24000800d0026032c33b807b01961a0c0428b08801b0014001807b00160004004824d010205fc33b8ad7002a003407a87070df648a434188f31aa6106a006c005090e02b48e0400b800a002400d8001001601ec006827d2486004e0598633049a10e406980f10d721c1c3aa808f01ca03d401d848901120dd4096869719fe009401380d72425003600280130cee2bb42548b108017001400d800b032605ac03d8ace8017001400d92430002002400d800b001a01ec588400d8002002433b8087001718cc126843901a604ac07880528013020400d818b01020024002812f137100262b28009066e01141a0801d0019)) (q (ReplayFast.packedGroup 2 0x934005800d012e001c03b80050a6e0934001817f002201e400a88f301260294061841a800f001c002807c800f002c0068009000202cc0c9824d000d0036002800b0012000c000807b001a004c065867715ae12ec5848d531f8623e488f8ab88027003425480050006003400880151f6200d2006c00300f6) (ReplayFast.packedGroup 1 0x1480070132000c33b800500520004040800f257e274a001c029000500160028af2800f00140bf800300020264040899b257e021a001c0010012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25671 : (runProg 6 (evenMask 217) (s25671,get4 s25671 0) p25671).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h79 h84 h96 h108 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u76 := (R u12 Z546 12)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s25671 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4447 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5571 u127 127),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z1974,(R Z6690 u108 108),Z1974,Z1974⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7298,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z5013,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1331,Z5670,Z1331,Z1331⟩,⟨Z2204,Z6858,Z2204,Z2204⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7509,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u12 Z563 12),(R Z5297 u127 127),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1553,(R Z5795 u127 127),Z1553,Z1553⟩,⟨Z2401,(R Z6978 u108 108),Z2401,Z2401⟩,⟨Z3569,Z7760,Z3569,Z3569⟩⟩,⟨⟨(R u1 Z823 1),Z5422,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1799,Z6142,Z1799,Z1799⟩,⟨(R Z2661 u116 116),Z7137,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4651,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,(R Z5600 u96 96),Z1114,Z1114⟩,⟨Z2052,Z6738,Z2052,Z2052⟩,⟨Z3018,Z7363,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z421 65),Z5040,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1375,Z5700,Z1375,Z1375⟩,⟨Z2241,(R Z6883 u116 116),Z2241,Z2241⟩,⟨Z3376,(R Z7563 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z638 79),Z5338,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u1 Z1663 1),Z5818,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2462 64),(R Z7027 u108 108),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3620,(R Z7787 u108 108),Z3620,Z3620⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5442 u96 96) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1827,Z6314,Z1827,Z1827⟩,⟨(R Z2691 u20 20),(R Z7165 u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4944,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1204 u20 20),(R Z5622 u96 96),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u57 Z2099 57),Z6769,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3060 121),(R Z7430 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z485,Z5217,Z485,Z485⟩,⟨Z1401,Z5738,Z1401,Z1401⟩,⟨(R u12 Z2258 12),(R Z6899 u116 116),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3445,(R Z7639 u108 108),Z3445,Z3445⟩⟩,⟨⟨Z686,Z5357,Z686,Z686⟩,⟨Z1729,(R Z5856 u127 127),Z1729,Z1729⟩,⟨(R u121 Z2542 121),Z7061,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3690,(R Z7819 u108 108),Z3690,Z3690⟩⟩,⟨⟨Z915,(R Z5487 u127 127),Z915,Z915⟩,⟨Z1857,Z6446,Z1857,Z1857⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7211 u108 108),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,(R Z4119 u127 127)⟩⟩,⟨⟨⟨Z267,(R Z4983 u96 96),Z267,Z267⟩,⟨(R u121 Z1279 121),(R Z5641 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6832,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3208 126),Z7469,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z5246 u96 96) u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1475,Z5771,Z1475,Z1475⟩,⟨Z2339,Z6931,Z2339,Z2339⟩,⟨Z3519,Z7715,Z3519,Z3519⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5395,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1758,Z5998,Z1758,Z1758⟩,⟨Z2611,Z7085,Z2611,Z2611⟩,⟨Z3739,(R (R Z7844 u108 108) u116 116),Z3739,Z3739⟩⟩,⟨⟨(R u84 Z1007 84),(R Z5513 u96 96),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1931,Z6570,Z1931,Z1931⟩,⟨Z2878,(R Z7268 u108 108),Z2878,Z2878⟩,Z4343⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4463 u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1082,(R Z5587 u96 96),Z1082,Z1082⟩,⟨(R u7 Z1986 7),(R Z6710 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2953 121),(R Z7303 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z339 7),Z5019,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1339,Z5678,Z1339,Z1339⟩,⟨Z2213,Z6864,Z2213,Z2213⟩,⟨Z3321,(R Z7527 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u12 Z569 12),(R Z5306 u127 127),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1564,(R Z5801 u127 127),Z1564,Z1564⟩,⟨Z2409,(R Z6990 u116 116),Z2409,Z2409⟩,⟨Z3575,(R Z7765 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z847 65),Z5429,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1815 u67 67),Z6190,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2667,Z7146,Z2667,Z2667⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4727 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1126,(R Z5608 u96 96),Z1126,Z1126⟩,⟨Z2068,(R Z6744 u108 108),Z2068,Z2068⟩,⟨(R u57 Z3022 57),(R Z7381 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z436,Z5045,Z436,Z436⟩,⟨Z1387,(R Z5707 u127 127),Z1387,Z1387⟩,⟨(R u12 Z2246 12),Z6887,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3385,(R Z7601 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z653,(R Z5342 u96 96),Z653,Z653⟩,⟨(R u65 Z1694 65),(R Z5827 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2489,Z7037,Z2489,Z2489⟩,⟨Z3647,(R (R Z7792 u108 108) u116 116),Z3647,Z3647⟩⟩,⟨⟨Z895,Z5451,Z895,Z895⟩,⟨Z1831,(R Z6342 u116 116),Z1831,Z1831⟩,⟨(R u117 Z2755 117),(R Z7169 u108 108),(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4951 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R Z5626 u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨(R u121 Z2119 121),Z6784,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 Z3089 64),(R Z7440 u108 108),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R Z489 u76 76),Z5233,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u12 Z1410 12),Z5750,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u12 Z2262 12),Z6910,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3454,Z7649,Z3454,Z3454⟩⟩,⟨⟨Z695,Z5367,Z695,Z695⟩,⟨Z1743,Z5866,Z1743,Z1743⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7068,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3708,(R Z7825 u116 116),Z3708,Z3708⟩⟩,⟨⟨(R Z941 u20 20),Z5496,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6502,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u126 Z2813 126),(R Z7225 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4243⟩⟩,⟨⟨⟨Z290,(R Z4988 u96 96),Z290,Z290⟩,⟨Z1302,(R (R Z5646 u96 96) u127 127),Z1302,Z1302⟩,⟨Z2180,Z6841,Z2180,Z2180⟩,⟨(R u64 Z3220 64),Z7473,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u12 Z551 12),Z5266,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1490,Z5776,Z1490,Z1490⟩,⟨(R Z2346 u125 125),Z6938,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3530,(R Z7727 u108 108),Z3530,Z3530⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5403,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1762,(R Z6022 u116 116),Z1762,Z1762⟩,⟨Z2617,Z7102,Z2617,Z2617⟩,Z3757⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z5518 u96 96),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6610,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2897,(R Z7276 u116 116),Z2897,Z2897⟩,(R Z4371 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4543,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5591 u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),Z6721,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),Z7313,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z343 7),Z5027,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1347,(R Z5686 u127 127),Z1347,Z1347⟩,⟨Z2232,Z6868,Z2232,Z2232⟩,⟨Z3339,Z7546,Z3339,Z3339⟩⟩,⟨⟨(R Z620 u15 15),Z5317,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1579 u15 15),(R Z5806 u127 127),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2428,(R Z7005 u108 108),Z2428,Z2428⟩,⟨Z3593,(R Z7774 u116 116),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z854 65),(R Z5433 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,Z6206,Z1819,Z1819⟩,⟨Z2672,Z7153,Z2672,Z2672⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4924 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1137 7),(R Z5612 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6753,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u57 Z3032 57),Z7403,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z453 12),Z5054,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1391,Z5714,Z1391,Z1391⟩,⟨Z2250,Z6891,Z2250,Z2250⟩,⟨Z3425,(R Z7614 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R Z673 u30 30),(R Z5346 u96 96),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1701 65),Z5841,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2504 u128 128),Z7044,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3663,(R Z7799 u108 108),Z3663,Z3663⟩⟩,⟨⟨(R u84 Z902 84),Z5462,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1835,Z6382,Z1835,Z1835⟩,⟨(R u117 Z2764 117),Z7191,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3881⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4961,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u57 Z1248 57),(R (R Z5631 u96 96) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),(R Z6791 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7449 u108 108),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z493,(R Z5237 u96 96),Z493,Z493⟩,⟨(R u84 Z1429 84),Z5756,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6919,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3491,(R Z7674 u108 108),Z3491,Z3491⟩⟩,⟨⟨Z701,Z5374,Z701,Z701⟩,⟨Z1750,Z5954,Z1750,Z1750⟩,⟨(R (R Z2581 u54 54) u58 58),Z7074,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3715,(R Z7830 u116 116),Z3715,Z3715⟩⟩,⟨⟨(R u84 Z952 84),Z5501,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1894 u53 53),Z6534,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2825,Z7245,Z2825,Z2825⟩,Z4267⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z4993,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5658,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2187,Z6845,Z2187,Z2187⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7483 u108 108),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u12 Z555 12),Z5275,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1499 u125 125),Z5781,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2384 126),Z6943,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3545,Z7734,Z3545,Z3545⟩⟩,⟨⟨(R u12 Z770 12),Z5409,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1771,Z6082,Z1771,Z1771⟩,⟨Z2632,Z7123,Z2632,Z2632⟩,Z3778⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z5523,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1957,Z6634,Z1957,Z1957⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7283 u108 108),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,Z4411⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4619 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,(R Z5596 u96 96),Z1105,Z1105⟩,⟨Z2041,(R Z6729 u116 116),Z2041,Z2041⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7339 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5035 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1365,Z5695,Z1365,Z1365⟩,⟨(R Z2237 u108 108),(R Z6876 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3357,(R Z7553 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z631,Z5325,Z631,Z631⟩,⟨Z1614,Z5814,Z1614,Z1614⟩,⟨(R (R Z2448 u103 103) u127 127),Z7019,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3611,(R Z7780 u116 116),Z3611,Z3611⟩⟩,⟨⟨Z873,(R Z5437 u96 96),Z873,Z873⟩,⟨Z1823,Z6262,Z1823,Z1823⟩,⟨Z2680,(R Z7159 u108 108),Z2680,Z2680⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4937,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),(R Z5617 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),Z6759,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3047 121),Z7416,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z473,(R Z5207 u127 127),Z473,Z473⟩,⟨Z1395,(R Z5724 u127 127),Z1395,Z1395⟩,⟨Z2254,Z6895,Z2254,Z2254⟩,⟨Z3433,(R (R Z7628 u108 108) u116 116),Z3433,Z3433⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5351 u96 96) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1715,(R Z5851 u127 127),Z1715,Z1715⟩,⟨(R u57 Z2515 57),Z7055,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3679,(R Z7810 u116 116),Z3679,Z3679⟩⟩,⟨⟨(R u84 Z906 84),(R Z5472 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1839,Z6422,Z1839,Z1839⟩,⟨(R (R u117 Z2770 117) u125 125),Z7197,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,(R Z4071 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4978 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1271 121),(R Z5636 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2151,(R Z6814 u108 108),Z2151,Z2151⟩,⟨(R u126 Z3204 126),Z7458,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u79 Z532 79),(R Z5241 u96 96),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1461,Z5766,Z1461,Z1461⟩,⟨(R Z2321 u61 61),Z6925,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3503,(R Z7693 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5380,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1754,Z5974,Z1754,Z1754⟩,⟨Z2596,(R Z7078 u108 108),Z2596,Z2596⟩,⟨Z3722,(R Z7837 u108 108),Z3722,Z3722⟩⟩,⟨⟨(R u84 Z999 84),(R Z5509 u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z6554 u108 108),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R Z2848 u53 53),Z7258,(R Z2848 u53 53),(R Z2848 u53 53)⟩,Z4303⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z5001 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1322,Z5663,Z1322,Z1322⟩,⟨Z2193,Z6851,Z2193,Z2193⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7488 u116 116),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u12 Z559 12),(R Z5284 u127 127),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u126 Z1544 126),(R Z5788 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2391 126),(R Z6957 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3563,(R Z7752 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),(R Z5417 u127 127),(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨Z1788,Z6118,Z1788,Z1788⟩,⟨Z2651,Z7131,Z2651,Z2651⟩,Z3784⟩,⟨⟨(R Z1049 u53 53),Z5549,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1968,Z6650,Z1968,Z1968⟩,⟨(R u57 Z2941 57),(R Z7290 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4435 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4451 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1076,(R Z5576 u127 127),Z1076,Z1076⟩,⟨Z1975,(R (R Z6694 u108 108) u116 116),Z1975,Z1975⟩,⟨(R u121 Z2949 121),Z7299,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z336 7),Z5014,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1336,(R Z5671 u127 127),Z1336,Z1336⟩,⟨Z2207,(R Z6859 u108 108),Z2207,Z2207⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z7510 u116 116),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u12 Z564 12),Z5298,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1554,Z5796,Z1554,Z1554⟩,⟨Z2402,Z6979,Z2402,Z2402⟩,⟨Z3570,(R Z7761 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z840 65),Z5424,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1805,(R Z6154 u108 108),Z1805,Z1805⟩,⟨(R Z2662 u116 116),Z7140,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4671 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1123,(R Z5603 u96 96),Z1123,Z1123⟩,⟨Z2053,Z6739,Z2053,Z2053⟩,⟨(R u57 Z3019 57),(R Z7366 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5041 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1376,(R Z5701 u127 127),Z1376,Z1376⟩,⟨Z2243,Z6884,Z2243,Z2243⟩,⟨Z3378,(R Z7584 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z641 79),(R Z5339 u127 127),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u1 Z1666 1),Z5821,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,(R Z7031 u108 108),Z2463,Z2463⟩,⟨Z3633,Z7788,Z3633,Z3633⟩⟩,⟨⟨(R Z887 u20 20),Z5444,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1828,Z6318,Z1828,Z1828⟩,⟨(R Z2692 u20 20),Z7166,(R Z2692 u20 20),(R Z2692 u20 20)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4946,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1205 u20 20),(R Z5623 u96 96),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2112 121),(R Z6775 u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3069 u127 127),Z7431,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z486,Z5220,Z486,Z486⟩,⟨(R u12 Z1404 12),Z5740,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2259,Z6900,Z2259,Z2259⟩,⟨Z3446,(R Z7641 u116 116),Z3446,Z3446⟩⟩,⟨⟨Z689,Z5361,Z689,Z689⟩,⟨Z1735,Z5860,Z1735,Z1735⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7064 u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3691,Z7820,Z3691,Z3691⟩⟩,⟨⟨Z917,Z5492,Z917,Z917⟩,⟨(R (R Z1865 u108 108) u116 116),Z6462,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7220,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z4191⟩⟩,⟨⟨⟨Z268,(R Z4984 u96 96),Z268,Z268⟩,⟨(R u121 Z1280 121),(R (R Z5642 u96 96) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6835 u108 108),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3209 126),(R Z7470 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u12 Z548 12),Z5248,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1478,Z5772,Z1478,Z1478⟩,⟨(R Z2342 u125 125),Z6932,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3521,(R Z7716 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5396 u127 127),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1759,Z6002,Z1759,Z1759⟩,⟨(R Z2612 u116 116),Z7090,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3741,(R Z7845 u108 108),Z3741,Z3741⟩⟩,⟨⟨(R u84 Z1008 84),(R Z5514 u96 96),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1937,(R Z6586 u108 108),Z1937,Z1937⟩,⟨Z2885,Z7272,Z2885,Z2885⟩,Z4347⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4465 u96 96) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1088,(R Z5588 u96 96),Z1088,Z1088⟩,⟨(R u7 Z1990 7),Z6713,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),Z7304,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z5020 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1340,(R Z5679 u127 127),Z1340,Z1340⟩,⟨Z2215,(R Z6865 u108 108),Z2215,Z2215⟩,⟨Z3322,Z7533,Z3322,Z3322⟩⟩,⟨⟨(R u12 Z570 12),Z5310,(R u12 Z570 12),(R u12 Z570 12)⟩,⟨Z1566,Z5802,Z1566,Z1566⟩,⟨Z2413,(R Z6997 u108 108),Z2413,Z2413⟩,⟨Z3577,Z7769,Z3577,Z3577⟩⟩,⟨⟨(R u65 Z849 65),(R Z5430 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1816 u67 67) u103 103),Z6194,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2668,Z7147,Z2668,Z2668⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4729 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1128,(R Z5609 u96 96),Z1128,Z1128⟩,⟨Z2070,(R Z6746 u116 116),Z2070,Z2070⟩,⟨(R u57 Z3029 57),(R Z7388 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z440,Z5048,Z440,Z440⟩,⟨Z1388,Z5708,Z1388,Z1388⟩,⟨Z2247,Z6888,Z2247,Z2247⟩,⟨Z3386,(R Z7603 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z654,(R Z5343 u96 96),Z654,Z654⟩,⟨(R u65 Z1695 65),(R Z5831 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2495,Z7038,Z2495,Z2495⟩,⟨Z3649,(R Z7794 u116 116),Z3649,Z3649⟩⟩,⟨⟨Z897,Z5452,Z897,Z897⟩,⟨Z1832,Z6358,Z1832,Z1832⟩,⟨(R u117 Z2757 117),(R Z7170 u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4952,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1235,(R Z5627 u96 96),Z1235,Z1235⟩,⟨(R u121 Z2121 121),Z6788,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3091,Z7441,Z3091,Z3091⟩⟩,⟨⟨(R Z490 u76 76),(R Z5234 u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u12 Z1413 12),(R Z5752 u127 127),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2295,(R Z6913 u108 108),Z2295,Z2295⟩,⟨Z3456,(R Z7656 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z696,Z5371,Z696,Z696⟩,⟨Z1744,(R Z5867 u127 127),Z1744,Z1744⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7069,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3710,(R Z7827 u108 108),Z3710,Z3710⟩⟩,⟨⟨(R Z942 u20 20),Z5497,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z6518 u108 108),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u126 Z2815 126),(R Z7234 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4255⟩⟩,⟨⟨⟨Z291,(R Z4989 u96 96),Z291,Z291⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5650 u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2183 u108 108),Z6842,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u64 Z3221 64),(R Z7475 u108 108),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u12 Z552 12),(R Z5267 u127 127),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R Z1495 u125 125),Z5777,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 Z2377 126),Z6939,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3531,(R (R Z7728 u108 108) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5405,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1763,Z6062,Z1763,Z1763⟩,⟨Z2619,(R Z7103 u108 108),Z2619,Z2619⟩,Z3763⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z5519 u96 96),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1951,(R Z6614 u108 108),Z1951,Z1951⟩,⟨Z2914,Z7277,Z2914,Z2914⟩,Z4375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4555,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5592 u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),Z6724,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),Z7314,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z5028 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1358,Z5691,Z1358,Z1358⟩,⟨Z2233,(R Z6870 u108 108),Z2233,Z2233⟩,⟨Z3351,(R Z7548 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R Z621 u15 15),Z5318,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u79 Z1591 79),Z5808,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u79 Z2431 79),Z7009,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3595,Z7777,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z856 65),(R Z5434 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,(R Z6218 u108 108),Z1820,Z1820⟩,⟨Z2674,(R Z7154 u108 108),Z2674,Z2674⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4927,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1141 7),(R Z5614 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2079 u72 72) u103 103),Z6754,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u57 Z3033 57),Z7404,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z456 12),(R Z5056 u127 127),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1392,Z5715,Z1392,Z1392⟩,⟨(R u12 Z2251 12),Z6892,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3427,Z7615,Z3427,Z3427⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5347 u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R Z5842 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2505 u108 108) u128 128),Z7048,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3674,Z7800,Z3674,Z3674⟩⟩,⟨⟨(R u84 Z903 84),(R Z5463 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1836,(R Z6386 u108 108),Z1836,Z1836⟩,⟨(R (R u117 Z2766 117) u125 125),Z7192,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z4055⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4964,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u121 Z1265 121),(R Z5632 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2128 121),Z6796,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7451 u116 116),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u12 Z503 12),(R Z5238 u96 96),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u84 Z1435 84),Z5758,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6920,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3498,(R Z7678 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z702,Z5375,Z702,Z702⟩,⟨Z1751,Z5958,Z1751,Z1751⟩,⟨(R (R Z2582 u54 54) u58 58),Z7075,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3716,Z7831,Z3716,Z3716⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5502 u127 127),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u117 Z1903 117),Z6538,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2830,(R Z7246 u116 116),Z2830,Z2830⟩,Z4271⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z4995,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1317,Z5660,Z1317,Z1317⟩,⟨(R Z2188 u108 108),(R Z6846 u116 116),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R (R Z7484 u108 108) u116 116),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u12 Z556 12),(R Z5276 u127 127),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R u126 Z1533 126),(R Z5782 u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2386 126),(R Z6944 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3546,(R Z7737 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u12 Z771 12),Z5410,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1773,(R Z6094 u116 116),Z1773,Z1773⟩,⟨Z2634,(R Z7124 u108 108),Z2634,Z2634⟩,Z3780⟩,⟨⟨Z1023,Z5530,Z1023,Z1023⟩,⟨Z1961,(R Z6638 u108 108),Z1961,Z1961⟩,⟨(R Z2928 u128 128),(R Z7287 u108 108),(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R Z4419 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4623,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1107,(R (R Z5597 u96 96) u127 127),Z1107,Z1107⟩,⟨Z2042,Z6731,Z2042,Z2042⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7349 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z5036,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1370,Z5696,Z1370,Z1370⟩,⟨(R Z2238 u108 108),(R Z6878 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3359,Z7556,Z3359,Z3359⟩⟩,⟨⟨Z632,(R Z5326 u127 127),Z632,Z632⟩,⟨(R u64 Z1615 64),(R Z5815 u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2454,(R Z7020 u116 116),Z2454,Z2454⟩,⟨Z3612,Z7781,Z3612,Z3612⟩⟩,⟨⟨Z881,(R Z5438 u96 96),Z881,Z881⟩,⟨Z1824,(R Z6286 u116 116),Z1824,Z1824⟩,⟨Z2683,(R Z7161 u116 116),Z2683,Z2683⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4939 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),(R Z5618 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),(R Z6760 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3048 121),Z7418,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z476,Z5208,Z476,Z476⟩,⟨(R u12 Z1397 12),Z5730,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u12 Z2255 12),Z6896,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3439,(R Z7629 u108 108),Z3439,Z3439⟩⟩,⟨⟨Z679,Z5352,Z679,Z679⟩,⟨Z1723,(R Z5852 u127 127),Z1723,Z1723⟩,⟨(R u121 Z2535 121),Z7058,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3683,(R (R Z7813 u108 108) u116 116),Z3683,Z3683⟩⟩,⟨⟨Z907,Z5475,Z907,Z907⟩,⟨Z1845,Z6430,Z1845,Z1845⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7198 u108 108),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z4095⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4979 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1274 121),(R (R Z5637 u96 96) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6816 u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),(R Z7459 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z535,(R Z5242 u96 96),Z535,Z535⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5767 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2323,Z6926,Z2323,Z2323⟩,⟨Z3505,(R Z7701 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5381 u127 127),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1755,Z5986,Z1755,Z1755⟩,⟨(R Z2607 u116 116),Z7079,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3733,(R (R Z7838 u108 108) u116 116),Z3733,Z3733⟩⟩,⟨⟨(R u84 Z1001 84),(R Z5510 u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1924,Z6558,Z1924,Z1924⟩,⟨(R Z2849 u53 53),(R Z7261 u108 108),(R Z2849 u53 53),(R Z2849 u53 53)⟩,(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5006,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1325,Z5665,Z1325,Z1325⟩,⟨Z2194,(R Z6852 u108 108),Z2194,Z2194⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7499 u116 116),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u12 Z560 12),Z5290,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u126 Z1545 126),Z5790,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2393 126),(R Z6967 u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3564,Z7754,Z3564,Z3564⟩⟩,⟨⟨Z811,(R Z5418 u96 96),Z811,Z811⟩,⟨Z1789,Z6126,Z1789,Z1789⟩,⟨Z2656,(R Z7133 u108 108),Z2656,Z2656⟩,Z3786⟩,⟨⟨(R u117 Z1056 117),(R Z5550 u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1971,(R Z6658 u108 108),Z1971,Z1971⟩,⟨(R u57 Z2945 57),Z7293,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4439 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4457 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1077,(R Z5580 u127 127),Z1077,Z1077⟩,⟨Z1976,(R Z6698 u108 108),Z1976,Z1976⟩,⟨(R u121 Z2951 121),Z7300,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z337 7),Z5015,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1337,Z5672,Z1337,Z1337⟩,⟨Z2210,(R Z6861 u116 116),Z2210,Z2210⟩,⟨Z3318,(R Z7518 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u12 Z565 12),Z5301,(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1557,Z5797,Z1557,Z1557⟩,⟨Z2404,(R Z6980 u116 116),Z2404,Z2404⟩,⟨Z3572,(R Z7763 u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z843 65),Z5425,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z6162 u116 116),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R Z2663 u116 116),(R Z7141 u108 108),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4683,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1124,(R Z5606 u96 96),Z1124,Z1124⟩,⟨Z2055,Z6741,Z2055,Z2055⟩,⟨(R u57 Z3020 57),(R Z7368 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z427 65),Z5042,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1377,Z5705,Z1377,Z1377⟩,⟨Z2244,Z6885,Z2244,Z2244⟩,⟨Z3382,(R Z7593 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R Z650 u69 69),(R Z5340 u96 96),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u65 Z1689 65),(R Z5822 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,(R (R Z7032 u108 108) u116 116),Z2472,Z2472⟩,⟨Z3642,(R Z7789 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u84 Z892 84),Z5445,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1829,(R Z6334 u108 108),Z1829,Z1829⟩,⟨(R u117 Z2748 117),(R Z7167 u108 108),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4947,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1207 u20 20),(R (R Z5624 u96 96) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2115 121),(R Z6777 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3071,Z7437,Z3071,Z3071⟩⟩,⟨⟨(R Z487 u76 76),(R Z5221 u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u12 Z1406 12),Z5741,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u12 Z2260 12),Z6902,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3447,Z7647,Z3447,Z3447⟩⟩,⟨⟨Z690,(R Z5362 u127 127),Z690,Z690⟩,⟨Z1740,(R Z5861 u127 127),Z1740,Z1740⟩,⟨(R u121 Z2547 121),(R Z7066 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3696,(R Z7821 u116 116),Z3696,Z3696⟩⟩,⟨⟨(R Z938 u20 20),(R Z5493 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1867 u116 116),(R Z6486 u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u126 Z2809 126),(R Z7223 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4195⟩⟩,⟨⟨⟨Z269,(R Z4985 u96 96),Z269,Z269⟩,⟨Z1288,(R Z5644 u96 96),Z1288,Z1288⟩,⟨Z2169,(R Z6837 u116 116),Z2169,Z2169⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7471,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u12 Z549 12),Z5256,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1481,(R Z5773 u127 127),Z1481,Z1481⟩,⟨(R Z2344 u125 125),Z6933,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3524,(R Z7719 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5401,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1760,Z6010,Z1760,Z1760⟩,⟨Z2613,(R Z7091 u108 108),Z2613,Z2613⟩,⟨Z3754,(R (R Z7849 u108 108) u116 116),Z3754,Z3754⟩⟩,⟨⟨(R u84 Z1010 84),(R Z5515 u96 96),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6590,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2888,(R Z7274 u108 108),Z2888,Z2888⟩,Z4359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4467 u96 96) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1097 u30 30),(R Z5589 u96 96),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1992 7),Z6715,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),(R Z7305 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z341 7),Z5021,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1341,Z5680,Z1341,Z1341⟩,⟨Z2226,Z6866,Z2226,Z2226⟩,⟨Z3325,(R Z7535 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z599,(R Z5312 u127 127),Z599,Z599⟩,⟨Z1571,Z5804,Z1571,Z1571⟩,⟨(R Z2423 u15 15),(R Z6999 u116 116),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3579,Z7771,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z851 65),(R Z5431 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6198,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2669,(R Z7148 u108 108),Z2669,Z2669⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4731 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1132 7),(R Z5610 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2073,Z6748,Z2073,Z2073⟩,⟨(R u57 Z3030 57),(R Z7392 u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u12 Z443 12),Z5049,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1389,Z5710,Z1389,Z1389⟩,⟨Z2248,Z6889,Z2248,Z2248⟩,⟨Z3388,Z7604,Z3388,Z3388⟩⟩,⟨⟨Z657,(R Z5344 u96 96),Z657,Z657⟩,⟨(R u65 Z1698 65),(R Z5836 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2501 u108 108) u128 128),Z7039,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3651,(R Z7796 u116 116),Z3651,Z3651⟩⟩,⟨⟨Z899,(R Z5453 u127 127),Z899,Z899⟩,⟨Z1833,Z6370,Z1833,Z1833⟩,⟨(R u117 Z2758 117),(R Z7184 u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3875⟩⟩,⟨⟨⟨Z141,(R Z4953 u96 96),Z141,Z141⟩,⟨(R u57 Z1239 57),(R Z5629 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),(R Z6789 u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3095 u58 58),(R Z7442 u116 116),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z491,(R Z5235 u96 96),Z491,Z491⟩,⟨(R u84 Z1422 84),Z5754,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2310,Z6914,Z2310,Z2310⟩,⟨Z3458,(R Z7663 u108 108),Z3458,Z3458⟩⟩,⟨⟨Z699,(R Z5372 u127 127),Z699,Z699⟩,⟨Z1746,(R Z5868 u127 127),Z1746,Z1746⟩,⟨Z2560,Z7072,Z2560,Z2560⟩,⟨Z3712,(R (R Z7828 u108 108) u116 116),Z3712,Z3712⟩⟩,⟨⟨Z943,(R Z5498 u127 127),Z943,Z943⟩,⟨Z1871,Z6522,Z1871,Z1871⟩,⟨(R u126 Z2816 126),Z7241,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4259⟩⟩,⟨⟨⟨Z293,(R (R Z4990 u96 96) u127 127),Z293,Z293⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5651 u96 96) u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2185 u108 108),Z6843,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3231,(R Z7479 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u12 Z553 12),Z5268,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1496 u125 125),(R Z5778 u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2380 126),Z6941,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3533,(R Z7729 u108 108),Z3533,Z3533⟩⟩,⟨⟨(R u79 Z754 79),Z5406,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1764,Z6070,Z1764,Z1764⟩,⟨Z2620,(R Z7114 u108 108),Z2620,Z2620⟩,Z3775⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R (R Z5520 u96 96) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1954,Z6618,Z1954,Z1954⟩,⟨Z2920,(R Z7279 u108 108),Z2920,Z2920⟩,Z4383⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4563,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1103,(R Z5593 u96 96),Z1103,Z1103⟩,⟨Z1998,(R Z6727 u108 108),Z1998,Z1998⟩,⟨(R u121 Z2963 121),Z7323,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z387,Z5029,Z387,Z387⟩,⟨Z1363,(R Z5692 u127 127),Z1363,Z1363⟩,⟨Z2235,(R Z6872 u116 116),Z2235,Z2235⟩,⟨Z3352,Z7549,Z3352,Z3352⟩⟩,⟨⟨(R Z625 u15 15),Z5320,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),Z5809,(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,⟨(R u79 Z2434 79),(R Z7012 u108 108),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3596,(R Z7778 u108 108),Z3596,Z3596⟩⟩,⟨⟨Z864,(R Z5435 u96 96),Z864,Z864⟩,⟨Z1821,Z6222,Z1821,Z1821⟩,⟨Z2677,(R Z7156 u116 116),Z2677,Z2677⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4930,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1143 7),(R Z5615 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2081 u72 72) u103 103),Z6755,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u57 Z3034 57),Z7406,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z459,Z5198,Z459,Z459⟩,⟨Z1393,Z5718,Z1393,Z1393⟩,⟨(R u12 Z2252 12),Z6893,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3428,(R Z7623 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5349 u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),(R Z5846 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2506 u108 108) u128 128),(R Z7049 u108 108),(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3675,(R Z7801 u116 116),Z3675,Z3675⟩⟩,⟨⟨(R u84 Z904 84),Z5466,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1837,(R Z6394 u116 116),Z1837,Z1837⟩,⟨(R (R u117 Z2767 117) u125 125),Z7193,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z4059⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z4965 u127 127),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R u121 Z1268 121),(R Z5633 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2140,(R Z6802 u108 108),Z2140,Z2140⟩,⟨(R (R Z3121 u108 108) u116 116),Z7456,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R Z519 u15 15),(R Z5239 u96 96),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R (R Z1443 u76 76) u96 96),Z5759,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6923,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3500,(R (R Z7683 u108 108) u116 116),Z3500,Z3500⟩⟩,⟨⟨Z703,Z5376,Z703,Z703⟩,⟨Z1752,Z5962,Z1752,Z1752⟩,⟨(R (R Z2585 u54 54) u58 58),Z7076,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3718,(R Z7833 u108 108),Z3718,Z3718⟩⟩,⟨⟨(R u84 Z997 84),(R Z5507 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u117 Z1905 117),Z6542,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2842,(R Z7253 u108 108),Z2842,Z2842⟩,Z4279⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z4996,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1319,Z5661,Z1319,Z1319⟩,⟨Z2189,Z6848,Z2189,Z2189⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7485 u108 108),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u12 Z557 12),Z5278,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u126 Z1535 126),Z5786,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2388 126),Z6951,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3547,(R Z7739 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u12 Z777 12),Z5415,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1782,Z6102,Z1782,Z1782⟩,⟨Z2637,Z7128,Z2637,Z2637⟩,Z3782⟩,⟨⟨Z1044,(R Z5531 u127 127),Z1044,Z1044⟩,⟨Z1963,Z6642,Z1963,Z1963⟩,⟨(R (R Z2930 u116 116) u128 128),(R (R Z7288 u108 108) u116 116),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩,(R Z4427 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4639,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1110,(R Z5598 u96 96),Z1110,Z1110⟩,⟨Z2044,Z6732,Z2044,Z2044⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7357,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z5037,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1373,(R Z5697 u127 127),Z1373,Z1373⟩,⟨(R Z2239 u108 108),(R (R Z6879 u108 108) u116 116),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3372,(R Z7557 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z635,(R Z5327 u96 96),Z635,Z635⟩,⟨(R Z1627 u30 30),(R Z5816 u127 127),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2459,(R Z7023 u108 108),Z2459,Z2459⟩,⟨Z3613,(R Z7783 u108 108),Z3613,Z3613⟩⟩,⟨⟨Z882,(R Z5440 u96 96),Z882,Z882⟩,⟨Z1825,Z6306,Z1825,Z1825⟩,⟨(R Z2689 u20 20),(R Z7163 u108 108),(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4940,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1182,(R Z5619 u96 96),Z1182,Z1182⟩,⟨(R u57 Z2095 57),(R Z6762 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3058 121),(R Z7421 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z483,(R Z5209 u96 96),Z483,Z483⟩,⟨Z1398,Z5736,Z1398,Z1398⟩,⟨Z2256,(R Z6897 u108 108),Z2256,Z2256⟩,⟨Z3441,(R Z7630 u116 116),Z3441,Z3441⟩⟩,⟨⟨Z680,Z5353,Z680,Z680⟩,⟨Z1724,Z5854,Z1724,Z1724⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7059,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3684,(R Z7814 u108 108),Z3684,Z3684⟩⟩,⟨⟨Z908,Z5479,Z908,Z908⟩,⟨Z1848,(R Z6434 u108 108),Z1848,Z1848⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7199,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,Z4099⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4981 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1276 121),(R Z5638 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6817,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3206 126),(R Z7466 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u79 Z538 79),(R Z5244 u96 96),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5768,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2332,(R Z6928 u108 108),Z2332,Z2332⟩,⟨Z3506,(R Z7708 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5388,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1756,Z5990,Z1756,Z1756⟩,⟨(R Z2608 u116 116),(R Z7080 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3737,(R Z7839 u108 108),Z3737,Z3737⟩⟩,⟨⟨(R u84 Z1002 84),(R Z5511 u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1925,(R Z6562 u116 116),Z1925,Z1925⟩,⟨(R u117 Z2852 117),Z7262,(R u117 Z2852 117),(R u117 Z2852 117)⟩,(R Z4319 u96 96)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5010,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1326,Z5666,Z1326,Z1326⟩,⟨Z2196,(R Z6854 u116 116),Z2196,Z2196⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7506,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u12 Z561 12),(R Z5291 u127 127),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u126 Z1546 126),Z5791,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2394 126),Z6972,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3566,(R Z7755 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z814 1),Z5419,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1790,Z6130,Z1790,Z1790⟩,⟨Z2658,Z7134,Z2658,Z2658⟩,Z3789⟩,⟨⟨(R u117 Z1058 117),Z5557,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1972,(R Z6674 u108 108),Z1972,Z1972⟩,⟨(R u57 Z2946 57),Z7294,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4443 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4459 u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1079,(R Z5586 u127 127),Z1079,Z1079⟩,⟨(R u7 Z1984 7),(R Z6702 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2952 121),Z7301,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z338 7),Z5016,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1338,Z5673,Z1338,Z1338⟩,⟨Z2212,Z6863,Z2212,Z2212⟩,⟨Z3319,(R Z7520 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u12 Z566 12),Z5305,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1560,Z5800,Z1560,Z1560⟩,⟨Z2407,(R Z6988 u108 108),Z2407,Z2407⟩,⟨Z3574,(R (R Z7764 u108 108) u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z845 65),Z5426,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1814 u67 67) u103 103),Z6166,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R Z2664 u116 116),(R Z7143 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4707 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1125,(R (R Z5607 u96 96) u127 127),Z1125,Z1125⟩,⟨Z2067,Z6743,Z2067,Z2067⟩,⟨(R u57 Z3021 57),(R Z7379 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z428 65),Z5044,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1381,(R Z5706 u127 127),Z1381,Z1381⟩,⟨Z2245,Z6886,Z2245,Z2245⟩,⟨Z3384,Z7598,Z3384,Z3384⟩⟩,⟨⟨Z652,(R Z5341 u96 96),Z652,Z652⟩,⟨(R u65 Z1692 65),Z5826,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2482,(R Z7033 u108 108),Z2482,Z2482⟩,⟨Z3645,(R Z7791 u108 108),Z3645,Z3645⟩⟩,⟨⟨(R u84 Z894 84),Z5447,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1830,Z6338,Z1830,Z1830⟩,⟨(R u117 Z2749 117),(R (R Z7168 u108 108) u116 116),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4950,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1221 84),(R Z5625 u96 96),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2117 121),Z6783,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 Z3088 64),Z7439,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R Z488 u76 76),(R Z5222 u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1407,(R Z5746 u127 127),Z1407,Z1407⟩,⟨(R u12 Z2261 12),Z6906,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3451,(R Z7648 u108 108),Z3451,Z3451⟩⟩,⟨⟨Z692,Z5363,Z692,Z692⟩,⟨Z1741,(R Z5862 u127 127),Z1741,Z1741⟩,⟨(R u121 Z2548 121),Z7067,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3707,(R Z7823 u108 108),Z3707,Z3707⟩⟩,⟨⟨(R Z940 u20 20),Z5494,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6494,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u126 Z2812 126),Z7224,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4227⟩⟩,⟨⟨⟨Z270,(R Z4986 u96 96),Z270,Z270⟩,⟨Z1290,(R Z5645 u96 96),Z1290,Z1290⟩,⟨Z2171,Z6839,Z2171,Z2171⟩,⟨(R u64 Z3219 64),(R Z7472 u116 116),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u12 Z550 12),(R Z5257 u127 127),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1487,Z5774,Z1487,Z1487⟩,⟨(R Z2345 u125 125),Z6937,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3527,(R Z7723 u108 108),Z3527,Z3527⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5402 u127 127),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1761,(R Z6014 u108 108),Z1761,Z1761⟩,⟨Z2614,Z7097,Z2614,Z2614⟩,⟨Z3756,(R Z7852 u116 116),Z3756,Z3756⟩⟩,⟨⟨(R u84 Z1013 84),(R Z5516 u96 96),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6602,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u64 Z2896 64),Z7275,(R u64 Z2896 64),(R u64 Z2896 64)⟩,(R Z4367 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4491,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5590 u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z6716,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),Z7308,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z342 7),Z5022,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1346,Z5685,Z1346,Z1346⟩,⟨Z2230,(R Z6867 u116 116),Z2230,Z2230⟩,⟨Z3326,Z7539,Z3326,Z3326⟩⟩,⟨⟨Z609,(R Z5314 u96 96),Z609,Z609⟩,⟨(R Z1574 u15 15),Z5805,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R Z2424 u15 15),Z7003,(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨Z3589,(R Z7772 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z853 65),(R Z5432 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1818,Z6202,Z1818,Z1818⟩,⟨Z2671,(R Z7150 u116 116),Z2671,Z2671⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4921,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1135 7),(R Z5611 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2077 u103 103),Z6749,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u57 Z3031 57),(R (R Z7393 u108 108) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u12 Z452 12),(R Z5050 u127 127),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1390,Z5712,Z1390,Z1390⟩,⟨(R u12 Z2249 12),Z6890,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3390,(R Z7608 u108 108),Z3390,Z3390⟩⟩,⟨⟨Z663,(R Z5345 u96 96),Z663,Z663⟩,⟨(R u65 Z1700 65),(R Z5837 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2503 u108 108) u128 128),Z7043,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3658,Z7798,Z3658,Z3658⟩⟩,⟨⟨(R u84 Z901 84),Z5455,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1834,Z6378,Z1834,Z1834⟩,⟨(R u117 Z2761 117),Z7190,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4957,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u57 Z1242 57),(R Z5630 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),Z6790,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),Z7448,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R Z492 u76 76),(R Z5236 u96 96),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1424,Z5755,Z1424,Z1424⟩,⟨Z2313,Z6917,Z2313,Z2313⟩,⟨Z3489,(R Z7669 u108 108),Z3489,Z3489⟩⟩,⟨⟨Z700,Z5373,Z700,Z700⟩,⟨Z1749,(R Z5872 u127 127),Z1749,Z1749⟩,⟨Z2576,Z7073,Z2576,Z2576⟩,⟨Z3713,(R Z7829 u108 108),Z3713,Z3713⟩⟩,⟨⟨(R u84 Z945 84),Z5500,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1873,(R Z6526 u116 116),Z1873,Z1873⟩,⟨(R u126 Z2818 126),(R Z7244 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4263 u96 96)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4992,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5652 u96 96) u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2186 u108 108),(R Z6844 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3237 u61 61),(R Z7481 u116 116),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u12 Z554 12),Z5270,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R Z1498 u125 125),Z5780,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2382 126),(R Z6942 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3534,Z7733,Z3534,Z3534⟩⟩,⟨⟨Z758,(R Z5407 u127 127),Z758,Z758⟩,⟨Z1765,Z6074,Z1765,Z1765⟩,⟨Z2623,Z7118,Z2623,Z2623⟩,Z3776⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z5522,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1955,(R Z6622 u116 116),Z1955,Z1955⟩,⟨(R (R Z2925 u116 116) u128 128),Z7280,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩,Z4387⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4587 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1104,(R Z5595 u96 96),Z1104,Z1104⟩,⟨Z2030,Z6728,Z2030,Z2030⟩,⟨(R (R u121 Z2964 121) u125 125),Z7337,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z5034,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1364,Z5693,Z1364,Z1364⟩,⟨(R Z2236 u108 108),(R Z6874 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3353,(R Z7550 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z629 79),Z5322,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1611,(R Z5810 u127 127),Z1611,Z1611⟩,⟨(R u79 Z2440 79),(R Z7018 u108 108),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3609,Z7779,Z3609,Z3609⟩⟩,⟨⟨Z869,(R Z5436 u96 96),Z869,Z869⟩,⟨Z1822,(R Z6226 u116 116),Z1822,Z1822⟩,⟨Z2678,Z7158,Z2678,Z2678⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4935,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1146 7),(R (R Z5616 u96 96) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,Z6757,Z2083,Z2083⟩,⟨(R u121 Z3046 121),(R Z7407 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z472,Z5206,Z472,Z472⟩,⟨Z1394,Z5723,Z1394,Z1394⟩,⟨Z2253,Z6894,Z2253,Z2253⟩,⟨Z3430,(R Z7627 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5350 u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1712,Z5850,Z1712,Z1712⟩,⟨(R u57 Z2509 57),(R Z7051 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3677,(R Z7808 u108 108),Z3677,Z3677⟩⟩,⟨⟨(R u84 Z905 84),Z5471,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1838,Z6418,Z1838,Z1838⟩,⟨(R (R u117 Z2769 117) u125 125),Z7195,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z4063⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4966 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1270 121),(R Z5635 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2145,Z6811,Z2145,Z2145⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z7457 u108 108),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z531 79),(R Z5240 u96 96),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1447,(R Z5760 u127 127),Z1447,Z1447⟩,⟨(R (R Z2320 u46 46) u61 61),Z6924,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3501,(R Z7684 u108 108),Z3501,Z3501⟩⟩,⟨⟨Z704,Z5377,Z704,Z704⟩,⟨Z1753,Z5970,Z1753,Z1753⟩,⟨(R (R Z2586 u54 54) u58 58),Z7077,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3719,Z7834,Z3719,Z3719⟩⟩,⟨⟨(R u84 Z998 84),(R Z5508 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u117 Z1914 117),Z6550,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2843,(R Z7255 u116 116),Z2843,Z2843⟩,Z4291⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5000,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1320,(R Z5662 u127 127),Z1320,Z1320⟩,⟨Z2191,Z6849,Z2191,Z2191⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7486 u116 116),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u12 Z558 12),Z5283,(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R u126 Z1536 126),(R Z5787 u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2390 126),(R Z6955 u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3550,(R Z7750 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u79 Z788 79),(R Z5416 u127 127),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1787,Z6114,Z1787,Z1787⟩,⟨Z2639,Z7130,Z2639,Z2639⟩,Z3783⟩,⟨⟨(R Z1046 u53 53),Z5540,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1965,(R Z6646 u116 116),Z1965,Z1965⟩,⟨(R u57 Z2940 57),(R Z7289 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4431 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4647 u127 127),Z35,Z35⟩,⟨Z1113,(R Z5599 u96 96),Z1113,Z1113⟩,⟨Z2047,Z6733,Z2047,Z2047⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7358 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z5039,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1374,Z5699,Z1374,Z1374⟩,⟨(R Z2240 u108 108),(R Z6881 u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3373,(R Z7561 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z637 79),Z5330,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1659,Z5817,Z1659,Z1659⟩,⟨Z2461,Z7026,Z2461,Z2461⟩,⟨Z3619,(R Z7785 u116 116),Z3619,Z3619⟩⟩,⟨⟨Z884,(R Z5441 u96 96),Z884,Z884⟩,⟨Z1826,Z6310,Z1826,Z1826⟩,⟨(R Z2690 u20 20),Z7164,(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4942,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1197,(R Z5620 u96 96),Z1197,Z1197⟩,⟨(R u57 Z2097 57),Z6764,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3059 121),Z7427,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z484,Z5213,Z484,Z484⟩,⟨(R u12 Z1400 12),(R Z5737 u127 127),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u12 Z2257 12),Z6898,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3443,Z7631,Z3443,Z3443⟩⟩,⟨⟨Z684,Z5356,Z684,Z684⟩,⟨Z1726,Z5855,Z1726,Z1726⟩,⟨(R u121 Z2541 121),Z7060,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3689,Z7818,Z3689,Z3689⟩⟩,⟨⟨Z910,(R Z5480 u127 127),Z910,Z910⟩,⟨Z1851,(R Z6442 u116 116),Z1851,Z1851⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7200 u116 116),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,Z4111⟩⟩,⟨⟨⟨Z247,(R Z4982 u96 96),Z247,Z247⟩,⟨(R u121 Z1277 121),(R Z5640 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2160 u58 58),Z6819,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3207 126),Z7468,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z5245 u96 96),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5769,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2336,(R Z6930 u116 116),Z2336,Z2336⟩,⟨Z3517,(R Z7714 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5389 u127 127),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1757,Z5994,Z1757,Z1757⟩,⟨(R Z2610 u116 116),Z7081,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3738,(R Z7843 u108 108),Z3738,Z3738⟩⟩,⟨⟨(R u84 Z1004 84),(R Z5512 u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1928,Z6566,Z1928,Z1928⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),(R Z7263 u116 116),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,Z4331⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),Z5012,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1328,Z5669,Z1328,Z1328⟩,⟨Z2198,Z6856,Z2198,Z2198⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7508 u108 108),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u12 Z562 12),Z5296,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R Z1547 u96 96),Z5794,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2396,Z6976,Z2396,Z2396⟩,⟨Z3568,(R Z7759 u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u1 Z817 1),Z5421,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1793,Z6138,Z1793,Z1793⟩,⟨(R Z2660 u116 116),(R Z7135 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3792⟩,⟨⟨(R u117 Z1067 117),(R Z5558 u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1973,(R Z6682 u116 116),Z1973,Z1973⟩,⟨(R u57 Z2947 57),Z7296,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4445 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25671 ok25671)
