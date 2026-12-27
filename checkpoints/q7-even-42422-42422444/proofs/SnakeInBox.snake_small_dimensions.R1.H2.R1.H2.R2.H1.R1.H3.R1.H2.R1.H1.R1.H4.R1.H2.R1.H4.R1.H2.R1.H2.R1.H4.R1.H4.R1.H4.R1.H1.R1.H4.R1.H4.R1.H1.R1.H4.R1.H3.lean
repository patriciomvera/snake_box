import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1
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
private def s28647 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85769960734748) (lf 90117) (lf 90117)) (node (lf 90068884478223274941366282) (lf 1103464381473275916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1513254010252525584) (lf 7453250299084138692628) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 3277083)) (node (node (lf 385041) (lf 1144013269854847028) (lf 385041) (lf 385041)) (node (lf 1482805) (lf 1130500273828397082) (lf 1482805) (lf 1482805)) (node (lf 15772459235) (lf 7453340377673756033056) (lf 15772459235) (lf 15772459235)) (lf 3195205)) (node (node (lf 10404224881745549475850) (lf 102260219052090) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1414164371814563866) (lf 1130534359763107882) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15906676909) (lf 855785091249979448) (lf 15906676909) (lf 15906676909)) (lf 3252619)) (node (node (lf 6644097059) (lf 981896877006602316) (lf 6644097059) (lf 6644097059)) (node (lf 11953940565911115702276) (lf 882780299124572168) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 2007277) (lf 1144016568389681176))) (node (node (node (lf 1597603) (lf 6863008545114027376684) (lf 1597603) (lf 1597603)) (node (lf 1351106279510458404) (lf 1103464382010146836) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 186922681647124) (lf 8191264177221939052564) (lf 186922681647124) (lf 186922681647124)) (lf 3309861)) (node (node (lf 1812111379) (lf 1053941276905127988) (lf 1812111379) (lf 1812111379)) (node (lf 9002839869819446395028) (lf 1103483074513403936) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1099008066820260004) (lf 7453340379872779288612) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3539277)) (node (node (lf 18143888236557) (lf 9371927876426256826426) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 1130512370872401982) (lf 1564735) (lf 1564735)) (node (lf 1949872) (lf 909835981749305414) (lf 1949872) (lf 1949872)) (lf 94566053412875)) (node (node (lf 10773132750418740527108) (lf 125352379449430) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15503777987) (lf 666609716033650700) (lf 15503777987) (lf 15503777987)) (lf 1148555359906676926) (lf 119854821228568))) (node (node (node (lf 10000375941) (lf 1053936877918748716) (lf 10000375941) (lf 10000375941)) (node (lf 3288719403) (lf 1130525562193559572) (lf 3288719403) (lf 3288719403)) (node (lf 9224371956933029675162) (lf 855766397941694486) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3211569)) (node (node (lf 83418980840614172431630340) (lf 981884780365217846) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104703966975552176150) (lf 1130504672546062372) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1108016365720846534) (lf 828753596270444582) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3490139)) (node (node (lf 121506572181645) (lf 1144026463994478656) (lf 121506572181645) (lf 121506572181645)) (node (lf 139650796044470) (lf 138003608223824) (lf 139650796044470) (lf 139650796044470)) (lf 2023603) (lf 8053751819)) (node (node (lf 8412526040113556504708) (lf 1144042956669255786) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 129207314784459) (lf 6789149493632830849036) (lf 129207314784459) (lf 129207314784459)) (lf 3178761) (lf 8486313007608072929308))) (node (node (node (lf 1122437) (lf 8043600170231632674868) (lf 1122437) (lf 1122437)) (node (lf 1450157) (lf 1130504671606538262) (lf 1450157) (lf 1450157)) (node (lf 17114587355) (lf 7231979445490303877146) (lf 17114587355) (lf 17114587355)) (lf 3277113)) (node (node (lf 12215050386) (lf 8412697182392592056374) (lf 12215050386) (lf 12215050386)) (node (lf 35737953558553) (lf 1103492970520854566) (lf 35737953558553) (lf 35737953558553)) (node (lf 131407411962059) (lf 855777394668585002) (lf 131407411962059) (lf 131407411962059)) (lf 3342697)) (node (node (lf 1827007) (lf 1053962166686400576) (lf 1827007) (lf 1827007)) (node (lf 13624713411) (lf 7453160220494521352200) (lf 13624713411) (lf 13624713411)) (lf 7986798679) (lf 98960341893144)) (node (node (lf 12416508041) (lf 1103483072902791176) (lf 12416508041) (lf 12416508041)) (node (lf 1062970472097464516) (lf 909804097522712588) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 3293455) (lf 85767544635420)))) (node (node (node (node (lf 155659) (lf 8634103132980131954716) (lf 155659) (lf 155659)) (node (lf 102815948431523) (lf 1130491476795719692) (lf 102815948431523) (lf 102815948431523)) (node (lf 1728595) (lf 7305739396888977145876) (lf 1728595) (lf 1728595)) (lf 3490077)) (node (node (lf 1140957193) (lf 1035926877187506228) (lf 1140957193) (lf 1140957193)) (node (lf 1387139475112869908) (lf 1130514567479771162) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 15504007363) (lf 909815091028377632) (lf 15504007363) (lf 15504007363)) (lf 3211591)) (node (node (lf 10537361555) (lf 1035930175722225722) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029098) (lf 1130525564072607792) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 61030076833871) (lf 8781541992974418231352) (lf 61030076833871) (lf 61030076833871)) (lf 3473785)) (node (node (lf 12013838499) (lf 1053954471044661324) (lf 12013838499) (lf 12013838499)) (node (lf 13758931077) (lf 5534689831825006821388) (lf 13758931077) (lf 13758931077)) (lf 1941693) (lf 125351036977176))) (node (node (node (lf 1409359877) (lf 9371765739143089799212) (lf 1409359877) (lf 1409359877)) (node (lf 103915728511147) (lf 1130491477332590612) (lf 103915728511147) (lf 103915728511147)) (node (lf 12618104422856248672278) (lf 7453205264187376533526) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3260711)) (node (node (lf 12013707411) (lf 7527109351664846848054) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930803) (lf 1130512368859136032) (lf 34638441930803) (lf 34638441930803)) (node (lf 1892455) (lf 909817290051633188) (lf 1892455) (lf 1892455)) (lf 3260753)) (node (node (lf 1279039888305635340) (lf 1035930176930496570) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356211759) (lf 1130525565012131902) (lf 35738356211759) (lf 35738356211759)) (lf 811091) (lf 1144014369366392843)) (node (node (lf 15369281699) (lf 1026940569861783642) (lf 15369281699) (lf 15369281699)) (node (lf 1630345) (lf 5682272791614206427148) (lf 1630345) (lf 1630345)) (lf 3162371) (lf 1144040757645852696))) (node (node (node (lf 13221666949) (lf 1053936877918912556) (lf 13221666949) (lf 13221666949)) (node (lf 3154468903) (lf 1103466581167652886) (lf 3154468903) (lf 3154468903)) (node (lf 1810651) (lf 7453376400973216923670) (lf 1810651) (lf 1810651)) (lf 3326257)) (node (node (lf 85771907383428) (lf 100063611715638) (lf 85771907383428) (lf 85771907383428)) (node (lf 100617327796375) (lf 1130514568150859812) (lf 100617327796375) (lf 100617327796375)) (node (lf 66527500755045) (lf 7231979452087373643814) (lf 66527500755045) (lf 66527500755045)) (lf 3318163)) (node (node (lf 8117414157133615939724) (lf 126450682986560) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738356162593) (lf 138004682096744) (lf 35738356162593) (lf 35738356162593)) (lf 1859795) (lf 139646433427467)) (node (node (lf 10847144912192639614982) (lf 1130484879457419272) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128657491853515) (lf 765688909446594572) (lf 128657491853515) (lf 128657491853515)) (lf 3293449) (lf 819740898383806492))) (node (node (node (lf 614411) (lf 9371765743541136310324) (lf 614411) (lf 614411)) (node (lf 3959873587) (lf 1130514567211335702) (lf 3959873587) (lf 3959873587)) (node (lf 1826977) (lf 909811792493494298) (lf 1826977) (lf 1826977)) (lf 3473723)) (node (node (lf 18143619768329) (lf 9371927874227233570870) (lf 18143619768329) (lf 18143619768329)) (node (lf 66524816023605) (lf 137999850209318) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224444023324234498218) (lf 8191264189316566958122) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3457387)) (node (node (lf 35736342732817) (lf 1053967664244621376) (lf 35736342732817) (lf 35736342732817)) (node (lf 14161600707) (lf 7453205256490795139080) (lf 14161600707) (lf 14161600707)) (lf 17114783927) (lf 1053941275965161496)) (node (node (lf 12416589961) (lf 1103489669972656136) (lf 12416589961) (lf 12416589961)) (node (lf 8707854107422429315212) (lf 7010456383720266088468) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3227925) (lf 1053928081825726492)))) (node (node (node (node (lf 548883) (lf 9371981903129110954012) (lf 548883) (lf 548883)) (node (lf 128655344107691) (lf 1130496974353940492) (lf 128655344107691) (lf 128655344107691)) (node (lf 6107619411) (lf 828743702276407316) (lf 6107619411) (lf 6107619411)) (lf 3244321)) (node (node (lf 2214731785) (lf 981883680853770292) (lf 2214731785) (lf 2214731785)) (node (lf 103915996995749) (lf 1130534358689366042) (lf 103915996995749) (lf 103915996995749)) (node (lf 1876069) (lf 6789149506826970382372) (lf 1876069) (lf 1876069)) (lf 3342663)) (node (node (lf 120409073885339) (lf 918836586618650682) (lf 120409073885339) (lf 120409073885339)) (node (lf 9224227823600260169882) (lf 1130512370469748792) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040943847) (lf 7305793463174249873470) (lf 16040943847) (lf 16040943847)) (lf 3416479)) (node (node (lf 15235113123) (lf 119854821228628) (lf 15235113123) (lf 15235113123)) (node (lf 47834057990211) (lf 6124985642184786214924) (lf 47834057990211) (lf 47834057990211)) (lf 8523735135) (lf 139646432968728))) (node (node (node (lf 2483134469) (lf 837764096744439852) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511117) (lf 1130496974890811412) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232909905947) (lf 7453232285785140805654) (lf 52232909905947) (lf 52232909905947)) (lf 3195179)) (node (node (lf 7748434236364146507923) (lf 8412553067204515938358) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508503) (lf 137999447359520) (lf 65424767508503) (lf 65424767508503)) (node (lf 57731273252903) (lf 6789167522324991524902) (lf 57731273252903) (lf 57731273252903)) (lf 3424597)) (node (node (lf 88521223397517) (lf 1144016568390189114) (lf 88521223397517) (lf 88521223397517)) (node (lf 11732417495893935570990) (lf 138001997496390) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 2023669) (lf 5637668875)) (node (node (lf 15369347237) (lf 9371999951612480929882) (lf 15369347237) (lf 15369347237)) (node (lf 58829979623499) (lf 675616915288408076) (lf 58829979623499) (lf 58829979623499)) (lf 3252619) (lf 774704902110019612))) (node (node (node (lf 319495) (lf 1026915281094344748) (lf 319495) (lf 319495)) (node (lf 7449468967) (lf 1103472078725873686) (lf 7449468967) (lf 7449468967)) (node (lf 1810589) (lf 7010483408616565243930) (lf 1810589) (lf 1810589)) (lf 3473717)) (node (node (lf 98966516703364) (lf 1026920777310175286) (lf 98966516703364) (lf 98966516703364)) (node (lf 9076653869361651925142) (lf 1130534359360454692) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 197920146923620) (lf 7453376409769309945894) (lf 197920146923620) (lf 197920146923620)) (lf 3391845)) (node (node (lf 1319063) (lf 119852807929920) (lf 1319063) (lf 1319063)) (node (lf 4362543137) (lf 630578719991365640) (lf 4362543137) (lf 4362543137)) (lf 2007269) (lf 1026906483658555416)) (node (node (lf 15503515811) (lf 1103469878763061256) (lf 15503515811) (lf 15503515811)) (node (lf 44535388921925) (lf 828739302619283468) (lf 44535388921925) (lf 44535388921925)) (lf 3244301) (lf 8633895967397272535068))) (node (node (node (lf 81000833945388945089052676) (lf 918833285130879028) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550840499) (lf 134700241584150) (lf 12550840499) (lf 12550840499)) (node (lf 6913040483) (lf 6789149504627947126816) (lf 6913040483) (lf 6913040483)) (lf 3211583)) (node (node (lf 31338296188949) (lf 9371972910223507357750) (lf 31338296188949) (lf 31338296188949)) (node (lf 11511308769138242404376) (lf 1130507971483648042) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1941739) (lf 7453367408067613327408) (lf 1941739) (lf 1941739)) (lf 3309935)) (node (node (lf 1297071879269613584) (lf 126451891093568) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 8338874188302428700867) (lf 7453232278088559411208) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1693419988264484920) (lf 100059853537304)) (node (node (lf 101166211170440) (lf 1130514566271811592) (lf 101166211170440) (lf 101166211170440)) (node (lf 6376005711) (lf 7453205263087864905748) (lf 6376005711) (lf 6376005711)) (lf 3227927) (lf 918820093944234012)))) (node (node (node (node (lf 1335429) (lf 810742495222071340) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 1130514566540247052) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569875) (lf 855765300040679444) (lf 14698569875) (lf 14698569875)) (lf 3522851)) (node (node (lf 5436088337) (lf 1026919679140855860) (lf 5436088337) (lf 5436088337)) (node (lf 101716973625493) (lf 1130494776672829472) (lf 101716973625493) (lf 101716973625493)) (node (lf 1603338648727339044) (lf 7453277329477995986980) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3375437)) (node (node (lf 120409073868947) (lf 102262635151418) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685058221) (lf 1130525564609478712) (lf 12685058221) (lf 12685058221)) (node (lf 139654017663206) (lf 909831583702794302) (lf 139654017663206) (lf 139654017663206)) (lf 8053260295)) (node (node (lf 55528357404707) (lf 1144040757645852756) (lf 55528357404707) (lf 55528357404707)) (node (lf 12027664488512300269574) (lf 7010429357724455305228) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 140203773386943) (lf 8053751832))) (node (node (node (lf 4630814725) (lf 94563771875372) (lf 4630814725) (lf 4630814725)) (node (lf 8707709976289488486564) (lf 1130507970007253012) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1558295504352788506) (lf 7453313350578433622038) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3375405)) (node (node (lf 46732801155093) (lf 9371783759039157452854) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424633159703) (lf 1130494776941264932) (lf 65424633159703) (lf 65424633159703)) (node (lf 131407143526567) (lf 7010591501604692099110) (lf 131407143526567) (lf 131407143526567)) (lf 3359063)) (node (node (lf 121506840682645) (lf 1026932871938015296) (lf 121506840682645) (lf 121506840682645)) (node (lf 12819325111) (lf 134703731048522) (lf 12819325111) (lf 12819325111)) (lf 2007219) (lf 128649974513675)) (node (node (lf 99517413499013) (lf 9371999957110039068772) (lf 99517413499013) (lf 99517413499013)) (node (lf 99740291179273090748661770) (lf 7010483400919983849484) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3318163) (lf 9371720694350722990108))) (node (node (node (lf 9739988966106397196292) (lf 9371999926323713490988) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1369121227842879504) (lf 1103475377260806166) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 69825364451415) (lf 7453232287984164061210) (lf 69825364451415) (lf 69825364451415)) (lf 3408183)) (node (node (lf 10256777027746147745798) (lf 981884780365398070) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1515577) (lf 1130504672680280102) (lf 1515577) (lf 1515577)) (node (lf 1630363545429098538) (lf 7453277332776530870314) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3539301)) (node (node (lf 1564827) (lf 8053768256) (lf 1564827) (lf 1564827)) (node (lf 4765294659) (lf 7010429355525432049672) (lf 4765294659) (lf 4765294659)) (lf 8121147495) (lf 94562295316504)) (node (node (lf 12416508069) (lf 1103473177297993736) (lf 12416508069) (lf 12416508069)) (node (lf 1495237412451287052) (lf 855760901994168332) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3162383) (lf 7527109337371195686940))) (node (node (node (lf 112160656171140) (lf 1026919677798383668) (lf 112160656171140) (lf 112160656171140)) (node (lf 12282388643) (lf 1130491477735243802) (lf 12282388643) (lf 12282388643)) (node (lf 7181492323) (lf 7010591498306157215776) (lf 7181492323) (lf 7181492323)) (lf 3350935)) (node (node (lf 10330428896601853558792) (lf 1053942376416755766) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 34638576050203) (lf 1130514568553513002) (lf 34638576050203) (lf 34638576050203)) (node (lf 1941733) (lf 7231979461982978293816) (lf 1941733) (lf 1941733)) (lf 3424627)) (node (node (lf 2617548835) (lf 139646433427520) (lf 2617548835) (lf 2617548835)) (node (lf 55531042086981) (lf 7453313342881852227592) (lf 55531042086981) (lf 55531042086981)) (lf 2056379) (lf 100063611633688)) (node (node (lf 32438747504683) (lf 134699302060040) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731147) (lf 6789149498030877360148) (lf 7449731147) (lf 7449731147)) (lf 3522841) (lf 1053928081825890332))))) (node (node (node (node (node (lf 155653) (lf 8486484144393913319452) (lf 155653) (lf 155653)) (node (lf 90068884532267570048622602) (lf 1130485979237498892) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1513254010252525584) (lf 6789194534027151147028) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 3293467)) (node (node (lf 385031) (lf 8633995059783214399540) (lf 385031) (lf 385031)) (node (lf 31339638579237) (lf 1130504671874973722) (lf 31339638579237) (lf 31339638579237)) (node (lf 15369789635) (lf 855771895499833376) (lf 15369789635) (lf 15369789635)) (lf 3227973)) (node (node (lf 10404368996933625331722) (lf 102260353269818) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1414162721943142426) (lf 1130504673351368752) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15906480301) (lf 7453367412465659838520) (lf 15906480301) (lf 15906480301)) (lf 3375481)) (node (node (lf 87650737709102135901454371) (lf 1026932873280389196) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13758931139) (lf 909801896888844296) (lf 13758931139) (lf 13758931139)) (lf 2007261) (lf 112155286831128))) (node (node (node (lf 106663500726404) (lf 819749694476828716) (lf 106663500726404) (lf 106663500726404)) (node (lf 1351104630041640972) (lf 1130485979774369812) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1531270608053633044) (lf 909808495569223700) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3162407)) (node (node (lf 1812127763) (lf 9371999930721760002100) (lf 1812127763) (lf 1812127763)) (node (lf 9002857884217955877012) (lf 1130504672277626912) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1099004218327990436) (lf 855774096133701668) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3178833)) (node (node (lf 15944730714125) (lf 1026922977675739194) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244535) (lf 1103492972131467326) (lf 35738356244535) (lf 35738356244535)) (node (lf 1933488) (lf 999910174259544138) (lf 1933488) (lf 1933488)) (lf 98960341893131)) (node (node (lf 10773348923200854310916) (lf 1144040757645852758) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15436669122) (lf 8191020978444014092300) (lf 15436669122) (lf 15436669122)) (lf 1040505) (lf 125352379449368))) (node (node (node (lf 11074117765) (lf 94566053576748) (lf 11074117765) (lf 11074117765)) (node (lf 3288719399) (lf 134700107366420) (lf 3288719399) (lf 3288719399)) (node (lf 9224371956933029609626) (lf 855766399552307222) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244337)) (node (node (lf 99516339626131) (lf 1026920777310011446) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407757334) (lf 1130507971080994852) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108016365720846502) (lf 8191183122324250886182) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3539291)) (node (node (lf 6936696433977169445004) (lf 5772050496) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738356228145) (lf 16442523728) (lf 35738356228145) (lf 35738356228145)) (lf 2056419) (lf 119854821228555)) (node (node (lf 56628540203047) (lf 1103458883646619656) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314768067) (lf 7453232280287582666764) (lf 129207314768067) (lf 129207314768067)) (lf 3211529) (lf 810733702887145500))) (node (node (node (lf 106507) (lf 8486322028001467220020) (lf 106507) (lf 106507)) (node (lf 1466419) (lf 1130507970141470742) (lf 1466419) (lf 1466419)) (node (lf 1827035) (lf 7453340374375221149722) (lf 1827035) (lf 1827035)) (lf 3359035)) (node (node (lf 18143619768341) (lf 8486484158687564480566) (lf 18143619768341) (lf 18143619768341)) (node (lf 66524816023607) (lf 1130514568285077542) (lf 66524816023607) (lf 66524816023607)) (node (lf 131407411765419) (lf 7453367404769078444074) (lf 131407411765419) (lf 131407411765419)) (lf 3359083)) (node (node (lf 999903581619568790) (lf 119854821228608) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 14161584323) (lf 675614717875765256) (lf 14161584323) (lf 14161584323)) (lf 7986798647) (lf 918833285130780696)) (node (node (lf 12416589989) (lf 1130504670667014152) (lf 12416589989) (lf 12416589989)) (node (lf 990904631520952460) (lf 76972793921548) (lf 990904631520952460) (lf 990904631520952460)) (lf 3326223) (lf 85767678853148)))) (node (node (node (node (lf 286731) (lf 1026906485001322524) (lf 286731) (lf 286731)) (node (lf 129205167038635) (lf 1130493675819008012) (lf 129205167038635) (lf 129205167038635)) (node (lf 5839167571) (lf 7453313349478921994260) (lf 5839167571) (lf 5839167571)) (lf 3522845)) (node (node (lf 2214731789) (lf 1053941275965423668) (lf 2214731789) (lf 2214731789)) (node (lf 1387137825643986964) (lf 137999044706330) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15772442819) (lf 8191264183819008819232) (lf 15772442819) (lf 15772442819)) (lf 3227975)) (node (node (lf 12550643867) (lf 1053944574500143162) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150620029082) (lf 1130507972423172152) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69826438324303) (lf 909828285167910968) (lf 69826438324303) (lf 69826438324303)) (lf 3539321)) (node (node (lf 15235063971) (lf 9371999943915899535436) (lf 15235063971) (lf 15235063971)) (node (lf 15369543813) (lf 5682263784414951669772) (lf 15369543813) (lf 15369543813)) (lf 1810621) (lf 126450682822680))) (node (node (node (lf 2483101701) (lf 837764092986343468) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292621) (lf 1103472078591655956) (lf 97318390292621) (lf 97318390292621)) (node (lf 12618104419007622332438) (lf 720658410730946582) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3309863)) (node (node (lf 14161191059) (lf 837769591886659638) (lf 14161191059) (lf 14161191059)) (node (lf 34638441930791) (lf 1103492970118201376) (lf 34638441930791) (lf 34638441930791)) (node (lf 61029942616135) (lf 8191264186018032074788) (lf 61029942616135) (lf 61029942616135)) (lf 3342673)) (node (node (lf 1279038238836817932) (lf 9371981919621785370682) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 69823350956087) (lf 138001460822078) (lf 69823350956087) (lf 69823350956087)) (lf 811059) (lf 102262634921995)) (node (node (lf 125905692565667) (lf 8634112174264247173210) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613961) (lf 6124994649384040972300) (lf 1613961) (lf 1613961)) (lf 3187075) (lf 128650914381848))) (node (node (node (lf 13221798021) (lf 94566053740588) (lf 13221798021) (lf 13221798021)) (node (lf 4228243499) (lf 1130488178931875862) (lf 4228243499) (lf 4228243499)) (node (lf 14832853197) (lf 909809593470238742) (lf 14832853197) (lf 14832853197)) (lf 3375413)) (node (node (lf 98966516703378) (lf 1144014369366474806) (lf 98966516703378) (lf 98966516703378)) (node (lf 135801968320663) (lf 1103503965503078436) (lf 135801968320663) (lf 135801968320663)) (node (lf 197919140266084) (lf 7453340380972290916390) (lf 197919140266084) (lf 197919140266084)) (lf 3342687)) (node (node (lf 8117414155484147122316) (lf 128649974677568) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592305) (lf 5460866824533992112136) (lf 4362592305) (lf 4362592305)) (lf 1859763) (lf 810733698323546136)) (node (node (lf 10847144912193109417990) (lf 1103464381204840456) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1053962173263995074) (lf 7453277316283856453644) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 3326217) (lf 7527091322972686172188))) (node (node (node (lf 1155085) (lf 837768491032854580) (lf 1155085) (lf 1155085)) (node (lf 3959840803) (lf 134700241387542) (lf 3959840803) (lf 3959840803)) (node (lf 1810593) (lf 8191264180520473935898) (lf 1810593) (lf 1810593)) (lf 3506491)) (node (node (lf 31338296188951) (lf 8486529194683838267446) (lf 31338296188951) (lf 31338296188951)) (node (lf 66524279119897) (lf 1130534359494672422) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224444023324234301610) (lf 909820590197129258) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539307)) (node (node (lf 35736342700049) (lf 125352379449408) (lf 35736342700049) (lf 35736342700049)) (node (lf 15235342531) (lf 720650714149552136) (lf 15235342531) (lf 15235342531)) (lf 16577781943) (lf 98964099989528)) (node (node (lf 828759099600830600) (lf 1103490769484300296) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1062970472097415308) (lf 7453178241490100633620) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3293461) (lf 85769960554524)))) (node (node (node (node (lf 548899) (lf 1053928082765594652) (lf 548899) (lf 548899)) (node (lf 1053944578930204834) (lf 1130500272888872972) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5839151171) (lf 7231979442191768993812) (lf 5839151171) (lf 5839151171)) (lf 3277089)) (node (node (lf 3288473609) (lf 98964100268084) (lf 3288473609) (lf 3288473609)) (node (lf 103915996995733) (lf 1103472079396962336) (lf 103915996995733) (lf 103915996995733)) (node (lf 57731139264581) (lf 7010510435711887654948) (lf 57731139264581) (lf 57731139264581)) (lf 3162443)) (node (node (lf 12550627475) (lf 102262635135034) (lf 12550627475) (lf 12550627475)) (node (lf 12685107381) (lf 1103492971728814136) (lf 12685107381) (lf 12685107381)) (node (lf 17114718443) (lf 7453367415764194721854) (lf 17114718443) (lf 17114718443)) (lf 3383707)) (node (node (lf 8338730055520019054755) (lf 1053967664244621396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630151012419) (lf 6272559594774731063308) (lf 56630151012419) (lf 56630151012419)) (lf 8523735103) (lf 112158239719448))) (node (node (node (lf 4630618117) (lf 9371783753541599313964) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577741) (lf 1130500273425743892) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232909840411) (lf 7453250300183650320406) (lf 52232909840411) (lf 52232909840411)) (lf 3244331)) (node (node (lf 1220629) (lf 8486340043499488362550) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 1130525562998865952) (lf 30239992635415) (lf 30239992635415)) (node (lf 61029808136231) (lf 7453250308979743342630) (lf 61029808136231) (lf 61029808136231)) (lf 3473749)) (node (node (lf 86322065875085) (lf 112155823800384) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732696719620923932718) (lf 1130525565549002822) (lf 11732696719620923932718) (lf 11732696719620923932718)) (lf 2056437) (lf 119852807749643)) (node (node (lf 12148056197) (lf 1144034160576233562) (lf 12148056197) (lf 12148056197)) (node (lf 58829979639883) (lf 675616916899020812) (lf 58829979639883) (lf 58829979639883)) (lf 3260675) (lf 774704903452196892))) (node (node (node (lf 581639) (lf 1035922480349102124) (lf 581639) (lf 581639)) (node (lf 7449600047) (lf 1130493676490096662) (lf 7449600047) (lf 7449600047)) (node (lf 14832738461) (lf 7453205266386399789082) (lf 14832738461) (lf 14832738461)) (lf 3506485)) (node (node (lf 1237015) (lf 1053942375477051446) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 1130496976098770982) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1925227) (lf 909818389563260966) (lf 1925227) (lf 1925227)) (lf 3424613)) (node (node (lf 1564833) (lf 125351037157440) (lf 1564833) (lf 1564833)) (node (lf 4362477601) (lf 6051198663690790535176) (lf 4362477601) (lf 4362477601)) (lf 2007221) (lf 1035913683047514136)) (node (node (lf 15503646887) (lf 1130491476527284232) (lf 15503646887) (lf 15503646887)) (node (lf 44535388921869) (lf 828739304229896204) (lf 44535388921869) (lf 44535388921869)) (lf 3260685) (lf 819740902141902876))) (node (node (node (lf 81000834017446539126980612) (lf 98961684168756) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170915) (lf 137998776467478) (lf 12148170915) (lf 12148170915)) (node (lf 7181475939) (lf 7453232291282698944544) (lf 7181475939) (lf 7181475939)) (lf 3244351)) (node (node (lf 31337759285257) (lf 8634112154473037873206) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416639157) (lf 1130511270018580522) (lf 12416639157) (lf 12416639157)) (node (lf 15906726117) (lf 7453376415266868084784) (lf 15906726117) (lf 15906726117)) (lf 3482023)) (node (node (lf 1297071879269580816) (lf 1144040757645852736) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 1613893) (lf 7453250292487068925960) (lf 1613893) (lf 1613893)) (lf 2089211) (lf 1026920777309929496)) (node (node (lf 101166882275464) (lf 134699301863432) (lf 101166882275464) (lf 101166882275464)) (node (lf 7449747535) (lf 6789140490831622602772) (lf 7449747535) (lf 7449747535)) (lf 3277079) (lf 9371864809538799108124)))) (node (node (node (node (lf 1597573) (lf 8043591158634331406380) (lf 1597573) (lf 1597573)) (node (lf 26941055131661) (lf 137998105182220) (lf 26941055131661) (lf 26941055131661)) (node (lf 119860928987282) (lf 7453376399873705295892) (lf 119860928987282) (lf 119860928987282)) (lf 3195173)) (node (node (lf 5436219409) (lf 9371972909123995729972) (lf 5436219409) (lf 5436219409)) (node (lf 103915996881045) (lf 1103475377931894816) (lf 103915996881045) (lf 103915996881045)) (node (lf 1603336999258325028) (lf 7453313358275015016484) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3440973)) (node (node (lf 981886983818403986) (lf 1144016568389910586) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12685058205) (lf 134702523285560) (lf 12685058205) (lf 12685058205)) (node (lf 16040960177) (lf 8191264200311683235902) (lf 16040960177) (lf 16040960177)) (lf 8053260299)) (node (node (lf 29140078338053) (lf 128650914381908) (lf 29140078338053) (lf 29140078338053)) (node (lf 12027736546106338197510) (lf 7231790286609372577804) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1148555360443678942) (lf 139646433132568))) (node (node (node (lf 9463472261) (lf 981879282807078956) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488486540) (lf 1130512368053829652) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510733373595) (lf 828744801788035094) (lf 121510733373595) (lf 121510733373595)) (lf 3457325)) (node (node (lf 46732801187861) (lf 918834384642506806) (lf 46732801187861) (lf 46732801187861)) (node (lf 93694038668630720082395158) (lf 1130496975964553252) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135805726941383) (lf 7231952430489609371686) (lf 135805726941383) (lf 135805726941383)) (lf 3359067)) (node (node (lf 103914654638221) (lf 1035940071326974016) (lf 103914654638221) (lf 103914654638221)) (node (lf 140200551866551) (lf 138002265931850) (lf 140200551866551) (lf 140200551866551)) (lf 2056439) (lf 8053587979)) (node (node (lf 125906229502117) (lf 1144039658134372452) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291233317385855918090) (lf 7453205258689818394636) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3326211) (lf 810733699129049116))) (node (node (node (lf 1188959098322862084) (lf 1144008871808794668) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11215908654132681342992) (lf 1130496975025029142) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 69825364451407) (lf 7453250302382673575962) (lf 69825364451407) (lf 69825364451407)) (lf 3424567)) (node (node (lf 10256777044238889312262) (lf 1035927976699150390) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 35737953558581) (lf 1130507971215212582) (lf 35737953558581) (lf 35737953558581)) (node (lf 1630363545428901930) (lf 7453313361573549899818) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3457383)) (node (node (lf 1826971) (lf 139646433148992) (lf 1826971) (lf 1826971)) (node (lf 5033730115) (lf 7453151213295266594824) (lf 5033730115) (lf 5033730115)) (lf 8121147479) (lf 94566053412888)) (node (node (lf 11208532105) (lf 1130494775062216712) (lf 11208532105) (lf 11208532105)) (node (lf 112713566560397) (lf 7453367388276404027404) (lf 112713566560397) (lf 112713566560397)) (lf 3211535) (lf 837755300651417628))) (node (node (node (lf 112161729912964) (lf 1035926877187342388) (lf 112161729912964) (lf 112161729912964)) (node (lf 12282388627) (lf 1130493676758532122) (lf 12282388627) (lf 12282388627)) (node (lf 6913024067) (lf 7453313356075991760928) (lf 6913024067) (lf 6913024067)) (lf 3522881)) (node (node (lf 1269787) (lf 9371999931821271629878) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 138000118448170) (lf 32439015923739) (lf 32439015923739)) (node (lf 1941709) (lf 7305766438277950718008) (lf 1941709) (lf 1941709)) (lf 3473779)) (node (node (lf 2885984291) (lf 1053954470104957004) (lf 2885984291) (lf 2885984291)) (node (lf 46734412128261) (lf 828737105206640648) (lf 46734412128261) (lf 46734412128261)) (lf 2056429) (lf 1144014369366392856)) (node (node (lf 58827831877675) (lf 1130534357481406472) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 7010510426915794632724) (lf 6375989319) (lf 6375989319)) (lf 3162395) (lf 85769960718364))))) (node (node (node (node (node (lf 286725) (lf 981870488727535644) (lf 286725) (lf 286725)) (node (lf 90068884532266470469812234) (lf 1130488178260787212) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 184723389923344) (lf 7453277320681902964756) (lf 184723389923344) (lf 184723389923344)) (lf 3375389)) (node (node (lf 647215) (lf 918833288083767348) (lf 647215) (lf 647215)) (node (lf 31339638464533) (lf 1130507970409906202) (lf 31339638464533) (lf 31339638464533)) (node (lf 15369789603) (lf 7453367399271520305184) (lf 15369789603) (lf 15369789603)) (lf 3342661)) (node (node (lf 10404369013426366930954) (lf 981886979388473402) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 105015911211163) (lf 1130507971886301232) (lf 105015911211163) (lf 105015911211163)) (node (lf 1957999) (lf 882806687403638840) (lf 1957999) (lf 1957999)) (lf 3408249)) (node (node (lf 11208532131) (lf 1035940072535146572) (lf 11208532131) (lf 11208532131)) (node (lf 15369543875) (lf 8191264170624869285896) (lf 15369543875) (lf 15369543875)) (lf 2007229) (lf 5637668888))) (node (node (node (lf 1089541) (lf 8633895976193365557292) (lf 1089541) (lf 1089541)) (node (lf 1351106279510409228) (lf 1130488178797658132) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 186922681532436) (lf 7453178242589612261398) (lf 186922681532436) (lf 186922681532436)) (lf 3211559)) (node (node (lf 10134659219) (lf 1144013269855305780) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 1130507970812559392) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003074083391570215076) (lf 8191237164420267802660) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211601)) (node (node (lf 18143888187405) (lf 9371972912422530613306) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244527) (lf 1130514569895690302) (lf 35738356244527) (lf 35738356244527)) (lf 974931) (lf 98964099989515)) (node (node (lf 10773348927598900822020) (lf 128650914381910) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630405) (lf 666609717644263436) (lf 1630405) (lf 1630405)) (lf 1040449) (lf 1144039658134208536))) (node (node (node (lf 13221601413) (lf 1144008871808335916) (lf 13221601413) (lf 13221601413)) (node (lf 4228259887) (lf 137998642249748) (lf 4228259887) (lf 4228259887)) (node (lf 9224362949183415074970) (lf 7453367393773962166294) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3260721)) (node (node (lf 99516339626117) (lf 1035927976698970166) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015777091751) (lf 1103489671851704356) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108012517094375590) (lf 828753597881057318) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3162463)) (node (node (lf 8117288054694580748428) (lf 119852807913536) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738356228129) (lf 138004682096720) (lf 35738356228129) (lf 35738356228129)) (lf 2056403) (lf 125352379449355)) (node (node (lf 10846928735012479320070) (lf 1130480481410842632) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 119860459299010) (lf 7010528436916257636364) (lf 119860459299010) (lf 119860459299010)) (lf 3227913) (lf 9371756723147742019612))) (node (node (node (lf 221195) (lf 8633895980591412068404) (lf 221195) (lf 221195)) (node (lf 3691421747) (lf 1103489670912180246) (lf 3691421747) (lf 3691421747)) (node (lf 2089183) (lf 7453367395972985421850) (lf 2089183) (lf 2089183)) (lf 3391803)) (node (node (lf 13745439023113) (lf 8634058111277509328950) (lf 13745439023113) (lf 13745439023113)) (node (lf 66524279136281) (lf 137999850012710) (lf 66524279136281) (lf 66524279136281)) (node (lf 129207851638955) (lf 7453376411968333201450) (lf 129207851638955) (lf 129207851638955)) (lf 3391851)) (node (node (lf 1318945) (lf 1144034160575987776) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 7453178234893030866952) (lf 15235326147) (lf 15235326147)) (lf 7986667575) (lf 1026919677798285336)) (node (node (lf 11879620745) (lf 1103486371437723656) (lf 11879620745) (lf 11879620745)) (node (lf 1062962225558880396) (lf 7010438369321756573716) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3178773) (lf 1026906483658850332)))) (node (node (node (node (lf 548875) (lf 8634112140179386712092) (lf 548875) (lf 548875)) (node (lf 102266125508770) (lf 1130494775330652172) (lf 102266125508770) (lf 102266125508770)) (node (lf 6107603027) (lf 828743700665794580) (lf 6107603027) (lf 6107603027)) (lf 3178785)) (node (node (lf 3288473613) (lf 98964100251700) (lf 3288473613) (lf 3288473613)) (node (lf 1387139475112755220) (lf 1130525562596212762) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 15772442787) (lf 909815092638990368) (lf 15772442787) (lf 15772442787)) (lf 3260743)) (node (node (lf 14698127515) (lf 102262634971194) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150619963546) (lf 1103489673193881656) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 13503516619794991923246) (lf 8191264197013148352568) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3187075)) (node (node (lf 11476983971) (lf 1144026463994839116) (lf 11476983971) (lf 11476983971)) (node (lf 1026932878448541828) (lf 5903624713299868942348) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1126034063100707004) (lf 128649974513688))) (node (node (node (lf 4630585349) (lf 8043618180232095678508) (lf 4630585349) (lf 4630585349)) (node (lf 95119232770189) (lf 1130493676355878932) (lf 95119232770189) (lf 95119232770189)) (node (lf 12618104422856248573974) (lf 7453223278585886048278) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3326247)) (node (node (lf 12013723795) (lf 837769592020877366) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930775) (lf 1130514567882424352) (lf 34638441930775) (lf 34638441930775)) (node (lf 61029942616103) (lf 909817291662245924) (lf 61029942616103) (lf 61029942616103)) (lf 3375445)) (node (node (lf 1279039888305586188) (lf 1053944575440011322) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 34638576148527) (lf 1130534361105285182) (lf 34638576148527) (lf 34638576148527)) (lf 679987) (lf 112155286831115)) (node (node (lf 12148121765) (lf 9371981937213971415130) (lf 12148121765) (lf 12148121765)) (node (lf 13289160840) (lf 7231799293808627335180) (lf 13289160840) (lf 13289160840)) (lf 3195139) (lf 1144042956669141016))) (node (node (node (lf 73735) (lf 94566053756972) (lf 73735) (lf 73735)) (node (lf 7449468971) (lf 1103469879702585366) (lf 7449468971) (lf 7449468971)) (node (lf 14832853149) (lf 8191264178321450680342) (lf 14832853149) (lf 14832853149)) (lf 3391797)) (node (node (lf 98966046916740) (lf 918834387595395126) (lf 98966046916740) (lf 98966046916740)) (node (lf 7010591510958326464662) (lf 1130525563267301412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1621361843598311524) (lf 855775195645329446) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3514795)) (node (node (lf 8117414157133615890572) (lf 8053751872) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4362592289) (lf 7231754255613330292744) (lf 4362592289) (lf 4362592289)) (lf 1728691) (lf 819740897712504856)) (node (node (lf 88859811120685952352403462) (lf 1130485978969063432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128657491845314) (lf 7231952416195958210572) (lf 128657491845314) (lf 128657491845314)) (lf 3178765) (lf 819740899725983772))) (node (node (node (lf 42334217805837) (lf 8043618184630142189620) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959840787) (lf 137998776270870) (lf 3959840787) (lf 3959840787)) (node (lf 14899970208) (lf 909811794104107034) (lf 14899970208) (lf 14899970208)) (lf 3522875)) (node (node (lf 31337759301641) (lf 8634103147273783115830) (lf 31337759301641) (lf 31337759301641)) (node (lf 66524816023577) (lf 1130500274902138922) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224435015574619766954) (lf 7453313364872084783152) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3162479)) (node (node (lf 10625612834976674545680) (lf 1144039658134208576) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 14161633475) (lf 7453223270889304653832) (lf 14161633475) (lf 14161633475)) (lf 139654554501302) (lf 1144013269854748696)) (node (node (lf 101166882275492) (lf 1130512367248523272) (lf 101166882275492) (lf 101166882275492)) (node (lf 5436465227) (lf 6789122476433113088020) (lf 5436465227) (lf 5436465227)) (lf 3162391) (lf 1144000075715313692)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9371999917527620468764) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128655344099490) (lf 1130507969470382092) (lf 128655344099490) (lf 128655344099490)) (node (lf 5839151123) (lf 7305766418486741418004) (lf 5839151123) (lf 5839151123)) (lf 3293473)) (node (node (lf 5435957257) (lf 981883682867068980) (lf 5435957257) (lf 5435957257)) (node (lf 99517816152213) (lf 1130493677161185312) (lf 99517816152213) (lf 99517816152213)) (node (lf 57731139018789) (lf 7453232293481722200100) (lf 57731139018789) (lf 57731139018789)) (lf 3195211)) (node (node (lf 14698111123) (lf 1144016568389894202) (lf 14698111123) (lf 14698111123)) (node (lf 12685107373) (lf 1130514569493037112) (lf 12685107373) (lf 12685107373)) (node (lf 17114718439) (lf 882809987549134910) (lf 17114718439) (lf 17114718439)) (lf 4295163911)) (node (node (lf 1351717) (lf 125352379449428) (lf 1351717) (lf 1351717)) (node (lf 56630687883331) (lf 6493920523659648335884) (lf 56630687883331) (lf 56630687883331)) (lf 8523604031) (lf 125351037141016))) (node (node (node (lf 2483200005) (lf 918828887084367916) (lf 2483200005) (lf 2483200005)) (node (lf 103915460010125) (lf 1103483073708097556) (lf 103915460010125) (lf 103915460010125)) (node (lf 1558297154224275530) (lf 7453277321781414592534) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260715)) (node (node (lf 29139004497941) (lf 8633913996089433210934) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638307581975) (lf 134700912672800) (lf 34638307581975) (lf 34638307581975)) (node (lf 108203214782563847118798918) (lf 6789194543922755797030) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490133)) (node (node (lf 88521223348365) (lf 112155958018112) (lf 88521223348365) (lf 88521223348365)) (node (lf 11732696719620923899950) (lf 138001997692998) (lf 11732696719620923899950) (lf 11732696719620923899950)) (lf 2007267) (lf 125351036977163)) (node (node (lf 15369412773) (lf 1035953266674679908) (lf 15369412773) (lf 15369412773)) (node (lf 58829979607107) (lf 7010456379322219577356) (lf 58829979607107) (lf 58829979607107)) (lf 3285391) (lf 8633850931400998748188))) (node (node (node (lf 1122313) (lf 9371981911925203976236) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 1103473178237517846) (lf 1450033) (lf 1450033)) (node (lf 1826911) (lf 7453223280784909303834) (lf 1826911) (lf 1826911)) (lf 3522869)) (node (node (lf 47832447000599) (lf 100063611879478) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 1130500274633703462) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 61030076604459) (lf 8191264187117543702566) (lf 61030076604459) (lf 61030076604459)) (lf 3457381)) (node (node (lf 1826977) (lf 126450683002944) (lf 1826977) (lf 1826977)) (node (lf 11806208975238511067168) (lf 6272559592575707807752) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 2023543) (lf 85769960259608)) (node (node (lf 126456052375714) (lf 1103472077786349576) (lf 126456052375714) (lf 126456052375714)) (node (lf 42336231399437) (lf 7231979437793722482700) (lf 42336231399437) (lf 42336231399437)) (lf 3293453) (lf 9371765730346996776988))) (node (node (node (lf 112711552966797) (lf 98961818386484) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148170899) (lf 1130534358420930582) (lf 12148170899) (lf 12148170899)) (node (lf 6778806339) (lf 7453250305681208459296) (lf 6778806339) (lf 6778806339)) (lf 3277119)) (node (node (lf 31338296188937) (lf 1035927977907241014) (lf 31338296188937) (lf 31338296188937)) (node (lf 12416630964) (lf 1130512369530224682) (lf 12416630964) (lf 12416630964)) (node (lf 15906726093) (lf 909823887121399856) (lf 15906726093) (lf 15906726093)) (lf 3359091)) (node (node (lf 1319069) (lf 128650914381888) (lf 1319069) (lf 1319069)) (node (lf 55530505150531) (lf 7453277314084833198088) (lf 55530505150531) (lf 55530505150531)) (lf 2056427) (lf 1035927976698888216)) (node (node (lf 101166882259080) (lf 137997836746760) (lf 101166882259080) (lf 101166882259080)) (node (lf 5302214727) (lf 7453223277486374420500) (lf 5302214727) (lf 5302214727)) (lf 3293463) (lf 1026906483659014172)))) (node (node (node (node (lf 1335443) (lf 8633886968994110799916) (lf 1335443) (lf 1335443)) (node (lf 24741897609229) (lf 1130525561656688652) (lf 24741897609229) (lf 24741897609229)) (node (lf 46734814781461) (lf 891794097059708948) (lf 46734814781461) (lf 46734814781461)) (lf 3227941)) (node (node (lf 1204243) (lf 8634112153373526245428) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 1130496975696117792) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1603338648727093284) (lf 828752498369429540) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3457357)) (node (node (lf 1286173) (lf 8634058113476532584506) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 138001058168888) (lf 12684992669) (lf 12684992669)) (node (lf 1949932) (lf 909831585313407038) (lf 1949932) (lf 1949932)) (lf 85769960259595)) (node (node (lf 55528894341157) (lf 139646433427540) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736550504854511622) (lf 7305577262904345001996) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1148555360443678910) (lf 8053768216))) (node (node (node (lf 10000343173) (lf 1026915279751872556) (lf 10000343173) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 1130514567077117972) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122610245001371) (lf 7231979443291280621590) (lf 122610245001371) (lf 122610245001371)) (lf 3522861)) (node (node (lf 83417800140907063963435012) (lf 100061195796534) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93696104730989123407855654) (lf 1130500274499485732) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135805726941351) (lf 7305739406784581795878) (lf 135805726941351) (lf 135805726941351)) (lf 3440987)) (node (node (lf 121506840682637) (lf 1053954470104891456) (lf 121506840682637) (lf 121506840682637)) (node (lf 17114325179) (lf 1130525565817438282) (lf 17114325179) (lf 17114325179)) (lf 2023651) (lf 139646432968715)) (node (node (lf 125905692565637) (lf 1053968764695822438) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385788735498) (lf 7453223273088327909388) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3514795) (lf 810733700471226396))) (node (node (node (lf 1188963496369373188) (lf 819754092523339828) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1369129474381430800) (lf 1130500273559961622) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 69825364418639) (lf 7453277323980437848090) (lf 69825364418639) (lf 69825364418639)) (lf 3522871)) (node (node (lf 10256777044238822162438) (lf 100063611895862) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 31339772813337) (lf 1130511269750145062) (lf 31339772813337) (lf 31339772813337)) (node (lf 1630361895557480490) (lf 828755796904312874) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3228009)) (node (node (lf 1564823) (lf 1026940568519524416) (lf 1564823) (lf 1564823)) (node (lf 5033746499) (lf 8191020976244990836744) (lf 5033746499) (lf 5033746499)) (lf 8121147447) (lf 819754091852234776)) (node (node (lf 12416589991) (lf 1130496974085505032) (lf 12416589991) (lf 12416589991)) (node (lf 121509793849485) (lf 7453376395475658784780) (lf 121509793849485) (lf 121509793849485)) (lf 3244303) (lf 9371783744745506291740))) (node (node (node (lf 112161730035853) (lf 1053941275965259828) (lf 112161730035853) (lf 112161730035853)) (node (lf 12550824099) (lf 1130494776270176282) (lf 12550824099) (lf 12550824099)) (node (lf 6913024035) (lf 828750299346173984) (lf 6913024035) (lf 6913024035)) (lf 3547567)) (node (node (lf 32437539397651) (lf 1144014369366933558) (lf 32437539397651) (lf 32437539397651)) (node (lf 1414164371814629418) (lf 1130525563669954602) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1941677) (lf 7453340390867895566392) (lf 1941677) (lf 1941677)) (lf 3506547)) (node (node (lf 2886000675) (lf 112158239785036) (lf 2886000675) (lf 2886000675)) (node (lf 11953940561512599404548) (lf 7453340364479616499720) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 2056413) (lf 102258876825624)) (node (node (lf 32438747488291) (lf 1103463281961631756) (lf 32438747488291) (lf 32438747488291)) (node (lf 7449731143) (lf 7453232284685629177876) (lf 7449731143) (lf 7449731143)) (lf 3195163) (lf 1144000075715477532))))) (node (node (node (node (node (lf 548869) (lf 9371927859933582409756) (lf 548869) (lf 548869)) (node (lf 90068884532267569981440010) (lf 1103469879031496716) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 184723389906960) (lf 7010591491709087449108) (lf 184723389906960) (lf 184723389906960)) (lf 3440925)) (node (node (lf 9961593105863934033926) (lf 1026919677798547508) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 1387139475112869924) (lf 1130512368456482842) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 15772475619) (lf 7453376406470775062560) (lf 15772475619) (lf 15772475619)) (lf 3162439)) (node (node (lf 10404369013426299748362) (lf 1026922976333267002) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 7010609527555859234970) (lf 1130514568956166192) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 69826438324327) (lf 7453376419664914595896) (lf 69826438324327) (lf 69826438324327)) (lf 3449251)) (node (node (lf 11476967587) (lf 9371981929517390020684) (lf 11476967587) (lf 11476967587)) (node (lf 15369609413) (lf 8781559980984648679432) (lf 15369609413) (lf 15369609413)) (lf 1941725) (lf 5771886616))) (node (node (node (lf 872488965) (lf 819749698234925100) (lf 872488965) (lf 872488965)) (node (lf 97318390292645) (lf 1103469879568367636) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232641372183) (lf 7010483406417541988374) (lf 52232641372183) (lf 52232641372183)) (lf 3227943)) (node (node (lf 10403094675) (lf 837769590544482358) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 1103489671583268896) (lf 1499191) (lf 1499191)) (node (lf 1099008066820014244) (lf 7453376408669798318116) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3244369)) (node (node (lf 1279039888305635348) (lf 8634112156672061128762) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 69823350956091) (lf 138001460625470) (lf 69823350956091) (lf 69823350956091)) (lf 974899) (lf 100059853537291)) (node (node (lf 12148056227) (lf 139646433427542) (lf 12148056227) (lf 12148056227)) (node (lf 13356277897) (lf 8781316788803793485836) (lf 13356277897) (lf 13356277897)) (lf 991297) (lf 126451891093528))) (node (node (node (lf 11074183301) (lf 918828890037256236) (lf 11074183301) (lf 11074183301)) (node (lf 7449485359) (lf 1130534358286712852) (lf 7449485359) (lf 7449485359)) (node (lf 9224371956382669815962) (lf 882787995705966614) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3309873)) (node (node (lf 810733704834072708) (lf 1053942375476887606) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107859607) (lf 1130512369127571492) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076870067985174806694) (lf 8781478932684030279718) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3277151)) (node (node (lf 8117414157133615939732) (lf 125351037141056) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4362592313) (lf 1130534363252768862) (lf 4362592313) (lf 4362592313)) (lf 2056371) (lf 128650914381835)) (node (node (lf 10847144907794593103878) (lf 1103463281693196296) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128656552321218) (lf 7453250294686092181516) (lf 128656552321218) (lf 128656552321218)) (lf 3260681) (lf 6863008536317934354460))) (node (node (node (lf 352267) (lf 819754096281436212) (lf 352267) (lf 352267)) (node (lf 3959857203) (lf 1130512368188047382) (lf 3959857203) (lf 3959857203)) (node (lf 17114587355) (lf 7453376403172240179226) (lf 17114587355) (lf 17114587355)) (lf 3440955)) (node (node (lf 31337759301653) (lf 981884782378696758) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953542169) (lf 1130525563401519142) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224444023324234498250) (lf 909820588586516522) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3441003)) (node (node (lf 35736342732825) (lf 1035953265466703936) (lf 35736342732825) (lf 35736342732825)) (node (lf 13624729795) (lf 7010483398720960593928) (lf 13624729795) (lf 13624729795)) (lf 17114783975) (lf 1035926877187244056)) (node (node (lf 12416491657) (lf 1130507969201946632) (lf 12416491657) (lf 12416491657)) (node (lf 1062970472097464460) (lf 7453160227091591118868) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 3195157) (lf 1035913683047809052)))) (node (node (node (node (lf 286739) (lf 1035913684256079900) (lf 286739) (lf 286739)) (node (lf 128654404575394) (lf 1103475376589717516) (lf 128654404575394) (lf 128654404575394)) (node (lf 5704933443) (lf 8191183112428646236180) (lf 5704933443) (lf 5704933443)) (lf 3211553)) (node (node (lf 5435957261) (lf 1144013269855010868) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740181) (lf 137999044902938) (lf 101716973740181) (lf 101716973740181)) (node (lf 8634112179769926238370) (lf 8781559994178788212768) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3293511)) (node (node (lf 102814874558611) (lf 1144016568389730362) (lf 102814874558611) (lf 102814874558611)) (node (lf 9224218816401005428890) (lf 1103490772705525816) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 13503584176538181550126) (lf 909828286778523704) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3219847)) (node (node (lf 12013887651) (lf 8053768276) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 6051198665889813790732) (lf 1630279) (lf 1630279)) (lf 2089087) (lf 8053587992))) (node (node (node (lf 1409392645) (lf 8633913990591875072044) (lf 1409392645) (lf 1409392645)) (node (lf 97318390243469) (lf 1130494775867523092) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794139) (lf 6789149499130388987926) (lf 1794139) (lf 1794139)) (lf 3162411)) (node (node (lf 14161207443) (lf 8043618185729653817398) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 134700912476192) (lf 31339772698647) (lf 31339772698647)) (node (lf 65427989127207) (lf 8781559996377811468324) (lf 65427989127207) (lf 65427989127207)) (lf 3391829)) (node (node (lf 88521223397525) (lf 9371999934020294885434) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823216705591) (lf 1130514570432561222) (lf 69823216705591) (lf 69823216705591)) (lf 1666396739890462770) (lf 5637668871)) (node (node (lf 11611185285) (lf 1053962167626055770) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 7453160222693544607756) (lf 1663051) (lf 1663051)) (lf 3227907) (lf 139646433427480))) (node (node (node (lf 188423) (lf 981879284820557868) (lf 188423) (lf 188423)) (node (lf 4228243495) (lf 1130491477466808342) (lf 4228243495) (lf 4228243495)) (node (lf 1810637) (lf 909809595080851478) (lf 1810637) (lf 1810637)) (lf 3424565)) (node (node (lf 810733704834072708) (lf 9371864823832450269238) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925158) (lf 134701181108260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 197920146923622) (lf 7453367402570055188518) (lf 197920146923622) (lf 197920146923622)) (lf 3375461)) (node (node (lf 1319067) (lf 139646433132608) (lf 1319067) (lf 1319067)) (node (lf 35737953509409) (lf 7453115184498247565320) (lf 35737953509409) (lf 35737953509409)) (lf 9224480056518695862450) (lf 85766202163224)) (node (node (lf 12282290339) (lf 1130488177992351752) (lf 12282290339) (lf 12282290339)) (node (lf 1679437) (lf 7453313345080875483148) (lf 1679437) (lf 1679437)) (lf 3195149) (lf 8486322014807327686684))) (node (node (node (lf 80999653353768227677749252) (lf 837768494790950964) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282405043) (lf 1130525562327777302) (lf 12282405043) (lf 12282405043)) (node (lf 1859683) (lf 7453223284083444187168) (lf 1859683) (lf 1859683)) (lf 3162431)) (node (node (lf 18143619751945) (lf 1026920778652483638) (lf 18143619751945) (lf 18143619751945)) (node (lf 11511056563710617616408) (lf 1130504672948715562) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 9224444022773874507946) (lf 7453340386469849055280) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3285391)) (node (node (lf 1297054836503805968) (lf 1053968763756265536) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 15235375299) (lf 6789149491433807593480) (lf 15235375299) (lf 15235375299)) (lf 8121032761) (lf 837769590141796376)) (node (node (lf 96768164659336) (lf 1103492968507588616) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436465223) (lf 7010483405318030360596) (lf 5436465223) (lf 5436465223)) (lf 3211543) (lf 8633995046589074866204)))) (node (node (node (node (lf 1204357) (lf 1144000075715772444) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 1130512367516958732) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 7453340371076686266388) (lf 14698569923) (lf 14698569923)) (lf 3326241)) (node (node (lf 3288604689) (lf 8634103146174271488052) (lf 3288604689) (lf 3288604689)) (node (lf 103916265447573) (lf 1103473178908606496) (lf 103916265447573) (lf 103916265447573)) (node (lf 1603338648727339076) (lf 7453250307880231714852) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3244363)) (node (node (lf 14698373275) (lf 981886979388653626) (lf 14698373275) (lf 14698373275)) (node (lf 12685107357) (lf 138001057972280) (lf 12685107357) (lf 12685107357)) (node (lf 140203773485287) (lf 7453376422963449479230) (lf 140203773485287) (lf 140203773485287)) (lf 4295163915)) (node (node (lf 29140078338083) (lf 126451891093588) (lf 29140078338083) (lf 29140078338083)) (node (lf 56630687948871) (lf 6789068428839538032652) (lf 56630687948871) (lf 56630687948871)) (lf 69826438225983) (lf 126450682986520))) (node (node (node (lf 4630683653) (lf 94563637657644) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 1130504671472320532) (lf 130303739076749) (lf 130303739076749)) (node (lf 1558297154224275482) (lf 7010591492808599076886) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3309867)) (node (node (lf 46731190542357) (lf 837769594302578742) (lf 46731190542357) (lf 46731190542357)) (node (lf 65425170161687) (lf 1130534359092019232) (lf 65425170161687) (lf 65425170161687)) (node (lf 131407143526599) (lf 7453277330577507614758) (lf 131407143526599) (lf 131407143526599)) (lf 3539285)) (node (node (lf 103914654638229) (lf 981896874993221696) (lf 103914654638229) (lf 103914654638229)) (node (lf 11732696719070832541742) (lf 1130534361642156102) (lf 11732696719070832541742) (lf 11732696719070832541742)) (lf 2007251) (lf 128649974513671)) (node (node (lf 15369281669) (lf 1053967665184194660) (lf 15369281669) (lf 15369281669)) (node (lf 99739700883462732043010058) (lf 7453178237092054122508) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3293443) (lf 774704905868115996))) (node (node (node (lf 9739988966106397196292) (lf 1053936878858616876) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11215908654132681342992) (lf 1130494776001740822) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232909938767) (lf 6789149501329412243482) (lf 52232909938767) (lf 52232909938767)) (lf 3359031)) (node (node (lf 10256632912558071889926) (lf 1144014369366638646) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9076653868811560468630) (lf 1103483074916057126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1630363545429098570) (lf 909818391173873702) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3506533)) (node (node (lf 1269911) (lf 128649974693952) (lf 1269911) (lf 1269911)) (node (lf 1597507) (lf 6789068426640514777096) (lf 1597507) (lf 1597507)) (lf 8523817079) (lf 1144000075715018776)) (node (node (lf 11879637157) (lf 1130493675550572552) (lf 11879637157) (lf 11879637157)) (node (lf 44535388872717) (lf 7453340366678639755276) (lf 44535388872717) (lf 44535388872717)) (lf 3326221) (lf 837755296893321244))) (node (node (node (lf 94568470126724) (lf 981883680853590068) (lf 94568470126724) (lf 94568470126724)) (node (lf 12550856883) (lf 1103469879971020826) (lf 12550856883) (lf 12550856883)) (node (lf 6778806307) (lf 7453277327278972731424) (lf 6778806307) (lf 6778806307)) (lf 3309887)) (node (node (lf 10330428900450345598996) (lf 9371981917422762115126) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1531963) (lf 1103492970789290026) (lf 1531963) (lf 1531963)) (node (lf 15906726061) (lf 8191264192615101841456) (lf 15906726061) (lf 15906726061)) (lf 3391859)) (node (node (lf 1335331) (lf 1144042956669141056) (lf 1335331) (lf 1335331)) (node (lf 55531042021443) (lf 7010591485112017682440) (lf 55531042021443) (lf 55531042021443)) (lf 2056411) (lf 1053942375476805656)) (node (node (lf 1400875) (lf 1130525561388253192) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 738671709728833556) (lf 6375989323) (lf 6375989323)) (lf 3408153) (lf 1035913683047972892)))) (node (node (node (node (lf 1597587) (lf 810742498980167724) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 1130534357749841932) (lf 26941055082509) (lf 26941055082509)) (node (lf 186922681647172) (lf 909808493958610964) (lf 186922681647172) (lf 186922681647172)) (lf 3260709)) (node (node (lf 1543675923) (lf 1035926878395613236) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 1130500274231050272) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1099008066820260036) (lf 7305766427282834440228) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3490125)) (node (node (lf 18143888236565) (lf 981886981401952314) (lf 18143888236565) (lf 18143888236565)) (node (lf 851282596235411612) (lf 1130511271360757822) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 15973843120) (lf 104460584615998) (lf 15973843120) (lf 15973843120)) (lf 94562295316487)) (node (node (lf 55528357404677) (lf 119854821228630) (lf 55528357404677) (lf 55528357404677)) (node (lf 98531217821735768159698950) (lf 7453151215494289850380) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1148555360443547838) (lf 1053962166686400536))) (node (node (node (lf 11074084997) (lf 1035922479140831276) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488437388) (lf 137998642053140) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9224371956933029675210) (lf 7453340372176197894166) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3178801)) (node (node (lf 83418980732527781374738436) (lf 100061330014262) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93696104730989123407855638) (lf 1103483074781839396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 131407143297191) (lf 7453313359374526644262) (lf 131407143297191) (lf 131407143297191)) (lf 3473755)) (node (node (lf 103914386137229) (lf 112158239719488) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114325175) (lf 1130534361910591562) (lf 17114325175) (lf 17114325175)) (lf 2023635) (lf 112158239719435)) (node (node (lf 125906229436549) (lf 1144040757646000230) (lf 125906229436549) (lf 125906229436549)) (node (lf 129206375243971) (lf 738667311682322444) (lf 129206375243971) (lf 129206375243971)) (lf 3547567) (lf 8412526031313100505116))) (node (node (node (lf 1188963496839159814) (lf 819754093865517108) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1369129474381414416) (lf 1103483073842315286) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1576329145188302926) (lf 7453313352777456877594) (lf 1576329145188302926) (lf 1576329145188302926)) (lf 3178809)) (node (node (lf 12282159251) (lf 1144014369366655030) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136309) (lf 1130512369261789222) (lf 66524279136309) (lf 66524279136309)) (node (lf 131407546245323) (lf 7453340383171314171946) (lf 131407546245323) (lf 131407546245323)) (lf 3309929)) (node (node (lf 1826967) (lf 1035947767908483136) (lf 1826967) (lf 1826967)) (node (lf 13356277955) (lf 7010438362724686807048) (lf 13356277955) (lf 13356277955)) (lf 8523800663) (lf 837768490630152216)) (node (node (lf 11879637129) (lf 1130500272620437512) (lf 11879637129) (lf 11879637129)) (node (lf 130305886822541) (lf 909804095912099852) (lf 130305886822541) (lf 130305886822541)) (lf 3260687) (lf 918820090991345692))) (node (node (node (lf 918828892453707908) (lf 98964100087860) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12550824083) (lf 1130496975293464602) (lf 12550824083) (lf 12550824083)) (node (lf 15504023779) (lf 7231979448788838760480) (lf 15504023779) (lf 15504023779)) (lf 3178821)) (node (node (lf 50031738724379) (lf 918836583665762362) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814629402) (lf 138000118644778) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15906676941) (lf 855785089639366712) (lf 15906676941) (lf 15906676941)) (lf 3539315)) (node (node (lf 3422871587) (lf 112158239801420) (lf 3422871587) (lf 3422871587)) (node (lf 11953940565910645915652) (lf 7453367386077380771848) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 2056381) (lf 102262634922008)) (node (node (lf 90067113590792198824411146) (lf 1130484879725854732) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 747678908983590932) (lf 7449862223) (lf 7449862223)) (lf 3244315) (lf 981870486714236956))))))
set_option maxRecDepth 524288 in
private def p28647 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28e42f3809f1cd20b6c16f89749d070b640ab815914c6085c2bf85330a8e15d42bc8195053a053c1088aa515e203ac10e8a151cca28e414287689d030a9c72885730af20d04542426d9ca209b22d5c5ab0c4539fe2bd85229cfb13244ba4e7b8992228273cc5330a8615ec2ba84a1118e0bcc43e819d12d139de14e88a3094206744dc4e7582a229e2739c32f064625da728ca25064e3942731c1570a8e14ec2ba82d1118d394651285750b4625d2512c5730aea25dc180c5a7138109b617f830104da09a413381f90bc9197e1698e5103ae36a22f2c2171cc617940ac89cf0cbe2894502821d043629ec0f28a808cbf39c40a9865e9ce307a40f38a811cdf086453d465f94f22a0c0ae8a4b009e035c2f685f30e1a1bbc32f862905de35f41a78a7d03be2a02512ca2502ba292a735c099010d28967018e6b144a374453c80eb150607a40f083a91cb236a2735c57f0afa02cc0a981468bcb085c54289e702ae298c7358a151c0639940988a39154a038c0ab8a631cca28e402780d70bda17cc38686ef0bca18a47348d7d006a2b6c0ed8ac29cd7087410d8ac303ca2c12731ce63150a39ac736c14f154939ae0ab8a63012203a4733804d042e015c2e085c30e1a1c3c31185e71afa2b6c7348a15043a086c56181d7160939a62bb85791cca28e405e811d0236005c03b4e658aee15e47324e678aee15e40138029142a28e4732c0a70266046a731c04d00ce05640ae816102a6292c5468a79012203a406b85f30dde177c04383fb07ee0fc47148a889cc3179c38785c29cbf29fc26a8a889a7334e44e74e5d909e11644264e5b82ba0b4a72cc5430a7615cc2ba84c50a31395e120824315a5395612a8e539b5239462b985790682074c6b94e3987f60fdc71c4a2d945a038c5294e3184ce38c2727c0d70146027c5124e4d810e36ac3184e4b8e1a18ba720c5a71089282e7208a0b1421392607480569c8f15dc2ba8af91a9e2bd2722c0871bba35f2721c7010c4d390610f821b157538fe3088e3d8e02171270fc0511c3d38ee2bb857507f20ff471ccae31a9e2b7a71bc04f010e377c06e4e35810e17642d5c5ab0c7e0972719c24704b938c61438d6d05fd38be3898662966b12b42598b349c5b362c57c4e2b855e23ca714c5770aea353c5984e27812e024c4e94de592ea168c4bb45cf9bca173a712c2191c470804710c6311bcb379412c4a0b8432282a70fc02900ad387642c85a51081386e04b8dec9c332b8c2598b2e9c2f1c3c2e74e1595be12ac5744e138bb2021a4d8c5911361384602180769be7019c028817d1be6383e1008e0d8c4a382e38786309bbb37743134e0980a237ca703c08700e238162ec870d0b99380e01d80769baf0fe41fe8b2e8b73188c31585ab0b7217043478dd69c03177404345b1810e17642ee85ab0b6217043458dd79bae016a6ffc087073617746fec7010d1537ee3118df29bf318ac364868e9bef01440298ade9beb05dc10a4df382fa071a6f8c35d084e0e7a6f7c5790ae636fa6f6c0870bb216ac31f82589bd7353c5994de980ae000c06b4de780de095c2e78de58e1e19026edcddb010d378e38085f09bc3025c1a78d7a9bbf17c46eec7010bb9376e2ef8d4501ad37662dc86469baf001c1cd4dd589aa29a26e9c06500ce29fa6e8c1351af1373e027828501ce0bbc06b865f1b9b1c342f64dcb809e36726e4c04f005602440748dc780ae291e0438a470b81371637786009b8715e42ba8dc1831a0852162c5790ae60b141a04d4b9a96095a6dfc2a70681363e6c786229aff35ec6bb8d7e9b7b0d3c12b4dbb8e1a188a6dcc70f0bf936de11f8db5830e08526d9c70d0d0d36c60438daf8bb216ac35184009b5b17f46d5c70f0bb536a62bd851e9b4f04046cdcd9b0bf5368e0338241069e025c6d14da580a20d3c0e2816d0c461c343064da382da021c6d0ca470c19367e08e80769b3b021c2ec8d9b8b5618340b745b582da184c2da864504b936660e28d978be6365637786289b27035c02b8d918bda363e38685c09b1b1c3c2f34d8b8af215d41084d89850a00d40d04d878b7218aa6c2c57d1b0705840a9846c8dcb1c443724d818c56021c2dc85e09aff05545a34d7d82fa07126bdc257010e18fc523c70d0bb1287e08e811f0242291c50f8d79808201da6bbc5770aea0fec1fb8d75966e353c59f4d738aea15cc28c465d8a2a16722dfc5bf0cb935b66b686629ae303fc093464d8e2219326b7c55304de0a7a32bc7130cad35b6389864a9ad710342104d6981aa0afa37cc6f90a5d181e30386b18e0e1ac235dc6bb0e2618126b3c6c10d9a19aa6b2c6ad1ac71c4c35d4d618a5e1af438386f89abf1ab435cc7130d7135762bc830b061a09f410745bd8512194c2de86b50841193e383864e9ab706441074d5989ea112c1e083e09aaf102c20f4d55861e354e0c3820e9aa30d9c1e24d4f86ce0f326a6c2591a97188c6a4c70d0c7d0c3e2bc830e8cdf1c343374d478d1a351637785f283170c4c138829c831306240c5854e883702ac20d4d4382aa34e2362c70d0d89350605280c89a7f113c1f54d3d8ae615d42bc892e9a771c343514d3993e210cc4fb4d378aa606d42534d3588a61632699c18d041934c638286d18e221b42697c44f0b1934b61d884389a5712fc6934d2984d20c8c17e4d27831a0752692c4110869) (q (ReplayFast.packedGroup 6 0x386c2f6870d0b8217cc377862901d2024402685730aea364c02b824304920944002802b1cee072473984a90a322c0256ec0e901223a646c9824304922a047398a7e864b15fc2be81651d32052408e80e90122034c02685770aea29f403280a31c3617b42f985f10e1a1bbc38085c10bbe17fc0808103064a2b8c1e483db1d5a2b72192c0650a8e14ec2198ae702c20b5c56d82b1064a0ecc0434ebb849609045824eb9941239945144eb7812202545584eb58ae615d41fa83f916662d1c759c4bf0a313ac626a8b3c9d5f0134756c02d00b138e62bb85751c713aae1298b009d532bc41568aee9d4f024c752c34904b93a8e59282ad16293a861ab839a9d3f372455d4df58aea15e46be81c51bea296a74ec5750af235f40e28df51539364e0268de90d9218ac0e2800f000a364a6f4c04d0b9217d46f44e9b9b2e035a6bbc3ff1aed37766ee81ca9d33053c0ad8e978afa11b274ac5770ae615e44748327115d3a4e5568d4f15513a4608e816e9d1f021c19a8e8d8bbe3a2e37786749b43021c6d081729d13055c0a78a4f02b2298c1a4815b14de3a1471a4e879ce6280a742c5770aea0fdc1fd8a691a9e299a740cb05056a297273ec0a300ce0be415a81011c36378c2ff4dab802a021c6d585ac9cf31b2431b4e778aea15e455e8db515d939d673a8a909ca7061c7294e7585f22c02738c0651ce11a0e38086828d2319e43484e738aea15e411582109ce30cc408086771cdb1b243014e059c0a021a731c5db010d36b617c80871b5a040269dc087080a34ec2ec4e6180520134048811f00b2398405e4e558142027c53e815714ad394e2ba8579044e084a71fce3f02d9394617c81009c9f38f42e84e1b8146035a707c14f029936a62d2887c8ccb1c443324d49809a02440b680d71bc6184269ec6ef0c69175e35586790bad2a3e31b8a258d921752476c22f1c21219636485b6905f378c31946af8bc2021a331ca8502ae298a30ac7110d5d179e133828883f315dc2ba857903f20af4331861502ae179c5828a63009e053c552809702b62ca44178af1042a370c0108adb079a090c592806907ee37b2417c0970ae615d40338241105e2cb428c84a91bda37cc1fd8adb097e2c82417c3ff105d21661e68b24905f09040338e1a8cbf085457845e782ae179c3cf857f0a8e14ec2bd82d705a2370c0ec82391049179e2bf85470a7615ec41282b105ae0b446e1865e856315d42bc85e7056234f2317c62f1a92095a3cfc5750af21e7a412c5730aea15e441247ad82fa1ce67078d7c8c2b198c15e81f90e722a142b985750af2370c30a81d30f5a20964178859064e21023d6ca81150a15fc2bd8575047207640d88a83151e0d0c4b48e7d12dd18565408a850afe15ec2ba85790c2a08e40ec8a8306861e7e2f3890a8c2b15cc2ba85790c2a20ba3bbc0510aea15e46be81c51bea29fa39cc6630eee1ce473a477794fa2a142a3853b0aea15e452582d7056a179c45a473994fa014415e8a810cc62a1412281f90aee151c29d85730aea15e41a4809712161ce44b089770bce35ec16b845b02be2a32331c2bd03f215cc2bc8da902b22a0472a8a7d00a2090c1a08d73054e054c2548a790396025c6a6465f83b208e215ec1f90579185642c832f1049179e2b985751ce615cc2ba88fb064e231a15ec2bd0ae615d42d2826110b10af62ba8261108109b638086271af907e60fc826c85630cac45a426d9a7a15d42bc85a5121507e615e81590aea07e42b982b111f60af413685470a76396c2bf85330a8e150c2b9857b0aea394c0eb8e7714f507e610b82bd1b1629fc0fc826d1506374c15885e7043208745408a0502a629e40ae8a4b009e03ac30a86c90c5635f453e81df139e02440158dc900ae170438681610bda2a3422e80da8c2b2a0c0a98a79149603ac02785470a7615cc2bc85f50c2a393c0208077023a05bc0488341139e077c16945e7842e0af46c58a7f03f209b46e982b114f605745258a830aee151c29d857502c2054c5468a7901d6179c32f88e48bcf013c22c845b01b617cc37785df0c52021c6be809114fa076c4e7426d857a085c6c582b104da198c389864b0aee15cc2ba82d902a605740ac816114f2292c53f8dd3151a07e473889cf01d21eb43bb879f05e6116c3b48dc90bcb099c14342bd8562394451282bd160a17940f18ac30b4a39e22f2ce5105622a1451285a51cc50af61588e51150a055c531804f042e362c57881f9057a2b6c6be862b0d9217d413686630e26192c10c821b142a399451c809f0bca099c14380e701ad0af610b8d8b15e2055c2a3853b0aea3a1458582d1057a2c14463834f1cd90af62bf85330a8e150c2bd857503ae2b0c14e84a110ca067447642b19ca209b433387070cb6198c389864b042e09a4740815702b2298c6c58af103f2179c56d8e8516160ac415e4e8583b2077456182191609179e0ac82171b162bc4033815714c60abc58585e704322c140f489e702b6053c5948aa51b923a0e1fb83fb07e238a45924e69964a0fe459645e79616085c2ba857915860a1c0f381e313ce2c142f38a1504362bc4733c1870425179e0498e6702ae298c7328a39013e039470f8e611cd10af60ab815914c6013c10b85750af22b6c15e8e831586076c0c281d713ce084c5828e6701da2bc4049821b00ae28542e18e650e1e) (ReplayFast.packedGroup 6 0x146425485ab03951dde1278e991cae1ddc31586c90bc2172474c804d151602541f880870002016a764cebd15a203fc0ba87c89d7b15dc2bc8ebd115d1c4674c8ec9150a0c942e9865f01a63b5474a8729009a3b443888b2d1da63a040498ed69da715d42b985190aee150c29d8579098a353c5928433120a25841308211107607ec57847119d322a14032865f01a601342bb857504a20ffc71a8e810e22071c31586c90bc21a3c0438ed301122c9450a84331ce6258426a8af09c6b094402680931c693b5e12185730aea146425485ab038d3b261928ed51d2a3a640a98ec914f13b3e10a8a9c8e530c9474c87291daa3b3c542815314f13b560aa816115493b3e06983250e523a542e985750af23b247688ed5048609247678e809dab197c0518065009a15dc2b98575164e02541f880870bb2176c2ee870d0e1e1c042e085ad0bfa1a5431381c70952146459684b31642353c59284330206047476a800700b53b560268015076e009401383cf00f22852769c5770aea353c1e68b2106ae109c1fd839e8e2312b459546f78e221bdc2974ed18cbe028c032804d0aee15d476881c50c561b242f085f501ba109c5908d4f164a0fdc0438095164d3b462ba8579048609245828ecf95e23b3613082109d93174c19285730af2054c1a082a71b2a090c1248a9f153a3b1e1308d8a9b2b01340518d95155a0fdc0328ec69b2b15dc2ba85791a9e0f345548021084e085406e8a9d0be609246ca8d7c9d2b2ca40a98ab28e53174c19280d31d3201342bf85470a7615cc2bd85750af20c8412782b505ae3a5415887291cae019455881631d922c240498d9301ca290476588b905f203fc57e87d5042a084409a8187047d3b2e2bb85751d96072c31586c90bc2021c1d9850b167a2d1c6a78e589d9715cc2ba8eca9d930ad4127804d0ae615d42bc8a2511723b24364862b03963b2e25485070a322d1a764c04d0b9217d470d80ed1632078c5668b410056025402d4a2580ca093c02685750af20be407f8afd042a08447398177042e28740e28089004e01bc512862a95630ad41278ab09d8b085c0ff4ab182aa01947648aa915620554026809507de3b12764c15500ca01342bb85751a9e2ab41d98ec795620254762c0870bba1c043138e9c9caf2a340aa8a788e530ad474a824f0af23b1439483271cad1ca674c804d0ae61ca476484571d8e021c2ee87010c4e1dda764c57311bd3b1e74c809515153b1619080d31d3211540b18e950ae63af419380ff02ea1f5275ec5730af222e472bc4591159174e19280d31d3215dc2a3853b0ae615d42bc8a7d1532054c0aa82d715b62b9c2e98def08662b8c6a783cd15be0084213821515a60be4456832b123537be2bb85730af23a54191832b1241174e1928a9902aa2b9c069815315b6151c29d82d71d3229f42bb85750af2174c569821500420f34571843315a315dc2b985791182259419789048ba70c9454c815515ce054c56d8e9914fa15dc2b9857905f2243c482845912050c962b985790ba636fc19285d315a23a6453e80e90122013470d8d498bda1c34306817295a337bc5684645809a395a2e9c32501d2024474c804d0c8a174c7568ebd150a2c140518e1b1a9217b408e81210e1a28542e0805911da00ac5614ebd8c8a174c0748091049e364a2e9c6451d320c940748091009a29f456d80a31c36174c6a485f1141a047408f8701145e19cc6bc8ebd15a63b0e1258add85f20cc2322ce99064a03a40488add14fa2b6c2e98a0d0c8a047408f8a2f1af23af474c8a7d15b62b4c17c85790ef93af610b804d1ce608b456a8ab9048a00ac12b80571b4f38f432146458ba6283474c8a7d064a03a404885750af205b458f8613065a0be43778ad30c8a0844739821704ae2b522e9ce9914fa019419280e9012215d42bc812102da2c7c30982f90dde2b4c2e98211042e009c0374b1f814601946d34add9d7a3a6415a8a8500ca197c04880d3009a2c9c7608025004e00ac0168a1515862c7c03b807911da085c1ed8e81164a090c1f68d7a864b03a404880d31d3201342b98579064a0a9c1a08add056a2a140328ebd0cbe2c9c7608025004e00ac0168a1515862c7c03c88ed07b63a04592824307da291e523805e9d833a6454280a300ca03a4048804d0aee15d402c85c10e1a16a400a8357079a2c941ad835d163e0e94590465f8aea15e40bb817d0cbd3af60748091023a05bc30887010b8a03a473bc0911c77013402f4add8af215cc19282a7068203a456d832306561e02192c0e90122034c74c804d064a2b4453e80651c3617b42f9870d0dde17042ef8add010e38ec55c8e578056015a71dc091009a015c0128027141a23b403b8ad5045a395a71cc0271d792b762bb85470a8614ec2b985751c7638e45758ae70a32058416b8adb1d2a0ac41d98ae31a9e1312568c0e901223a647568ad115022b7453d8e531cee29fa56ec0e901223a6402685730aea05e46c98de904a21b24548862b1d812b467568add01d202440268e1b0bda1c342e08ad11426009c02b4ead81d202441218d9295a301340748e1b0be61bbc31485ed0e1a170404885730aea3ab46c9805704a200140158ad11d83072475fc4a90a313af6090806e95a32c047298ad09d5b03a40488e778492364a192c3250afe15f40b28e9902922b7602680e915ba))) (q (q (ReplayFast.packedGroup 6 0x1a2e74c82b11b86374c02680870bba1c042f885d90e1a18341628e7f15e2391c54e8a5b16021a2c4768e9e9aef04741628e7f1d320ac46e18dd31d262aa45338af5164204841258a1711da372456343339d320ccc7624ab385620b142d5804d1d263b4c5548a670d4e03a4520c7010b8a017a199c2b1058a16ac6e18ecf1d32374c026815d1da20be412580870666176c38785fd0202000c74c82b11b86374c50ec04d149516ae2bb85750b5635dc5998eb51d0916ae7498b3307e22cc2199c11d0562370c1628ecf02ba3b4412582f91d32374c02685770aea021c2ec85db0bbe1c3438786ef0d4618c433a8ed306662ccc5a38ab31a9e047c0908b3d1482287426a8d79042e080a199ced104960be42bb8575086635d42cb83331dae2aa46a785aa9daf15cc2bc81670f0135d62bb85751ae93b4e16282b11d2610145984ed18aee15d45908b291a9e10cc5924ecf9c8e10cc57e4ecb89aa2c92764caf1049a2cb2762cd8502c53b0671a80e902dd3af62be85770af615d403b807d003601141e683e09d67165c19b42c5858a3aae2bd851c9d430f3c1e44e9594b6280c5298d791d0f05ec7624e5f809a03a406c4d838562370c74c8a9183f2397c5484b1f89aa0ef242cce990562370c53f804d10b11a2e1588dc3153a3a6453f804d0afe15f4508814902421a2c57e885982be296c0748e1b163e201e191816c8d1715dc2b985970866201a343c24b1d5516c60748b1e858b0e3c02a85770aea0b141fa83ef16760f341b083ac858b01341588dc31d32374c2b985750a3212a41628687080a2bec12585b08d0f15dc2ba86a70d561c0433c868b0bc60e6c043835706ba092c1e68af8858b3a642be82c51b062a12162c5750ae61464254804d10b2351c1628aa5164e054453184270d0e0e72162c2b1009a0b140a9815d1546293c07680a3084e017c6c880d89a8f3b5474a48598aea15cc28c84a9009a216422a81611c6a2c9c6a3839b0d0f1a1c38686a30809351e00380131d8121662b985750a3212a4158804d10b22ca41628b1901ea017c2e0870d0d0e0e6c1ae8e8690b315d42b985190952013442c815d1d42028c6a348598aee15d459384050d4e1c04345839b06ae0d7442c4ea182ca0ac474c804d02c60b145368a6101ea101402f8e979c7a1a9a6a3c04d01d2109c06c8d47073924be26a8593125d3a4e2b985751d653a3e12582f90022004c08383b5040d16c602685b09aff0fe46bf4e8d8432095a743c04d0aee15d459e8d4f079a3a845994d7f8aee15d46bf83ff07fa05545584e859a9e2cf271cc4271c6d375e6eb8b3707ea2cfa71acb2902be298a6facebb048a2bc26f7cdd314fe05f44d84deb8aea15e40bb817d1d9d36566ca825104a62b6a6cacaeb049e2cb26c0cdef15a12ac66f58b3c94e7085c12c4a4b810e28962ec870d0b82016a192c2a701c10ac615883250e23054474b45ab8aee15d42bc85ab1549174e26a891c8b572ab417c84d508662472192c2b1064a3a640268a4b14ae29bc03287111d0a16ac52d8a2514ea09442e989b1012602247438a5c944b0c9474c8a4b056229bc2ba85790b56296c52b82111d0a1c44032804d0ae61464254879f1362090c1308a5c936336040e345ab864a0ac45378e8514ae1c4474c8a4b00ca01342b98575049216ac53a85190952071c31586c90bc2021c3cfc09514d916ae1928a5704920ac45378e851d32292c2bb85730aea16ac53484330e5313544d845ab8e2201342bb85751a9e0f34533835709660e6c34786c90c56071a158c32502be295c3888e99149601940b08a63049e055452780910a8e14ec16b804d0aee150c2b985750b560ac46f7872914ea146425481c7098a29b43158d4f0d9229a42f0877787da021a394c7111d32292c032824f01220134394862b0d92178404383b307e60ff47148a688e53093c0e385d3895a29ca2d5c32502be295c3888e99149601940b08a63049e055452780910a8e14ec16b804d0aee15cc2ba85ab038e12a4394851914ba29d42598a671a9e29a41fc80870bb2176c386870f0b9a18c42e98a5b05f2135410347298e223a645258065149e0244531804d0f3e3b5c53a85091c691c462ba857902ee05f410a8a5a8b570134192815f02c2298c74c8a4b14ae055452780910b56093c311870d0c7e1c4412e8e808e23057c1928155149e024474c8a4b00ca295c0b08a63049e013431586c90bc2021c31387010ce618cc2ea85770a8614ec2b985750ba6296c0be82f90666081c2858a750a3213145368d4f07da29a22e9ce9902be292c0328155149e02442ba8579042239cc10b8e39140516ae032824f0aee15d42bc8df50c56189c36487010bc219cc043833105f2296c10a8021079a29a41f68a6c864b151c29d80d3064a174c394871106420b5c2d582b50eee0c840698e991562058c7648a249aff15dc2ba83f907fa3a4a512c57916122b4451288a68b570c942e987290e220ad406985470a760c8416b8777049e013404985ab1afe2ac46ca8b4695630ad43bb857515a22ac44634d9580ca093c2bb85730aea15e46ca8afd05f222bc45c8ecb116936562bb85750af208541088021042e0f346bd83f9167935fe026824f056a024c2d5877700ca3a646ca8ebd1afe165c1ff8e8e9caf3a340434d7f8aea15e46bf8e75042e08422d5c5730aea) (ReplayFast.packedGroup 6 0x2bd42638a3d0b27164c47b4b41855e07a45854b3394ae0aac5304b3184da19ca596cb3b01322ab258fcb2701322a92588c00713a602644fa4a3b9476092c1248ada947728ec5784afd95c60aac58a4ad1809a371a55bc3f51d262c82554caa914e92ace15a8d7c95633aec6fa8aec9553135452d4a3d960212cc5694a3b849e2b4a51cc0e500ad288e6d985c094372b6c28785770a8614ec2ba84c7164212cc4d54a1986922b4250bc34304b928262cb84b31359249e6ee8086924309246be491d8d121a563878694922f15dc2ba83f107da2ac242cc04d010e176438685c100b600144d8479f95a639cc5064729879e100a378ca151ce62bc2363c0871bbe0362345c5770aea0f32343c4d51169177e03285de8ceb0ad46c94647848a093c56a45df81460ad471b45d38956249a2d8c4b3124d16ae103800f0201143e6c28b2c8a17021c2f086c90de2143a1ddcb3f0a8614ec2b98579098e386449543339c7a18ca158c643069609720ffcde9020b1b24323825c800f3a6400380951516001c04a82b10aee15d42bc810502a605540ff8e2906660eec28585ab16522cf45a382f90ba516ae2858333000e02540ff8e29020a054c2bb85730aea15e42d5891d124216c42cb8eca8b630ac4003809503fe0eec5a245ab820a054c00380950a160be4593450b8562001c04a8dc315f50eee7498b30866707fc00380951c522cec0828433000e02540aa8b40858b2d1c2138a7483ff04140aa815102a6001c04a82b11b861e7c57d81ff0aee15e45938b4105f2109c48b41ff820a001c2ba8155071e025404480550aee2d0450d843316760f241ed83ac820b3adc003c2b11d3215dc2ba82c5000e2a1c6a78e931b05001e1628e990562370c6e9804d0666001c0a8815302aa1a1c2d580870bb6177c38786ef0bfa18c434a86c703fe3a4c2ba857703fe353c2b98a09020a288c051810705f22ca43948b24820b29d40828b2c83ff299c57a8b21020b028c17c8106800f0ccc1628e990562370c6e9804d0aee15cc2ba8579077605840af86870cea001c50c8d4f03fe04142fe870f0bb6021c5548e6905f2248448e85b10a162ada082c103020a028c17c8a6283ff0ac416281610d0e3a646e18dd3009a28ec42c8086800f19d41dd816106660b142bb85730aea15e408e868b000e07fc6a78e6905f2248448e850b1aed07fe59b8dd707e638a2003c11d0d1619d415882c507760584343815f066639fc74c8dc31ba601342bb8575010e17642ed870d0e1e17042fe86310d2a07fc50b8d4f1446028c08382f9154a2c940748007163d288e5318a691d1e2c7a50bcb2105f2285a345c67505620b141dd81610d0e057c6e18a3b0d1519d615882c507760584343815f1b863a4c57a8a1916420be451143bb85620eec1628d850d0d0eee33a82b11cfe0b142d583331d32370c6e9804d010e36141dd4a1f809a001e00380588777177c37786c70bb61c3c34a86310bfa374c2bb8575077604140818011143e0be45908b2d1a9e2c7c5924a1f8bbe1bbc3638a08877715dc2ba811d141207fc50f8b21154a353c08f8121164a28e450a84d500820eec1e78078943f15dc2b985750af20be450b8921123a353c2cb8eb083ff2adc5968a1f05f2085c083800f03fd28265788afd1602165c22f467585620b142d58e991b86374c0268ed315661aac0ae86790d0e178e2f1808686670b1473f8e990562370c6e9804d0aee15d4199815102a6055476886871d9e16ac04385df0dde19d45048a3d1a9e2c4453782f9125e2cf42cb833703ba3a8a497c2f90ae615d42bc892e94df29bc2198a6896232d1c2198d74947b370c76782f9166e2ccc5338597066e0ab40ee8b1094133a641588dc31ba60b1419981530d0e01340aa85ab010e176438686a30aee15d47498b33166210cc2018ea1165d0cce16282b10aee15d4199816102be28243438d7f1b9228646a78e931cd20be455485b114792aa653a83f914d128660af8161058a3a641588dc31ba62aa45338a1901d2366a6e4cdc315ea3a4c51d46878d0e092c1268b211d262cb2343cdc315e22bd474986869aff2824199815f02c20b1474c82b11b86374c02685770aea021c2ed870f0bfa18c450c8d4f1d2621646bf8101001e028c1038dd514e935fe1998a0910b21764386860d02c2115417c8ec1154921662ee87010be21764386860d02c20ac46e18af110b22a7250cca6715ea2c840518e5094130ccc0af80ff141202145118a19147b35fc55b4a198562370c1628a3b010a03fc08e8e7f1d32374c026811f024235dc1f983f91c5229a451e8a1901d223b46bc8ac9042e00ac0bd81ff0c661c042e280589aef35d41f68b4494831c042d74a3b9c8e0fe45804a23858a39fc74c82b11b86374c0268e931552299c57a80e9142e29043194a098666057c0b082b11b8635dc50486871d912826199816102be35dc07f811d058a39fc74c82b11b86374c02685770aea021c2ec85db0e1a1c3c2e0860d0bfa18c434a868b142e353c5118ab71daa2ab474784d50772080c1e7806d042e01f45044a2381fe04740af81611cfe3a641588dc31ba6047c0908a2301d205cc51d8dc909aa0d345924dc981d23a641588dc31ba60134563c207000a016251dc34d1659288e5118a0311da3a5250bc11d1552047c0908a3b142e23b46bc8e87158d)) (q (ReplayFast.packedGroup 6 0x273a339c3bb1b86001c2bf85330aee151c2bd87110ce6279c5928af10e3e2c140f081db16162b0c11c829d04321e7c219815516511e7e40d884f05d220ea38fc0070f3d19ce38883bb1b8615fc2bd88030e3e0be433981e103b608e44168155104920b62bc8b07162a22a456448258a8e15fc299829d05f215dc2bc8825117210cc416886d119f086456048b98af22c6456688a986860864415482596122c0c219886c8ce71c7c17c88030e220eec6e180070aee15e44ef88250ce607644f18343120919ce00389df0afe15dc2bd857913ae08e43394825800e350a38fc3bb1b86200c55887111ba6001c2bf85330a8e150c2bd89dd15da2be40f081db15fe1284577823915760a741a1871f1ba228c41428879092a0eac579471f8aee2844505808d104a20ec38f83b31af5200e1dd87111006077c17c80070afe14cc2a381d703ba278c14e88a910db15dc2bc8905123e0ba443648a982aa34e2401c3bb1b86001c0ef89dc8fb3076c11c47cf812e022c50947119cfe0eec003879f0776001c38887cf0776077c6e1800713f624bc4ee47cf8776001c3cf83bb1d26370c6e987cf15f22cec5968b2f0496014c1f78d3a8f9f0eec2b985750a3212a47498dc31ba6077c3e5c00713ba2c444fa89ed04960fb4029835d1bfd1e7e0ef89e68e23077c4f846f19c9a081a343c34f04b9131e2b984c7064e233a339c2191059197e02881c68ba715fc2bd85750af236dc1084545869235ea1ddc1631cfd0b1604d83f1010d058e2ba857902c62a141628ecd15210b1653e824f00a22a2403485730aea15e428c8a8b09520fb41628e73042a28140bb8672858b2a2454583ed0ae615d428c84a91cb229f400389cf0a8e150c2a282c5011e02645028a7900761e7c0a88710858b093c0288dee82c701941dd8adb00a2197c0b18d950a1e39a416286f1165612b43398b26858b0eec0b1850f15b62c9400389e7058a151c2a1853b0aea13542e982d714c6130c59581e9095a38ac58545d38a1e2b6c1c785770a8614ec2ba815f1da2130c59584ad1355058e2ba85791d9a0eec5928b2707da15cc2ba851909522b6c32f805100ca28ec0b18155163e26c20b1ca3b0776174c2b985750a3212a45938adb164a001c4f382c50a8e150c2a281630d0e285401d879f0e2304d40f280b10742064c011468787da197c02880650ce7023c4d845d387762c9459383ed0aea15cc28c84a900ca15e40a88b1f1d9a2b6c32f8051147626c22c9c0511cf90eee75582c500ca151c29d85730aea146425483bb15c60144127859305ae29a405182b50d0e0be40be85d3039a2cf4315862702aa1b243808aad0bea180c33980d70202059c56e46878aea15e47668af88ba70ad4051824f00a215dc2b9857905f205f445788b9039a11645a0862a8b272cec1c7815102be2cb448b8d3a877715d42bc8ecd0a8e14ec1dd82d70ae615d428c84a9058a019451d85d302aa164c34382f90e22295c5728a99009e028c1f68099010e176c38785fd020204743cfc2611d791c460aa80070e220ad415589cd03d22982388c17d00a215cc2ba8519095215f42bb857b0af2131c45a88af039a0f841d9862b0d92178404383a716211a1e0aa806515f62a745698a5b07da026402882b5124d164e2bf857d0af615e41f381490d0e0be42638711056a2b9454c859314191c462bc8a4f14da164c501468795f62a745698a1114b60f4c09082b50f95174e2a3853b07760b5c162838f000e15f42bd8d811a723b3c53782f9098e16c61d583e08b2704841e987d8898f15dc2ba8579116a22bc1d888a88777057c38842c580ca37dc72c8dd71b2a0b145928adb0a1e2c8432f835d09660eec53180a3098e135457886f11ca62b0c01880150b5a1c3c2ed8689010e37c40458d46898f0eec53185470a760b5c56d8e590a1e2c84259800713ce150c263857511e50eee56d8e590a1e2c84259853b0a86131c2bf857d0aee034c0a88e35154a10cc50d84d515e21bc473981210292200a162c53b1cb2150c26385470ae615e41628ae3167e386446c8e59167e386429d8543098e15fc2be85770ae605440af8b3d0b2e0eec4d682f901fe2be44088e7302910b1672c8d950a76150c2638dd71bee01942bf857d0a8e15d42bc859305ae0b140aa8a090b6207dc7298e73042208540a4821702ee174c3438adf14ae2a643cf8ab906ba028c090803101160054520806e8d0f0ad45338a4f140612cc04589b08ba7174c70a8b350ba715dc2bc88b311c603fc3e745b18a76150c26385750af21a1c2d88adf15a62ba417c84d50ba5282629d8543098e15fc2be85770af22bac53a8b37056a2d2425888b311c639d407f8e7302921f3a162c5470a76164c16b8e590589164e29d8e590a86131c2a3815f141207a41678d8108662b9c58c82ab0b25236616b8a69056a22cc47b8327118916c615a85b105f2296a343c5750af228f417c8686858b2c0429d8543098e15dc1628aeb15be2b9c57484330956238a162c5770b26238c46c8b35058a2cda2c9c57308662d1c59a8592941314ec2a184c7000e15dc2b989db13f627b469c8a0913ed290652085d0968b38140394b418d9217d406e4b019b0229be2198a6f056a2b9a479cb4111e51f1e3e3832b0fad16c62ba8579056a299c53a8aa90b612bd60bc81c4947b2c042a1853b0ae6) (ReplayFast.packedGroup 6 0x5f4049821b1c450c1e2fd83070a1f316462e8bb718b60144127806304361eb2183c5fb00ca1774032824f060e336461a82f902fa028c26ac107076b174c1034307860e1354339850f076a3ab4331467396e62d3c17c821b114e208c18a830c89ab0d241da80a309aa198e0aa8c7489ab093c028806505f213521dac24f00a201946198baf05f235f410d8e0d04050c1e18383b511ca191e28985a08bf717ec62c82b5184917ee03285950bbb32dc6598c311786091417c80a30436041c10185d39a7a18022cac065049e0ad461a8b6118662ebc04982f902fa086c71082068afb37a42a1c6c90ced14ce12783430a1e30cc5b9809301da364a287c24f00a22cc456e44d59afa041c736862a898f0abc6c943bb99b20d0c66d43b5888e14fc2cf4307860e0ed422188c111d20c9c457830d062216242a584ec876b161c2c584ed061a152422388af11820c9c47443b3857a30c41568cbe860f239447d88c7088e110c193854d0b160c1c45a42bd856a0aac61c41f98e1a17ea0c9c0070afe151c29d857b0af20eec07d815703261c7c16881f9057a27c45928b07162a29a47518343114e0ed46e18af903f61f641d943b587760af41da814f15590ed615e8193160e1c7c57185470a760eec0ab82d10ae629a47518b25162a0d0c4658579114e1c9c02782451b0203ec0fc8097076a2be46c582171bc2116c0ad8b3c876b35f40fd8d4a857b0eec0a782bc876715cc2bc882310420c9c41442bd80d20eec07d85470a76055c38f82d103f2064c33982bd0cc62a945858b05009e0ecc56d8dc303b62ac45788ac309aa08642878ab71bc10ece1a780fb0cc6013c03481f90aee15e415782431182229c1d98de1042e07ec6c58af0857b0eec0c9871f0ce601a407d85470a76055c16881f90afe15ec6c083b307620ed46e181db156208e429984c7057a2a8c54a8a9d06860ab410c8822857b013c55880fb0a8e14ec0ab82d103f2174c73282bc898f15e454f8b0315da0ab426342bd809e025c1a482bd1af60ab44678ea88a6701a40ab8a4f14ba1f2c1a48736876b0eec07d85470a76055c38f82d103f2064c6c083b300d215d42bc87110a86191c29983b502b61f3c2ca857d0bba36d415e45dd95462a645148e9d013e039c74d42bd8af2025c1a48d7b010e229c2ee81fb0e0228c42f882bc8afb0eec2be857b1cca0f9a2cac573153e2c0c58483450b2a232a3e7c157149e297404b8e888e3f0eec0a783bb03261c7c00389f103c22b8c0f38ac902f22c94323815714d2013c15a81c50c461c3431f85470a760b5c58380fb03f215e455680970692229c12b81fb042e38b238fc67303c2079c0a781570e2201a42b98575076a2b6c5528b0516562b0c121809702f2056c5948e83136212a425685190a1d0ed60ab87110a8e14ec16b867300d203ec0fc86471b020ecc1da83b10f961f3c54f8a99152a0ad46f58e9d0c561b242f085b7010e023475c809f0e3d1f3e32381570e22174c7328803012e0d240438d7b0bb2085c3868d8b1c06183408e881a8ba71f3c2e9882d0692282c6bd482d94262af4576821d00622d12412c01510ca18aa40dc16d01c628b410c8a3090071c4456a8a33157a3a040bc8d9905791f2e0ab8a4f14ba294c04b83491af6085c10c8d8b14b519ce03480fb03f2055c00385470a76279c4ef89cd029e09140278e2713a619cc1a48d8b1b86085c16b8d7b0766286239bcdc30aea014c39b8a671d262aa2339c06902ae001c4ef8e27139a274c02783490ce62724071815b13ee0fdc6d04673800e27744ef857f0ae615ec73289c50476086c0ad88450b2a27da15ec09f01c6035a0c9c3bb01f6001c0c982bd03be279c0a781931b86001c4f889dd0ce613544fd4777803e0e3238fc035002919ce0348dc30ae615d47498ebf0f95064e1dd814f0325150e4018b3283270eec0ab871101f6001c0c9866313ce2c9456d81e916160abc763806915b628ec5788d7d0c561b242f08b27163e1dda299c71f1b01064e1dd81570a8e14ec16b867303d207941308d8b077603ec0ab85470a760b5c0fc85791476064c5568af9162a2bf4263c3451035064e2a18547032636040ab871101f607e42be857b00d20ecc1da83b10a66209440184c707ce0f84732803b10da05f46be862b0d9217842db882d0706008c04e8015115228a401a8a94915339ac0758b1690db200c54c8a2f15b22ae472a83451b9d20b62f085f5010e035c04f8a29013228fa412c57914ae293c53083450556206e45381fb104514ce2a185330af612843888ad3153a296c57d8aef15762bfc15a8099068a05e44d888c90992230a38fc3b10e3e131c401c2ad056a2b62263c4c711751e7e25889b08e3f295c5278a61068a0aac45d4711809e014452b467381f607e40ab80070aee15cc4ed89f113a62734028824f00d20ad433989fb07f213544ee8d8b1ca639cc10b89d7138a022c0188b450762056c474859713ed19ce0348051000e15d42bc89f516220fb404385dd0e02189c33981cd02ee05f410a89dc8ce715cc2ba8ebe8777001c2bf85730af60eec6e18673150a2a244e78a7f15223a4c54383f50e222a0438f81e103b605545418a7b04722a341a182190b2a211238fca811d262a1c0298a851b8629fc1258007139e374c53c80970692076c7378d7a8e2319cc1dd800703be)))) (q (q (ReplayFast.packedGroup 6 0x18c4380870f0c4e183c31587390e220aac6be47118e2231ea39cc6310e1e183c2fd821903ce31bc388c097069205c2315c11d1c06085c2fd460198f6047c60545fd8c621c3c32086330e02189c02882451afa0aac63d825b812e096a2fdc6310e1e19042fd809b012e32222fdc24504b117b610d821917790ed603382f9076a04022e9c2451966316403382f902a231cc04b85951786086c09082030c6e1b242ea86030bd916561a4809705f209142ca82171c0604740b885ab80ce184c30786ef0e1e18d42fe85aa8b2b091417c80970692019c3178202838f071c2ca8ccb19de318c66f8c3f048601940be85af1902025c2e98bd70436048410086370d92175403780311942079c67e82af01d636922e9cc630b5e320404b817d00ca090c2fd8cfd055e03ac6d2871f0ba517ee63185af0be7320403285f1012e174a2f8c21903ce32822e9c17d0486388a2d7c0a300ca16bc5eb824300ca05f410d82010c621c3c32085d28b5f17c467e85af013634622f8c17d048601441578d7d0c521bbc31385f30e02035c31980e70402305c10b8dd08b5f05f412181e71c4a32822cac59518ba32dc66c8c3500ca0be40518051049e05f415a820709aa18cc31886370e021c3c36485f10ce2180c28780dd15ba0cdc080816708b231dc0aa8cf68b2b0eec2ca85af18b630cc5e3808d056a01940288245075233ac6738ce507de12c449345e1811a01440bc821f1a9a07122d7c24500ce05f42d78c25175e0be410386310e1e19042f045ed80de000c08045e18436174e04682588b5f0ad40be806700a209142d78bb704361ce22d7c2b502fa019c028824505f217ea2cac245196631646188bc300ce0be402780a30436080c31886370e1e1b242ed86030202048463981550b2a33521ddc245060e01441368c5b1866019415a83bb0b5e31d404b80eb19b6079c1d48ceb192e339c672817907de1e7a2d7c5d30c0216ba2e9c03b19b6039c60081351ba20eac03c844f0a060f822d7c0a300ca01442e9862b0c461b2438685e10bea180c31f808701ba16bc08e810308ae055467443bb856a143c2f685f30e1a1bbc31f8629048a174c1dd825d0c03026c67345d380a2079c57a8c9684db09142e98c25056a1804388826d012e314a300c17d00ce01446be86270e0218cc1008217043231540f38c5f01d6039c3008c5284db0ad40be8051048a1c44629834904da1cde03386110c6605b4100871f823a085c701471182fa019c0288d7d0c56189c36487010bea18cc06b8201013e085c300cdd117d5174e0be806700a2091417c82070c6618c431b87010e1e1b2431386410c06174c04d8ab31895174e17c8051048a35f41d982b50ba6079c6148c2d06923a322e9c5d30b5f29cc701450f80a20ad470d430798b20c1c04d8cd2860f30c40518cb305f2019c1228307023a040430086ef0c6a081c0bd8c9503ce0ecc65f83431ce10c1e1228e030bfe085c710425b8692096a0e3c3070a1e332c6778c6319be2df461f8051048601940be81c701d203942d78c80838f024c0be806504861c7c0e38c1700a2047409a8c8100be0e4e04985c50e0218441a9816c80bf024c02f41c78146024c0be8065048601440148e1f0b821c342d486231c2600540e3835707261c4468b471f9c46085c10c8e1119411c46028805f07461704254870d1bf50b1616283f11b5d16be60b8dd102aa085c68d82010c621c3c2ed8533858a346226ac06509a9143e183850f196e32cc5b88c591862019c17c8093014614cc08085af18e603a41a487110c621c3c30781728e23024c0268067048a081c00280570cc7171438086431d4916be08e8067048a17fc2ee86310e1e176c2d745ff80ce081c101817b042e384464a45338126013417c8067048a17fc30087010dde171431a82070406001410b85331c9231ca299c04d1ba228e45fe445b8146024c02682f900ce0914299810708b6335433180e902aa31ca331c093009a0be41228e1b0bda1c342e0804d00ce37a43648637158d116e3318e3701ba116c2fa8543066d198e22c84571cae0cda299c04d00ce17fc30087010dde17c431a8e1b040603a4072821718e637445fe450f860e0144127850f056a309461a8b611866019404982f902fa081c318870f0bb619042998c4d02aa3a9461445d380ca047409a810101422f9a299c2c51895143e12780510a1e2d9462e8c5b184a024c033817d1d5a35f46c98c530c4e03943808beb0c66374410b82008a1f093c02880650cc6093c66c8c3316e62bdc756809318ea14cc6c98cdb01ca300409a80411ba201e4281846b0b1a0a5c06843078ba60c1c2878cb719662dc462c8bc3048a019c17c8093004e086c10186310c6e1c3c36485db0baa01bc0908c730bba16be02682450b2b0b14669450f856a165461243078ba6143c2e9830700ca16bc65b8cb316e230c45e1824505f20134051821b040618cc31887010e1e17c43388e1b01ba0cdc074845918e617762348cd48b5f0194028824f0bba2dd466c8c3517960be40be80a30112009c10386330c621c0438785af0c4e176c00a81cd010e19de1ab83930ce712a41d18cf28bbb093c02880650bba198e17c817d0bf7081c13686328bbb30cc5b98bc71d5a31d40aa802719d2024c127805100ca339c51282c48ba7332c6778c6319be2df45eb824300ca) (q (ReplayFast.packedGroup 6 0xbe410b8b6518a6024c331834917d635e408e8170877705f412182a707762df432e86251b0e382c2e48201042e374460b879f0e1f03942f9c151187d0eee153815102fa090c32e86251b0e382c103820105f2085c5b28c251ba2024c6f480e517d5080e0a28193010e0a9c3388203028a064c04382a7077617cc63a8cdf18b60d24121805100ca025c12e863f0e1b1b34383c62702be33a22f9c5f318c6314c04b865d0e0336ec31f86ee8d0f02841da45f382fa090c32e86251b76382c31f820704020be410c8c811942025c12181e70d0e33f21ddc1450406064c04383bb059a337c2f98c62840705140c98087054e080c338ccef18ba33642d7c24b05f205f422dc207060f18cc16ace4303890b36166854105a9080e1018cdf02a20eea136cdf90735080e0a8814504da30fc2d78c62828b31646658cb3196e0be412581451786086c0468e210405051662c8ccb1966092c17c8cb70326021c153830716e2116c6398349066219c47058207001e0514738445b98b2116c37fc1511861165631a8e8b06610c1e62c8ccb196632dc183859502a231ca02fc04d00bd0b1604d82c48bb709042ed46fd80c6379a37dc051136116e602985b8876b092c1da46f9812a1002379c3f108091bbe1228ea48bbf093c2ef46ed81423982374c2491be5016e026805a80bb013402e4059809a0162080c0650201071602881c480e7018c039420580ce0812100c0670401040e0328102820f0194083439b80a60e6a037c06300dd0ee603483b88733014c1cc439f80a60e7a1cec0530739072602881c8839b01440e641cb80a2072a06ec04f01b9036602780d881b7013c06d43b780d20eda038c06300e1081e0338206877b01a41de420380ce080a323c5730c8d1b8e38386f88cb71c1c32d46d38e0e1b4a36ec7010db91876380861c8bd31c042f446cd8e1a384a2d4c70d0b511a4e38686ec8cfb1c3434941838cfa060a33dc67d0cf519b633e866c8cab19f432a463d8cfa18f2305c67d0c1517e633e85f88d831b3436046b58d9a1ad234fc6cd0d3d182636686088dc31bcc37446db8de61b6a34ec6f30d391b5637986d48b771c4c2dd46df8e261b8a33cc6790dc11b2e33c86ca8d5719e435546858cf21a12364c6c90dbd188636486208cc31bbc33046138dde184a2d6c70f0b591a0638786808c371c3c30d452f8dfe14ba37ac6fd0a5d186637d852e8b771bd429741838c32060a00ac5bb002916de2db80148b6716cc00a45ad8b5a00522d4c5a90029015e048804d00ad1f2e026809301de00a408f80568cbb014449046378146035e02780d68c6315cc32e44a18aa21282150c55305410a8e2a982a289d315d427445a18ae616822cec5730b390c2e2bc830a8b3715cc2cd459f8ae6167a220c577088113b62ba84ec888715dc22144458aee111221fc577087d127e2a8849e894f154425344a38aa2128a252c551094913ae2ba84ea89df15d427744e78aea139a14fc553053d0a962a982a4853b154c14e43118af20c42186c57906190c262bc8308888f15dc223418b8aa6062a317c00713e1180e00389e28be3001c4f345338482071e0338e22810f071c0438ccb19de05446408c630a662df42ec87ad182d176e31782008bb30d4c40d453399de0544640809718c6337c0be8065048601443d68c17023e057c68d85330bb2176c386870f0c1a18c410085f119fa0d3c078816c80af38fc02b4087838e021c62e8cb719b2019417c824f02fa081c31b86c90c06054463b85d30f5a30122e9c0650142047c0804087810e071c2e98c5b19662dcc0a88c750692206c3e5482d8916008a40dc09301de047c71f8e1e8b8b387c2e287010c860972401c4f50b191906328863b8de618ea2e9c087038e174c401864116ca314c33187ad17d517f602080c71af201e414c82970bf9198e049824501de198c70f464190361eb4320481b848a019c0be82f9040e18cc38085c500a202841da811f16d2024c014805a8c830914033817d05f2081c318870f0c822d6c7538bf0900709145b88c5918e6024c17c834910061eb45fe480381de047c3ecc5ab02d91e7e0498e1e8bab13c429145d382a2071a0a2c11d0bfd021e0e3814518ba32dc66c824f00ca05f417c82070c621c3c2ed815118ee014467a8099010e0fc40af8cf6828b071c2e985d502a21e7a0a1c1450b16050a3e7c1e7192d1e7e63a8349048a1e7c66d82ab0ee203c43e5cc010f5b0294070479f98ea025c62d806500a2079c64b8ceb02f2057c67486270bf626c2313c3f119cd17f628182388bf712c41d48ce48bab0914033817d02a217ec2ea8bb718a6086c10086310e1e190412d45d582fa019c12282f9040e175431987010c4e014412285fd1afa086c39cc2ab179d1c4604e80a5076a18ae3158121023e2e7a315cbbb02462fc22eac17d0baa086c10c862383ce2ef22eac24500ce0be410386310e1e190431987010c3a096c5dd808d0baa048c311803d17e1175603382f9040e18dc36485d5076a000c037425b848a096a311c11d1776048c5f880a5018e0a0414c8c6f006206822fdc17d00a2091401d862b18a6025c1a485fb18be0aac6be88c70c46189c38687010c7e1cdc12b80f1042e2fac701807b0756050427a83e08bf705f4033824503ce315410c85fb040118ae0be806700a2091417c82070c66) (ReplayFast.packedGroup 6 0x7b403b814100f6286c43683e094370e0c1c38a1b019a00740e04a1b8186069c011492f812e24ba4e7c40f00761c4c0be81650e52272610b89ce8e53025c29942c5810e1c4c20782c51392025c5c1804102fa01441208067142a1abc3668e790d46080410b872900f528561f88a14939301040f3809702fa01441208067144a28a404b8a1b07de27241d48ca694530fc41fd83a91a41289635786cd1cf21a8c1008217043201ec3948ca8943705846914a198c2605ba50ac1611709284e60f83f102c230824fdc15d16c10b160be8241058a080410c821702ca27ec5b68043139f273c03b49fb82ca00ec70185b100f5278e08f816e858b05f412086331c8607141538051012e019c7058e630c6a37141628b5b1706174c1f883f305ee2e144f18b86858b05f412086331c8607141538e090c6a371404b805100ce00ec0f38533042e086403d8bf5195a32a41e785d3095a0b1417b8caf1956278e2cc834093b70d7c1d1440f8e2605f44fd8093081e1c044ed49df812624ba454c4a907462f7223dc0ed13bd103e38080870e2627ec207847b17e201045558093000e22a409f8141125e085c10c807b18de0f3c2c68237190a3224016805b0b961aac20348a98082024c0be824100ee085c0e3447b81ca277a207c70113f61c4c043840f13c628346378007155611ec09f814111511f3e17b810088f70a6402180d0881f1c044fd8a0d18de010c049871302fa0144120806717e202843cf80290b82170c2e48dbb1c9616a46c68dd9038a3824100820708f6158c10b82fb1b3e02f43e7840e9423016c6c7865c881f02f420780be941b024c1208219066528260be80510482019c504821917ea02843cf80290b82170c6dd8e4b0b5236340e28e09040e11ec05e80bf0ac60bec207c5e5081e282e2dd864a9413024c0be8241066608045fa86331c7a1e7a502c21b011a14ca4fdc713010e1c045b489fb013632224fdc9fb18f6090464489df1407014403382af0cba361c1d486af07de321a2d8c453028e16242d849fb82fa079c4e28c6e93eb343c2588d0693db1b74268492182fa014403389ed13ea27dc05080e7189e248401b83a9189212c41ac88251c1127de028806717ce0abc32e8d8707521abc1f78c1a93eb343c1d48d0713e312c437dc3ef0df527b66858c1f01ce312a4f3c4b106b20e6a4f1cc7b135a277e0ae8c2893bb342c4d68c4a93b72eec10d853293af2f3c4d68bae8bdb05f42f6853293a731ec4d68c28939f01ec2298147139b162429149c982fa27161208219038d08d60218235027601da4d8c01d015a0a7c0e049ad855e26ae32e8d970c6d24be0be853292430eac62248b5827e05042c647138e0231cc04b80870e262dc445a8bc304360484013806f0ba238f402c80e911e7057461848b5812e23cc65f834f01ea22d464a80431242085c6cf80f5069e025c12085b4924f38f471d49218482019c12b85db0c86001471e805891f7047c014805691e723cc5fe815d186203a404b88fb042e35e448bc11d072738ec074839291f7010404b824111f6245c00281c6922f03a447448fb8482025c0748333192a0a6408e80d0866705ec015820106660162479c11f01de00a4474c35300ad1c4e3808c73012e090404387131786086c09088e5192a1bf41a781e7197d1bf610d824100ce1bf400285da91cb00c40bd88e380de2a3c100471398e6025c12080670e2632fc467815d1862013c0758de10e3e368a46cc11d1c05233e0b08cd511730fc466948b580ce08640bd85da915f115c06c47138482079c3898c948b9f173c03743df846e16321b2c36506c6153a11bc043046e0f7c03d48a98b1a21b6021823709f601ea432c0591b2218da3e7c2db04b91c4e10c817b038d1c060a980868ce300d40b8c17b050a08040d081458c3a18ca043c193010e0a9c0a281710ce10c1e2d283368563048c343417182e205140c98087054e0ac41838c5b19be2f1c63a834902421c4c66d870116e6009c07a80568e032f1c63a87cf011a090c38081ca8f9f17ec6754713978e31d41a48c5b0242219464b82a70f9e2dcc75687cb1866300405280470e2506260c4854f0bc207023e7cbc718ea0d2462d81210f9e2196121808d0062087c37e42b18326021c0a2830702e22f1c0a882b08bc3120c01142b199be0b34153808d048617845b98027056238f402d481b838a361c2e4805a8bc3090c0f385e1192d0c1e0a2817d048605c40c98087054e0c1c5db821b0cc708042fec6330777390c32e430782fa090c183820704020be410d8bd682e305140c98087054e05c4338420381d218da0b8c203028a064c04383bb18b6337c5b985fd18ea0d243e58c01054e3ab4619804119be024c121866301ea336c0b881c502f2206c64b4171869218a46dd86130c7e096c10b8d9f02e1198e1538cdf0692024c1218663038a001402b8059023a17246bc8dd9042e096a331ccdf0692024c3148dbb0c2618fc0b6825b023a085c6bc45fd8486024c0a88065054e0b3461980a31b260394600813502aa33a42fe801f04f60b5c2b583a319ca0fec71c43bb828a090c1018193010e0a9c0be83bb0cc62df46318c811d5a176432e8c3f182e18946c38e0b0b92080410c8ca10082017c40d80f519f9206e052871385320332331c17d04860a9c32e86250c52382c30982070402))) (q (q (ReplayFast.packedGroup 6 0x80c6df858f08bd08d6043808315c62b842d981f111da08d4021822f027a17ae2ec807a8b6716cc6598c59010e17ac09a8bfd01421c7c1da85b48e3f05ec380c1e3192917fe17c81008b67021c0418cb318b204742d945eb810e316465980830b6716cc2dac153199516ce5b888ed192a00ac12582f90bfe071e3198e3d00b9022e12582f9068a1f62041c087196616d40418c731786022c62c812103ca32540bd8031043a335c03785d10c3a1c040d14083810e31640e385b518e6020c12cc09919a505160bd8201028a068a041ccbf03ca32546598259199605ec66b85eb17fa019438f80830f3e04740ae8c3101460ea41d58cd1199e00e41ac816f0c2616ca3cfc03b03ca380c118872981920344054829c8e3f32cc12c8ccb119e0984701811d11e601946e545eb8142047c01a8285057e17ac31081a50e0312541d58cce84b332fc12582f9068a09645e1812101161f6212cccbf068a0be412581e5192a05ec12c820717fa18d47458ec3054e1eb41d945db86b20e622dac1530b690b1601782c48bb313ec2c645b5996631640438ccb0b6a2f0c2e281e51929171617c824b00ca05ec018821d040e18cc705861d0346335c24a8ccf074e33446698053011e0fbc73145b59966316466582f9038e32fc04381e5192a09645fe8dd10462054418682cd07661dba12cc17b0496028401a83b50e3e05c20e3c1e9010f021c0e382590b6a33b43cf80eb02a631da2dac25919b2071c0438ced196e31744d6879e858b08740b842bf806a0a1405e4259838e021c12c82bf19b6054c63a80eb11c50afe15f81c704b2336c62d80870e0231d41628b7300a2090c0328097069e131c6198ce702be33a41f88da0858b31d462d8cdb04860d3c162840f91c60dde1578636858b025c2fa8dcd1bb2183412b816d042e04740908e03178d03060328051004a0104021804500b2300464b8ce30b8602840bc82851b1a186c2d680c106ee069212cc2bf02fa281415f817d00ce090c02881c7010e09645db8c5f081e054c1628097069e03d42ed8b65042e00ec1d4807b18ce0f3c63483ef1b61103e15f81c704b2317c5db840f012e0d3c0be80670bb6085c2da8b650b8a23945f545c5812e090c2e245b582fa025c033834f0bb6085c12185b51c05103e12c870118a5096615f81c7010e103c12c8bcf0bb203ac0ae8bae8bb305744eb4259881e0afc0e3808704b21ca42ec80f501d21bea2ecc09702fa019c2ec87cb0df60d3c2ed821711cb0d3c0208097048601dc2dac11d0b691f2e2ec8041012e24bc10b891700ed1766506809702fa019c02885d9069e1f2c2ed8bf5042e010c03b811d1426368a2ecc5d918151ca65bc8729115303ac4fd4729935a27ea37dc15d187119de0be806701d6188e1d489f51a0e1bec6854259939e071c15f8729081d071e0438259038e32dc62e8cd9179601940a98c770116188c5ba89c5004e057433b8c348e27022c1c94623979632dc1248c5d18ee0484045821f03ce326210fc21d11c9071e12c8087057e1c4c10f809718b605f41218bb70436071a10fc21f0c462f1c45480e911c7057461948a9804e048447446fd84ce0bf2311c24302fa188c01388e28c4717645cf815d175e03a45068bbd0532025c5d785d9173e03a45068bbd122e011c068435381d205f402880590b8237346dd86cd0b52397c7048357072e22a210fc09706a62f1c5b9812103ce087c0188c968b9f0f5c038421f8486079c64b821f0b9d0d4e0be8065012e090c0288353169e086c2f6c2011c16398c50a8b8286a717b4090809706a61bf22f6c623012e06542f648e3812e048410d88e28e270afc12c871318b62edc0be8a048e27021c207867382a631d215fcc590e2632ca12cc08704b20afc65b8c5d19b22dd40a98c77138a19cc67a4677814609240be805100b217046dd86cd0b5219dc70449c581d21e7a339c0910ce61e7e0ae8c348ce7028c0328673005a33c4299824900a236ec3668e0907de12a44ed8cf28ce709240be805100b217046dd86cd0b5238241f783570ce50afe12c8087057e32cc5b980510486024c0a98c7519ce05746198c5b00ca27140748a468a67170471d43939432171a162c40f18a50afe50d825905b2021c1908a25058a2d9415f8beb02ba30940748a0d145a315215fc17d048203bc014879f141a17042e18c551b76392c6c68043038a382410082070ac6085c718826900ee0bfc08e8667017a196c04f82be858b289450d82d9010e0b141c980410086057429980ef01d22f9a299ca0d1412047c5fa43939392057404b817d00a20904033839301d2312c299821700f60f3c6d883f102c231321c9c15d012e28344ef821700ee04745168393185928b604b82991c7605f412085c11b76071415382f4939305944e489de944b021c207815318a5286e3898c5884b3021c12c8cb719ea286c62e806519b20924028803b02a631dc04c8a25042e01ec1e78db0944b09240be80510402382c7318a1b82c20fc467b486d884e037212cc08710da32cc12c8ce6938b0fc44e242598136316c032824300a200ec0f38ceb192e096410b807b079e36c431389c582c233a2336c66d0a5d09660bc824304b2190c30e8e430cbe12c467283a719c600e424a81a290db21b462c8c6902fa026c0f389c518a921b602a82c48e5305f401d8729042e) (ReplayFast.packedGroup 6 0x2f61c8821700ee01f402283cf09f6129c05e43918b66323205ec0a102fa12b41c880bd033a16cc4048513191d0e4608f89c519090cce0208d79028204fc03d811d09f616340b78aaa804b022c1c88087010600946318bb7004e09240be858f00b208042e0821d1b76315432e82ab03c6317a012cc630d8a314c124817d0666317c1a282ab0cba18943148d871c16184c2e4820102da016410b811d004a01da199c24902fa0ccc4e485c10b8e36ec72586130cba201c10349c98c8a078c62a4333849205f408e88ed18aa0ccc32282170b8601f403b861b0d020f3c020804517d6319463689c5805612540d280bb07011b1663182490cea1b12497c02707ae016447dce4f00e1031e31580c7175e048461440c7823a0eec0638bcf024231ea063c047014a0a6406343bb977a048463742b185622f3a1c8c0870106022c1c8824902fa0eec2c7820705f22f5c01380590b8e184c0a88c810cc704840b743bb810e020c0458663072209241dd8151190224bc67e88fb182e010403b811d06a205b4493861091f7028447d8029023e01642e085c31b76363432e82db017924be33182490776054464085b3182e010403b811d072624ba4d6c4f509d90e4e1c986448b6700a408f85b28cc709240be82f9040e163e493863285630ac46054391849205f41c88c3f05f2163c103811d0c6638f43228059185a009c33143918492131c6c982b519fa028c1c8892f83c632821c8c2491b260ad40be806700a200ac32285c11b9a36ec36685a901b238241ab839109520e8c68b466391da2eba1ddc217045e0ccc650408b8106021c04583bb16ca198c471c15d18491ce61f88c688cc7198c0a98c5303d2317c157865d143218a239bc16118d5198e08e8737176e07a462f82af0cc51cde124817d1c06085c10086331c86197415785ed83d2317a1ddc3bb0bda27ea388c4f10b1917b62f689ad16f117b612485ed169e054c5b486718242087c0f18b6c8bdb0924033815316d217b40b08b850e72372a2f6c153049205f403380510b2a085c2f643bb877605740a9824903d219c410f81e5185a26b464d46718242274a30fcbe706ee302a1ddc15302ba0eea2fec4f10a2613aa1ddc3bb03d2275a1ddc1e90492019c02883bb0c3e30a46ce81610bfa313230fc1e90492019c4d68c7b02c234346e585fd87e227721ddc1e90b2a085c374811d077630a408f879f17cd0eee4d683a913e90bbe10b86708117020c12480870116318c5b285fd18a60eec5db8711184a238c0be811d024a2fac01e80a503d207940638c5f18aa0a041a282ab006208740d082ef0cc2187a388c2b507762edc331c711049205f410e8662877717f4629824902fa07a462f834505560eec39b4917856a19722fec2490bfa04742d58bb711c7087c388c1e518a916ae36281e918be0aac09a85ab17d517f62c98bb70bfa1b160a88c248bfb09240be82b503ca197462a8625043a382c10045ab813e035c2fa8d870cb9164e124817d1c0607a410b8c5f04020aac2fe408b8106092404385930be618b42d58249043e245c124821f03ca07a4637808b193518b6035824902fa0474090862b16d2320401e82f9040e18cc6f1861d0a1e30a438881e5018e31bc1408031043a06822f9c2490bd305f447185dd03d217a22eec24902fa0be410386331c8605440f483b28b27020c12485dd0be6164c2d5cb7d16d20be42d5816e8b27020c04385930d8a233c31686ab02be346c3798d18919f34741248e0909620ea468b46c58b2630fc0f489ad19f9164e124817d05f20ed42c98207013a18cc72186c50f970c9432e46c59852022c0f48c388be7177404185f316fa164c46745f38bba020c2f98bd70b261f2a2f9c5dd0106021c0f486c5026a23942f4ccfd135a17ca15fc0a103d233f42f482bf122f079465048e5849205f417c83b5040e02843198c0b1c860aac32e45dd810e020c124817d00ce01442ee8b7d05f2081c3198e0b1bc6398c2878b6102be2e1439cc3f117051776124817d0bba2f5c17c82070c66390c0f487390cb9177608e824902fa019c0288e03042e08043198e0b1bc6398c47281e90bba057c68d83f11a3123960be8249023a380c10b82010c66390c47248f382fa092410086331c8607a432e82ab1936343c681849500720512472c8e502be23a60f4865d055634341f88d0a91cb19740f482bc91c72df417c82070c66378c28788cf82a22d82362c083049205f404386c517ae22d617c82070c66378c28787cb82a22eba362c24902fa380c10b82010c66378c721815103d217741d9c3b30cb9177661f837719f9165608e8e0300ee2da4020811f16b502165e782f905561654103408398b2020c5b880851786177436280890f9631cc3ecc3930e3d1f2e0a985dc8e3f022401380588d8b04840a98c728bbb020c5b88085178602246598c591996163c62c8cb301062dc40428bc30112009c02c812118e6332c1258089009a01942e086cd19a608d61f885dc810b021c0418b7118b22b8c6598ae1046a31cc04286c5005600b40148c95199e2ff4476823711691b1604885b3872601622c7c2050b82016400180050769081617c824b03f2392c2ff800f040d0216048811d023e23b45fe8c95008205ec015807700b2085c2e083331b9a392c36280850496081466582f701fe05840ae8cd51862)) (q (ReplayFast.packedGroup 6 0xf841bb8c6c86d3021c01280c705aa0da21bbc4f509fe125444b43698492054449042d585aa0d1e0f48b6485ab07140be805103d208d60a9815516fa0b545c241c584922e0c60f81e5195200d40f48d0b02e20b1410b8bdf0756380c01d813d00f613ec1f040c7804a021c62c81c516e2013411a8c7301ea02440748c3102ba057c6658cd51172031a199c36b06d2153a063c2b9001e05ec12c8c95023a23b40634235838a2dc411a809519a508d60e28b71004a08d465f80ed0dfd0bc6033824b0572178c0098691073108d666981c516e2021c62c804d02a6332c380817b046a0ae216ac3f105710966033824b1b59071616a81c504b231ca16ac087004a079464a817b18b207a465f81c518e603ac61883a919a2334c02983ef0572057466542bf86360a7215cc06704960be437842b39c16081a0e2c087038a079464a8c5905622f0c2e285b4856300f40f481e5017e04d439441c7889e0f820e2c08703ca32545fe8c59014205ec03381e5192a00d40f48cbf050a335c1d583a9199e334424a805301070d640d280578c4216da012c02500ae020c5b98085812a339a041c057004a020c63a809919cd020e0a9805718b600940408083010e0214045c1511865021666f82b50a1e17d46c381c502f2022a02bc02500ae0254634802500ae02240488081010602145dd81c702fa22d20e3c15317ad02160128057012a02440e38085004a015c04a809101060204644817d1ba2085c10086331bc6054468c850f189502160128057010a025404881c782a63222042c02500ae0244041817d010202146408bf105f200a40e38206810b009402b808501050aae0be8c170182302a042c081012a05f468c82f9040e18cc6f1850f02a2312a02bc0250106021c02b8b65010a318c0a9816c810b02140d0cbb7011e31a2042c08502db314c04c8c68810b16ac2c94057804a020c043808500ad02fe118813f1c0502160428153017d05a637186bd086902160a981e902ba274c04c89dc80af05a40428057010600940408087034205f45be82f9040e18cc721816d014a1f2a0d0c1e9034205f404082f9076a081c04e86331c86197415380e1057905a60438083004a02042f44085810605f40128081010e17a431682ab169e2eec5eb81e902d20212155c0870106009404080570bd2072c067817d010217a42ca8217040218cc7218041119e05f410086331c8604746a083b2839707a405fcb6901322e0a02bc08302fa0094040808700ae05fc05f81e90302068664080991a3106060be82f9076a081c050863517e2302c745834505563b0a05fc08302fa021c012808100ae05fc0b181810342079405f8c1717ae33f41628ca0817f05f417c80bf056106860be803b11ca2c8c60b8cfd057e18cc10082171c0601ec09e813b03ca3284152828510061da20c0c08302fa021c012808100ae07a40bfcb7d0d0e2d6a0b6c17d16fa2d8417c850f105e081a02bc0570be601be0be806f05f2081c3198e430cba0aac30040cf82fa2df45bc80c185f202fe155845a80af015c0f480bd96b6047c5b4406f982e047c640405782a207a45be8b61056a26aa012c083010e009462d80bd00ae01bc66d80bf178e009c0b640bf82fe30040378cdb18b62be457b80c1027e050405f864500b2325c01683df19c503060bf8c0100de336c62d80c111da01dc64b821702f200ac32285c10b86373430d8377034230cc14080a5019d05fe62d806f19b600a40b6c059017f17046e6840e80df316c03780bf178e009c02c816d0e2619ca0b6c1210ce502fe600815d1866028c16c806500a2078c0208c9702f200ac32288650b82170c2e382b9056637342d4861b0c26036420980bf023a01dc10b81a103460a2423a8a0a80df316c037802900b2171c30980bf82a605bc63a406f823e19ca02bc0bd004a316c0418087066633ac66f8cdb055601bc6008057178e009c02c85c70cc20d1c2b782f080af093c1558391192e08bc4768dd1023a31d41a2805702da001416a861080df093c1558391192e131c6198255014200a402c85c10b8607e46dd8e171b1a07140e5818102fe12bc1dd8bc70246040c03780bf081a088431e852e877723b408e815118ea0d1402b4333804a020c05e808719be0ccc62d439182f219146c781c48667093c33a8c3300ca01440f18c970c8a1c342e040bd804a020c04380bd16e607a462d815d06650d4e137829c86672dcc67581e5192e05e466d8c33055e0ddc2fa8d870bf6072205ec02519be021c5b98c5b010607a466d808b0556093c032805102f207146c386af0556093c0bc81c50c52351428787071865022e0f28c96804b020c043808b004a02f41998c5f0a6636ec32e82af11c50cce0f18c550492019c02886450b821b3439c8736817b02f40a9833302ba092471d85c70c26275c3318390866705740a981e302fa09242c7820106a60ccc2e3861318de0eec0b743538492019c015821d175e2eec05183528667191402c8027177902f60a982491c7617040ae817d1c96080410b85c70c26373400380bd07220ccc2d9861e872330a42638c7a817b38ec2e08dbb0cba0a9c1248e0902fa392c1008217040e0bdc2e386130b861a0430d8d8d00a2019c36681f91b9a001c0ae834103c605841998a1300520e4408e811f017a31ba1c8c0a1020616cc61488af1915) (ReplayFast.packedGroup 6 0x21e016839b010b288c02c4083807601e201ac4ab0a1900c615680d6804b0ad406b4007810e00940038cb300622dcc01a8c7501de03a46008c3302ba337c127809118b601940288083178e009c673815f19d20fc4525408382ba337c1278c5b00ca0144673804102be33a404883f10bc61b3435585c100b6100401583cf192e01be117807a806b00c45b9803519b603b4045403580622dcc042808b00622dcc01a8083178e009c05e806f02a6337a037c24f00dd02f60bc81e3192d020e6e88153045e054466f8c971866093c0bc802b00df0ad440d403580622dcc60080e5011500c60f28c9702f200c463a81e919b603ac619815f19d233ac1d583a90c4e338c6728039092a12c41ac839b0d121a3c30d8d87034a0b740e4403183ca325c0bc805118b607a466d803518020ac45e3803119d6022c032805101460abc1d583a919c633942588359104a072201ac1e5192e01940508035050a0eac67181e5192e33ac1d4849501063392003c025010e01bc05e8091012a02246448bdf1672001c0a88c4b01ca307c6e88233046211ac2c640bd80de02fc0b680bf00de031c04380bd03960574067809918f6030464040cf9a16030468c40bf80de021c06780bf16ca0ac40d040cf819e031c1248087017e2d945f58c5f03ca05c2067c087068e02fe0a880bd80de009404380bd01322e0c62581e901d6342a05ec0c702fa01440338087017e2da461480bd03ca028c63d8c6f055e0ea41d5865d190e32143128359007216b205fc0bf018e021c0678153043d033e0f48b610146054c0aa8206817f009404380bf18522fc405e80e718f502fe0638025010e05140a980cf017e30fc0608c38817f092415583a901ce02fa0a2c145030202840a9815503d2081e124817d16fa2e1417c82b5040e135431986351bc63a2c06e8459066d087e06781e506d204d42ee82d4830307a45b0414583d22d6a05ec1e916d101be063802500de051405e8c5318d203bc5f580e9184a02940af8c6b0492014403382b2817b051403780c7004a02f4043417f891a20b205ec24900a2019c0bf818102ba058410f80e9189602f462686cd0d461bca10fc067043e31ec7008e3d03c631bc100c02b00b5060607a847a82ff05fc124805100ce0604052815f0402346468d82b387e21abc6c387ca84030c942d74181849205f4028818105f20ae410386331c7a390c10080e918960fbc6248e0900b612a401683a306be311211ac01f015202ac1d184b70976153a100c17d04920be410386351d1630a415a83071d85060664080e9187d05fe028817d030205740c082010572057c0bf80ef043f32241f88c8a82ff05fc60f4201982e03bc6404181830230a40778be6830303940748bf0828b031c0a2815302a205546318c2518d61ce4124805100ce0ad47224145810e0094063806f028a054c0c041c58a3616320c0c1c502a205540c08cfd01da30fa0e2c24902fa0144033815102aa060468c8d1b07e21abc73c8201042e37445eb81e3043a32820c0c24902fa014417c82b9040e18cc7218917017905160a9814482ff0fc461041638b1214720a2c1450e1e305a0a2c24902fa014417c82b9040e18cc721891702a2055405ecc4b07e23132037c0c702fa0094043814500de2d945b480bd16ca2e0c0b18b7d02fe22a45bc417f9706058c5be824902fe06043388b4e830327bc317824902fa01440338a151cc6382c100821700ee01ec0a0813f0bb105fe0208047169e07145b6416382fa014415c83f1170a058c0af8b6082c705f412482f9040e18d474580a3056a0ed40b38ec2817b2da45ad80bd01c627ec0bf40bf849205f44fa8cfd1c120be4159862480df031c124817d00ce01bc6348c6d075227c4633406f810e009406381e903ca06040438025018e07a403780bf049205f4033815d057a19dc1d48c4f189627c462440bf849231ec33b86fa80df01bc10f8141017e00f40f481e5049205f40338163046a030468c8d1d075227c468b40c1849205f4060423582fa014467e8b13046a0e9c47982170bd508d667e8d0b1a0e0fbc15c421f80de07a40f282c5030306040ae8249046a0af41778677175e087c61642ef84920af433b8121175d0af61248c89140630a211acbcf18f6326c0e2c121043d06060f481e5049205f402882d505f20ae410386331c861974474815f057901be0f28249038a07a40c0806f028600ec11a837701e216c403d82ef18dd0dde124817d00ce188a11ac249183e302c0ae89f6838b314c5f580f10bd906060f2824903d2060431581c5043e2fd463780f1193507165cf8bcf01e22eea0c0c06f049205f402880671c06085c10086331c1618740c086771cc605740b08a29189906066378bf11b1231ea037c249055601bc0c08c8101e233f20a2c0c702fa01440e2814516ca08d45c140cf8492033a0a2c0c70492021c0f2837718aa31b41588bb7006208740a286e9092a12c463283a718cd0dde04381e5018e0da409a85dd06ed0da60f481e5058a0da41bbc15305a90da6124817d05f2081c31981511c860eca16ac24917ae328468e8031043a051437484950962344c1d38d16858b07a43cf41c5810e031c0be8051038a0b1411a8b64858b021c06382d5049207941b48beb18be05c662a8285006a05c416283ab042e2edc632803b1c0604f409d807b054a))))) (q (q (q (ReplayFast.packedGroup 6 0x8a418a8a4b04520c5411d846c94970f74118423b829e054c186423184c208ea10fc579043d08a61148231149628f2530ca03145f16942d18962940725942d389b28607359c1814231947a08c451784db89b6169450144db929e169c4ce4231862a15e40fb83af14c228bc227858d0aa20c0426d85a50b4e26cc4dd8231102d136e53185a30fd6258c05d84da94c71fb44b2896d046302ec206823102f90c066f285a50601136e20684210d661ab43708d6309b6164421a4a2f862a28ba530ca2f14bb29744fac5a713e9297645285a510fd28be2278a2e94b722842d3887c94af007c00d80cc94a71b840be4a4f870e0eda525c57900ea0c74229858d021614e40a481530e01291e6b686fc94831ad436b4a3f86de0d8424f4a3d842a00841e64633870e18ca51dc7050c9a1854144852d084128e60d884a6846308c43734757817602e43ab441b8836153a519c40d02e2359420f4a318b461fb2517c579067a28b62cf85310b1928a62d285a7126106860d08d6d0bc9285e37186e709b908a650b844b0882112c2bb853704521632451cda9114508a61148522944b110429b8577043d287e16d85c494370b7c2e24a178896284a50ac6e30dcd284e0a7846c941b09844eb4a0985be231a502c7730849280e2d1894c93f7168c4b649f7831e08524fac5a3110126c605289b08b57156c2d5465f812a197a4f8c245142d277e04d825c93bb025c6de40cf8496033a01ac3fd0069245e2a58916916b156c45a482d89ee20b21f4c44b07d1173e04785ce8b5f102c2d749d789f6148a497c08f125d1bce04c86f28ddf025c37746ed81de1bb21dbc453076d0ac627982b0850b0f241e3802106da0a1410949d3841e00841e34305860a1102002c4b30009273e2c48587139304444e2c4410a9a0c3a4d5c06500ce0682111c19d0445248619086c6922f0c2c18883151ab523ce2a584c491d3120427984a08ceb03a433a48e58a9a0b4a471cd9100b1233e1388313061516e610c825a800b00142dc45ab881616ac45a475f85da0ba43af48b986f20b0a45ac40b085522be4cb8379130922a601e8d408f2b03d43ca4887807212541be476988a20c743b4482f830a0752416c20b047120966018b5703ca2fca40dc245013634ea403c04500ed1bfe25986fe900704c403c47cb881a107a246c35d09191efe21380d88f3f078c2504795812201623bbc4f90c651dd60fd8d288ee71adc32a828c8ed313f42c6476597060f545a847518ae216ec381474b88fe1282385c5530e1519d612786748bd315442f443b78a0601d41f540bf86ba0eda002c013000a02fa39cc4f9093d1cde01680590e270df434085c28e1f11c424b408786b2021a183c2ef060d03760e68d9701b91c3632682888e170c6c69a47078172186c2c785e68c3702e406844cd82f21a24347861b1b0e1b240d281c905be133232fc5c70d1a287c1cc44e589c6139426045b98b72197a380c31506151bfe128865e8d2f1a0c34b46fb8eaa1d3c174874a8de30f6c374c36107891b1e2b4859c8d8b0c5c69a46bd84a63aca35dc04f0d5d1a7e21e8d508d0f0634107467789c20dbc1e3467382ea18f2338c6e10d7d199636f864a8cc70ebc26b44938c9619542dd870b092615c2330c6610cc61d4405c87f48cc702d405d87948cc31d943df80b7110d19763ba84c90ee518ae35d81288b7b01b431545158a2a159c2cd452788e6125a292c5250a4e16f231ec45108d918d62c485870292051c020807a87d30f041f4463388fe127a318c69f0dad18be18e850300ea08ea316c3850716008a315c12d0c0e108a313c0170eed1896022807e8c4711cc24c82ef85de1b62310c6ad0d7210a230fc0b701a118162b386308c0318045d883d1175918061e983d5188d17ee1bc85f38dea17b635a841e8bd71ad437a45e989f216322f1c45307cd178624c85dd8daa19422e2c265051116fe5ec821d194516de23984988b6b07ec26c45b38aca35a22d8c6b501a116be2b280d5016e10a42d5cd5f0841165623981fb076213722c9c2890b1f195435b452983f60c0c26c851b8dc219a2287c6d5092d143637084d88977009c060c3f5018112de25d84b717de048c5dc44d58cca196225dc4bb18a1131e2df870a89772fa40928bb4896f047c0908b98895f3abc6c880d6877b011403d418f831e06442a7439f87ea0d741cf891d0779123602881790b510d1e051834688f731fc0908c6088eb01a41fb86cc88b70f441eb8bd6882708ac03d440f830e08321efc5a712e50eee4ce85a512990b0e239849a810b02141cc42bb8576149c16143b588660eda1d9c5870a450e9e25f81d48723028c08043779d2e100a1b4c09f01462e2a1afc5ad0b850d1e02786c6866f0ff4255839a864b09bc18d829e846708cc03d430788e21262068c40b0841032e068801701950be627c852285df195414342d58c2a1b4424b8529083d06ee0dd82a2858b1ac421242bd84de0a8215cc6df0c710ace35886668563120427342ab889a0a16088844084931af4118c6b1084108be24285e0843f0c542c6410d821a1102103c0bb0255072e71786048343099c181418180d2019c0bec47309b905c6206843882db112c2224145808a01e2067c2f9066d031e1e483cd06c234fa060c35d017f0e6c511805a817b121c273408b848a0d2435785430661) (q (ReplayFast.packedGroup 6 0x11b41e680c7003605d403b42ef81f607dc18742d586f20b52103c0b70ed9045e1e4806b875e01ac27e84f909f6045c3e6851514d2081c36c82ef0f7a1fbc3fd46d991161fbc4cd42ef8a2a0bbc3f7899711aa25f44258995129a11e40ce806d0c621b6432847ef8b4e20dc4a38949117a0674264826505be0c1a3e6c11709b51b6631d86e1044a135c12a85050a4110262138ba2822f10240358587022d1a860fb817c881301ac27d84fd075e081c350881509f6161c45186d90f9a10244c585a512791f3627c89b90b4626da36cc4fd1c391a8603584fd09f6081c52e86a10f9a1fbc0ce837911721ee436b86d90d6a195453687570b4a168c3f547ef80d613e43f785a50b4625aa3f7c06b09f226ec03584f90fa3169c4b647cd80d613ec3e685a314f11f3627d86eb13191ee605d8a7505851bae2d389408d4301ac37586a08f6b2a1c2e246eb8b46169427e88428d4301ac27e884509fa169c42d46998dd61b5a103c587050a273a035c207089601ac08bc117067a110429f859e8b43078c291418988f2049e13285630b7501ae03584da82330994143406b840e112c0358119024e15e40c442c584ee15ac1694189870e127c2a58551070e0fac24f84a70a9214f4021818880d7081c2258127058a0ae42d087e50f7201ac3dd45a1840e112c16282b90b4e169440b406b833a1fa41d7847300d61b3c36f8698857315e418b811114f901ae23982c306e60fac28e852300d6141412a84d705720892162c301024e081c52e844b0b421a6c05d86a1108606742368165058a10842058958858b1acc35b86d50c160b1416147b381760a34502865306e618241f5806b02591a862d2885b033a169435086d385ce1eba350c28d0ca61ad43d7861b134d164e2c9861a8d3725ac2f0c5a51375168605d83af0b4e168c4b68473108a067428e850509ae1b9c32786d3051a15bc24c42c5825a0dcc03583ea840f049c162851514d2168454182070bc21ecc3fc87f70f9a1f843fa87bd033a11e431886510daa126426487fa8bc3049c1628a83040e29a42f0869b109225ec46989931296067403686310ca218ec53d82248d3729a41d786a1128e20dc45e819d04ca1a6c328828705be2532350ca69075e169c4ca884b033a1a6c32888d50c63099416d82868c33099416d819d050d1786541820705df21cc2d3888c840f049c16285a114d2145410385e10c321fbc3da880d0fa220243f48379033a11c413282db05de126a30cc3af14d2168431886a108e61fc434d87b7033a22e436786df09ae14142cd85550fa62004132840b0c311a862d0880a8c63169c3f287b10fbe2a443e445e18b421eec2d387c28b43113414289c8840f0b1409385a1040e0ebc2f089b713120de442b806d0d4117862f085a7127a2104224840986f201b420445e18b4e25a2103c127058a168405d8a69075e17841038631103a24fa318c3af0c6220761bc869b0d66109234dc4730dc21a6651684d68c6311cc5348515108e0674466898504ca0b6c2b182870c9616ec205897e840f0ebc162851514d2049c2d085e11306214403680bb150a26d447784790ac609942e28449040d178605d85150b4e112431884730bc20de4204806d107e208c2648a1b0bba149a2f0c93b117620d42648a1b033a1782318c0bb118620f449c896704ca157450d806d08f2081e32586530b76182410345a18a2a0ebc2d08883103a225c44e837900da11c41ec869b0da639ec24b45a18a2a0ebc318889908e622141bc881f00da0f6434c86df09ae141419e85a08c63169c4388879103221ec036837909920f6431885268fe7010c03f42c589b6274c4e482c50fe6205640a85a50fd11fce541812713a627241628a8b152a1ee41d787f3102e16943f28473033a0de445c83c70d9e008400d83610dbe0704652859109ad1fce3f985a50fbd1ee63dc85a50f612a564e48a30952306741328a8d85be0bbc45c4a8b8f8a16943dd49c9889a0c5c4e442c5858a0c02350c44908110b16541812714ba2a342d286a1075e2a2c53c806d058a25aa546c6a1075e049c52e8a8b131a01b416289ba8d43049c52e83af15162a343504a8f950e0a22546c5a5024e210a350c12710b5102605d83d90d361a84358860b0846081e103840901f61102545c5a70b462a244a0806d12da0b160ce837905892a262d18e40950f1bac3294a8591de0b6c4b54a83947e0f1a540c4790a0e135a53fc06d07b129f622085370b1929ee12a8522944b195414549d3824e274a118c01d041d049e18a8229144a049c1e3801b00f208c21a8c3511463169c5184a758dae1b6432a86b514db29b41454a0985d22822536c52d084528b6282851c8dd71ad4212436f8ab6256a162c8b90c620f62093c127058a136a182c36f091d049e093855114d9049e09382c5862a15e42248a6d145a14dc1824127860207dc1148a25075e11245368537088203ec52e82c514f2049c1a8c8170b4a1faa093c0bb024e29d44b54127817616944dd817d06f21b9c375864f0d62182c21181270a5a0d441444a79927e16944c642c58b46169c52e89410fda25b41bc80bb058a05f253ac17d06f20b1616286e694e707d4537c083047d29b6224821e8233106408c844094d30cec2b4859e94cf09842914a6386f2355a525c367078d28962268111144908ee28c851c8453) (ReplayFast.packedGroup 6 0xe074865f1a8a397c00880030109231e22488c695ff059c3034afd863206b414e45158a2a181257dc49f103a18b257cc0bb0bcd2bde18c858c95eb11942364af382a6167a578c8c111f1181e20680b70842181c6b848c788c211b2460c5a7118d21a643488cb05be2202430c86110ee0b7c460486185d20b8c43048a591fa25e416d88a495df099c50a498b8b461a82142c2850c63262c318486985c60ba4434475d8eba217a25dc08909752bb64b9847912ed2bae16681d709422ba62a5853d05a12b9e6dc85c295cb12f42a7476f864e1dba0d5c48503561282571c04901992ab6556897895c31214563423d842a08f256fc1fb04412b7664e8bd3043a337256dc5a30b4e1e42565c3c903252b1e27c84a090430cac19388208b9f00cc2e74ac384e20a7a560c36100452aee04f80d88d171a2c0c9436d86da0f12084c109028e05440584a839506216a1a3c427068d2ab6498832311f91f3656a87cd1321264e2bc83170f9521f643e8992951b243c0fd8976950727040fd893094fb08342764a2b8942152c24184850546282e0618022941309cc13a8022938b09e413d8022935f1f2c6b9851e9327243419788c892a3396c16745e380ea178a369c54d059d1a864a886a10da622924a8c79112f20bac44046a185d21a82456c327065622b23c0c3230f01234e5bb8c0701de31e2450c901065e22f243ec32b064e22da1cfc433073d21060af82cc815302a4055854e894b13dc2ba858c861b05540a341b1863a082c0d88111089a27140b0830c8363234c24084f7041613b41e28361036212923e5c4510b191db620b83c68ebb264c16f885e8daf231c3c680d512ad1a8644082ed0ed918c63ae82ed05ca21722b2c853033a227a249c4710c310a164c58284857311cc26b42858eba21fc1708866821f043c142854d04e209dc15c85a70602252c541849285730a1413b82710a72098c08784730572169c3628a7d0c621a84206856510461b5c45d46a19076230449b819d151918c643b885d10e210342ae85fa85730a1413b8271021e169c26d88730fde0cf4302428595720c0408785a71572043c14285a310890a1655c810f057218c41428451062e298452e86a1033a13ec3e5837307c225ec03546318b4e154c362857908a20c5c2c686310d43168c53086a1128118c618b811114550ae655c84da850b0c5c08882b90509124e43e89611082231c0ce8a0904ca10342ae82870ca6124c55d456588e62b1a1ddc40d08162542087c10f0a721b1413b827104c615342b28a7d077629743188a61148206743e5888b86f229e22b2ca8314161594445863190ae26244d788f90c6225d2445c47311161034450884d108e2ab441348a1881a11cc0ce87cb06f2233449f861912fd159644288a110ce22541bc8473081a17cc2b288929417282c446488b933e102c4454a0b931e212c4cd88d5129a26442088a0a955b0de45614a7d8a9a29f2541c4610555290642185a510b51f2e52087ca821f2ae4087831709b62ab453083010d4229e2515ca830615043e55c810e92f70c5c085897a821f0c5c2bc810f09f61b1438582b914c229742d2884312b21164085819d1aaa0c2c0b08aca857313ec15c410f8af2216c27d870b114a067427d85790e161b1408588a5133a043c18b8d5510f200643d780cd017228aa15cc45108c60ae2505c4730c33159450586189573042c560488b91ce2ae44454ad5881a10444c746718ce234b255ecabd050d2b1e2ae8ac68da71b4c4bc4ad392c60b6c47344898ad6074c24483a109892b3627d83ea91730de434c88b89593175c200451582c214522e6c67d0b992b1e13282df0b7617cc2498703050e12542b84ac38aca17ca560c317067a0c2a559c6d10c2a16dc55984208d8b13ec36246d7833a0de445c8abb0dad2af62ee82c28c630de40ce86310ca62aee35a87ca94832904161410f862e00740874ab98aca282e1328a0a956f099416e828981720a22371c2650aca1b8a559c0b3032a0a8a558c47309b12ab60888317050b0c3c4bd82848c4706743114aa988e611e44b345f78c9a17da552c67109ad2a8e0ce81188d971b2c00a46a187620de43e58a330d6603ec37086a1061d2a7e2918a9d83ca0eb2199c33307452a661bc87cb148212722f6c3790bd92a560a38149152301040664a0581722812545c4f90b421282142c44d050a110a543c0af01c106fe06281bf05452a161d581f09507054c31a44a38716128a2c9c0b90b2529f618b811112f60aaa3a5c4f90e9529ee27c84a694db1c142b84a3f80f6052a516c40d1a59286e0db84a693270ba445e475d93161d743b082e30ed5217e446887305c6217a4c5c98b1372264a4e9c5570aba156447b410f821e21e213ec27d04fe008a4e7c55d0ab622fa4dcc2e905b60b9c3bc499391920b743c7498b85be0bac174877092f705846ae463389fe18ca469c55109fe1b12451c27706760c2a44ece030759225e27e821e9117213c4b1861911cd220e23c89b490f3083c18748499a6215c240ec4850352128240ac94100da2112406c5570ab2261a404c4f9147d1fe62d3894a845313e428e41178e0615c2063c261047d01ae035811709f608a406345ed8a4e17b436b47b986f21ee23fac40d0f9b102c4cf47bd85ce1d6a114c4fb04511b661bc8a328d8b15e436240c7889e))) (q (q (ReplayFast.packedGroup 6 0x2e92040c15902c22e2c5d18065010203061ff81df03c22e545cb8247012e0d3c08286ba810305845d183ff02b22e2c0328b4b012209340408ba4802303045cc862909962e9c5a5809104da2e3c015886500b22e2c2e085c302b637343408ba3162a035c2138011173a12fc1d28b0517362e7c5848ba083ff080c5c540c189962e9c5a5809117322e54122834901820a9c0ff40c196962e641a48245012210245c7802b1666085c10c8b93031a34ac693820f173a12a427180c1173d132e5a58091173202042658b8b02b62e8c2cb868f172a15f437782a70c86102471e8645171d1a3e5a5809109962e2c0ad808117321a3c314c2ad0c511a3e5cc8ba30b2e02446f48543066a0d14314c1dd172d15f604883490afa0cd2136c409054e2d2c0488b9903ae07645ca8b9704da37a2265cb9901022d2c1a383f3174110265cc81d703b22e545cb8349055a1dc21a3c0a300ca0f9456882ad00561a42126c34708122e72040cb4b01020934129824717262e645ca818d02a605740ac8161171a2e245c58369174603a40eb8b8f0056016443285c10b920a9c6e686c903aa1efc2548b9d074a2ee4265440980ca2b4401683a51735072620484bf0391102601083a3039310245ce4173812a03d40b9417987da0d6c1dc40db887605e401a8b8d01d607243148d450812036a202c15b174507361568b88806b003c0ed8b8f039a2e745d28035174107360a88b89001e054c5cc81e103be2e5c5ca82ad0399003e007839b87522e72007c00f02a22e22007cb91174a12c41d58b9b06b205545d183fb07361a3c6c3868d1a8a003c15a86dc801f0724007886c806b00d420246dd82a62e620e6c24506860ea45a5809301da07fa06ec35b1611002e02782b50016380471b8e43001e0732005c00900160372349c3f11a751a465cb81d9171d192612286cc899f0e6c5118e3a887712c45d2440982c2102201ac35907de00d41cc8151171205542044035892a00e41ac86890d02221c1e786910b961a3c36484cd169610ec5ca80350995133604a805a806b37f41f78053013600d40a98e01048a2e6221dc3ab17360d641f781e5171e2ee401c81e9172e13340ef8b90880b0eac5cd403580ca2e2c0348b9f00ce2e4c4fe803509622e9c5c884e31b820f24343843b112d0d5e0a78b8c866f10f46a74035806a277c04d83ef066e1a9c202433789561b742d384ce806b091c1f786430c7e19246fe86930d560cdc01a8b0b06ae0d7426983cf078e2e7a478c29d1ade011c06447638ec623c417582e7127d23c643882ed110908e627e8261047122c6484892b064623da419c8f112da0c8c492482b9056230c197890690570cac19388b090432424195832711651e063c0882310560cbc4224781904220a419188328ef71d5c3c087908eaf1d5c3bd487d90fa2ab25e3c94d0fd602ec43f479b840e1e6a086c44d02192c86232859e8ec71e4c3b182e90f052c5607480da922b22bc4da47f787a22c823e2c15901611f062888b148edf00441cc47538ea61fdc05c87c08eaf1dbc3b842078eae081c3e2443584c20832124c40d049210d246bc8d7122a0c8c4a7491b9236237c191895a9663028c598412d80da02ec0964bc3881a02dc210435f809a0d7a552c3b1154a10d233cc4fb0a39134601384d1167619e42e54bbd98f203a461b4bbb8822049a320c64115bd03f607e8daa91e715044794bb9971e12545cd44c18ace121c2604a678b12299a371c41107621b8c37384d6861f05641874bb78ae6163211cc319035a08e25dac3790a4d2ec61158e02975b07944eb4b878b4a1eba5bccb7911192e162d38760970716042914b7d8b46256a5bcc37911092dd6295828696e711c4093485f812a3aba3aec75d10be235416d894c96e31dac0ce87a296db1fec05c87c296d316944d3416d82da10fe0ad843e8983145c2604b65808201fa261c5670a2e130a5b0c5870b120522599cb330c891a5e1ad83b90d2e0df25adc03b00f52d5e345836103252d46197826905f92d2627f84a6968f029c055844086a70bcc1a94b458a2202f25a0c5850b06051a3a6c74f0eaa0b8c3a64b3f99f612c465c4b3d8f1e1e2c26487390f111b4e29f86d2921325cc484832f11890ff6271820e800b0ff40024713805a0d6c1ea87131677022402d4b398a5a10aa3d2c5a30f492cde0518102966b10bc374418f831e0832599cda704ad0bfe13482fe9663352406b4b2f81c603ac5cb4b2d84820972595cb2b0962327c24a8d109657324c24a8cc8965300f40664b0586ce0e8a266c4b1099a0e6a279c4f316092c9e224846108811c3605c870c964b02ec2e24b2384ca0b7c2c94835906a211a590c3ed08052c7e18982a2963306d43a54b17836a11fc14e8589094120d62d38834962b121c2614b138b1611b2560c04b158110de6b38436962323d44b882db113d2c2e04d840295cf00a4050811f0122040c573805896130f444434b0787ea0d741cc4191842208340c884e6960b12042744b038a26147a580c51309d102161fe817901092b0e13385ba947b098c2dd435f86be016a4efc24713bd06fe18d81be93e315cc2f4482d89c628f237fc50114711abe18a882c87d313d41f441ab8a0206aa32fc31315850f960278dda872702441c943e387ca161c1f144b3848a1abc136cdd913e10216259826d0dfd) (ReplayFast.packedGroup 6 0x7463a981d1016e02ec3b341d18f2e02d444441cd87d6112c1e683e283930fdc1da41c3808e010c0a541bb89b2146c17e41b9808201e20d7c0b505ba03dc2fb85c4833722b445f419788c604320c6c0210419061627d8d2e8127031404940c789fa06bc06341738a2616720a1c5750e21041657d881d045e18b450d40fd86f2125a06dc47f094503662888678819f0c740a340c3863206b41a940c187d60f9c04bc3610799024e0dc802481170c6413a80c3037502062a98af680bf07ec5a840358a06178a018c7570ef60cac197877c804b09c458f4011805a1332007c4e3042900361e683c708961102005c4b915c9002638086870621000e2cd853d09cd00065d0801100020fc45d1800300622d2a000c0011696000e001839a8003003c5c68ba1002200345c8800b00ca00040048b8b02ae05645c48b9901d2238c012400b801e2e345d08011001600345c8803110b22e8c1278b99006a38ec2e586ab0de5003e5d08011001600345c8800f029e054c5a58b8b1732019412788588023025404c80108017000c5ce800b07522d2a02ec187044e083a005c00b001a2e4412781c3173200d402e8104801712a40018b9d074a2e6c0168a1d00d22c145cf40039742000c5c48151171a02640ab8b8b00ca00345c8805102ba2e64127815f0d262e8a001cba107de00345c8805100be2e3404c8003084e2e8c0b0815b17322e2c1b4824f056a019470083e51bfa03a45a583ab174a279c5cd40039742017c5c6809907de00345c8805100162e640ac8b8b00ca02040018e011bfa0e72001c00d1722090c5ca800b17322e8402f8b8d07de02640018b4b001a2e440f281e9171e2e5c15780da8103003421d8b9080172e8402f8b8d07de02640068b91049e10ec005405f97420fbc0068b91001e053c0aa815316962e2c5d18b99012a109c2ef405d9b2238ea01ac15302ba2e340748b88806300345c8815f02c205545c48b990cea2e32006c00d00622e3401a8151029e05540a98b4b17122e2c5d18b9901da01945cb81dd03b22e545c78093048a00ac0678ba0806300340b28031169607840ef8b2f1712057c1d9846c8063003407480f517122e5c0ae815702be07745cc8b8b17462e540328ba1009a0fc440d400d80be37340068b9503be07745a580d9172e01745cc85c70c2600c45c6834502e500c60a881cd028500360068097012600465c680351695003602f800d172e07840ec8b4b174a2e3c026805d018217245d18dd901b22e641228475173e00445c48151171a0d242dc825b1c662e4c10b8ba7031a0ff2008c00d172e078406c8b99048a2d2c02e85c91bb22e940608ba31c7a013404581d9171e017c0fc8dcd010200445d38b8d029e00c41b482570f7e08645ce8d2b1725036602f8dcd011605740ac819717120da45ce808101b22e9c0e483a6806305440a7815302862e245c5836917320ca419180d900ca041c22b8e00801b00341a783430dba2e32006c05f1b9a00343218e3d00ba2d2c1cd8197173200c407e8ba28063057c0ad8b8906d200c207ec05307f61c5c259400d85b2095404580fd001a2e740fa8185074e38cc5d3400d81fa2d2c02e8e3d009a017c6e6808b032e2e64122819b105e2e9425480c117460fec700800d099d066e16c825503e903f602f8dcd011600d40ed8b8d171e38cc5d380fd172606346958b9d00a6065c5cc825b042e083c2718b9f00d20fd4324419782ba05640b08b8906d21efc5d1405f8116170431f805d169600d40f081df03b62e345cb8b95171e017c6938b9301fb090410c89dc80bf077c5ca81e1172e00d45c6834f012e38cc5d384a903a212fc25e8b9d0dde097c5968b99042e2e4c0ae815902c2083c2728b8917162e8c2698b9f084e0e7a02ec05f172a075c5c7802b00b9022e0458b4b01fa075c5ca80930a66022c07e8ba501822e8c5a581d7172a024c0ec8b97009a0a9c3378dcd020a2e641228343066a1e1c38b845d0c9103f60458b4b054e2e3c015805d0b8237340828b9901162e3c07e8b9503ba2e5c5a5802b054e37340a18b8d068a1e542e3861302e705cc5d0414382a2053c5c48637171503f60458b4b00560a9c04980590b8219bc6e68105173203f45cb82c7174a2e24432801106ae2e2a082c15302ba05645c681ff171103f60498343048a2ccc198821704320412045c2a703c2077c04580fd171104165c982f71a6503f65cb8035171a2e541a780fd1716056c5d18787084e0e6a07ec035171a0d3c04b8b308117076c0f082bd03a60a9c5cb8035171a077c5ca834f012e2e3c4ff89fd02ba055c16482cb17322e2c0a187150ec21e1c3a783330e2e1e2c1228b9d072e0e546f0808b032e066c07e40d7812a033e1f88a1c8183057c0b08155171200445c64081819e054c0ac8161171a2e2c5d1808100ca03a40608b4a819f2e6412980cf006a077c0f08b8d172a2e5c5978349012e0ab412e86430c7e378c3378637066a2e2c2cb8404819f2d2c06780651716053c5c680e901ad033e5a58b9904a6033c07680e9172e2e340ee81d902aa2e545c78ba3012600ac1ff8a1c819f2d2c5cc825301ae2e340a7815517162e8c1ff80cf00562e3c0eb834701262e52067c1551746165c1ff814f06d22e2c129804f1b8e024c5ca81dd172e0ab401885f50a86033c35e8b9305ee063421a40d78022)) (q (ReplayFast.packedGroup 6 0xd4a164c2cd02ae054431a424d86620b2427c8523049a14b42b781b511d208ea2b7c2c909f2148c082801f049a14b41d186dd070e0ef42a8856f0d92264c2d385a3129e22044ad87910e0e243a364c0cb0b46169c3648207840e253a36eca9d14f514b627c81050ad61d2c0e981e30a591b3618d87ca8d9300042d3881514611b1e22486bd88c611b2296c0df05a50a2e20f840d08162244296840d08160a2c3ff42c98b920b2235dc479154914364b389470fca1e244a9883d12d2241c30f847903f6143435946af8662132434cc78b12aa25bc4a48473107e1f9c30f86b30d3a1b84331893b060e01b41bc816507b2231c1d8895e8cc719e427d8663092d1a4e13084fd063a26ba33ac5a7099219d2348c5790bbd0b26164868f8b4e27ea343c579099d0b262d384c9059219d62d189728cdf146433c46638a0a198a23ac51308e9161e13086ae8a3f11242c6451187460eb225fc18d078911160ff80a70889122627885110a390cfe2c3851c859f161c28f42c9867e19c452e85a7059e0b6419f83310912168c4a7879112b625b442287ed059206743b9861e8913169c19f833103a615ac3e085a3129e1e444ad896d0cde043c487433184c212fa167c1d3067e12242b587c10b4e0b3c33a81f102a606540b083310c7a1a1a167c5a7067e12242b581d30f820b3c16689c500c205440af81f1066218f40ca86878b46130a33ac061138a396a19fc33f0c0919c60e9856b04de0bcc4a8466f84ce19ba08dc0a7023519be17585928cdb2c141d6465591360ba44b64649814e0322321c5770309131e26385708c7f0c7403a845302910c0e27d870a8103113c040427784d207ec181400984ee057c0ad800905ad063e28984f1031d0c2e0b986470a82056c1854117824e045a316c1fb142d130607f8411098110e6132820286070ec420880ff060610e2315c62b087113063388594831f063c26045c988ca1722251c41116e507d621984a283c307840fa80ed0c5a18de31b83d307a22f3231bcd0307ae2f3a0fac1f50eca0f441eb8b4e8c5b2f4468583d51a0918a61208cb08c030564590414b9c1e052a2fec1d9054506be0b381ae8bef082c26045f588ca29a2267c553099d178e289851c8bbf114418b87690286043a2edc61b05ce1dca040c5030101110e2308b270eda110a2d8c5b10de9175e13485f28b37144c323859b0a7e056422045c98ad20cfc2cf45c58aa60c6c0a142098a26118410486470a7e056459345b988e607ec0dd459785aa29b210cc6550431163e2a58273099b08341da436d8a260bfe1f281728567113c232846d02a6191a0c8c0ff17860acc17f418f8ae606441b6818e898317f42a183b485f711cc1d8840d06f2133453185f30d660bec529400389e2144c00184e702c214f40b943e582c2166a05ec4c107ca354405e457d8ac211c4336420988c2166a049c0930411150e24583c4855713c4581420993920aac10484168a6713ec69f451b818a282a0fac1f51699145e5b180f51855143e07680eb16d5142e07480e3138d13de05b848687330fbc1cc44ef81660342272c4fd0101133e189818485fb0cec0b9428b85fa02ec14544cd87621b621fec55b07f9132e1f683d30802175c03944c38f22253c4a0896d12ee1fb405b88b8897f13f429144bd8822251225cc5770a9e105e20c84170045078630081e1175e0f5c62543e387c62ddc0738b5887c703940768c0681e72f9461b80f316bd016e02d83e300520002259c09b0fed117603286cc8647117419187dc89530c640d682a4894f067410144a3817e24745834497889e0f820dec501037a06ac316432585e60c92243c3790d3203f21f0c3e7100e0f82136c41101fe09b223ac33f0d8d03062c585890181115e13082f8837b06f424f40b5840e1e6c3fe80b5111d08be3af845705ce1dfa0dec22f037a129a21bc0ff081a10dc17f445d8f8e0c8e19187ed065e1f2222bc75f10dd10fe21f8b6d016e02d4446443f8f321d5405d876a86470c9c19187d488771bec21d87c305da1eea21dc6fb05d60b9c3f54435980e31e40718c368497093c1258cb08517163c1454409905620ca202c5410a72151c2a689f683ff07fc22243fd8aba155c46f40bd890e02f2087c491021d02fe1fa80be82f30f440bc43358a060cd21f4c3ef0bb5071e27d81c687cb121c26143e3804e2cea1dac4f1160106e609a81b8876713c45a241938aea15dc72c8d4f02c2064a1cfc31b14550bc602982f0873b13c453e439b802e26c21cac4d300d50da64308ad311290d5e29f88e4869f165c2854349889e13fc1c383e0865311c42648328868f0b84191834486530ca46ab434584d216ca1a1c44f176d0cd61c38a38843f140c10f4331889e11b2194c50f0d650c1e1bc840b016e16f217ec0bb08490b7643488a485972ef45bb42c9929e02ec3f640bd8a2e02f427784f71a650b1e2b4833f059d0ab61c3873882db0f040b684190192012402083e8835f03540d7427b862e044443c427998e230bc0748b6e839703fc0b383231ae2072c17f426d876219c426b425f84d21bda12ec3ef0805096e0ce86d10c9a2dd424c425781de2b9a126c54b04f609e4123c62d0e71090e05a80b90fc1086623885610a5d08561c38b488407132418341ff887e046a0facb8107a62dfa0f0c6011889076600c801d0191) (ReplayFast.packedGroup 6 0xcc423c8759015e1bec0da819903160dcc2eb877c815f11e4205832906f20dcc3c18687038e1df41d7862c810b168c4e780170ae21c14326808505d6133c17a8b1d163603f43b48753037a02bc4a140fd8a2a1e42042c017139e15c438286e50c9a1b442d18085128625543c3895b08f20cc42b980af10ea08c449a80fd12a613e40da819915c20ef416a8105041e146c21640af84ca0a22042c017139e15c438186b90cae1c2436d87050dca185436885a30312021438286151aae0dcc2d18199015e1e4419885730485066627c8d36815f2aa438186b901aa22d41c787050c2a187c06880b31aae0dcc20586f704be098c057829f0546079c1d640af86360c4c3eb408589b625242b98479072e0cc441b8085128e13e41148105103a141428d84d903f62402042c331106e252423c878501aa16dc29380850fc2198c499807d00da2f8c5d983d101c2055c0af8be1003e02bc0064085833e066406a87310e5e154c18d85df030a2404499826903f60dd416084d9010a10520c4c01705ea112c20581890c3e2c8c3dd8b1b0d2606f20c4c78b03121d82225c2f50f0a0cc40de439f89f206fe0df839e88330c6c20c42d58aa61b32121c6e50f0a1e2c3c482d508f21e0c118c4fb0e16198a056c0e102be1eb4056815116260a7a0dec0d5187603840ab815d02be1eb405682310622304433982430895022e04581bc885b20e449a87e3120610ae03681fb1791105606a842b085a105420886cb08bd112e52d8761103221ac06a81fb187608c466e439788f214241cb84b482130384056810886730ffc3a6423184620382004c339001105b6225816c84a309bc478400584a20012174c2e9162114364a5870d0f19133e17582f50c62005c0658c110a2a081e2d385a3040d12f62d3887088331c1420c8702888f0124394441988e6102c51e8ab285d70cc417543fd86ca0dfe024838c85d72c6433882eb0af2133c28a837e85d7145420c86790a0a0ff42d385a309b61a3c180871712b60bac487840b08e62ac41348a148833005c2d185a709b61a3c180895b1282102c2f6437f802e169c2d184db0d1e1c5c3c889410aba0b942cb428b85ca212213fc1d312a1089606a8b390b65088625e894283df118457988c681b706dc06d4015802a1a141bf41d187462a7a00bc331002d0736264807e8257057c0ae859e8227098427e83190472349c0d681ee80ff2084458406b88f214a200bc71500d613e42918105103a083c089801f08ca19cc0e683c7022a04ac1d186dd06e61474282824d0ab2005c12381b5158e1524237853d0b3e05740ac80b10166169c03f89430fc22404499894b04da251203fc3bb084a17cc35986e100fe088426b81d1076220ea110caf104d2242a0e8c4d709b20ec40fd890480ff20d449e85b511fd005e38a806b09f2148c082881d041e044c00f84650ce607341e3811502560e8c36e8373002e01fc12681d504aa1474282863105ea07442d3822504420654542422590e6250c499894b117a251423c86e28443093414586b30c7609fc11087b110321c1c4114221844a088403687e903f61f5a13fc835127a2b7c47f41d185ea18c4065871103a2000460583d31819044e13f833d02260c4208ac41908ce0454223449788f20ec431641cd89f208541c382ad13ae23b424181cc80d701ac380871480d704ac38a850d00d601f424b85a7049a24e43c489531186251c4b3883d0fca01b406a80b70b56000425881d90f5a07545d5449782561c5426485a70d3101ae2b984fb092e133c232806a8a1b04ac12685a70ab61e244a988c3128e259c3f2850d01aa02dc25585aa8ab704ac357871485db09343af868b0cba132417688c28ab315642ad42478a9609cc13a82468ebf1a2c26486fa8e2b04ac38a874f89f208ea38ac12b0b46169c34784c912e51a2e12687150cba0bb446245eb960a227228dc27f062606d443c80a700490ba617482df05c621ea174c8c505d2218a261c8cb12b6243c1a2879085d72a3442241938a3606cc0d384c28257145409584510bd6154427c87770e960be428e867306e606540eb81930b1a0c6c2d185a714ba136c17587908bd704ac2f5897b0ce517ae126812b0bd61a2c12683fd0b46169c465894f12ee256c48787d11282102c23982690bf51a2e2a984fb0cf2275c38586c5068219cc5ab868b03260e840ef83ac8bd709342d185a712b622043c888cb1646253a28dc31b057e0a940628a0889870c6c28d8a09053d04ae3a78b190a2a04aa1ffc2e505da1f22095c3510b4e1d3c1ff8579099e168c3c88815128225b41898271129e130c05b8379032a10942fe86b710f2182c09543ff849a168c487896d119625dc13484730f220934465855d129e256c30f840b0bd50d3e1ff834e8eaf09c4364c31303161b2413883130316354c18445fd84e617f23a9c51514b91d3e28a84db0a2a0d443a7851514ba0b7c59280bb0ca61ad406885150b4e2df23a7c515049a1c5e2d385a311951c1e13287068c5b09a4316455b8ab6157446d46f580da1bd238ac2e305ca1e2a388c5a712751c1e05d8a8e8e031194339412b81f604aa37dc2e305ca1e2237ac0b700011bbe06580008d9305646aa41ff889207fa126c5c9049907be53781ee8adf156c2ac85a712a902a605480c8829b010c023814c85d70bac502452d836a)))) (q (q (q (ReplayFast.packedGroup 6 0xeb454f806103be0a842a5806b141208c411d83c30376039c23d8c1283772cf42d3830281cf0d04073816503762454595833883770bb42d1868f167e0b82035cd010736333462182af00d5066e58283a300420dac1ce823a81eb0c8c0f0887d0062073405b8c1105ca1c5a003c0470636001c14d800b04c502a603f887d0062102438789d305161c5a003c047053602cc005831306820c6418d858b0afe16242a98a7b03b2148c28e84191af2077c106806111520ea42998649019206ec2b680ab09a602a433b8445000e066c15481bd060614cc1a081bd01ea059419c8b2b064d06f617682e319fd03d61a0846d01ea115417181bd05962cac40742e385da168c59f8637130d0aa668a8ca31a3e2f646708039011e16fc265419b8f0221f40e6819b15ba0aa438b400b808e0c4c1a08489010a21f4056800b05c60eac22f42e38016011c2c48523015a0c4c244808510fa14741a082e303ca117a171c2a104e60c1c1d482e28017011c18d858b0b1202b428e8313063212242bf855305260a6c6bc8b1703760eac02481f1019202ac00541bb810a076400f887d159a0c1c0308649019202ac075842b0322079c1a883010b4a06ea183c1f1074e0eb2131c1d901e30eac20c40eb878e1112073c43501ce03c40758be481cf2fbc0738c2683ff162c0af815108d9064e042885b010a270449889790eea23f207dc1b511d101ae46685a71175011e2a9804708a2050c03588970ead01ae02384510aa6050c042834108b601ac0c2887d175a17c2035c45b036a06b4023830708a2154c0a181b30682021443e83a107c60a7c51f819301f610a407981db03ca1484282834110fa03cc13183ab075208c41d7832f08f624540ff806b136d07fe43e838f083a0de423889891222211c46681ff0c5911ee67c80e718790cbe6098bfb182a0cbc60c444b889624421b2c5f106660eb41b2838c8743011c22885530286021443e845b036a06b4183834107c60a7c0c983a111e6076c22fc0f308510f8e023845108b606cc0d383e308be04bc23484170881117e22886bc87c7011c2a9834108b606b40ba845102860f8c56587ca829701ec0a5445b808e154c14e85470f9606142a985470ed205d41f1c45108da056c31a40f387c603ca225c93f119a211c3ba898884631534118419b8812078403f819b08e2102c2b085b087372f6468f83d71a290e3e4cd89130b72212a0c6c18d06e90cbe25889148657122c1ce419b9236066c19788ad12050c9e4b885a5137d0a26042869a84eb2a0c1a885a5108601b449f41ff901a22bc2b188cc83c3235c4508327065622aa0e8c53d0739068e10689ac808f011c1388afd031606cc32f86491aaa007c06481b50d0e13c4244862703a1011e198804708522b6c023c1a3036a068c0ca8553008e021443e84db06020d4405b81bb0b4a0e3c3218190837721f44ac8979119225ac421890d0b5e11cc0fd82690b2206ea023c1a3060e06cc1a08553028612242ea81e508d6011c0e682888347154c152829d0bfa068c12f80b30a9a151c13a804100c206141d681f1074e0cfc0568143010a292c0ff81e0860f0e6c07042e19346204442a8987060e2662023c0ed02ae011c14a8077096e0b8446941cd8812073443e444784c213f453944378aee147a0f0c1e1085b0ffc3f8442b810a1052214cb870f1d0b2e1ff845b05950ffe48888cd1302072c49f42cb88f62f5207accff188203ac64140ed859603b407a80eb16bd03b661380ed16cd0b861ff87d305c21faa20cc1d503e110563d587550f3a1e843bf87a30f2613043ad41e78ff6244c425897d1322079c03680ff175106f60de8994877f215c40989b7134a266c1838988832326cc47e819113390eee4d3898d13762674183881686071d5418187a10ef21e6421b877e8323205c0c88930872f0ae444184d680d721440358922871f27044c6899d117226ea1bac3bf13590dc613481fb0a0e06ea144c28916f631f40748c3a85f7158c17d4339901626a4491860713290ca672e885a86071e743d084590f5d0b8e0ef88f285830b0425684b11a110b0665e84ab198d0a262878516803f007c00d80c884bf1ca4152424784e2009443c80490c91090e0148027000108c62a583708443035447741e7931e035446a41bd9016248c47784371351011e14e829f008e35020d1c4470549067e07f8a3280af015c0d141898776088207ec57708921392057c5730605024e2b984e4810b02144608085031202bc049801705d6156404280fd0ae21c1430a87f90b4e06d43c6861f0fd20c6c12384ef054506262d38956812702bc1758559010a03f404987f90b4e005c07e85710e0a18544b7878d12ae25a4238861f08161fa412f810f121503f617182e50f19024e05781ad05d6156404280170ae2169c38186b90e0a18542ac894b0dae25bc3c6895712d211c430f840b0fd2097c214890b08aa009404980b31ad62582057c0851182296c31880170aba09942b887050b4e1432042c5a7139e005c04288bd0e2e1dc445f85730a2a0cc441180af0ae20b6431880fd118613e40da819905aa207410a818b0c4a0ce410788bb0856229a07ec8c5117e0ca41bc8373117613ec29981c705aa17aa057c7050c2a355c30f861b06e61f2442e81990832230a042c9cf010a0b6431882e505d61e143c587870816) (ReplayFast.packedGroup 6 0x8ee02f80b105e601f40188553025602de07980b7085504ae10488c70892053c22140b781e602dc409812b0ff502de11f8167016e0efc4c8884b12fa244c56a83b101fe01b4315412b816e1f4c40787f1101620043ed82fb100902de05b8001042601b41ff411590861fac464893f12b224344b1827712e902c6179803100fa0b6402f81b511d22b1c27c8a7b08de14f4241848506e604ac05880b3052e012412380c90c920f1c08a85230a3a119412a85050b3e0c8411d87930f3a1eac3aa877f04da1e8211dc23b03ce109435686b70cae19ec1aa8167028102c617981b5158e00c429e812b158e13e429e854b0a9218040588104847f210c3f5893f0dea2532110c2211341072e405896b11de26a40e5892282831f4c40083470fb5024e04984fd028208fa11ec53f164d08ee42187eb119225d449f895912c601b406a83b1175d08d62348af28427210c418875b104e1edc0e5884e83a313a42a184ea80bf017c0618031010a024c2898261059d02a61f2859c80bf02a402f80fb05d5017e054805f03a2084c0f8852c842703ec054416391d20212054c0a902c60bac28a8007031b15ac0e987c082c702a402f826f02c61b240c641e189f60f820c6c18d02c6017c2e4866e831b07440b1805f049a063419280b30d1e168c2d384db15da121c4a0418d80be09340b181e1032a074405481f11ade094400f818d0156112407541ff86a607c62c4823a83c3074402f83530b12058c11d41d18b92017a0cdc48f0835058e0cd86870336058c02f80a90aea154c01180df85360612011c1b3034e09bc6b789cd03ae008c06f83570f8a0b320cdc0a902c6066c32f819f89e2154c0cf837f1326007a0cfc4f10aea0b5454f801f0745066e0b181a70366067c0cd84f1015907360eb89d683470e8c582832a833f189c1c68ac1065506362d1868f0b4e298426d8a991281058e0c6805f06a6162c13780a9057e062c15e819b02c607c46bc83ab1599058e0cf816309c2162c2788d7907cd067e0ec81a3075e2c140b6817f06e60d442d185a714c2136c0cf890e832309bc4a8418d80be09bc05482bf057a007c1bf818d007a06440f841bf8a92056457481bb82ae057c2204191874605fa0c6c0a900be0af40c5826f057e0d4c2a980c9031a029400f81d90376064416941bd878a0e720ddc01f06fe15d40b1823502fd063602f83530b1602a415e826f057e03245a380a5031a0584166418d80be02a415e826f057e007c1d1837f02ff0eb40ef85d4804705fc0c6802282b305640b08440833711d402fc08500be0214018819b0062021405485530316163c15082bf03b2021428982090cf206ae0c7853d0999066e289840f03330ed429e82fe8327063c29e840f076906461e281d081fb0c1422240f389e2144c0c7853d076a12fc27340a985e602140188513010a13c428e408b89ea0d0a03fc1e30555017e0188313067a0c2a018c05f006206d447481990115017e0cc8031036a23a4042887d158e152c23784f9103a2c6453d83410426017c337862500fe169442d8817150626340368bc480ff021443e884312e225d4464897906e2243202fc1b5037d00c602f819910fa169c0cc805f10fa102404284f10aea0b5424481cd00fe168c2388323006202a44a084f709b502a60cc80f300be1024003887d010a122403f8471039a274c16c80fd12ca35641b980a881fb21f426d840d0ea1017e0cc8341000e017c0cd819309fa03f40dd85a50321064e0cd805f0332001c16c81ab12621ebc47e81bd08a217140c941bd800e23f43d7819912620b640de81938326199c32d8345134d06f600387af102e216c47e81991262154c27881ff131a01b40f08a61086e0a5c0de823180fa00020ffc4f10f5e205c47e844f03c229841e083e083c3072c0dec0b709b506ee16a85f103d2148a0d5c5a500bd066e2d3805f8662017c2ba84f105aa06ea02fc007033623240cc890d12f21e3c16c81ab00bd06ee0cd800703320b643f5890d11921e3c4ac83450cb2185430f84da8357199c32d834512b1066e0cc800705b2168c4b688cb0aba021424489730992131c261419183221eba0ccc1990336154c2bc8768833706640d68025062613f4130823f00821a1c03c419984e206640cd81b5073d066e0cc819b0aa615e42ef82888337066418985790aa613c43e541998336066428c80fb09e2001c0d585a1004906ae278819b000e007c343852303d20dfc2884199862609c40cc83130aa60cfc0a1419b8af2154c0cd87690912066c58c8085021e1a6a0cdc331091209c4189819980c2354c13883130bfa03d61078060811706d410a83190a02022c37f81ab071601e411e40f3921e09a446540e78b4a25c2035c9230f4623bc1a289a080bf02144ba88c91086017c4864061861e0c22023c7af102e216c4bc81670775002e3d189951352248c4058aff12d5001e02383190636162c2c4800b000e0184073806b13ae0e241c183e114120a840f2858904760f041898341063603d40ff80f315b60c0a073c1b5158e152c150406b80c2001c005804706260d0418d855301ea0eac03581b3052215b41b2406b854209cc20c4061808e162c18d8319001601ac03040ad83362a7a035c9d7159a380c476807700321062030c04706360c4c1a083190016001c0cc80f50b1201f429180ad0336)) (q (ReplayFast.packedGroup 6 0x178a004c5a30012001405b86a0808f0de42114009801202c412685a70fbe24cc002804710e1002600280b10182030c2b48a69001202c4062c33b0ad205ca061c0b1049a01aa060c0b70162030c060824d0b4e168c48787ed129e25dc5da85dd15f103062d380b10b460302061c0b1049a11d403540c18b92220205bc5c90163001414280b1010a12242d184c9010a13c428e851307bd02c605b80b10b46030428a86ea8183021400284bd0dd6082406040b1810a12242d180850b0e13c4002851d0a2601f406180b104ca169c4b984a71089030e2d388808127169c38b8a5d12e6024c42240b7810a00142d180b70dd6082405e84bd0183169c2ac88bb127603042388116818324dc2088934816f0cc4042800500ee12242ac85a70b2e1fbc43940b190521f540ce806d177d02be05c85da815b122c1ba409784a60d3a049c19d087101de3a5805f80be01da03fc56f0ae101de474874e80df17244c5406b94ba136c0238a3080bf17240b140478176149451d85708087144c279403188921102012c97d00da212a011c5730bb1002e021806e800b002c002802304de15ac13f402380621454002400b800a0bcc28a8030800b002c3438004801700140058023006213ec18d835304de0bcc16a81cd0a762542011c005015e002e00580050cde00142a985750046037c005803106a6162c01180c3000a017c0b684fb03c235e41d783eb06e60d4426d8a61146603fc514890c80470014005803105e6030c01182bc8017001450680050aa615cc33c81850a26002c00cc1ef118e14fc0a78b268017113c0608e0303c2025c3364007803201da002c00500be001c1388afd031606d4005865f0166069c2bc831b0aa6011c13d8092800f002c228855300be011c0128005000e030c137831b0a5a0c941a98195034e031403f80ad0af601ac05881db082e056416440b1875a0ccc29f819680d71a6c07c806a80ff06541b9837f06c6065c035c0d10d35009600280b70ae6002c18d80050aa6009413785690a5a0c941a983fd0ad215cc163833303b60eb2012c00b008e001402f8025036a06cc06380b3032a01ac0c4814b0fea108435986ad0daa38bc03f80b10895031e228831b053e28fc2a08600804b001400584510ae60c6c2a982a5053a03142a0827303aa180411a858d004a052205bc14115f9011e005831b0aa611440a1402596b608cc0f5400b801609c418980050cbe062c0d38afd01ea06d40cf400b808e1124012800b008e0014003826f0aa6031c07580f1034e06d40d980b681d7031c01280470a7e007c07540f181e6031e012855301e2154c01280050016001c13780c301f6011c2bb80c707fa0d4c0c885891a6603dc2a484ed160a05fa07bc57704de154c0df854e81e30a6c0a140c7804a00140058047000e03ec29f844507860dfc58280f102fe031a078c53f02b1031e0dd82cc804b00140058007057a06d402f80c3004902de20b80fd0971011e06380470016001400380c300be03c40da81b31cce1a6c07b80b701f3222c26d40b796ca02dc00f83ca81ef189c06440f3800a002c0ff800681e30014005800706a6011c0f840d182361b3c36f83270602298453c83b115022a0c0be40c7808e0014005800703e235ba05bc30114c229e41d88bdb04ea338a023c0050016001c06180fb008e076400f837f037a14f40c881a302fd011e002800b000e030c07d805f057a00963f980250b4a011a058c379023501fe47789b712461dd4428400b825603440588573000a154c005826f0ad20b1c0e7807f003e066a03fc00b04de001416382bd1ade075c4e6400b80be03440588005016e02cc00581ad0632097c02080c68017002c20a8115042610b403f814a816f017c06880050aa612a403e80b681a300140da8a7b15c2172407840b18162001406882950526111c2c780b081a302c400284a90b1d02c6095800515fa154c05881d9035502c600282a115fa154c0c94025847e1e3a002c2f300620094058828f15720012049c5df132a260c4d089b7136a26a41d880d108f21acc35686e11ac613741778a2c800b0094058829906360bcc018800504c2024a002c02501620bcc018800500d7231c230812f047a2bca002c2f30062154c012831b08a202c405982d900be03cc4f8818902961fd421086b30d5a1adc37086571c5e1ae42fc844b039603dc1a6806b000a09a40898345134a267c2ca884c800b1dfc4948919123e24b40b5856301aa0ec411280f9057600141cb41cb916e23bc41388e70b2a23e207bc0f70f461dfc134811281ef03dc11080d5134a267c42685951231052e46a8991131e265c4ca891302962b54134857c8313210c4648971127e24340c4896312ea158c24b414b91aa266c425877512250506130823905561012058c0250162154c349411b89360b0c23889bc82271de43c987a70f3a1e642b18471081617ea058c0250636114405881b3029502c6012831b08a20bcc01882a30a82180411a8146804b00941798112804b0bcc018802505320a5c14780b1023617f410480f4823702c4012828f052e0a6417980310bfa007c07a83c5000502c6179803102560bcc01287ad016602c403e803100be154c08d80f3085604540e58213085a079c03fc7f506f2108c35686570282059c2de402585e600c411d831304e200940d3807f01e9) (ReplayFast.packedGroup 6 0x2b64662803d001a04dc09c81c4801b32e462b80cb0192076400f88cf0156003400784d305e232c2039c01100e30eac65d403f87a607d201eccc70582025a019c03902a231c200dc01119760eac0f94013811e2b2403840119782004c5b783d7011e00e463880e306ee0042009cbc1003600fc01e8c9117f2331424a83d7006601cc30e8683110e004c1c04073807231c42e885cf0246053c62b405782a230ba00dc03918e2331400d80e31782079464883d700ae1a0c443835902b1015e1eb808f00ad004e00980b90349006e0028bc107ae00cc1b9808f196a07b403d8c5701ce100c3528e1700e6085c10d8cb105f2006a073c3f307de0fb41f88cc7197a32fc661836702820cdc22784df07d501ee1eb808f007231c403d840301c70fc4066c155198501ee3528e170b9e0474091805581962fe201cc05516de039c61780e317f20ea41d5803d197a32ec66083ef000a02640668c5700722f0409081628073039c61780e317f201545b7803d075632ec66083a9197a0d640028099019a315c051806507de013c00a807b025600e446c407b80aa2dbc1d58cbb19820ea465e8359013233141f781e51922221c34180578d4e100200accc5079e01ec10b803903ca104c00a8c9119620de41bd817b00ad00e665a81ed01ea08b4314401583ca104c6488cb1007212540bd80148257019465a81ed01ea100c12086a5196236e40c3822d0f9e0832066c0a70199039e0ab805516de039c06fc3ab1976315c5fc80a1023e01940b2815f0752330465e80df0132014c0b18bc10076057465c881b04b232d46588bb10826114c23640e7814a01545b780e1800a2ca202ac05502ca039c0778bf904f205ac070810d800a032a070c00502ba047462b8cc3014a02440b28ae3197600b407086d3021a295c5488bc116c234fc09583c5197d05ae02a816502ae09e20b4c15718ad058e1eb8ac90b9d05661d48cbc825b0fb465f40e782be09e2068ca4514861632063c6410bc9010e1988043000a227c063899712e2001444f88530086203c06880e702ce1e9a073c043101e058c14686530c1204b44c284fb089e1eca068c327000a227c0b181950aca26d42e48a7b11ea0dcc3da4043808624a418b857908a217a44da80d10a721a42068c32700862ae449440438662039c4df8005113e058c02189b50aca17943258e2f10a605a40b589bd03f603440ac416b81ce26fc23a816981ce26fc002889f02c6010c4da85650bca192c717885312e223d4694877503ee26f41da853d06d9010e27c80e7137e214c002889f05ee058c4b885c911ea20741068043137a07ec3ba86670cd2193c37085e5032a2b1c237853d09b21414054416380da0014174415990a607ec44f8565156219942f2414d8cc200d421f414b80da1d720a0c43d078904ae1ad83d503921734038411b800a297208bc24d05e9045652385e680b3090c02c404b84fa0c42018c4f90a3a19dc39c84a10dd2012c0188449087a284a018c463006206a420b41138b461ea207fc06d05090086228840f0af20c5c2f4801b02ea053200dc187000a0702001c51300060664233859b0c8e113419e840f0011000e00184f1000a144c1e281d10042006c404820d03820cf40048317061503f60ce800510cd03ee00282f481f31d6c0fd877e81ef0fb41e886f881eb026c6f68db1042e0f3c5ad40f39b9a36cc21383fb0ede1efa078c4b1097503ae5b8875a81bf32f41fd8cc281b30874194406d800a01b2037c207087d01b6036845701be01bc2e485a301b1037e03684570b9201bc4b585a501b319544dd406d8b92262c03640d382c22102036c0d909f20b64291806d02ea18f40b0815f15d501b6069876301e610ec065843f00d90366037896b0b4a17244dd40d38c66034a036c06d0461034e1a484ff070e17ac69f40d18a0a248437e40bb902602ec4cd40c7932e02ec407406f8b9201bc00280d301b20cc407980c70d42034452e85a5033a1e3c05c88b90cde1d8a06cc0050d4201bc06980df08e203ac06380f101b2116419880f314ba16940ce878f0c3602e435982490daa0ebc24d837306f2071c3b140f1800a1a8403780eb01a6037c2b08471018e102c52e85a50f1e186c35986ad0daa16ec141849b06e60de407c40d38b9201bc002818d01a2074c06380eb08160b64350855f01ea036422c80f701e20b140698a5d0b4a1e3c310861a81ef001435084590abe11cc20580f70ec6275c33c82610a0a03cc0fd8a5d15de2ac207ac1d3089203d40ae835702b103e66ac876281eb1b4c07a40f7876205a41338a5c81eb0b340ab815f006103ce42187bd103d03c6117890c81d7224c3ce82e712b1037e3d3897105ce227a06cc8950f420b9c4b140d194b61eac1738974818f1e644a682e71119030e5b48958815b15a417e818e80df001403740938aae0dba01ac09300d60214130862f09ea00d4271851c8127021427a80050bc6024a03bc0a5152901ae03585a30186001416e406b800a01ac264808500ee168c2d382b301b225ca030c0ad04fa0182035c077010a0acc03540c380ee0acc04240938b4612240494077800a169c03b40c18162005a03bc6310b4601dc00480b7010a065438b8265040612244b940778b46021405888808013169c00480770182168c2e4896c818301dc00485a312da02de04280b189e2))) (q (q (ReplayFast.packedGroup 6 0x32fc65e80150bde1a5405f8013198610cc62b800f029e31c200acc2f003e2fe40068aba8027003c01e4011985e33041e78007197e003c63883d307a22f0465d8045028a200c08e8c57003e2fe404f800f18e2001c65f80110bde36e408184330199004600f8bf9013e32f40078c71001a00ba007ccc1000e32fc006800f197a004465d804107522dba007c00f002232ea007c007197e0d740078cc101320fdc00683d1008210045b786a7002637f41cc401180722f046608099001a0eac01686110d4e00440b74013801e007c02a84270029004608e804f0289003e661800f0756330404c802d0c220122007c00f197632f466283ad0022001c65f8cc107a2026400f8bf9006e0d741fa805300d20034050811f00262f0402684b3007632d4648816101ba125465c867f0d2e09642d484d3196205dc115820e809b047c04c8a190d5100ee0038cbf0966079465a400f800e32fc034801f17f200341d28cbb006e0d6c660809907da0f441d48b6f198a217c39b85c10b9612540fc867d0d5632441dc815b0966134c62b8cb500ba02842e98ad106be07f46584007801e31c40038bc10073007c5fc81250025001e01d8cc1001e31c40268cc307e2001c65e8099079e10041d4803916dd01360038cbd001e31c46608099003e2fe40ad83a918ae2dbc12b842f00e1001e0078c71007633041e7805718ae01940398059009a058465c8253049609146638cb509c608ac003820e80b3007c0078c7100ae315c032804d007633041ee83cf00b20edc0a3831700e6058465c82530496331c271821080e70fbc02980991b61015e0ad804d8076330402c8cbb07de003c6388099079e007c5fc800d198601340b78401023e1a9c62b8dfd00aa0fa201dc057001e31c400f8bf9007632f46a8869f085e0ea462b825716dd00ee0398b6f16b6085c041811d007633041f7805300ae003c6388099003e2fe40ad8c57019e0194050844d0792058465c82591962138c2098cc7196a094c2a2407399820fbc02c8cbb06b2014c02b8455001e31c404c801f17f200dc1d7800d10be021c2e08db303f20fa42b0815b18ae0194050811f0dda040c2e985a91a4a1044133847d1ac1015e0078c71198202640068cc3009a05bc08e808316de00e4379404d80b232ec00686111c7a217c5b781590c1a003402c8cbb0c2238f442f8b6f1bfa330c0078c71003e0fa402a80f3002b037c617400f80b232ec0068cc1001e2dbc026809510be17040fc801500ae32f41b38151185e05540a781531986315c2578cb907e21174129824b065a331c2718107085e0f3202bc057002a003402c8cbb001e2dbc42f85c11b9a00be3df80cc802b007c5fc809f00ad003e02c8cbb075232f46628015005e003c6e6800d02a2055461787bf1985003e1ac867f0d46003a00ac073178200ec1d48cbd07de016465d835900a6007c5fc83cf1006315c03280a1002901ce00f8bf9029e315c091801280b3007c5fc800d00e62f041d28cbd1982004c047812518e20eac5b780590b82054461780f3019901ce02283db00f21bc422683db077a011403c8361078e0c7456b84a480e30d9c1e684d31aa20f3c00f8bf90092056c0aa81610c1e183430b8c5718e232e46dc86ab023e174c10282f7198232c4416840107e6331a01fc9ed0d4d00be00f8bf9013e02840b48c2e802700fc0ac8cc1003e2fe401783ef00e232ec1eb801280e30eac01fccc1003e2fe4017800d16de24bc65d871f007e17042e583cf07a61aac65f83a5197a01cc661815b0dd2315c217807080e7003437980f300ae31c2038c01f17f2048c05085c103f2040a02ac42702ae30ba024c01f17f20034234815b18e2278c62b404190be3a5c07b403380d20fb41e88db0803f0434006811d00922f040208135026631c462b806500aa32ec660809902de184471e885f16de0ea40198cbd185e014c1ac83ef0146007a02ac05507562dba02ac049178204d4638800d023a330404c816f0c2238f409f8ad715b2191464882370f95013e1e783db025a1002024c11d009e2dbc0248c71011200343ec4049809e012465d811d025e315c02b8b6f1982009c006803f0e3e0f3c1e985c1197e07e459a8b36809f01c4024c049011e3302024c11d00920ea46608cbd07de058a024c11d001a2dbc4978cc0807f1c7c04488fa807b055463840398132003449386a680670294070402d96de0034493401f813200340b781630c2e2f043558015080100460ad8c56801f221c64881e5196a026c12e400d9982003c006803918e2054c0a882cd0022020c7018335000a053402a4011807231c40a88c2f001e003456c8b6f01ca2fe40dc8dd10102032a007c00d007231c409a8bf9001e004465e8053001a00e4638813517f200cc61783ab19760d6401d813118ae01941f780a1002a00dc662813b027a04741868153198632e421383e90d121a346dc86810b5a35141c881030bfe221c1be847704d621b42188183056e14ba008c3a9001a00e4638801117f2374410b8b6f074a32ec0168095009a055466183f1029e054c62b8cb900ca007c65a82451bd9007e115801b8496035a008c03918e2003e5b780e500ad00360088cbb074a2f0401c8c71029e315c0aa8cc3197a01cc0198c2f084e00fc65f801119762dbc0728bf90092054c65c801b01c6013c047806315ae) (ReplayFast.packedGroup 6 0x23aa026c55301fe0134298853902a605441688175004d01360ee80fb0a6214e40a8815305ad01160228a5e809703a40f489f8804f160c2a885850b02154c0658026809315442a98a71006a2882022c9e101d22a82013c027008100ee56781e31635002e036800a8073113c01d401b8b9202da006c0b10a620114006850314ce0d0a006c0450ad2021400c87cd0002159c298804b003602140218049000a15cc433889314b621fc0c28331103e00343e1831f00720dcc01081c70b5e11541ca400d8d8a21bc00680208073107c01c86b2808b15a404285670086000402480190f9a012c0028555009a219c4498899112a2de452d888507620cc440f862d10de355c35986ad021e1a7453f8044809b0cc42b480850002012c00dc04d11ba006c46480af004101362b480850032159c021800100921f3402581270c962adc010404b8002006400285690ace14c42b9803d00862644446898f11aa26542388bbb0c96012c0188a1f0ed210fa025c567007a010c00c89910ad223544c78005111a26542388bbb0c96212c0088aa2809311c423c89b6808b202c3e1880109461f4a01fc9550b4e010a01ec5a700630cc4000894d000a251c0188949099220dc439814b04b61fbc38280168063145426d4017849a01b400b851500fd005e2d380930ae1000e5018003000226a44c88005112a267c198884f12c6005c014c19d015d000e00180290062169c000895c8063001401880c10b4e21dc4828267066220ec311819d12c2080c05e895e8053000c0028001007e00a42d389048053001401882670b4e257428a895f04060674506883a8007000c1598028800700f42fa8003010900fe2d38876807b17dc01e8084806f2a540654035887e0934013402f9d2201aa010c78f002f0cc401080010f4616943d78005002e00dc075802f006a1eac01f85c90ef100fe23981190ca200e63708662806b169405887ae805f0014000875b0f4616943d780190f42005c01780350f3a031420887790c3211c42448042805f00843c98005000203ac3aa87a3002e1eac3dc8798804300043d185a50f5e00643d08005002e00dc198875b01d600843c9804b09e20132010c00500020cc407584510b4a1ebc00b8037005e00d418b80490042011201ac5a50f5e00643d0879d0822001400080eb0f46005c01b80390a2a099c2f28219008500be01a800500020cc4075875b0f46005c01b87190f56043c01c80f9005e031c1a5803e80970014000833101d61d6c3d185a50f5e00643d08017006e1e4c025804d8f5601340878038809b1794332859480970cc43ad80010f4616943d780190f42001400b879d0822012c4c980ad017a1de42498042809716943d785130f260014000833101d61e8c00c85350f320ed427383790dd200845624049818a050c07d8abe808b0c5c22980610216070a01ac0490b4e012c024806500d2000439a804d006a1cb402787310db20112026c0490b920132025c04b009201b416f8726809f168c024404d8b461cf2025c0050e45012639d804f0e76012438e806500c60154361860b0252059c38d404980ca01a402486391ac6013402987428093012c390806300ce00043a282230091012e025804d80321d242d2873a8097015c39f804b00d2018c3a180550d7e1a74370804d0e8e06c43a283d906f21d02026c1810099015e025857900c6019c03a8a4f0e8a015c3a180550d7e1b840c087470416283c3b44057822205d431f404b8e561cec025866b0d820154027c7430032013a02ac06500d2014e0b88740809f16943a4404d80021d12025c9ab0093001439240458e66006439e4041946a28dc2c6403f802e045401c403d862a228c0ad8a68807711945798af480731dfc2d3877c806f01b44dc403180da0da2017c19d08e6099c0fd85e503422af4328864b006e18ec3708e2f04462b7c26c84dd0dfa023409183d504a60fe4703402d811e058a013c43f00d6198200dc01b104d007e1e78008802f2e143b5400f889e087a000c01f0d8e0002005c2db11f10006016801f09f2004431e82f90a3a003c0058491000a207419880cb041e01f40178001002e018c54581e303d2077417a848308fe19dc02f83a3020a172404e80310112009c02d84d10b8230746118bf7091a2ffa018cb5d16a603645aa4017981e30346088bed0de6005c01f402f800a002c21f80850b46172405a402d803e002c27c881d0a3a0be4198820f08ca14643a5877701b6075c0f281e3070a056c0b0815f01a6012c042887d01da10a2007c3870c66003c10a401f82ea11ac27c8523003e078c00881e50c0617a40db800b00ba115c002831f029e054c48b804b070a127a00fc01f045100a62e48084803f1d2c00f846502a6167c29e8ac6803f1464005c481055a0be401883b3056213e4240849f13b623a427682270042002c0eb81950a260954002879f0022032c003806f000230444128c0b01e2302200dc0fd11dd00563d68a870211004e21f86ee8023001407f400f85f2079427c8739153e0dac288400d868e13543ba4007803e2fe40098b6f005200440078c71000e32fc034800d074a33046628cbb012a217c1e8835b0e6e17042e584950cfa1aac64881790966134c65a805d02aa054c661801b1971004e1d48011801e31c40a88cbd001e31c46178011084e0332008c011000e)) (q (ReplayFast.packedGroup 5 0x96c4fa801b8b92002600b801d010a15d4278848900220b5400d89f500122a2200bc705002e021424480110036005c4e986750ae10026326825b033a2a8c12684c90bca22ca003c009089e0074002831f005600b40ce8007151100b6004844f003a001418f800714b900ae004801d000a0c7c03580170e0a1934368824d00da16dc24c852b050e296c0168a5c8013001403580170e0a1b441268009032a00ac24e8379007900ae035824d00da00240ca80170e0a193436884990a560a1c25e401d803a0c5c228802b021d0076248801d151201ac1268011002e1c1412d811a806b0a0407f403392d617842e48021000a2264380880b12d623bc0d789a0805f18142cf859d0086115428286ba8047256400d8b7c800f001c011402d800e022a015c0070285009e0038690800728bc001400f800e003a00ec5f50039007e00d868e803b01ac04280b10d1d001e0038b82802b10fc00d8206800f160c2a88553009a001c0f48015003e00740658035144e271c074804902be11b200ec04d000e07a400a85830b02154c08e801d13a2009c0ab89cb0a16029c0998ae3138634fc4f483ad13e611b4016869f07da27ba013c00703d2077400e89d900a201344e881e313aa005400f85830aa214d429885390aa614dc5a080b314ae009c4e5802b13e611b422a802f098a0e940b089e905ae279424a8197056a093c46888e100660922017c553074627ac2588117008500ae04c89f2803b0474026800703d2005400f81e303ba160c2c28553006e2a4c54b803b004e293401f8a77152a052400e802b012a2aba015c0a3005608042e081f902020bdc07d82a7142200bc54d403f8aa6295c2c18581014e04cc5718a071a7e2a9c24a871315560504236403b8b061614513814701ca055c5264037809a001c00a85830b0a03a40778037028e055c5104037809a001c00a80e9012204740f181dd0aa6009c528802b040217042e181f91c2e00dc053813315c6280453285cf14d500de52a8091023a160c2c28553152a0524524801d013a040417b80fb054e284452c802f84560832013c5830b0a154c0ab8076803f160c2c285810aa62ad44fc804b01de29c40688157004d00560f481e30aa603fc010801500762ad44fc80911cee172c3558393023a007c2038b42802b00842a98116800f01342a980ff0aa22c6c550800713c2024400a89e11542160c2c285810aa6011407781570082009e0528036802b008473b801b049a171c309802f0f49001e2a980ff163614d429881df03ca001c55f83a9161e12c42628043002a006c08940158b0615442c28043007e093401380150756297c58680d5092a) (ReplayFast.packedGroup 4 0x5800f000a000c0188017003a003401d80410816157c000800700221ab4561847108e6010c24480088023000c6ab8040801b00c419880230816006c002801d001e0004003800d033a00f453a804b0845003e0028003001600c400e80410816000400383790092007c009800f003600e421080110ee5004e0018041003a00ec13380350b260082005c0130002001c198800500060084005804500520102009c00309b5002e52e80038066000c00f8001000e0014001802d066220d40ce800a801b009c003400b800a00dc016802b015e0082001c0b1001a02a400c8003001200341d8803f005e0f3c0008007000a14142cc82b90dce1ac43398015008e002c198807d004a004a025c49b0d6e14ac51240498172008201cc19d023500ce0068038801300241804007800e00ca017c007005d008600380208027001c0094043800e010a012c007004901160038a408083001c061403f800e1f3201ec007178d00ee003890c806f001c4be402d800e2212015c00712fd007e003893e803b001c43f401b800e210a00bc00712f1002e00387fa8013001c4ba85c9000e001452d80090e02204c47c899b01762c9432986b5003235ac00140098016001e000801f0662001c00d8a89000a005c004806d049a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28647 : (runProg 6 (evenMask 217) (s28647,get4 s28647 0) p28647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h64 h79 h84 h96 h100 h108 h112 h116 h120
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u104 := (R u120 (R u112 (R u100 Z2073 100) 112) 120)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u100 Z2273 100) 108) 112)
  have u106 := (R u112 (R u108 (R u100 Z2279 100) 108) 112)
  have u124 := (R u112 (R u108 (R u100 Z2285 100) 108) 112)
  have u76 := (R u112 (R u108 (R u100 Z2286 100) 108) 112)
  have u48 := (R u112 Z2454 112)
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
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28647 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5027 u107 107) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1046,Z6034,Z1046,Z1046⟩,⟨(R (R Z2052 u36 36) u48 48),Z7112,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,Z3446⟩,⟨⟨(R u7 Z305 7),(R Z5351 u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1288,Z6252,Z1288,Z1288⟩,⟨(R u121 Z2538 121),Z7455,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3633⟩,⟨⟨(R Z620 u15 15),(R (R Z5511 u96 96) u106 106),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6492,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2816 126),(R Z7739 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3854⟩,⟨⟨(R u1 Z827 1),(R Z5730 u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1738 u36 36),(R Z6858 u104 104),(R Z1738 u36 36),(R Z1738 u36 36)⟩,(R u126 Z3204 126),(R Z4825 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5208,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6102,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7160,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3495⟩,⟨⟨(R u1 Z392 1),(R Z5413 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1338,Z6310,Z1338,Z1338⟩,⟨(R Z2608 u116 116),Z7533,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3679⟩,⟨⟨Z654,Z5565,Z654,Z654⟩,⟨Z1553,Z6576,Z1553,Z1553⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z7818 u104 104),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩,(R Z4247 u124 124)⟩,⟨⟨(R Z885 u20 20),(R (R Z5805 u107 107) u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1794 100),(R Z6896 u104 104),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R Z3261 u128 128),(R (R Z4881 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5243 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1132 7),Z6160,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2344,(R Z7260 u104 104),Z2344,Z2344⟩,Z3546⟩,⟨⟨Z464,(R Z5435 u96 96),Z464,Z464⟩,⟨Z1365,Z6364,Z1365,Z1365⟩,⟨(R Z2660 u116 116),(R Z7592 u104 104),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3739⟩,⟨⟨Z696,(R Z5607 u96 96),Z696,Z696⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z6680 u104 104),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,(R u121 Z2957 121),(R (R Z4583 u106 106) u124 124)⟩,⟨⟨Z915,(R Z5871 u124 124),Z915,Z915⟩,⟨Z1905,Z6961,Z1905,Z1905⟩,Z3351,Z4947⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z5319,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z6196,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u112 Z2430 112),Z7362,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3585⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z5482,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1400,Z6426,Z1400,Z1400⟩,⟨Z2757,(R Z7658 u116 116),Z2757,Z2757⟩,Z3800⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5628 u96 96),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u65 Z1692 65),Z6758,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z3032 57),(R (R Z4786 u76 76) u96 96)⟩,⟨⟨(R u84 Z1004 84),Z5990,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1971 u104 104),(R Z7025 u116 116),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z3388,(R (R Z4981 u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5043,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1054,Z6044,Z1054,Z1054⟩,⟨Z2083,Z7130,Z2083,Z2083⟩,Z3456⟩,⟨⟨(R u7 Z335 7),(R Z5377 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6272,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2547 121),(R Z7474 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3644⟩,⟨⟨(R u79 Z626 79),(R Z5516 u96 96),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1495,Z6524,Z1495,Z1495⟩,⟨Z2837,Z7753,Z2837,Z2837⟩,Z3862⟩,⟨⟨(R u65 Z845 65),(R Z5748 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1751 100),Z6884,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u126 Z3208 126),(R (R Z4832 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5221,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1104,Z6112,Z1104,Z1104⟩,⟨(R Z2212 u44 44),Z7196,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3503⟩,⟨⟨(R u65 Z421 65),Z5420,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1342,Z6324,Z1342,Z1342⟩,⟨Z2613,(R Z7552 u104 104),Z2613,Z2613⟩,Z3692⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5579 u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1558,Z6592,Z1558,Z1558⟩,(R u57 Z2945 57),Z4367⟩,⟨⟨(R u84 Z894 84),(R Z5826 u124 124),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6901,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,Z3317,(R Z4897 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5273 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),Z6170,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z7272,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3551⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z5441 u96 96) u124 124),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1381,Z6380,Z1381,Z1381⟩,⟨Z2668,Z7597,Z2668,Z2668⟩,Z3756⟩,⟨⟨Z702,(R (R Z5612 u96 96) u106 106),Z702,Z702⟩,⟨Z1614,(R Z6712 u116 116),Z1614,Z1614⟩,(R u121 Z2961 121),(R Z4731 u124 124)⟩,⟨⟨(R Z941 u20 20),Z5960,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z6980 u116 116),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,Z3357,(R Z4953 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5326,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1248 57),Z6212,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 (R u108 Z2487 108) 112),(R Z7383 u104 104),(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,Z3594⟩,⟨⟨Z551,Z5487,Z551,Z551⟩,⟨Z1407,(R Z6444 u116 116),Z1407,Z1407⟩,⟨Z2767,Z7675,Z2767,Z2767⟩,Z3806⟩,⟨⟨Z772,(R Z5639 u96 96),Z772,Z772⟩,⟨(R u65 Z1700 65),Z6787,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z3057 121),(R Z4795 u76 76)⟩,⟨⟨(R u84 Z1013 84),Z5998,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1975,Z7059,Z1975,Z1975⟩,Z3415,(R Z4987 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5050,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1073 u69 69) u87 87),Z6056,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u57 Z2095 57),(R Z7135 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3471⟩,⟨⟨(R u7 Z339 7),(R Z5382 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1319,Z6292,Z1319,Z1319⟩,⟨Z2560,Z7491,Z2560,Z2560⟩,Z3651⟩,⟨⟨Z635,(R Z5540 u124 124),Z635,Z635⟩,⟨Z1499,Z6544,Z1499,Z1499⟩,⟨(R u120 Z2852 120),Z7769,(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z3875⟩,⟨⟨(R u65 Z856 65),(R (R Z5766 u106 106) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1776,Z6888,Z1776,Z1776⟩,(R u64 Z3219 64),(R (R Z4837 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5233 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1116,Z6124,Z1116,Z1116⟩,⟨Z2308,Z7221,Z2308,Z2308⟩,Z3519⟩,⟨⟨Z436,Z5425,Z436,Z436⟩,⟨Z1351,(R Z6332 u104 104),Z1351,Z1351⟩,⟨Z2623,Z7568,Z2623,Z2623⟩,Z3710⟩,⟨⟨Z680,(R Z5586 u124 124),Z680,Z680⟩,⟨(R Z1574 u15 15),(R Z6636 u104 104),(R Z1574 u15 15),(R Z1574 u15 15)⟩,(R u121 Z2949 121),(R (R Z4431 u96 96) u106 106)⟩,⟨⟨(R u84 Z903 84),Z5834,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1879,(R Z6912 u104 104),Z1879,Z1879⟩,Z3322,(R Z4924 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5301 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),Z6178,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z7298,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3568⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R Z5467 u106 106),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨Z1390,Z6400,Z1390,Z1390⟩,⟨(R (R (R Z2692 u20 20) u36 36) u56 56),Z7612,(R (R (R Z2692 u20 20) u36 36) u56 56),(R (R (R Z2692 u20 20) u36 36) u56 56)⟩,Z3776⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z5617 u96 96) u107 107),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u64 Z1625 64),(R Z6726 u104 104),(R u64 Z1625 64),(R u64 Z1625 64)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4745 u76 76)⟩,⟨⟨(R u84 Z947 84),Z5970,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1925,(R Z6996 u104 104),Z1925,Z1925⟩,Z3375,Z4962⟩⟩,⟨⟨⟨Z269,(R Z5341 u96 96),Z269,Z269⟩,⟨(R u121 Z1268 121),(R Z6226 u116 116),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2509 57),Z7413,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3608⟩,⟨⟨Z558,Z5498,Z558,Z558⟩,⟨(R Z1419 u20 20),Z6460,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7706,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z3824⟩,⟨⟨(R (R Z782 u15 15) u48 48),(R (R Z5645 u96 96) u124 124),(R (R Z782 u15 15) u48 48),(R (R Z782 u15 15) u48 48)⟩,⟨Z1706,Z6812,Z1706,Z1706⟩,(R (R Z3095 u44 44) u58 58),(R (R Z4800 u76 76) u96 96)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z6008,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1986 7),Z7076,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3425,(R Z5010 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5195 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1077,Z6080,Z1077,Z1077⟩,⟨(R u121 Z2128 121),(R Z7143 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3486⟩,⟨⟨(R u7 Z343 7),(R Z5406 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1328,Z6300,Z1328,Z1328⟩,⟨(R (R Z2582 u54 54) u58 58),Z7516,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3671⟩,⟨⟨Z644,(R (R Z5557 u107 107) u124 124),Z644,Z644⟩,⟨(R u126 Z1544 126),Z6560,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2877 u87 87) u103 103),(R Z7782 u104 104),(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩,(R (R Z4041 u76 76) u124 124)⟩,⟨⟨Z871,(R Z5782 u106 106),Z871,Z871⟩,⟨(R Z1787 u36 36),Z6892,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z3257,(R (R (R Z4866 u76 76) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5238 u96 96) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1124,Z6136,Z1124,Z1124⟩,⟨(R (R Z2320 u46 46) u61 61),Z7251,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3527⟩,⟨⟨Z456,Z5430,Z456,Z456⟩,⟨Z1361,Z6352,Z1361,Z1361⟩,⟨Z2652,Z7588,Z2652,Z2652⟩,Z3716⟩,⟨⟨Z691,(R Z5602 u96 96),Z691,Z691⟩,⟨(R u79 Z1591 79),(R Z6654 u104 104),(R u79 Z1591 79),(R u79 Z1591 79)⟩,(R u121 Z2953 121),(R Z4455 u96 96)⟩,⟨⟨Z907,Z5859,Z907,Z907⟩,⟨Z1894,Z6937,Z1894,Z1894⟩,Z3326,Z4936⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5309,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1205 u20 20) u56 56),Z6186,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2413,Z7326,Z2413,Z2413⟩,Z3574⟩,⟨⟨(R Z515 u15 15),(R Z5473 u107 107),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1394,Z6412,Z1394,Z1394⟩,⟨(R (R Z2741 u54 54) u61 61),Z7637,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3783⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R (R Z5623 u96 96) u107 107) u124 124),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u1 Z1663 1),Z6739,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z3020 57),(R (R Z4771 u76 76) u96 96)⟩,⟨⟨(R u84 Z998 84),Z5978,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7007 u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3382,Z4968⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5346 u96 96),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u121 Z1276 121),Z6236,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2518 57),Z7444,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3613⟩,⟨⟨(R Z570 u44 44),(R Z5504 u124 124),(R Z570 u44 44),(R Z570 u44 44)⟩,⟨Z1461,Z6472,Z1461,Z1461⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7733,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3837⟩,⟨⟨(R u1 Z814 1),(R (R Z5652 u96 96) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1729,Z6842,Z1729,Z1729⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z4811 u76 76) u124 124)⟩,⟨⟨Z1025,(R Z6022 u116 116),Z1025,Z1025⟩,⟨(R u7 Z1993 7),Z7097,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3439,(R Z5017 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5031,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1047,Z6036,Z1047,Z1047⟩,⟨(R (R Z2053 u36 36) u56 56),Z7118,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,Z3447⟩,⟨⟨(R u7 Z312 7),Z5369,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1290,Z6256,Z1290,Z1290⟩,⟨(R u121 Z2541 121),(R Z7456 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3635⟩,⟨⟨(R Z621 u15 15),(R (R Z5512 u96 96) u107 107),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6496,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2818 126),Z7742,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3858⟩,⟨⟨Z833,(R Z5741 u124 124),Z833,Z833⟩,⟨(R u100 Z1739 100),(R Z6869 u104 104),(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u126 Z3205 126),(R (R Z4827 u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5209 u96 96),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6104,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7161 u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3498⟩,⟨⟨(R u1 Z398 1),Z5414,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1339,Z6312,Z1339,Z1339⟩,⟨(R Z2610 u116 116),(R Z7537 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3689⟩,⟨⟨Z657,(R Z5575 u124 124),Z657,Z657⟩,⟨Z1554,Z6578,Z1554,Z1554⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R Z7834 u104 104),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩,(R Z4263 u96 96)⟩,⟨⟨(R Z887 u20 20),(R Z5810 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z6898,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,(R u64 (R u62 Z3265 62) 64),(R (R Z4892 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5245 u96 96) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1135 7),(R Z6162 u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2345,(R Z7263 u116 116),Z2345,Z2345⟩,Z3547⟩,⟨⟨Z472,(R Z5437 u96 96),Z472,Z472⟩,⟨Z1366,Z6368,Z1366,Z1366⟩,⟨(R Z2661 u116 116),Z7594,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3741⟩,⟨⟨Z699,(R (R (R Z5608 u96 96) u106 106) u107 107),Z699,Z699⟩,⟨Z1611,(R (R Z6682 u104 104) u116 116),Z1611,Z1611⟩,(R u121 Z2958 121),(R Z4643 u124 124)⟩,⟨⟨Z935,Z5954,Z935,Z935⟩,⟨Z1914,Z6965,Z1914,Z1914⟩,Z3352,(R Z4950 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5322,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,Z6200,Z1235,Z1235⟩,⟨(R u112 (R u79 Z2431 79) 112),Z7364,(R u112 (R u79 Z2431 79) 112),(R u112 (R u79 Z2431 79) 112)⟩,Z3589⟩,⟨⟨Z547,Z5483,Z547,Z547⟩,⟨Z1401,Z6428,Z1401,Z1401⟩,⟨Z2761,Z7661,Z2761,Z2761⟩,Z3801⟩,⟨⟨(R u79 Z754 79),(R (R Z5630 u96 96) u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u65 Z1694 65),(R Z6762 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z3033 57),(R Z4788 u76 76)⟩,⟨⟨(R u84 Z1007 84),Z5992,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1972 u104 104),(R (R Z7029 u104 104) u116 116),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z3390,(R (R Z4982 u96 96) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5045 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1058,Z6048,Z1058,Z1058⟩,⟨(R u57 Z2086 57),Z7131,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3458⟩,⟨⟨(R u7 Z336 7),(R Z5378 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z6276 u104 104),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2550 121),Z7476,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3645⟩,⟨⟨(R u79 Z628 79),(R Z5517 u96 96),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z1496,Z6536,Z1496,Z1496⟩,⟨Z2839,(R Z7754 u104 104),Z2839,Z2839⟩,Z3864⟩,⟨⟨(R u65 Z847 65),Z5749,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1754 100),Z6885,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u126 Z3209 126),(R (R Z4833 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5222 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1105,Z6114,Z1105,Z1105⟩,⟨(R Z2213 u44 44),(R Z7200 u116 116),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3505⟩,⟨⟨(R u65 Z422 65),(R Z5421 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1346,Z6326,Z1346,Z1346⟩,⟨Z2619,Z7554,Z2619,Z2619⟩,Z3696⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5580,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1560,(R Z6596 u116 116),Z1560,Z1560⟩,(R u57 Z2946 57),(R Z4415 u124 124)⟩,⟨⟨Z897,Z5828,Z897,Z897⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6904,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,Z3318,(R (R Z4899 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5275 u106 106) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1143 7),Z6172,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u126 Z2382 126),(R Z7278 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3563⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R Z5442 u96 96),(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨Z1387,Z6390,Z1387,Z1387⟩,⟨(R (R (R Z2689 u20 20) u36 36) u56 56),Z7599,(R (R (R Z2689 u20 20) u36 36) u56 56),(R (R (R Z2689 u20 20) u36 36) u56 56)⟩,Z3757⟩,⟨⟨Z703,(R (R Z5613 u96 96) u106 106),Z703,Z703⟩,⟨(R u64 Z1615 64),Z6713,(R u64 Z1615 64),(R u64 Z1615 64)⟩,(R u121 Z2962 121),(R Z4735 u76 76)⟩,⟨⟨(R Z942 u20 20),Z5962,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1922 u69 69),Z6986,(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z3359,Z4955⟩⟩,⟨⟨⟨Z247,(R Z5327 u96 96),Z247,Z247⟩,⟨(R u57 Z1253 57),(R Z6214 u104 104),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u112 (R u108 Z2493 108) 112),Z7385,(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,Z3595⟩,⟨⟨Z552,Z5494,Z552,Z552⟩,⟨Z1410,Z6448,Z1410,Z1410⟩,⟨Z2769,(R Z7676 u116 116),Z2769,Z2769⟩,Z3809⟩,⟨⟨Z775,(R (R Z5641 u96 96) u124 124),Z775,Z775⟩,⟨(R u65 Z1701 65),(R Z6791 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z3059 121),(R (R Z4797 u76 76) u124 124)⟩,⟨⟨(R u84 Z1017 84),Z6002,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1976 u104 104),Z7062,(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z3418,(R (R Z4989 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5052 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1074 u69 69),Z6060,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u57 Z2097 57),Z7137,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3472⟩,⟨⟨(R u7 Z340 7),(R (R Z5388 u107 107) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1320,Z6294,Z1320,Z1320⟩,⟨Z2563,Z7492,Z2563,Z2563⟩,Z3661⟩,⟨⟨(R u79 Z637 79),(R (R Z5549 u106 106) u124 124),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u126 Z1533 126),Z6546,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u120 Z2853 120),Z7770,(R u120 Z2853 120),(R u120 Z2853 120)⟩,Z3881⟩,⟨⟨Z859,(R Z5775 u106 106),Z859,Z859⟩,⟨Z1777,Z6889,Z1777,Z1777⟩,(R u64 Z3220 64),(R (R Z4857 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5234,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1118,Z6128,Z1118,Z1118⟩,⟨Z2310,Z7232,Z2310,Z2310⟩,Z3521⟩,⟨⟨Z440,Z5426,Z440,Z440⟩,⟨Z1355,Z6340,Z1355,Z1355⟩,⟨Z2632,Z7572,Z2632,Z2632⟩,Z3712⟩,⟨⟨Z683,(R (R Z5598 u96 96) u106 106),Z683,Z683⟩,⟨(R Z1577 u15 15),Z6644,(R Z1577 u15 15),(R Z1577 u15 15)⟩,(R u121 Z2950 121),(R Z4439 u96 96)⟩,⟨⟨(R u84 Z904 84),(R Z5837 u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1885,(R Z6915 u116 116),Z1885,Z1885⟩,Z3323,(R Z4927 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5305 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1149 7),Z6180,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2394 126),Z7301,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3569⟩,⟨⟨Z493,(R Z5469 u106 106),Z493,Z493⟩,⟨Z1391,Z6404,Z1391,Z1391⟩,⟨Z2719,(R Z7618 u104 104),Z2719,Z2719⟩,Z3778⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R Z5619 u96 96) u107 107),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u64 Z1626 64),Z6734,(R u64 Z1626 64),(R u64 Z1626 64)⟩,(R u126 (R u121 Z2998 121) 126),(R Z4746 u76 76)⟩,⟨⟨(R u84 Z952 84),Z5972,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1928,(R Z6999 u116 116),Z1928,Z1928⟩,Z3376,(R Z4964 u124 124)⟩⟩,⟨⟨⟨Z270,(R (R Z5342 u96 96) u106 106),Z270,Z270⟩,⟨(R u121 Z1270 121),(R Z6228 u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2512 57),Z7417,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3609⟩,⟨⟨Z560,Z5499,Z560,Z560⟩,⟨(R u84 Z1422 84),Z6464,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2803 126),Z7712,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3830⟩,⟨⟨(R (R Z783 u15 15) u48 48),(R Z5646 u96 96),(R (R Z783 u15 15) u48 48),(R (R Z783 u15 15) u48 48)⟩,⟨Z1712,Z6823,Z1712,Z1712⟩,(R u126 (R u121 Z3151 121) 126),(R Z4807 u76 76)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z6010 u104 104),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1987 7),Z7085,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3427,Z5011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5200,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1079,(R Z6084 u104 104),Z1079,Z1079⟩,⟨(R (R Z2131 u106 106) u107 107),Z7152,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3489⟩,⟨⟨(R u7 Z344 7),Z5407,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1331,Z6302,Z1331,Z1331⟩,⟨(R (R Z2585 u54 54) u58 58),Z7525,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3674⟩,⟨⟨(R Z650 u69 69),(R Z5558 u107 107),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u126 Z1545 126),(R Z6562 u116 116),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u120 Z2908 120),Z7784,(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R (R Z4043 u76 76) u124 124)⟩,⟨⟨Z881,(R (R Z5784 u106 106) u124 124),Z881,Z881⟩,⟨(R Z1788 u36 36),Z6893,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z3258 u128 128),(R (R Z4867 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5239 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1126,Z6144,Z1126,Z1126⟩,⟨Z2330,(R Z7255 u116 116),Z2330,Z2330⟩,Z3531⟩,⟨⟨Z459,(R Z5432 u96 96),Z459,Z459⟩,⟨Z1362,Z6356,Z1362,Z1362⟩,⟨Z2656,Z7589,Z2656,Z2656⟩,Z3733⟩,⟨⟨Z692,(R Z5603 u96 96),Z692,Z692⟩,⟨Z1592,(R Z6656 u104 104),Z1592,Z1592⟩,(R u121 Z2954 121),(R (R Z4463 u96 96) u124 124)⟩,⟨⟨Z908,(R Z5862 u124 124),Z908,Z908⟩,⟨Z1895,Z6940,Z1895,Z1895⟩,Z3327,(R Z4939 u96 96)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z5312 u124 124),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1206 u56 56),Z6188,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2415,Z7337,Z2415,Z2415⟩,Z3575⟩,⟨⟨(R Z518 u15 15),(R Z5476 u107 107),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1395,Z6416,Z1395,Z1395⟩,⟨(R (R Z2743 u54 54) u61 61),Z7646,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3789⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z5624 u96 96) u107 107),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u1 Z1666 1),Z6742,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z3021 57),(R (R Z4782 u76 76) u124 124)⟩,⟨⟨(R u84 Z999 84),Z5980,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1957,Z7010,Z1957,Z1957⟩,Z3384,(R Z4977 u124 124)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5347 u96 96),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u121 Z1277 121),Z6240,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2521 57),Z7447,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3619⟩,⟨⟨Z599,Z5505,Z599,Z599⟩,⟨Z1464,(R Z6476 u104 104),Z1464,Z1464⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7734,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z3839⟩,⟨⟨(R u1 Z817 1),(R Z5713 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1730,(R Z6846 u116 116),Z1730,Z1730⟩,(R u126 Z3197 126),(R Z4812 u76 76)⟩,⟨⟨Z1032,Z6028,Z1032,Z1032⟩,⟨(R u7 Z1995 7),Z7098,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3441,(R (R Z5019 u106 106) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5034 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1048,Z6040,Z1048,Z1048⟩,⟨(R (R (R Z2055 u36 36) u48 48) u56 56),Z7122,(R (R (R Z2055 u36 36) u48 48) u56 56),(R (R (R Z2055 u36 36) u48 48) u56 56)⟩,Z3451⟩,⟨⟨(R u7 Z316 7),(R Z5371 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1302,Z6260,Z1302,Z1302⟩,⟨(R u121 Z2542 121),Z7462,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3641⟩,⟨⟨(R Z623 u15 15),(R Z5513 u96 96),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1487,Z6500,Z1487,Z1487⟩,⟨Z2825,(R Z7743 u104 104),Z2825,Z2825⟩,Z3859⟩,⟨⟨(R u65 Z840 65),(R Z5745 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1741 100),Z6871,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u126 Z3206 126),(R (R (R Z4828 u76 76) u96 96) u106 106)⟩⟩,⟨⟨⟨Z35,Z5218,Z35,Z35⟩,⟨(R (R Z1102 u30 30) u54 54),Z6108,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7182,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3500⟩,⟨⟨(R u65 Z415 65),(R Z5417 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1340,Z6316,Z1340,Z1340⟩,⟨Z2611,Z7543,Z2611,Z2611⟩,Z3690⟩,⟨⟨Z663,Z5576,Z663,Z663⟩,⟨Z1555,Z6580,Z1555,Z1555⟩,(R u57 Z2940 57),(R Z4307 u124 124)⟩,⟨⟨(R Z888 u20 20),(R (R Z5812 u107 107) u124 124),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z6899 u116 116),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R u64 (R u62 Z3268 62) 64),(R Z4893 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5246 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1137 7),(R Z6164 u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2346,Z7266,Z2346,Z2346⟩,Z3548⟩,⟨⟨Z483,(R Z5438 u96 96),Z483,Z483⟩,⟨Z1372,Z6370,Z1372,Z1372⟩,⟨(R Z2663 u116 116),(R Z7595 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3750⟩,⟨⟨Z700,(R (R Z5609 u96 96) u106 106),Z700,Z700⟩,⟨Z1612,(R Z6688 u104 104),Z1612,Z1612⟩,(R u121 Z2959 121),(R Z4687 u124 124)⟩,⟨⟨(R Z938 u20 20),Z5956,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6973,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,Z3353,Z4951⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5323,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1239 57),Z6202,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 (R u79 Z2437 79) 112),Z7371,(R u112 (R u79 Z2437 79) 112),(R u112 (R u79 Z2437 79) 112)⟩,Z3591⟩,⟨⟨Z548,Z5484,Z548,Z548⟩,⟨Z1404,(R Z6432 u104 104),Z1404,Z1404⟩,⟨Z2764,Z7667,Z2764,Z2764⟩,Z3803⟩,⟨⟨Z758,(R Z5631 u96 96),Z758,Z758⟩,⟨(R u65 Z1695 65),Z6773,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z3034 57),(R Z4793 u76 76)⟩,⟨⟨(R u84 Z1008 84),Z5994,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1973 u104 104),Z7044,(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z3412,(R Z4985 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5047,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1070 u69 69) u87 87),Z6052,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u57 Z2089 57),(R Z7132 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3469⟩,⟨⟨(R u7 Z337 7),(R (R Z5380 u106 106) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6284,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2551 121),(R Z7477 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3647⟩,⟨⟨(R u79 Z629 79),(R (R Z5519 u96 96) u124 124),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1497,Z6538,Z1497,Z1497⟩,⟨(R Z2848 u56 56),Z7756,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3866⟩,⟨⟨(R u65 Z849 65),(R Z5752 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1763 u106 106),Z6886,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R (R u126 Z3210 126) u128 128),(R (R Z4834 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5227,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1108,Z6116,Z1108,Z1108⟩,⟨(R Z2214 u44 44),Z7209,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3506⟩,⟨⟨(R u65 Z427 65),(R Z5422 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1347,Z6328,Z1347,Z1347⟩,⟨Z2620,(R Z7555 u116 116),Z2620,Z2620⟩,Z3707⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5582 u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1564,Z6600,Z1564,Z1564⟩,(R u57 Z2947 57),(R Z4427 u96 96)⟩,⟨⟨(R u84 Z901 84),Z5831,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z6909,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,Z3319,(R Z4900 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5283 u107 107) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),Z6174,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u126 Z2384 126),Z7280,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3564⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z5462 u124 124),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨Z1388,Z6392,Z1388,Z1388⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z7603 u116 116),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z3763⟩,⟨⟨Z704,(R (R (R Z5615 u96 96) u106 106) u124 124),Z704,Z704⟩,⟨(R u64 Z1616 64),Z6723,(R u64 Z1616 64),(R u64 Z1616 64)⟩,(R u121 Z2963 121),(R Z4736 u76 76)⟩,⟨⟨Z943,Z5964,Z943,Z943⟩,⟨(R (R Z1923 u69 69) u103 103),Z6993,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,Z3372,(R Z4956 u106 106)⟩⟩,⟨⟨⟨Z267,Z5332,Z267,Z267⟩,⟨(R u57 Z1254 57),(R Z6216 u104 104),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R u112 (R Z2504 u104 104) 112) u128 128),(R Z7386 u116 116),(R (R u112 (R Z2504 u104 104) 112) u128 128),(R (R u112 (R Z2504 u104 104) 112) u128 128)⟩,Z3596⟩,⟨⟨Z554,Z5495,Z554,Z554⟩,⟨Z1413,Z6452,Z1413,Z1413⟩,⟨Z2770,Z7691,Z2770,Z2770⟩,Z3818⟩,⟨⟨(R Z779 u15 15),(R Z5642 u96 96),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨(R u65 Z1703 65),Z6800,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z3069 u107 107) u124 124),(R Z4798 u76 76)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z6004,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1981 7),Z7072,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3422,(R Z4990 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5053,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1075 u69 69) u87 87),Z6068,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u57 Z2099 57),Z7138,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3473⟩,⟨⟨(R u7 Z341 7),(R Z5395 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1322,Z6296,Z1322,Z1322⟩,⟨Z2576,Z7495,Z2576,Z2576⟩,Z3663⟩,⟨⟨(R u79 Z638 79),(R Z5550 u106 106),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u126 Z1535 126),Z6548,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u120 Z2856 120),(R Z7774 u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R (R Z3997 u76 76) u96 96)⟩,⟨⟨Z864,(R (R Z5777 u106 106) u124 124),Z864,Z864⟩,⟨Z1779,Z6890,Z1779,Z1779⟩,(R u64 Z3221 64),(R (R Z4862 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5236 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1119,Z6130,Z1119,Z1119⟩,⟨(R (R Z2316 u46 46) u61 61),Z7242,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3522⟩,⟨⟨Z452,Z5427,Z452,Z452⟩,⟨Z1358,(R Z6342 u116 116),Z1358,Z1358⟩,⟨Z2634,Z7578,Z2634,Z2634⟩,Z3713⟩,⟨⟨Z689,(R (R Z5599 u96 96) u107 107),Z689,Z689⟩,⟨(R Z1578 u15 15),(R Z6648 u116 116),(R Z1578 u15 15),(R Z1578 u15 15)⟩,(R u121 Z2951 121),(R Z4447 u96 96)⟩,⟨⟨(R u84 Z905 84),(R Z5855 u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1888,Z6923,Z1888,Z1888⟩,Z3324,Z4933⟩⟩,⟨⟨⟨Z141,Z5306,Z141,Z141⟩,⟨Z1182,Z6182,Z1182,Z1182⟩,⟨Z2401,Z7314,Z2401,Z2401⟩,Z3570⟩,⟨⟨Z503,(R (R Z5471 u106 106) u124 124),Z503,Z503⟩,⟨Z1392,Z6408,Z1392,Z1392⟩,⟨Z2735,Z7620,Z2735,Z2735⟩,Z3780⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R (R Z5620 u96 96) u107 107),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R Z1627 u30 30),Z6736,(R Z1627 u30 30),(R Z1627 u30 30)⟩,Z3018,(R (R Z4749 u76 76) u124 124)⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5974,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1931,Z7001,Z1931,Z1931⟩,Z3378,Z4965⟩⟩,⟨⟨⟨Z293,(R (R Z5343 u96 96) u107 107),Z293,Z293⟩,⟨(R u121 Z1271 121),Z6232,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2515 57),Z7428,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3610⟩,⟨⟨Z563,(R Z5501 u124 124),Z563,Z563⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),Z6468,(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R u126 Z2806 126),(R Z7718 u104 104),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3833⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R (R Z5648 u96 96) u124 124),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1718,Z6833,Z1718,Z1718⟩,(R u126 (R u121 Z3155 121) 126),(R Z4808 u76 76)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R Z6012 u104 104),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1990 7),Z7089,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3428,(R Z5015 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5204,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1082,Z6092,Z1082,Z1082⟩,⟨Z2145,(R Z7156 u116 116),Z2145,Z2145⟩,Z3491⟩,⟨⟨Z387,Z5408,Z387,Z387⟩,⟨Z1336,Z6304,Z1336,Z1336⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7529 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3675⟩,⟨⟨Z652,Z5562,Z652,Z652⟩,⟨(R u126 Z1546 126),(R Z6564 u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R Z7785 u116 116),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩,(R Z4115 u124 124)⟩,⟨⟨Z882,(R (R Z5788 u106 106) u124 124),Z882,Z882⟩,⟨(R Z1790 u36 36),Z6894,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R Z3259 u128 128),(R (R (R Z4874 u76 76) u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5241 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1127,Z6148,Z1127,Z1127⟩,⟨Z2336,Z7257,Z2336,Z2336⟩,Z3534⟩,⟨⟨Z461,(R (R Z5433 u96 96) u106 106),Z461,Z461⟩,⟨Z1363,Z6360,Z1363,Z1363⟩,⟨Z2657,Z7590,Z2657,Z2657⟩,Z3737⟩,⟨⟨Z693,(R Z5604 u96 96),Z693,Z693⟩,⟨(R u79 Z1595 79),Z6664,(R u79 Z1595 79),(R u79 Z1595 79)⟩,(R u121 Z2955 121),(R Z4467 u96 96)⟩,⟨⟨Z909,(R Z5864 u124 124),Z909,Z909⟩,⟨Z1897,Z6953,Z1897,Z1897⟩,Z3337,(R Z4942 u106 106)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z5314 u96 96),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R Z1207 u20 20) u56 56),Z6192,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2418,Z7347,Z2418,Z2418⟩,Z3579⟩,⟨⟨(R Z519 u15 15),(R (R Z5479 u107 107) u124 124),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1397,Z6420,Z1397,Z1397⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7650 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3795⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5626 u96 96),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u1 Z1672 1),Z6745,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z3022 57),(R Z4784 u76 76)⟩,⟨⟨(R u84 Z1001 84),Z5984,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1959,Z7016,Z1959,Z1959⟩,Z3385,Z4978⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5348 u96 96),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u121 Z1279 121),Z6244,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2522 57),(R Z7451 u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3620⟩,⟨⟨Z605,(R Z5508 u124 124),Z605,Z605⟩,⟨(R (R Z1469 u30 30) u61 61),Z6484,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7735,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3840⟩,⟨⟨(R u1 Z823 1),(R (R Z5715 u106 106) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1735 u36 36),Z6850,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u126 Z3198 126),(R (R Z4813 u76 76) u96 96)⟩,⟨⟨Z1034,Z6030,Z1034,Z1034⟩,⟨(R u7 Z1996 7),Z7101,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3443,(R Z5020 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5035,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1049,Z6042,Z1049,Z1049⟩,⟨(R (R (R Z2056 u36 36) u48 48) u56 56),Z7128,(R (R (R Z2056 u36 36) u48 48) u56 56),(R (R (R Z2056 u36 36) u48 48) u56 56)⟩,Z3454⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z5376 u106 106),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6268,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2544 121),Z7468,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3642⟩,⟨⟨(R Z625 u15 15),(R Z5515 u96 96),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1494,Z6512,Z1494,Z1494⟩,⟨Z2836,Z7748,Z2836,Z2836⟩,Z3861⟩,⟨⟨(R u65 Z843 65),Z5746,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1750 100),Z6873,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u126 Z3207 126),(R (R (R Z4829 u76 76) u96 96) u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5220 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1103,Z6110,Z1103,Z1103⟩,⟨Z2207,Z7193,Z2207,Z2207⟩,Z3501⟩,⟨⟨(R u65 Z418 65),(R Z5418 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,Z6318,Z1341,Z1341⟩,⟨(R Z2612 u116 116),Z7546,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3691⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5577,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1557,(R Z6584 u104 104),Z1557,Z1557⟩,(R u57 Z2941 57),(R Z4319 u96 96)⟩,⟨⟨(R u84 Z892 84),(R (R Z5816 u107 107) u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1848 100),Z6900,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u64 (R u62 Z3277 62) 64),(R (R Z4896 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5266 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1139 7),Z6168,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2347,(R Z7267 u104 104),Z2347,Z2347⟩,Z3550⟩,⟨⟨(R Z487 u76 76),(R Z5439 u96 96),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1375,Z6376,Z1375,Z1375⟩,⟨Z2665,Z7596,Z2665,Z2665⟩,Z3754⟩,⟨⟨Z701,(R (R Z5611 u96 96) u106 106),Z701,Z701⟩,⟨(R u64 Z1613 64),Z6708,(R u64 Z1613 64),(R u64 Z1613 64)⟩,(R u121 Z2960 121),(R Z4715 u124 124)⟩,⟨⟨(R Z940 u20 20),Z5958,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1920 u69 69) u103 103),Z6976,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,Z3355,Z4952⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5325 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1242 57),Z6208,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u79 Z2443 79),Z7377,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3593⟩,⟨⟨Z549,(R Z5486 u124 124),Z549,Z549⟩,⟨Z1406,Z6440,Z1406,Z1406⟩,⟨Z2766,(R Z7673 u104 104),Z2766,Z2766⟩,Z3805⟩,⟨⟨Z770,(R Z5638 u96 96),Z770,Z770⟩,⟨(R u65 Z1698 65),Z6784,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z3055 121),(R Z4794 u76 76)⟩,⟨⟨(R u84 Z1010 84),Z5996,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1974 u104 104),Z7047,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3413,(R Z4986 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5049 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1072 u69 69) u87 87),Z6054,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u57 Z2091 57),Z7134,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3470⟩,⟨⟨(R u7 Z338 7),(R Z5381 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1317,(R Z6288 u116 116),Z1317,Z1317⟩,⟨Z2556,Z7478,Z2556,Z2556⟩,Z3649⟩,⟨⟨Z631,(R Z5520 u96 96),Z631,Z631⟩,⟨Z1498,Z6542,Z1498,Z1498⟩,⟨(R Z2850 u56 56),(R Z7757 u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3868⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5759 u106 106) u107 107) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,Z6887,Z1765,Z1765⟩,Z3211,(R (R (R Z4836 u76 76) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5231,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,Z6120,Z1114,Z1114⟩,⟨Z2295,Z7217,Z2295,Z2295⟩,Z3517⟩,⟨⟨(R u65 Z428 65),Z5423,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1349,(R Z6330 u104 104),Z1349,Z1349⟩,⟨Z2622,Z7556,Z2622,Z2622⟩,Z3708⟩,⟨⟨Z679,Z5583,Z679,Z679⟩,⟨Z1566,Z6632,Z1566,Z1566⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4429 u96 96) u106 106)⟩,⟨⟨(R u84 Z902 84),(R Z5833 u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1871,Z6911,Z1871,Z1871⟩,Z3321,(R (R Z4903 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5290 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),Z6176,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z7281 u116 116),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3566⟩,⟨⟨(R Z491 u106 106),Z5463,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1389,(R Z6394 u116 116),Z1389,Z1389⟩,⟨(R (R (R Z2691 u20 20) u36 36) u56 56),Z7606,(R (R (R Z2691 u20 20) u36 36) u56 56),(R (R (R Z2691 u20 20) u36 36) u56 56)⟩,Z3775⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R Z5616 u96 96) u106 106),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1623,Z6725,Z1623,Z1623⟩,(R u121 Z2964 121),(R (R Z4738 u76 76) u96 96)⟩,⟨⟨(R u84 Z945 84),Z5968,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1924,Z6995,Z1924,Z1924⟩,Z3373,Z4961⟩⟩,⟨⟨⟨Z268,(R Z5338 u124 124),Z268,Z268⟩,⟨(R u121 Z1265 121),Z6224,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2507,Z7405,Z2507,Z2507⟩,Z3606⟩,⟨⟨Z557,(R Z5497 u124 124),Z557,Z557⟩,⟨(R Z1415 u20 20),Z6456,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2771,Z7699,Z2771,Z2771⟩,Z3823⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R Z5643 u96 96),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨(R u65 Z1704 65),Z6808,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u64 Z3089 64),(R Z4799 u76 76)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z6006,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1984 7),Z7073,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3424,Z5008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5056 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,Z6076,Z1076,Z1076⟩,⟨(R u121 Z2126 121),Z7139,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3475⟩,⟨⟨(R u7 Z342 7),Z5404,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1326,Z6298,Z1326,Z1326⟩,⟨(R (R Z2581 u54 54) u58 58),Z7506,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3665⟩,⟨⟨(R u79 Z641 79),(R Z5551 u107 107),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u126 Z1536 126),(R Z6552 u104 104),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2862,Z7776,Z2862,Z2862⟩,(R (R Z3999 u76 76) u96 96)⟩,⟨⟨Z869,(R (R Z5781 u106 106) u124 124),Z869,Z869⟩,⟨Z1782,Z6891,Z1782,Z1782⟩,Z3231,(R (R Z4863 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5237 u96 96) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1121,Z6132,Z1121,Z1121⟩,⟨(R (R Z2318 u46 46) u61 61),Z7248,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3524⟩,⟨⟨Z453,(R Z5429 u124 124),Z453,Z453⟩,⟨Z1360,Z6348,Z1360,Z1360⟩,⟨Z2651,Z7582,Z2651,Z2651⟩,Z3715⟩,⟨⟨Z690,(R Z5600 u96 96),Z690,Z690⟩,⟨(R Z1579 u15 15),Z6652,(R Z1579 u15 15),(R Z1579 u15 15)⟩,(R u121 Z2952 121),(R Z4453 u96 96)⟩,⟨⟨(R u84 Z906 84),(R Z5858 u124 124),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1893,Z6926,Z1893,Z1893⟩,Z3325,(R Z4935 u124 124)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5308 u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1203 u20 20),Z6184,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2412,Z7322,Z2412,Z2412⟩,Z3572⟩,⟨⟨(R Z514 u15 15),(R Z5472 u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1393,Z6410,Z1393,Z1393⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7621 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3782⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z5621 u96 96) u107 107),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1659,Z6738,Z1659,Z1659⟩,(R u57 Z3019 57),(R Z4750 u76 76)⟩,⟨⟨(R u84 Z997 84),Z5976,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1937,Z7003,Z1937,Z1937⟩,Z3380,(R Z4966 u96 96)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5344 u96 96),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u121 Z1274 121),Z6234,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2516 57),Z7438,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3611⟩,⟨⟨(R Z569 u44 44),Z5502,(R Z569 u44 44),(R Z569 u44 44)⟩,⟨Z1447,Z6470,Z1447,Z1447⟩,⟨(R u126 Z2807 126),Z7720,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3835⟩,⟨⟨Z811,(R Z5649 u96 96),Z811,Z811⟩,⟨Z1720,Z6839,Z1720,Z1720⟩,(R u126 (R u121 Z3156 121) 126),(R Z4809 u76 76)⟩,⟨⟨Z1023,Z6020,Z1023,Z1023⟩,⟨(R u7 Z1992 7),(R Z7093 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3433,(R Z5016 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5206 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,Z6100,Z1088,Z1088⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7158 u104 104),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3493⟩,⟨⟨(R u1 Z389 1),(R Z5410 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1337,Z6308,Z1337,Z1337⟩,⟨(R Z2607 u116 116),Z7532,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3677⟩,⟨⟨Z653,(R Z5564 u124 124),Z653,Z653⟩,⟨(R Z1547 u96 96),Z6572,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R Z7789 u104 104) u116 116),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,(R Z4201 u96 96)⟩,⟨⟨Z883,(R (R Z5794 u107 107) u124 124),Z883,Z883⟩,⟨Z1791,Z6895,Z1791,Z1791⟩,(R Z3260 u128 128),(R Z4879 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5242 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1128,(R Z6152 u104 104),Z1128,Z1128⟩,⟨Z2342,Z7259,Z2342,Z2342⟩,Z3545⟩,⟨⟨Z462,(R (R Z5434 u96 96) u107 107),Z462,Z462⟩,⟨Z1364,Z6362,Z1364,Z1364⟩,⟨Z2658,Z7591,Z2658,Z2658⟩,Z3738⟩,⟨⟨Z695,(R (R Z5606 u96 96) u124 124),Z695,Z695⟩,⟨(R u79 Z1598 79),Z6672,(R u79 Z1598 79),(R u79 Z1598 79)⟩,(R u121 Z2956 121),(R Z4547 u124 124)⟩,⟨⟨Z910,(R Z5868 u124 124),Z910,Z910⟩,⟨Z1903,(R Z6957 u116 116),Z1903,Z1903⟩,Z3339,Z4946⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z5317 u106 106),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R Z1208 u20 20) u56 56),Z6194,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R (R Z2425 u15 15) u48 48),Z7356,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,Z3581⟩,⟨⟨(R u79 Z531 79),(R Z5480 u107 107),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1398,Z6424,Z1398,Z1398⟩,⟨Z2748,Z7654,Z2748,Z2748⟩,Z3799⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5627 u96 96),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u65 Z1689 65),Z6755,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z3030 57),(R Z4785 u76 76)⟩,⟨⟨(R u84 Z1002 84),Z5988,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1969,(R Z7022 u104 104),Z1969,Z1969⟩,Z3386,(R Z4980 u96 96)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5350 u96 96) u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u121 Z1280 121),Z6248,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2535 121),Z7453,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3632⟩,⟨⟨Z609,(R Z5510 u96 96),Z609,Z609⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6488 u116 116),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2815 126),(R Z7736 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3841⟩,⟨⟨(R u1 Z825 1),(R (R Z5723 u107 107) u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1736 u36 36),Z6857,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u126 Z3199 126),(R (R Z4824 u76 76) u124 124)⟩,⟨⟨Z1044,Z6032,Z1044,Z1044⟩,⟨(R u7 Z1997 7),(R Z7105 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3445,(R Z5021 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28647 ok28647)
