import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s39997 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260715) (lf 855765300040679444) (lf 90117)) (node (lf 11476983971) (lf 8264952078723155656732) (lf 11476983971) (lf 11476983971)) (node (lf 1144019321196298414) (lf 9371954894725486215220) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 69825498701855) (lf 1144030862041350228) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 92368171745412) (lf 3359079) (lf 7231979445490303877146) (lf 92368171745412)) (node (lf 3288670245) (lf 954848890963263516) (lf 3288670245) (lf 3288670245)) (node (lf 57730333745223) (lf 1080963974181027894) (lf 57730333745223) (lf 57730333745223)) (node (lf 61029942616135) (lf 5903624711100845686792) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 11879456905) (lf 1026913083346157608) (lf 7969786164642314584102) (lf 11879456905)) (node (lf 4228243495) (lf 1144006672785080360) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 116556286296128) (lf 13893198023) (lf 13893198023)) (node (lf 69826438324303) (lf 7453340364479616499720) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 85232590831888008332066826) (lf 9329115208) (lf 972881980096708670) (lf 85232590831888008332066826)) (node (lf 105015642841239) (lf 8043735273822407524396) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441649815) (lf 1053968763756265544) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693419988264484952) (lf 720652913172807692) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 1204359) (lf 3440955) (lf 7453205264187376533526) (lf 1204359)) (node (lf 125905424130211) (lf 8855256896282189807644) (lf 125905424130211) (lf 125905424130211)) (node (lf 15235342531) (lf 954863182198341686) (lf 15235342531) (lf 15235342531)) (node (lf 140202699579599) (lf 1144031961552978006) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 81000834017446539126980612) (lf 3309935) (lf 8781442900588476366880) (lf 81000834017446539126980612)) (node (lf 792726454291169416) (lf 8855446047466539712540) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 99739700883462732043010058) (lf 1080966172667084858) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071983720075411622) (lf 5903651732698609958920) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 14161240211) (lf 98965375221812) (lf 7231979454286396899370) (lf 14161240211)) (node (lf 62126769446957) (lf 8043735271623384268840) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353743) (lf 1053965465221333056) (lf 132506252353743) (lf 132506252353743)) (node (lf 131407411994831) (lf 7674755336560062316552) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 2214830093) (lf 1026940571136852058) (lf 8781623065464292442182) (lf 2214830093)) (node (lf 991287) (lf 7822239241346715402292) (lf 991287) (lf 991287)) (node (lf 66526426882121) (lf 963882478497087564) (lf 66526426882121) (lf 66526426882121)) (node (lf 3252619) (lf 8781442889593360089100) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 3227975) (lf 7674701301061115166742) (lf 4630618117)) (node (lf 1368103) (lf 1026906483658850332) (lf 1368103) (lf 1368103)) (node (lf 117111747289221) (lf 7822338321638029361206) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709957996704) (lf 1026943868396666976) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 647179) (lf 3449251) (lf 7969903254934091546656) (lf 647179)) (node (lf 129204361715875) (lf 8264916056523206393896) (lf 129204361715875) (lf 129204361715875)) (node (lf 8634058123378647646346) (lf 1053944575440011322) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 57731139051561) (lf 6125057697579801018376) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 954862087049461892) (lf 1144014370239397942) (lf 1071950177185366058) (lf 954862087049461892)) (node (lf 8855234388183685070992) (lf 1035920281325846568) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14295916691) (lf 139646433427520) (lf 14295916691) (lf 14295916691)) (node (lf 62129454063665) (lf 6272559594774731063308) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 4228128799) (lf 1080992562758418538) (lf 4228128799) (lf 4228128799)) (node (lf 1414164371814563866) (lf 1080962874132135988) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14564376788) (lf 1035940072535146572) (lf 14564376788) (lf 14564376788)) (node (lf 3211535) (lf 5682272796012252938260) (lf 3211535) (lf 3211535)))) (node (node (node (lf 188423) (lf 3391829) (lf 6272613645666841002010) (lf 188423)) (node (lf 6715398561535624495238) (lf 7896125283639350624284) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 118211393151171) (lf 8855401025763917086774) (lf 118211393151171) (lf 118211393151171)) (node (lf 8634112179769926238370) (lf 1144042956669255786) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1187857) (lf 810733704162213916) (lf 7010555471708161441828) (lf 1187857)) (node (lf 11611234469) (lf 8855256902879259574312) (lf 11611234469) (lf 11611234469)) (node (lf 114362968211596) (lf 963882476215304256) (lf 114362968211596) (lf 114362968211596)) (node (lf 131407411962059) (lf 7010528434717234380808) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5972959255) (lf 126453166161984) (lf 909823888732012592) (lf 5972959255)) (node (lf 6863008549520194945170) (lf 94562832351276) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 118761551708308) (lf 981902372551442504) (lf 118761551708308) (lf 118761551708308)) (node (lf 1666396739890462770) (lf 675616916899020812) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 6510092321) (lf 8855193845887406506012) (lf 6510092321) (lf 6510092321)) (node (lf 35738356244535) (lf 8486457135990288580660) (lf 35738356244535) (lf 35738356244535)) (node (lf 999919527894007962) (lf 981901275053113428) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3391773) (lf 6272613642368306118676) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 155659) (lf 3522861) (lf 7969903248337021779988) (lf 155659)) (node (lf 15235113123) (lf 810733702887145500) (lf 15235113123) (lf 15235113123)) (node (lf 4362477601) (lf 1053941276905127988) (lf 4362477601) (lf 4362477601)) (node (lf 105785658228184424664121374) (lf 9371927891819419615318) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 221195) (lf 3178857) (lf 972862188887408666) (lf 221195)) (node (lf 7046766629) (lf 8855401011470265925660) (lf 7046766629) (lf 7046766629)) (node (lf 57729796874309) (lf 954865381221597242) (lf 57729796874309) (lf 57729796874309)) (node (lf 108203214782563847118798918) (lf 7969660047360073564168) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14027202705) (lf 92368305848360) (lf 7969849215037097885734) (lf 14027202705)) (node (lf 11879702695) (lf 1035920280117641256) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 1053959967663112256) (lf 16040714439) (lf 16040714439)) (node (lf 110621361578709332299202606) (lf 8781505937789120135176) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 120409073868947) (lf 1080976068271767559) (lf 7969885260326791331908) (lf 120409073868947)) (node (lf 104465887019158) (lf 9371900847131911159852) (lf 104465887019158) (lf 104465887019158)) (node (lf 122609976533143) (lf 1144042956669141064) (lf 122609976533143) (lf 122609976533143)) (node (lf 1720444884563640382) (lf 738667311682322444) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1335435) (lf 3244351) (lf 7453223278585886048278) (lf 1335435)) (node (lf 95119098552453) (lf 7527109337371195686940) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 1026920777310011446) (lf 1613893) (lf 1613893)) (node (lf 1144037465621446862) (lf 8855446081551400173658) (lf 1144037465621446862) (lf 1144037465621446862))) (node (node (lf 112711552868493) (lf 3441009) (lf 7674701306558673305632) (lf 112711552868493)) (node (lf 1400875) (lf 1026906485001322524) (lf 1400875) (lf 1400875)) (node (lf 113813212455107) (lf 918836586618650682) (lf 113813212455107) (lf 113813212455107)) (node (lf 57731273498665) (lf 7010456377123196321800) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5704491029) (lf 1008905281906409524) (lf 8781505956480817807402) (lf 5704491029)) (node (lf 91882494649641645491191848) (lf 954855488033030184) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 132506252353681) (lf 1053967664244621376) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203773452495) (lf 8781559980984648679432) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 88521223397517) (lf 1080983766665396314) (lf 1071967769371410506) (lf 88521223397517)) (node (lf 434217) (lf 837768491032854580) (lf 434217) (lf 434217)) (node (lf 66526963769429) (lf 8634058123372137234508) (lf 66526963769429) (lf 66526963769429)) (node (lf 3482023) (lf 7453367388276404027404) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9463472261) (lf 3424585) (lf 7453367393773962166294) (lf 9463472261)) (node (lf 88859811120682653817520134) (lf 85769960554524) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 954875284410613892) (lf 8633995060882726027318) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6913040483) (lf 1144037459111116896) (lf 6913040483) (lf 6913040483))) (node (node (lf 647215) (lf 3416479) (lf 7969930276531855818784) (lf 647215)) (node (lf 8633913991695816810634) (lf 810740296198815784) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535388921869) (lf 112155286896704) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500509225) (lf 7231862342004387381256) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5838921751) (lf 981886982677020730) (lf 7969849220534656024624) (lf 5838921751)) (node (lf 1466419) (lf 810742495222071340) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 1026932871938015304) (lf 14698569923) (lf 14698569923)) (node (lf 1657386792259289136) (lf 7305577262904345001996) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 6375596059) (lf 6346436651858344083484) (lf 6375596059) (lf 6375596059)) (node (lf 105015911276715) (lf 954862082686779444) (lf 105015911276715) (lf 105015911276715)) (node (lf 6376087627) (lf 8043744303011894837332) (lf 6376087627) (lf 6376087627)) (node (lf 3326223) (lf 7453160227091591118868) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1237127) (lf 3490139) (lf 7305631313796454940698) (lf 1237127)) (node (lf 8486322024707295297670) (lf 8486421093999130017820) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 963883583311200390) (lf 8412724203990356328502) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1603338648727339076) (lf 5682227753418909384712) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 5435957261) (lf 954848892238331932) (lf 792723701350400036) (lf 5435957261)) (node (lf 97318390243469) (lf 837761897721184296) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 1035940071326974016) (lf 6376005711) (lf 6376005711)) (node (lf 130857656139978) (lf 8191120055436793167880) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 2214764553) (lf 131950724382784) (lf 7674728344649111994430) (lf 2214764553)) (node (lf 1387137825643986964) (lf 1026915279751872556) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232775721031) (lf 1053959967663112264) (lf 52232775721031) (lf 52232775721031)) (node (lf 15168323762) (lf 7231817308207136849932) (lf 15168323762) (lf 15168323762))) (node (node (lf 123156108116112) (lf 7527046286976412385308) (lf 123156108116112) (lf 123156108116112)) (node (lf 69823350956063) (lf 8265105214304626065460) (lf 69823350956063) (lf 69823350956063)) (node (lf 745501) (lf 8634085149367948017748) (lf 745501) (lf 745501)) (node (lf 3195173) (lf 7305631310497920057364) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548899) (lf 3260721) (lf 8191327227616722354196) (lf 548899)) (node (lf 55528357437477) (lf 819740898920677404) (lf 55528357437477) (lf 55528357437477)) (node (lf 5033730115) (lf 7822257256844736544822) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195727) (lf 9371972927815693402198) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1269899) (lf 3359083) (lf 7453232291282698944544) (lf 1269899)) (node (lf 57727649128457) (lf 8486484144393913319452) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259970569) (lf 1080966172667019322) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407143526599) (lf 6272568599774962565128) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10134659219) (lf 94567328710700) (lf 909818391173873702) (lf 10134659219)) (node (lf 12819226795) (lf 7822338313941447966760) (lf 12819226795) (lf 12819226795)) (node (lf 62127843418185) (lf 1008926169741606976) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192090831) (lf 7969876220142187741192) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 8043618171440365453450) (lf 1080980467862077524) (lf 8191327254005001420868) (lf 8043618171440365453450)) (node (lf 4362526773) (lf 981879284820557868) (lf 4362526773) (lf 4362526773)) (node (lf 999917878962077846) (lf 8412670172889455689804) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 17114710238) (lf 7305676342096147333132) (lf 17114710238) (lf 17114710238)))) (node (node (node (lf 1597603) (lf 3375425) (lf 7010528442413815775254) (lf 1597603)) (node (lf 125905424130181) (lf 837755300651417628) (lf 125905424130181) (lf 125905424130181)) (node (lf 55530505183301) (lf 100063611715638) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332689952801) (lf 1026940569861783642) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7526974222789667537028) (lf 3391859) (lf 7305793446681575456800) (lf 7526974222789667537028)) (node (lf 58827831877675) (lf 1053928082765594652) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206375243971) (lf 954865383637680186) (lf 129206375243971) (lf 129206375243971)) (node (lf 66527500755017) (lf 7010483398720960593928) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 117108525670547) (lf 1080962875944468532) (lf 8781541985277836836906) (lf 117108525670547)) (node (lf 132503030849709) (lf 981877085797302312) (lf 132503030849709) (lf 132503030849709)) (node (lf 8855446076609906966672) (lf 1053968763756265536) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8855513644349823500462) (lf 972852293282758664) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537361549) (lf 1053967666459263076) (lf 999917871512141912) (lf 10537361549)) (node (lf 8120705065) (lf 918833285130879028) (lf 8120705065) (lf 8120705065)) (node (lf 8120901717) (lf 8412724216084984234060) (lf 8120901717) (lf 8120901717)) (node (lf 3227913) (lf 7969885229540465754124) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000375941) (lf 3244363) (lf 7674755344256643710998) (lf 10000375941)) (node (lf 100616656707747) (lf 963856087936204828) (lf 100616656707747) (lf 100616656707747)) (node (lf 1026937276964839556) (lf 8265096208204882935862) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15772459235) (lf 1053967665184194660) (lf 15772459235) (lf 15772459235))) (node (node (lf 1433745) (lf 3441023) (lf 6494001601647080685604) (lf 1433745)) (node (lf 26941055131685) (lf 8486313014205142695976) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082885) (lf 123151745351744) (lf 114912724082885) (lf 114912724082885)) (node (lf 108807751488355205487591464) (lf 6494001586253917896712) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 117657878806662) (lf 1080966174479351866) (lf 7674728336952530599984) (lf 117657878806662)) (node (lf 12550840499) (lf 810742498980167724) (lf 12550840499) (lf 12550840499)) (node (lf 5704933445) (lf 112158239719496) (lf 5704933445) (lf 5704933445)) (node (lf 132507124760752) (lf 8191020978444014092300) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1318945) (lf 756690504137375772) (lf 1318945) (lf 1318945)) (node (lf 1532085) (lf 1035926877187407924) (lf 1532085) (lf 1532085)) (node (lf 12765570287405265141786) (lf 8634040113371674230868) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293463) (lf 6125012668180596998164) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2751602697) (lf 3342687) (lf 7453223280784909303834) (lf 2751602697)) (node (lf 22542605918217) (lf 9371864809538799108124) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466157489704943750) (lf 8855464076158700388406) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1603338648727093284) (lf 6493884492663606050824) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 3288604689) (lf 1035913685531148316) (lf 7674755351953225105444) (lf 3288604689)) (node (lf 1433647) (lf 963862685005905960) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 1144026463994478656) (lf 7449731147) (lf 7449731147)) (node (lf 1071985919098699946) (lf 7305703361494888349704) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 270345) (lf 112159514787912) (lf 7674737351848366751806) (lf 270345)) (node (lf 12148056213) (lf 1144008871808335916) (lf 12148056213) (lf 12148056213)) (node (lf 52232641372183) (lf 1035947767908483144) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147447) (lf 6125039685380314759180) (lf 8121147447) (lf 8121147447))) (node (node (lf 1335331) (lf 8412490002516081475612) (lf 1335331) (lf 1335331)) (node (lf 96114251522628260181950494) (lf 9371909858729212428340) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 696397) (lf 1026937271326900308) (lf 696397) (lf 696397)) (node (lf 3211559) (lf 7453223277486374420500) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 5903651740395191353366) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 8043600157037493141532) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161584323) (lf 837769594302578742) (lf 14161584323) (lf 14161584323)) (node (lf 140202833862863) (lf 8855491115348650704982) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 42333143932933) (lf 3539307) (lf 7453250305681208459296) (lf 42333143932933)) (node (lf 97318121824393) (lf 9371927859933582409756) (lf 97318121824393) (lf 97318121824393)) (node (lf 57730333745161) (lf 1008908577555415098) (lf 57730333745161) (lf 57730333745161)) (node (lf 130857387704518) (lf 7674521149379438624776) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 10403111059) (lf 94567329103916) (lf 7453277332776530870314) (lf 10403111059)) (node (lf 16040583343) (lf 8486421100596199784488) (lf 16040583343) (lf 16040583343)) (node (lf 101553901350691461298487312) (lf 1080983764853276736) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507192058031) (lf 7969885227341442498568) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 18143888236557) (lf 1080981567642140758) (lf 7969930297422576746566) (lf 18143888236557)) (node (lf 532535) (lf 1080958476622889004) (lf 532535) (lf 532535)) (node (lf 48934106603593) (lf 954875279242330188) (lf 48934106603593) (lf 48934106603593)) (node (lf 140203706269886) (lf 7010555458514021908492) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 7453277321781414592534) (lf 2483101701)) (node (lf 6641602578041397330052) (lf 954848888547180572) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 117111747289283) (lf 1035927976699035702) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025113761) (lf 9371981937213971415130) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 253969) (lf 3252619) (lf 7453376406470775062560) (lf 253969)) (node (lf 90068884478223274941366282) (lf 774711499179786280) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314768067) (lf 1026922977675739194) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129454227529) (lf 7674566185375712411656) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 117110136283269) (lf 100064886784054) (lf 909820590197129258) (lf 117110136283269)) (node (lf 132503030833297) (lf 8486529186987256873000) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107619411) (lf 1080992560946430016) (lf 6107619411) (lf 6107619411)) (node (lf 1974385) (lf 5682263784414951669772) (lf 1974385) (lf 1974385))) (node (node (lf 10537312397) (lf 1053968765970890854) (lf 10537312397) (lf 10537312397)) (node (lf 34638576115755) (lf 1008905279020466228) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901705) (lf 1008918474770874444) (lf 8120901705) (lf 8120901705)) (node (lf 3195149) (lf 909804097522712588) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221666949) (lf 3211601) (lf 972859989864153110) (lf 13221666949)) (node (lf 127005875314855) (lf 1035913683047874588) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217785703672605851654) (lf 954863184614424630) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007363) (lf 1053968764695822438) (lf 15504007363) (lf 15504007363))) (node (node (lf 1433735) (lf 9329115143) (lf 7453250307880231714852) (lf 1433735)) (node (lf 1351106279510458404) (lf 819747495453573160) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114362968260804) (lf 131948912115776) (lf 114362968260804) (lf 114362968260804)) (node (lf 58830516477995) (lf 8191102041038283653128) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1543675913) (lf 119855827861568) (lf 8781541988576371720240) (lf 1543675913)) (node (lf 12282388643) (lf 9371765739143089799212) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530389) (lf 1026937269984591944) (lf 119311307530389) (lf 119311307530389)) (node (lf 974931) (lf 5903633720499123699724) (lf 974931) (lf 974931))) (node (node (lf 53328528777233) (lf 8264898035527627112476) (lf 53328528777233) (lf 53328528777233)) (node (lf 1482909) (lf 8043699249423435006004) (lf 1482909) (lf 1482909)) (node (lf 122060489244874) (lf 8265123246295321624660) (lf 122060489244874) (lf 122060489244874)) (node (lf 3244315) (lf 7305604288900155785236) (lf 3244315) (lf 3244315)))) (node (node (node (lf 92918464454789) (lf 3424613) (lf 7010555466210603302938) (lf 92918464454789)) (node (lf 57727649128487) (lf 8412670146501176623132) (lf 57727649128487) (lf 57727649128487)) (node (lf 40136939708425) (lf 1035927977907241014) (lf 40136939708425) (lf 40136939708425)) (node (lf 125909249589412) (lf 7674476113383164837896) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 10805715085) (lf 774711504212951080) (lf 7010528451209908797478) (lf 10805715085)) (node (lf 7449485359) (lf 1035920280117575720) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 1026937269984591936) (lf 14027448523) (lf 14027448523)) (node (lf 62129856929871) (lf 792708308187611144) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1269787) (lf 125353654517832) (lf 909831585313407038) (lf 1269787)) (node (lf 4228309015) (lf 94566053642284) (lf 4228309015) (lf 4228309015)) (node (lf 119311441748167) (lf 1035953265466703944) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798679) (lf 7231844329804901122060) (lf 7986798679) (lf 7986798679))) (node (node (lf 11208532131) (lf 810733699665920028) (lf 11208532131) (lf 11208532131)) (node (lf 105015844192430) (lf 8412724202890844700724) (lf 105015844192430) (lf 105015844192430)) (node (lf 1826911) (lf 9371981933915436531796) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 792714905257377812) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155653) (lf 3309867) (lf 7969885233938512265236) (lf 155653)) (node (lf 12013854883) (lf 8412526031313100505116) (lf 12013854883) (lf 12013854883)) (node (lf 4362592305) (lf 1026919679140855860) (lf 4362592305) (lf 4362592305)) (node (lf 69825364451415) (lf 8486484176279750525014) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 92368641532038) (lf 3408231) (lf 8781505947684724785178) (lf 92368641532038)) (node (lf 26940786647049) (lf 9371900838335818137628) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933166964745) (lf 1144014369366933558) (lf 48933166964745) (lf 48933166964745)) (node (lf 61029942616103) (lf 7010429355525432049672) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14026940553) (lf 1053934681110429736) (lf 792724800862027814) (lf 14026940553)) (node (lf 7449468967) (lf 918826688061177896) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 1144030862041055296) (lf 14966972619) (lf 14966972619)) (node (lf 110621361578709332567834670) (lf 7674701293364533772296) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 85232590957989897410068490) (lf 954875280517398604) (lf 8781623061066245931070) (lf 85232590957989897410068490)) (node (lf 100617327796375) (lf 8265096202707324796972) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976631495) (lf 1080990361923141704) (lf 122609976631495) (lf 122609976631495)) (node (lf 2089087) (lf 7010501415318493364236) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335431) (lf 3473723) (lf 7969714098252183502870) (lf 1335431)) (node (lf 125905692565667) (lf 819740902141902876) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161633475) (lf 963870381587300406) (lf 14161633475) (lf 14161633475)) (node (lf 1008928926708973774) (lf 8412724223781565628506) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 81000834017453136398098442) (lf 3342703) (lf 7231979448788838760480) (lf 81000834017453136398098442)) (node (lf 92919873962120) (lf 1008892086491807772) (lf 92919873962120) (lf 92919873962120)) (node (lf 99740291179273090748661770) (lf 102262635036730) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129454243941) (lf 6051225685288554807304) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7748434236364146507923) (lf 918833289358835764) (lf 7305766430581369323562) (lf 7748434236364146507923)) (node (lf 62125695672337) (lf 8265096200508301541416) (lf 62125695672337) (lf 62125695672337)) (node (lf 132506252353741) (lf 123153356161088) (lf 132506252353741) (lf 132506252353741)) (node (lf 131407411994799) (lf 7969903241739952013320) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1946329101) (lf 1035947770123173978) (lf 1071965570348154950) (lf 1946329101)) (node (lf 4362510377) (lf 8264961099116549947444) (lf 4362510377) (lf 4362510377)) (node (lf 5973401673) (lf 8265123241897275113548) (lf 5973401673) (lf 5973401673)) (node (lf 3293443) (lf 7231979437793722482700) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3260743) (lf 7969849206241004863510) (lf 2483200005)) (node (lf 56628540153895) (lf 1035913683047809052) (lf 56628540153895) (lf 56628540153895)) (node (lf 125907840311429) (lf 8043699250522946633782) (lf 125907840311429) (lf 125907840311429)) (node (lf 1013431976446263456) (lf 1035951067651424352) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 385031) (lf 3473785) (lf 8191264183819008819232) (lf 385031)) (node (lf 129205167022243) (lf 8633850937998068514856) (lf 129205167022243) (lf 129205167022243)) (node (lf 8634058124478159274122) (lf 9371999934020294885434) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66528037642313) (lf 6272631650169745866760) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 954862087519248516) (lf 102263910039610) (lf 7231979457584931782704) (lf 954862087519248516)) (node (lf 1080961229026328720) (lf 1053934679835361320) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14698602707) (lf 954875276826345544) (lf 14698602707) (lf 14698602707)) (node (lf 1657386792662138960) (lf 6493920523659648335884) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 6375612447) (lf 128652189565034) (lf 6375612447) (lf 6375612447)) (node (lf 1414162721943142426) (lf 98964100087860) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15034163414) (lf 1053954471044661324) (lf 15034163414) (lf 15034163414)) (node (lf 3244303) (lf 5903633724897170210836) (lf 3244303) (lf 3244303)))) (node (node (node (lf 319495) (lf 3359063) (lf 6493974574551758274586) (lf 319495)) (node (lf 8486285992611741450374) (lf 8043699236229295472668) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127007486173379) (lf 963870383869182006) (lf 127007486173379) (lf 127007486173379)) (node (lf 1876069) (lf 1144046255204139120) (lf 1876069) (lf 1876069))) (node (node (lf 1140957193) (lf 85771235622940) (lf 7231916400593078714404) (lf 1140957193)) (node (lf 95119232770189) (lf 819747499211669544) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 981896874993221696) (lf 1695823) (lf 1695823)) (node (lf 131407411962027) (lf 7231889363602151653384) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 188425) (lf 128652189450304) (lf 972874283515314224) (lf 188425)) (node (lf 1482805) (lf 918828887084367916) (lf 1482805) (lf 1482805)) (node (lf 117112082825364) (lf 1008923970718318664) (lf 117112082825364) (lf 117112082825364)) (node (lf 1859795) (lf 6125012663782550487052) (lf 1859795) (lf 1859795))) (node (node (lf 87046201075363972919820304) (lf 756690507358601244) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356244511) (lf 954862085102796852) (lf 35738356244511) (lf 35738356244511)) (node (lf 794715) (lf 9371927890719907987540) (lf 794715) (lf 794715)) (node (lf 3178785) (lf 6493974571253223391252) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 286731) (lf 3178801) (lf 8191264177221939052564) (lf 286731)) (node (lf 8338730055520019054755) (lf 9371756723147742019612) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1441187619047604256) (lf 1080962874669400116) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 105785658228184424395685918) (lf 8486511197877514797142) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 352267) (lf 3228009) (lf 7453223284083444187168) (lf 352267)) (node (lf 57727112224777) (lf 963856090218020892) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120437257) (lf 1026922976333267002) (lf 44535120437257) (lf 44535120437257)) (node (lf 108203214782563847118798886) (lf 666607518621007880) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1204243) (lf 810742500255236140) (lf 7453376409769309945894) (lf 1204243)) (node (lf 12819243183) (lf 1053934678895558696) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 1080981565829988416) (lf 16040845519) (lf 16040845519)) (node (lf 110621361574202983892762670) (lf 7305793433487435923464) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 837755303000948874) (lf 112159515148364) (lf 891820485338775620) (lf 837755303000948874)) (node (lf 100617260679318) (lf 8855401020266358947884) (lf 100617260679318) (lf 100617260679318)) (node (lf 999917878962176198) (lf 131949449314376) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1720444884563509310) (lf 7453232280287582666764) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1597579) (lf 3277119) (lf 738672809240461334) (lf 1597579)) (node (lf 125905692598437) (lf 7822257242551085383708) (lf 125905692598437) (lf 125905692598437)) (node (lf 55530236715075) (lf 1035927976698970166) (lf 55530236715075) (lf 55530236715075)) (node (lf 1144036915530088654) (lf 1008926171352268890) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 112710479093893) (lf 3457393) (lf 7969849211738563002400) (lf 112710479093893)) (node (lf 32438747504683) (lf 8634112140179386712092) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410416455883) (lf 9371864826031473524794) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642343) (lf 7305604282303086018568) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5704687637) (lf 1026919680415924276) (lf 7453367404769078444074) (lf 5704687637)) (node (lf 91882494582086001678942224) (lf 8486466136592473571368) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1080987069898670284) (lf 1080989262411497536) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 140203773452463) (lf 7969930263337716285448) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10805813403) (lf 119856096542810) (lf 8191327260602071187536) (lf 10805813403)) (node (lf 8120606761) (lf 837768491569725492) (lf 8120606761) (lf 8120606761)) (node (lf 6510288981) (lf 8855419052257054507084) (lf 6510288981) (lf 6510288981)) (node (lf 3383707) (lf 7969876222341210996748) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000343173) (lf 3490121) (lf 7674728322658879438870) (lf 10000343173)) (node (lf 88859811120685952419553286) (lf 1144000075715313692) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1026932878448541828) (lf 9371864823832450269238) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7181475939) (lf 8855473108646722584676) (lf 7181475939) (lf 7181475939))) (node (node (lf 81605370723245044590002182) (lf 3359103) (lf 8191327234213792120864) (lf 81605370723245044590002182)) (node (lf 8633913990596238000266) (lf 810740296735686696) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5167996997) (lf 116553870278720) (lf 5167996997) (lf 5167996997)) (node (lf 108807751488355205487820872) (lf 7453223270889304653832) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 84023517546408279781031942) (lf 1008908580441292858) (lf 8781505959779352690736) (lf 84023517546408279781031942)) (node (lf 3959857203) (lf 810742495758942252) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 1035940071326974024) (lf 14698569875) (lf 14698569875)) (node (lf 132507191877809) (lf 7453151215494289850380) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 4228112407) (lf 6641584557038233780252) (lf 4228112407) (lf 4228112407)) (node (lf 105015911276699) (lf 981883680853655604) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376087579) (lf 8265105231896812109908) (lf 6376087579) (lf 6376087579)) (node (lf 3227925) (lf 7674521155976508391444) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1368199) (lf 3178845) (lf 7453205266386399789082) (lf 1368199)) (node (lf 1384489) (lf 8633995046589074866204) (lf 1384489) (lf 1384489)) (node (lf 1035941177349128326) (lf 8486511180285328752694) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1603338648727339044) (lf 5903588682303826657288) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 2214731785) (lf 981870490002604060) (lf 8781442902787499622436) (lf 2214731785)) (node (lf 11879686285) (lf 92363809095720) (lf 11879686285) (lf 11879686285)) (node (lf 7449747535) (lf 1053954470104891456) (lf 7449747535) (lf 7449747535)) (node (lf 130857656139946) (lf 8781415865796572561416) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 270357) (lf 9060679744) (lf 7969876249829001691198) (lf 270357)) (node (lf 12148170917) (lf 1035922479140831276) (lf 12148170917) (lf 12148170917)) (node (lf 48934106488855) (lf 117655797940296) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523817079) (lf 7305604284502109274124) (lf 8523817079) (lf 8523817079))) (node (node (lf 15033704604) (lf 7822194192156302082076) (lf 15033704604) (lf 15033704604)) (node (lf 69823216705591) (lf 8486466143189543338036) (lf 69823216705591) (lf 69823216705591)) (node (lf 794709) (lf 8855446078252865290324) (lf 794709) (lf 794709)) (node (lf 3227941) (lf 7453205263087864905748) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309873) (lf 972858890352525332) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 7527091322972686172188) (lf 55528894308389) (lf 55528894308389)) (node (lf 5033746499) (lf 8412553067204515938358) (lf 5033746499) (lf 5033746499)) (node (lf 140202833862875) (lf 8855473100950141190230) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 1400971) (lf 3391851) (lf 7969741125347505913888) (lf 1400971)) (node (lf 7046766601) (lf 8634058096983858167836) (lf 7046766601) (lf 7046766601)) (node (lf 57730333810761) (lf 102262634971194) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407143526567) (lf 7010438362724686807048) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10403094675) (lf 1035922481624170540) (lf 8781559997477323096102) (lf 10403094675)) (node (lf 16040452267) (lf 8043699242826365239336) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192781) (lf 1026940568519524416) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090799) (lf 882780300735184904) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 981886983751221386) (lf 1080980468130512980) (lf 972885278631592004) (lf 981886983751221386)) (node (lf 450613) (lf 1008900882584829996) (lf 450613) (lf 450613)) (node (lf 999917328870719638) (lf 8486457149184428113996) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17114710206) (lf 7453250294686092181516) (lf 17114710206) (lf 17114710206)))) (node (node (node (lf 7158066364012550996100) (lf 3473729) (lf 7453250300183650320406) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 9371783744745506291740) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042054213) (lf 1144014369366474806) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332287299617) (lf 8634112174264247173210) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 7527046280383705464964) (lf 3424627) (lf 7674728328156437577760) (lf 7527046280383705464964)) (node (lf 58827831894059) (lf 1080949680529866780) (lf 58827831894059) (lf 58827831894059)) (node (lf 129207314784459) (lf 9371900854828492554298) (lf 129207314784459) (lf 129207314784459)) (node (lf 66527500754985) (lf 7231844327605877866504) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 117110136283283) (lf 98965107179572) (lf 7674755355251759988778) (lf 117110136283283)) (node (lf 132503030849705) (lf 8486511172588747358248) (lf 132503030849705) (lf 132503030849705)) (node (lf 1080987069898670224) (lf 1080990361923141696) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9372026984762365821102) (lf 8781623031379431981064) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 88521223348365) (lf 1080989264223535204) (lf 88521223348365) (lf 88521223348365)) (node (lf 991297) (lf 954862082686713908) (lf 991297) (lf 991297)) (node (lf 66526963769417) (lf 8486511192379956658252) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293449) (lf 7674755338759085572108) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074117765) (lf 3260747) (lf 7969903249436533407766) (lf 11074117765)) (node (lf 127004935774371) (lf 981870486714122268) (lf 127004935774371) (lf 127004935774371)) (node (lf 1630279) (lf 8412670160794827784246) (lf 1630279) (lf 1630279)) (node (lf 15369789635) (lf 9371999957110039068772) (lf 15369789635) (lf 15369789635))) (node (node (lf 1695889) (lf 3473791) (lf 7453232293481722200100) (lf 1695889)) (node (lf 26941055131661) (lf 8855247895680004816936) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 125351037042752) (lf 114912724082829) (lf 114912724082829)) (node (lf 108807751488355205353373736) (lf 7010510420318724866056) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 963870385950048390) (lf 102263910498362) (lf 882802290967740464) (lf 963870385950048390)) (node (lf 12148170915) (lf 6863008545114027376684) (lf 12148170915) (lf 12148170915)) (node (lf 5704818709) (lf 963886874261880904) (lf 5704818709) (lf 5704818709)) (node (lf 132507124760752) (lf 666609717644263436) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 2214830097) (lf 7527028272577902870556) (lf 2214830097) (lf 2214830097)) (node (lf 1532077) (lf 1080962874132201524) (lf 1532077) (lf 1532077)) (node (lf 122610245066955) (lf 8855401042256591503444) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326231) (lf 6272586620770541846548) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4899086345) (lf 3514795) (lf 7453232287984164061210) (lf 4899086345)) (node (lf 57727112241189) (lf 7896161312436369653788) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453701) (lf 1026920778652483638) (lf 44535120453701) (lf 44535120453701)) (node (lf 125909316706469) (lf 7010393326728413020168) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 5436088337) (lf 1053928084040663068) (lf 909817291662245924) (lf 5436088337)) (node (lf 3288719403) (lf 981877083783823400) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 963886874261880896) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 7453277314084833198088) (lf 1957999) (lf 1957999))) (node (node (lf 5972959241) (lf 117657073008712) (lf 7969885257028256448574) (lf 5972959241)) (node (lf 99517749035156) (lf 954857684640268332) (lf 99517749035156) (lf 99517749035156)) (node (lf 103367511432038939215151174) (lf 119854821228616) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800679) (lf 6272613637970259607564) (lf 8523800679) (lf 8523800679))) (node (node (lf 2617548835) (lf 774704905868115996) (lf 2617548835) (lf 2617548835)) (node (lf 105015911309487) (lf 8265123228703135580212) (lf 105015911309487) (lf 105015911309487)) (node (lf 696349) (lf 8634112170965712289876) (lf 696349) (lf 696349)) (node (lf 3227943) (lf 7453232284685629177876) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 693636812966674454) (lf 1335429)) (node (lf 88255274414891845003001860) (lf 8264961085922410414108) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15235326147) (lf 9371783759039157452854) (lf 15235326147) (lf 15235326147)) (node (lf 122610245099727) (lf 1053959968602800214) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 42334217805837) (lf 3162479) (lf 7453277327278972731424) (lf 42334217805837)) (node (lf 97318121808009) (lf 8412724189696705167388) (lf 97318121808009) (lf 97318121808009)) (node (lf 99135754527527676485877828) (lf 1026922976333332538) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 130857387704486) (lf 7969669054559328321544) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 12013723795) (lf 819754097288069172) (lf 7969786166841337839658) (lf 12013723795)) (node (lf 1450033) (lf 8633995053186144632872) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298454544) (lf 119854821228608) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 140203907735759) (lf 8191246156226359771144) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 15944730714125) (lf 117657073287254) (lf 936857581124190278) (lf 15944730714125)) (node (lf 8120705079) (lf 1144008871808794668) (lf 8120705079) (lf 8120705079)) (node (lf 66526426882133) (lf 9371900864724097204300) (lf 66526426882133) (lf 66526426882133)) (node (lf 3187075) (lf 7453277316283856453644) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 792716004769005590) (lf 4630585349)) (node (lf 8412490009117514285188) (lf 963856087936139292) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125907840311491) (lf 1080963973643829302) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709622460577) (lf 1080983765390327898) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 385041) (lf 3375481) (lf 7674737335355692335136) (lf 385041)) (node (lf 90068884532267569981440010) (lf 7822194198753371848744) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8043708269824413548682) (lf 9371972912422530613306) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129454227497) (lf 7969714090555602108424) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 810733704834072708) (lf 100064618414134) (lf 936842187961401386) (lf 810733704834072708)) (node (lf 132503030800529) (lf 8855464068462118993960) (lf 132503030800529) (lf 132503030800529)) (node (lf 14430150867) (lf 128650914381888) (lf 14430150867) (lf 14430150867)) (node (lf 62129856913489) (lf 5903624713299868942348) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 720662262378037388) (lf 126451891093515) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 34638576050203) (lf 1026919677798383668) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709622509781) (lf 9371954907919625748556) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244301) (lf 936825695286984716) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221798021) (lf 3244369) (lf 8781623039076013375510) (lf 13221798021)) (node (lf 100617059360931) (lf 1053928081825792028) (lf 100617059360931) (lf 100617059360931)) (node (lf 98531217821732469624815622) (lf 9371900852629469298742) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15504007331) (lf 1080990362460094566) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695879) (lf 756690508633669660) (lf 7969759141945038684196) (lf 1695879)) (node (lf 1351106279510458380) (lf 819747495990444072) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 936861435992506508) (lf 8053653568) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1630363545429098570) (lf 747672311913824264) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 188437) (lf 119856096297024) (lf 7674755358550294872112) (lf 188437)) (node (lf 12282388627) (lf 837764092986343468) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 1035944469373550664) (lf 117112149942421) (lf 117112149942421)) (node (lf 974899) (lf 7231799293808627335180) (lf 974899) (lf 974899))) (node (node (lf 53330676293661) (lf 8412471988117571960860) (lf 53330676293661) (lf 53330676293661)) (node (lf 1417373) (lf 8265060178308352278580) (lf 1417373) (lf 1417373)) (node (lf 122060489244826) (lf 8412697198885266473044) (lf 122060489244826) (lf 122060489244826)) (node (lf 3277083) (lf 7453178241490100633620) (lf 3277083) (lf 3277083)))) (node (node (node (lf 756683911430455428) (lf 3457381) (lf 7453277323980437848090) (lf 756683911430455428)) (node (lf 2751782921) (lf 8486457122796149047324) (lf 2751782921) (lf 2751782921)) (node (lf 48933703852103) (lf 9371981917422762115126) (lf 48933703852103) (lf 48933703852103)) (node (lf 125909249589412) (lf 8190984947447971807240) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 11879456909) (lf 810740301231980584) (lf 7453250308979743342630) (lf 11879456909)) (node (lf 3154468903) (lf 1053934678895493160) (lf 3154468903) (lf 3154468903)) (node (lf 14027448519) (lf 1035944469373550656) (lf 14027448519) (lf 14027448519)) (node (lf 69826572574823) (lf 8781442887394336833544) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 50031738724379) (lf 126452897726536) (lf 7969930293024530235454) (lf 50031738724379)) (node (lf 3691307031) (lf 8043699245025388494892) (lf 3691307031) (lf 3691307031)) (node (lf 119311441748119) (lf 1080989262411497544) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798647) (lf 7305631306099873546252) (lf 7986798647) (lf 7986798647))) (node (node (lf 11476967587) (lf 7527082315773431414812) (lf 11476967587) (lf 11476967587)) (node (lf 139650796044470) (lf 8486511179185817124916) (lf 139650796044470) (lf 139650796044470)) (node (lf 53332690034775) (lf 1053958869091172436) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162411) (lf 7231979442191768993812) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 286725) (lf 3375405) (lf 891794097059708948) (lf 286725)) (node (lf 15235080355) (lf 8486313007608072929308) (lf 15235080355) (lf 15235080355)) (node (lf 4362592289) (lf 8855473082258443518004) (lf 4362592289) (lf 4362592289)) (node (lf 69825364418639) (lf 8855419057754612645974) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 1138699) (lf 3424615) (lf 891797395594592282) (lf 1138699)) (node (lf 57727649128485) (lf 8043744272225569259548) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259986953) (lf 102259413745722) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273252903) (lf 7453151213295266594824) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11879587985) (lf 1080956277062172679) (lf 8781442903887011250214) (lf 11879587985)) (node (lf 7449600047) (lf 954855485617012776) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 981902372551442496) (lf 16040714443) (lf 16040714443)) (node (lf 110620845065368920025317422) (lf 7969849198544423469064) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 120407060603027) (lf 981896878281670732) (lf 1071961172301643838) (lf 120407060603027)) (node (lf 105015642742935) (lf 8634031084182186917932) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976631447) (lf 126451891093576) (lf 122609976631447) (lf 122609976631447)) (node (lf 69826438225983) (lf 7453223273088327909388) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1597575) (lf 3506491) (lf 8191075027137100775446) (lf 1597575)) (node (lf 125906229436579) (lf 9371765730346996776988) (lf 125906229436579) (lf 125906229436579)) (node (lf 15235375299) (lf 981884780365217846) (lf 15235375299) (lf 15235375299)) (node (lf 1144037465621479638) (lf 8486511200076538052698) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 112709673787525) (lf 3375473) (lf 7305766425083811184672) (lf 112709673787525)) (node (lf 96768366002312) (lf 9371954881531346681884) (lf 96768366002312) (lf 96768366002312)) (node (lf 99740291233317385855918090) (lf 1144016568389795898) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 66527500755045) (lf 6125012661583527231496) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1220629) (lf 981883684142137396) (lf 7453340383171314171946) (lf 1220629)) (node (lf 62126769446953) (lf 8486457129393218813992) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709085556881) (lf 1144037459110920256) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203773485263) (lf 8191264170624869285896) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10477894764999764770828) (lf 1035947770391609434) (lf 7969930299621600002122) (lf 10477894764999764770828)) (node (lf 532533) (lf 8855256909476329340980) (lf 532533) (lf 532533)) (node (lf 8120901719) (lf 8412697194487219961932) (lf 8120901719) (lf 8120901719)) (node (lf 3318163) (lf 7453340366678639755276) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3293511) (lf 855766399552307222) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 1053928081825726492) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125908377182341) (lf 8265060179407863906358) (lf 125908377182341) (lf 125908377182341)) (node (lf 123709555343520) (lf 1053965466160939104) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 385055) (lf 3187075) (lf 909815092638990368) (lf 385055)) (node (lf 6862972516324592599178) (lf 774711502937882664) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1679437) (lf 1080966173204283450) (lf 1679437) (lf 1679437)) (node (lf 66528037642281) (lf 6493992579054663139336) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1237015) (lf 102263910105146) (lf 7305766433879904206896) (lf 1237015)) (node (lf 1080961229026295952) (lf 1080956277599633448) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14430134467) (lf 981896874993221704) (lf 14430134467) (lf 14430134467)) (node (lf 1657386792662138928) (lf 7010429357724455305228) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 2080595991) (lf 131950724448368) (lf 2080595991) (lf 2080595991)) (node (lf 12819325099) (lf 1144013269854847028) (lf 12819325099) (lf 12819325099)) (node (lf 15034163412) (lf 1080976068808933452) (lf 15034163412) (lf 15034163412)) (node (lf 3260687) (lf 7010438369321756573716) (lf 3260687) (lf 3260687)))) (node (node (node (lf 581639) (lf 3408215) (lf 7010483408616565243930) (lf 581639)) (node (lf 8486322021408760414342) (lf 8265060165114212745244) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127008023044291) (lf 9371909859828724056118) (lf 127008023044291) (lf 127008023044291)) (node (lf 55531981545509) (lf 5460866824533992112136) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 2214731789) (lf 85771235688476) (lf 7453277329477995986980) (lf 2214731789)) (node (lf 11611234445) (lf 837761893963087912) (lf 11611234445) (lf 11611234445)) (node (lf 5436465227) (lf 1008918473160097856) (lf 5436465227) (lf 5436465227)) (node (lf 131407411765419) (lf 7305676339897124077576) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5972877321) (lf 131948912050183) (lf 1071953475720249392) (lf 5972877321)) (node (lf 3557187621) (lf 954857684640202796) (lf 3557187621) (lf 3557187621)) (node (lf 118761551593620) (lf 1026938369496236104) (lf 118761551593620) (lf 118761551593620)) (node (lf 1859763) (lf 6272586616372495335436) (lf 1859763) (lf 1859763))) (node (node (lf 123705863938193) (lf 6641602571436743295004) (lf 123705863938193) (lf 123705863938193)) (node (lf 69823350956091) (lf 9371900851529957670964) (lf 69823350956091) (lf 69823350956091)) (node (lf 745557) (lf 8412724220483030745172) (lf 745557) (lf 745557)) (node (lf 3277089) (lf 7010483405318030360596) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548875) (lf 3211569) (lf 909808495569223700) (lf 548875)) (node (lf 1351717) (lf 6863008536317934354460) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 1144013269855305780) (lf 1597507) (lf 1597507)) (node (lf 105785658223678075989245982) (lf 1008923972329013334) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 614411) (lf 3309929) (lf 738678306798600224) (lf 614411)) (node (lf 3288670217) (lf 8265123215508996046876) (lf 3288670217) (lf 3288670217)) (node (lf 57730333745221) (lf 1035930175722225722) (lf 57730333745221) (lf 57730333745221)) (node (lf 108203214755541699262988326) (lf 5682272789415183171592) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1812111379) (lf 94562295316487) (lf 7674755353052736733222) (lf 1812111379)) (node (lf 16040468655) (lf 1080956277062434856) (lf 16040468655) (lf 16040468655)) (node (lf 1712209) (lf 117655797940288) (lf 1712209) (lf 1712209)) (node (lf 132507192090855) (lf 7453367386077380771848) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 981870491076804746) (lf 981901276328181844) (lf 7969930296323065118788) (lf 981870491076804746)) (node (lf 104465886920854) (lf 963864886311043116) (lf 104465886920854) (lf 104465886920854)) (node (lf 999917878962176150) (lf 8043735291414593568844) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1720444884026638398) (lf 7010528436916257636364) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 1335443) (lf 3309887) (lf 7453232285785140805654) (lf 1335443)) (node (lf 99517145063557) (lf 8043618171436002656284) (lf 99517145063557) (lf 99517145063557)) (node (lf 55531042021443) (lf 1053942375476887606) (lf 55531042021443) (lf 55531042021443)) (node (lf 1843297) (lf 9371954915616207143002) (lf 1843297) (lf 1843297))) (node (node (lf 112711552966797) (lf 3482023) (lf 855771897110446112) (lf 112711552966797)) (node (lf 58827026571307) (lf 1035913684256079900) (lf 58827026571307) (lf 58827026571307)) (node (lf 129206509478091) (lf 7896161328929044070458) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129454243913) (lf 7453178234893030866952) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 46732801187861) (lf 1035926879670681652) (lf 7453376411968333201450) (lf 46732801187861)) (node (lf 91882494649641645491159056) (lf 963862687287787560) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1008921229322190992) (lf 125352379449408) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9372026984762366017742) (lf 936823496263729160) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 86322065875085) (lf 1144034160575987719) (lf 972891875701358672) (lf 86322065875085)) (node (lf 991285) (lf 837768494790950964) (lf 991285) (lf 991285)) (node (lf 66526426865737) (lf 981896877006602316) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178761) (lf 8781532961585907662860) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074084997) (lf 3162443) (lf 882787997316579350) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 918820090991411228) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026937276495052932) (lf 7896161326730020814902) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7181492323) (lf 1035953266674679908) (lf 7181492323) (lf 7181492323))) (node (node (lf 1187979) (lf 3383707) (lf 972865487422292000) (lf 1187979)) (node (lf 8633913991695749628042) (lf 7896017203845363302440) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 42336231399437) (lf 117653516124224) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807456308923179341512744) (lf 738665112659066888) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 118209782145171) (lf 1026922978950807610) (lf 7305793455477668479024) (lf 118209782145171)) (node (lf 3959873587) (lf 8043591158634331406380) (lf 3959873587) (lf 3959873587)) (node (lf 8043744303020015894674) (lf 1053954470104891464) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175186128) (lf 7674512144379207122956) (lf 16175186128) (lf 16175186128))) (node (node (lf 6375596055) (lf 6715371533333206204444) (lf 6375596055) (lf 6375596055)) (node (lf 105015911211163) (lf 1008905279020531764) (lf 105015911211163) (lf 105015911211163)) (node (lf 6107521051) (lf 8412679184486756958292) (lf 6107521051) (lf 6107521051)) (node (lf 3227927) (lf 7969669061156398088212) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1630343) (lf 3277151) (lf 7969714100451206758426) (lf 1630343)) (node (lf 26940786663461) (lf 8855355975473992138780) (lf 26940786663461) (lf 26940786663461)) (node (lf 1035945575395639430) (lf 8634085132875273601078) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13134550210374361710628) (lf 6051162634893771505672) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 3288473609) (lf 1008892087766876188) (lf 7231979450987862016036) (lf 3288473609)) (node (lf 11611185293) (lf 918826688061112360) (lf 11611185293) (lf 11611185293)) (node (lf 5302214727) (lf 1080976068271767616) (lf 5302214727) (lf 5302214727)) (node (lf 130857655943338) (lf 7010555456314998652936) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 172041) (lf 9329115200) (lf 882809987549134910) (lf 172041)) (node (lf 12148170901) (lf 1080958476085624876) (lf 12148170901) (lf 12148170901)) (node (lf 52232641470535) (lf 1144031961552699464) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121147495) (lf 7453178237092054122508) (lf 8121147495) (lf 8121147495))) (node (node (lf 123156108116112) (lf 8043555121041219354652) (lf 123156108116112) (lf 123156108116112)) (node (lf 96111964126363120197550110) (lf 8855401024664405458996) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 794701) (lf 1008922872817385556) (lf 794701) (lf 794701)) (node (lf 3309861) (lf 7969714097152671875092) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1106053) (lf 3326257) (lf 8781623037976501747732) (lf 1106053)) (node (lf 55528894341157) (lf 7822239228152575868956) (lf 55528894341157) (lf 55528894341157)) (node (lf 13356277955) (lf 8486340043499488362550) (lf 13356277955) (lf 13356277955)) (node (lf 123710025162959) (lf 1035945570093285462) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1663115) (lf 3441003) (lf 6494019613846566944800) (lf 1663115)) (node (lf 97318121824421) (lf 8855419025868775440412) (lf 97318121824421) (lf 97318121824421)) (node (lf 48933703852041) (lf 918836583665827898) (lf 48933703852041) (lf 48933703852041)) (node (lf 127008828350631) (lf 7231799291609604079624) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 12013707411) (lf 1053936880133685292) (lf 972868785957175334) (lf 12013707411)) (node (lf 12819226791) (lf 8265060171711282511912) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192777) (lf 1035947767908483136) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735783) (lf 7453376393276635529224) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1286173) (lf 116557561659476) (lf 909835983359918150) (lf 1286173)) (node (lf 8120623157) (lf 1026915281094344748) (lf 8120623157) (lf 8120623157)) (node (lf 1777753) (lf 8634031101774372962380) (lf 1777753) (lf 1777753)) (node (lf 17114579134) (lf 7969759128750899150860) (lf 17114579134) (lf 17114579134)))) (node (node (node (lf 1089541) (lf 3522881) (lf 765694407004733462) (lf 1089541)) (node (lf 125905692565637) (lf 85766739329052) (lf 125905692565637) (lf 125905692565637)) (node (lf 55531042086981) (lf 1008906378532159542) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025179345) (lf 8855473103149164445786) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 7527046286980976582794) (lf 3473779) (lf 7969876233336327274528) (lf 7527046286980976582794)) (node (lf 58827831861283) (lf 1144000075715772444) (lf 58827831861283) (lf 58827831861283)) (node (lf 129206509461699) (lf 8855401027962940342330) (lf 129206509461699) (lf 129206509461699)) (node (lf 57731273269289) (lf 7305631303900850290696) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 117108525670533) (lf 98965375615028) (lf 7969903260431649685546) (lf 117108525670533)) (node (lf 97318390276241) (lf 8855446054063609479208) (lf 97318390276241) (lf 97318390276241)) (node (lf 1080987069898653840) (lf 126451891093568) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 9372026984762097385646) (lf 1071931485487693832) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10805813397) (lf 125353654681700) (lf 10805813397) (lf 10805813397)) (node (lf 991273) (lf 963869282075672628) (lf 991273) (lf 991273)) (node (lf 6510288969) (lf 8634085144969901506636) (lf 6510288969) (lf 6510288969)) (node (lf 3326217) (lf 7969903243938975268876) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221601413) (lf 3342667) (lf 909809595080851478) (lf 13221601413)) (node (lf 100617059377319) (lf 1008892084880998428) (lf 100617059377319) (lf 100617059377319)) (node (lf 56630687899719) (lf 8634031089679745056822) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369789603) (lf 1080989262948466788) (lf 15369789603) (lf 15369789603))) (node (node (lf 1433739) (lf 3506559) (lf 747687705076613156) (lf 1433739)) (node (lf 24741897609229) (lf 810740299956912168) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 126450682888256) (lf 112713566560397) (lf 112713566560397)) (node (lf 1925227) (lf 7453232278088559411208) (lf 1925227) (lf 1925227))) (node (node (lf 117659959222406) (lf 1144016569262653498) (lf 7453376415266868084784) (lf 117659959222406)) (node (lf 12148170899) (lf 819749694476828716) (lf 12148170899) (lf 12148170899)) (node (lf 12544182333624451366932) (lf 981901273039798344) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16174940336) (lf 8781316788803793485836) (lf 16174940336) (lf 16174940336))) (node (node (lf 4362346525) (lf 7822176177757792567324) (lf 4362346525) (lf 4362346525)) (node (lf 1532061) (lf 98964100153396) (lf 1532061) (lf 1532061)) (node (lf 122610245066907) (lf 963886876543598676) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162395) (lf 7010456383720266088468) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4899282953) (lf 3375461) (lf 6494019610548032061466) (lf 4899282953)) (node (lf 3288670247) (lf 8043735265026314502172) (lf 3288670247) (lf 3288670247)) (node (lf 48933166964805) (lf 9371972910223507357750) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369781444) (lf 7231754255613330292744) (lf 15369781444) (lf 15369781444))) (node (node (lf 5436219409) (lf 1080949681804935196) (lf 972867686445547556) (lf 5436219409)) (node (lf 3288719399) (lf 1008898681950699560) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 981901273039798336) (lf 7449731143) (lf 7449731143)) (node (lf 62129856929895) (lf 7674638242969750470664) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 729121) (lf 119856096297032) (lf 891817186803892286) (lf 729121)) (node (lf 1499191) (lf 963864884029227052) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 1144034160575987784) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800663) (lf 6493974566855176880140) (lf 8523800663) (lf 8523800663))) (node (node (lf 2885984291) (lf 6715425576528734748700) (lf 2885984291) (lf 2885984291)) (node (lf 140200551866551) (lf 981883682867068980) (lf 140200551866551) (lf 140200551866551)) (node (lf 630813) (lf 8855473099850629562452) (lf 630813) (lf 630813)) (node (lf 3260711) (lf 7453250299084138692628) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 7010483406417541988374) (lf 1597573)) (node (lf 95119098552483) (lf 8412535038512355262492) (lf 95119098552483) (lf 95119098552483)) (node (lf 13624729795) (lf 100060390490166) (lf 13624729795) (lf 13624729795)) (node (lf 140202699612375) (lf 1080981566367072342) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 80999653353768227677749252) (lf 3260783) (lf 7969786161343779700768) (lf 80999653353768227677749252)) (node (lf 792726454291169416) (lf 8486511165991677591580) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1663051) (lf 1035930175722291258) (lf 1663051) (lf 1663051)) (node (lf 127008761233574) (lf 8191029983444245594120) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 14161207443) (lf 98965106720820) (lf 792726999885283370) (lf 14161207443)) (node (lf 35737416605737) (lf 8855355982071061905448) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085573325) (lf 1144034160575987776) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735727) (lf 891787499989942280) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1946378253) (lf 1008926172627337306) (lf 8191327255104513048646) (lf 1946378253)) (node (lf 450601) (lf 819754092523339828) (lf 450601) (lf 450601)) (node (lf 5973401685) (lf 8043744298613848326220) (lf 5973401685) (lf 5973401685)) (node (lf 3195139) (lf 7969786150348663422988) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 7305766419586253045782) (lf 1409392645)) (node (lf 8412526037914533249156) (lf 981870486714056732) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125908377182403) (lf 100063611781174) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709958062288) (lf 1144034160576233562) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 647185) (lf 3408249) (lf 7969885240535582031904) (lf 647185)) (node (lf 129204361732267) (lf 7895981175048344272936) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634004080183119200394) (lf 1035930176930496570) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66527500738633) (lf 8191075019440519381000) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 954848892909928580) (lf 100064618807350) (lf 972870984980430890) (lf 954848892909928580)) (node (lf 797232803100295312) (lf 1026913082071089192) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14698586323) (lf 1144042956669141056) (lf 14698586323) (lf 14698586323)) (node (lf 62129856913457) (lf 6051198665889813790732) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2214846491) (lf 126453166309478) (lf 2214846491) (lf 2214846491)) (node (lf 1414164371814629418) (lf 1035926877187342388) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123159866687700) (lf 8486529206778466173004) (lf 123159866687700) (lf 123159866687700)) (node (lf 3293453) (lf 972854492306014220) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7231862348606289805445) (lf 3293521) (lf 999881587628425238) (lf 7231862348606289805445)) (node (lf 127005875298467) (lf 85769960620060) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217821735768226848774) (lf 8265105215404137693238) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15772442819) (lf 1144040757646000230) (lf 15772442819) (lf 15772442819))) (node (node (lf 1695919) (lf 774704907143184412) (lf 765702103586127908) (lf 1695919)) (node (lf 1351106279510409228) (lf 7822239234749645635624) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 114362968260748) (lf 139646433034304) (lf 114362968260748) (lf 114362968260748)) (node (lf 1630363545429098538) (lf 8781397851398063046664) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 2214780937) (lf 125353654517824) (lf 7969903263730184568880) (lf 2214780937)) (node (lf 12550824099) (lf 837764093523214380) (lf 12550824099) (lf 12550824099)) (node (lf 119311307415701) (lf 1053958868151468104) (lf 119311307415701) (lf 119311307415701)) (node (lf 811091) (lf 7453160222693544607756) (lf 811091) (lf 811091))) (node (node (lf 4362346513) (lf 8486258964412544385052) (lf 4362346513) (lf 4362346513)) (node (lf 102266662387868) (lf 918833288083767348) (lf 102266662387868) (lf 102266662387868)) (node (lf 122060489179290) (lf 8486484175180238897236) (lf 122060489179290) (lf 122060489179290)) (node (lf 3293467) (lf 7969687075554907602964) (lf 3293467) (lf 3293467)))) (node (node (node (lf 79174032212100) (lf 3506533) (lf 792718203792261146) (lf 79174032212100)) (node (lf 7046766631) (lf 8634031075386093895708) (lf 7046766631) (lf 7046766631)) (node (lf 57729796874311) (lf 1053942376416755766) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369535652) (lf 5534689829625983565832) (lf 15369535652) (lf 15369535652))) (node (node (lf 14026940557) (lf 837761898996252712) (lf 8781415882289246978086) (lf 14026940557)) (node (lf 4228243499) (lf 1080956277062369320) (lf 4228243499) (lf 4228243499)) (node (lf 14966989007) (lf 1053958868151468096) (lf 14966989007) (lf 14966989007)) (node (lf 69826438324327) (lf 7231979435594699227144) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 50031738740763) (lf 128652189450312) (lf 936853183077679166) (lf 50031738740763)) (node (lf 34638307581975) (lf 918828890037256236) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881991) (lf 125352379449416) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986667575) (lf 7453205258689818394636) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013838499) (lf 7822230220953321111580) (lf 12013838499) (lf 12013838499)) (node (lf 139650796044462) (lf 8634085131775761973300) (lf 139650796044462) (lf 139650796044462)) (node (lf 69825498701915) (lf 9371999948313946046548) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195179) (lf 7453340371076686266388) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 548869) (lf 3391789) (lf 7674755343157132083220) (lf 548869)) (node (lf 12013887651) (lf 8633886960198017777692) (lf 12013887651) (lf 12013887651)) (node (lf 35738356162593) (lf 1035926878395613236) (lf 35738356162593) (lf 35738356162593)) (node (lf 105784551419033653416149022) (lf 981902374564741206) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 106507) (lf 3457383) (lf 7969903251635556663322) (lf 106507)) (node (lf 2751766537) (lf 8486466129995403804700) (lf 2751766537) (lf 2751766537)) (node (lf 48933703852101) (lf 918836583665762362) (lf 48933703852101) (lf 48933703852101)) (node (lf 61029808136231) (lf 7674512142180183867400) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14027071633) (lf 1080956277062172683) (lf 7231979452087373643814) (lf 14027071633)) (node (lf 11879702699) (lf 1026913080728682536) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 1035945568885194816) (lf 14966972615) (lf 14966972615)) (node (lf 110621361578709332567638062) (lf 855758702970912776) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 120409073885339) (lf 1008918476045942860) (lf 7674737355146901635140) (lf 120409073885339)) (node (lf 104465887019174) (lf 954857687056285740) (lf 104465887019174) (lf 104465887019174)) (node (lf 118211661586583) (lf 128650914381896) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884563640414) (lf 7969732107153134878732) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1204363) (lf 3522875) (lf 720658410730946582) (lf 1204363)) (node (lf 99517413531813) (lf 837755296893321244) (lf 99517413531813) (lf 99517413531813)) (node (lf 8338874188302428700867) (lf 1008906378532094006) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1144037465621479630) (lf 8634085152666482901082) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 112710479126669) (lf 3408241) (lf 7453340377673756033056) (lf 112710479126669)) (node (lf 96768365985928) (lf 8634103132980131954716) (lf 96768365985928) (lf 96768365985928)) (node (lf 99740291233317385788735498) (lf 8043699252721969889338) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 57731273498697) (lf 6272586614173472079880) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 3557007381) (lf 1008905281637974068) (lf 855777394668585002) (lf 3557007381)) (node (lf 91880723694654925561987088) (lf 8855392010868080934952) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 132505178579089) (lf 1035953265466703936) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203773485231) (lf 909801898499457032) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 88521223397525) (lf 1080983766396960858) (lf 936859780147445834) (lf 88521223397525)) (node (lf 8120705077) (lf 819754096281436212) (lf 8120705077) (lf 8120705077)) (node (lf 53332287332425) (lf 8486484170782192386124) (lf 53332287332425) (lf 53332287332425)) (node (lf 3350935) (lf 8781505939988143390732) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3342663) (lf 7305793441184017317910) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 1080949679992602652) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026937276964839618) (lf 8412634131997808754742) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1859683) (lf 1080987063925211232) (lf 1859683) (lf 1859683))) (node (node (lf 647199) (lf 3219847) (lf 8781559994178788212768) (lf 647199)) (node (lf 8633859947400709554314) (lf 6715425583125804515368) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921925) (lf 1144016568390189114) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129453998121) (lf 7010501413119470108680) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3691241495) (lf 963872584167505978) (lf 7453340386469849055280) (lf 3691241495)) (node (lf 1080961228892078224) (lf 1144006672785539112) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14430134419) (lf 1008918473160097864) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792661942320) (lf 7231790286609372577804) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 4228112411) (lf 139647305891960) (lf 4228112411) (lf 4228112411)) (node (lf 12819325083) (lf 918833285130944564) (lf 12819325083) (lf 12819325083)) (node (lf 1794139) (lf 1144026463994839116) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 7305586274501646270484) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1122439) (lf 3490135) (lf 7231844337501482516506) (lf 1122439)) (node (lf 8486322024707362447494) (lf 8412634117704157593628) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 127008023109831) (lf 981884782378696758) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731139018789) (lf 5534653800828964536328) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3288473613) (lf 918820095219302428) (lf 7969786163542802956324) (lf 3288473613)) (node (lf 11879686309) (lf 8633913988392851816488) (lf 11879686309) (lf 11879686309)) (node (lf 5436465223) (lf 1026932871938015296) (lf 5436465223) (lf 5436465223)) (node (lf 129207851638955) (lf 7453250292487068925960) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 729111) (lf 131950455947328) (lf 7305793463174249873470) (lf 729111)) (node (lf 3557072917) (lf 981879282807078956) (lf 3557072917) (lf 3557072917)) (node (lf 1761367) (lf 1035945568885194824) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 7010456379322219577356) (lf 1728691) (lf 1728691))) (node (node (lf 10805805200) (lf 774704902110019612) (lf 10805805200) (lf 10805805200)) (node (lf 69823350956087) (lf 8043744285419708792884) (lf 69823350956087) (lf 69823350956087)) (node (lf 745549) (lf 8486511196778003169364) (lf 745549) (lf 745549)) (node (lf 3178789) (lf 7231844334202947633172) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 286739) (lf 3244337) (lf 936830093333495828) (lf 286739)) (node (lf 29140078370853) (lf 819740898383806492) (lf 29140078370853) (lf 29140078370853)) (node (lf 4765294659) (lf 837769591081353270) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195735) (lf 1026938370838528086) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1155211) (lf 3342697) (lf 7010510433512864399392) (lf 1155211)) (node (lf 7046832169) (lf 8412697168098940895260) (lf 7046832169) (lf 7046832169)) (node (lf 48933166948361) (lf 1053944574500143162) (lf 48933166948361) (lf 48933166948361)) (node (lf 108203214782563847118569510) (lf 5903633718300100444168) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1812127763) (lf 94567328645164) (lf 7969903258232626429990) (lf 1812127763)) (node (lf 11745452199) (lf 92367030386728) (lf 11745452199) (lf 11745452199)) (node (lf 53331750395977) (lf 1144031961552699456) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735787) (lf 7674728314962298044424) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 981886983818403978) (lf 1008922874092453972) (lf 936856481612562500) (lf 981886983818403978)) (node (lf 855784546461073558) (lf 8265123224305089069100) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 972895731106496662) (lf 8265096220299510841420) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 140203773386943) (lf 7231889365801174908940) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597587) (lf 3350935) (lf 7969741119849947774998) (lf 1597587)) (node (lf 125906229469349) (lf 8264979100320919928860) (lf 125906229469349) (lf 125906229469349)) (node (lf 46734412161093) (lf 1080963973643763766) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690018385) (lf 8634103167064992415834) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 6346382602072256233604) (lf 3359091) (lf 8781505950983259668512) (lf 6346382602072256233604)) (node (lf 32438613270563) (lf 9371981903129110954012) (lf 32438613270563) (lf 32438613270563)) (node (lf 120410282221763) (lf 8043735281518988918842) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129454243881) (lf 8191047997842755108872) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 83418980840616371454885892) (lf 1053941278180196404) (lf 891806191687614506) (lf 83418980840616371454885892)) (node (lf 97318524526761) (lf 8265123222106065813544) (lf 97318524526761) (lf 97318524526761)) (node (lf 1080978823360118928) (lf 1144039658134208576) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 9372026984762366017710) (lf 8191327221019652587528) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10537361557) (lf 123154631426144) (lf 1071971067906293840) (lf 10537361557)) (node (lf 532521) (lf 98960878862388) (lf 532521) (lf 532521)) (node (lf 5973385289) (lf 9371927886321861476428) (lf 5973385289) (lf 5973385289)) (node (lf 3211529) (lf 7453376395475658784780) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221568645) (lf 3195211) (lf 7674737329858134196246) (lf 13221568645)) (node (lf 96218610196643) (lf 954848888547246108) (lf 96218610196643) (lf 96218610196643)) (node (lf 8412670172895966150788) (lf 8043735279319965663286) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504023779) (lf 9371981942711529554020) (lf 15504023779) (lf 15504023779))) (node (node (lf 1187975) (lf 3408255) (lf 8781623044573571514400) (lf 1187975)) (node (lf 1417261) (lf 8412526037910170271784) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 119852807815232) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751456828358694338600) (lf 6272640657369000624136) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 100065692762246) (lf 1053944576715079738) (lf 7453367408067613327408) (lf 100065692762246)) (node (lf 12282405043) (lf 8264952087519248678956) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 1080976068271767624) (lf 1744981) (lf 1744981)) (node (lf 16175186096) (lf 7969660049559096819724) (lf 16175186096) (lf 16175186096))) (node (node (lf 6375858207) (lf 756690503600504860) (lf 6375858207) (lf 6375858207)) (node (lf 855786745484361882) (lf 1026919677798449204) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 52232909840411) (lf 8486466160781729382484) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 675621314945531924) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1122313) (lf 3318163) (lf 720660609754202138) (lf 1122313)) (node (lf 2751782949) (lf 918820093944234012) (lf 2751782949) (lf 2751782949)) (node (lf 1035945575865442438) (lf 1008906380142968886) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1603336999258325028) (lf 6272523563778688778248) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 5435957257) (lf 1026906486276390940) (lf 7453340379872779288612) (lf 5435957257)) (node (lf 792728653582860428) (lf 954855485616947240) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989323) (lf 112158239719488) (lf 6375989323) (lf 6375989323)) (node (lf 129207784521898) (lf 7231916385199915925512) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 729109) (lf 139647305891904) (lf 8781532989073698357310) (lf 729109)) (node (lf 99517816152213) (lf 94566053576748) (lf 99517816152213) (lf 99517816152213)) (node (lf 65427317907527) (lf 1008926169741606984) (lf 65427317907527) (lf 65427317907527)) (node (lf 8121147479) (lf 7969687071156861091852) (lf 8121147479) (lf 8121147479))) (node (node (lf 15033704592) (lf 8264916049926136627228) (lf 15033704592) (lf 15033704592)) (node (lf 96114251527134608588390430) (lf 963869284357554228) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 794653) (lf 8486529211176512684116) (lf 794653) (lf 794653)) (node (lf 3162407) (lf 720657311219318804) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 1071938082557460500) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 7896026204447548293148) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624713411) (lf 8633913996089433210934) (lf 13624713411) (lf 13624713411)) (node (lf 140202833862871) (lf 9371981935014948159574) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 1155085) (lf 3457387) (lf 7305676353091263610912) (lf 1155085)) (node (lf 92919941079177) (lf 981870488727535644) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874249) (lf 954865381221662778) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407143297191) (lf 7453160220494521352200) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161191059) (lf 1080958477897957420) (lf 7010555475006696325162) (lf 14161191059)) (node (lf 16040452263) (lf 8412634124301227360296) (lf 16040452263) (lf 16040452263)) (node (lf 101553901283135817486237712) (lf 1053962166686400576) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192058063) (lf 7674737322161552801800) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 18143888236565) (lf 1080981567373705302) (lf 8781560015069509140550) (lf 18143888236565)) (node (lf 4362526761) (lf 1053936878858616876) (lf 4362526761) (lf 4362526761)) (node (lf 53332287348821) (lf 8855392030659290234956) (lf 53332287348821) (lf 53332287348821)) (node (lf 140203706269886) (lf 765688909446594572) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 872488965) (lf 3547567) (lf 7010555464011580047382) (lf 872488965)) (node (lf 125906229436549) (lf 918820090991345692) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681079912863791333380) (lf 1026920777310076982) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025179297) (lf 1035947769116541018) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 7527046286980775231620) (lf 3506547) (lf 882793494874718240) (lf 7527046286980775231620)) (node (lf 90067113590792198824411146) (lf 6715389554328785485864) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314800843) (lf 8265123232001670463546) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642341) (lf 7453205256490795139080) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 117110136348821) (lf 100064618348598) (lf 8191264189316566958122) (lf 117110136348821)) (node (lf 132503030833321) (lf 1008898683561574440) (lf 132503030833321) (lf 132503030833321)) (node (lf 5839167571) (lf 1144040757645852736) (lf 5839167571) (lf 5839167571)) (node (lf 9372022478413690945710) (lf 5534689831825006821388) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10805813389) (lf 1144039659006836836) (lf 10805813389) (lf 10805813389)) (node (lf 1531963) (lf 981883680853590068) (lf 1531963) (lf 1531963)) (node (lf 8120967257) (lf 8855446073854818779212) (lf 8120967257) (lf 8120967257)) (node (lf 3178765) (lf 8191264172823892541452) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074183301) (lf 3178833) (lf 936831192845123606) (lf 11074183301)) (node (lf 127005338443943) (lf 1026906483658915868) (lf 127005338443943) (lf 127005338443943)) (node (lf 98530627489893313900199942) (lf 8855392018564662329398) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772475619) (lf 1144039658134372452) (lf 15772475619) (lf 15772475619))) (node (node (lf 1695883) (lf 9060286475) (lf 7010528450110397169700) (lf 1695883)) (node (lf 26941055082509) (lf 9371756729744811786280) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 128649974579264) (lf 114912724033677) (lf 114912724033677)) (node (lf 61030076604459) (lf 7969741112153366380552) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2214780949) (lf 112159514787904) (lf 7674737344151785357360) (lf 2214780949)) (node (lf 12550856883) (lf 819749698234925100) (lf 12550856883) (lf 12550856883)) (node (lf 119311307530437) (lf 1008922871206674504) (lf 119311307530437) (lf 119311307530437)) (node (lf 974947) (lf 5682272791614206427148) (lf 974947) (lf 974947))) (node (node (lf 6509830173) (lf 8043537106642709839900) (lf 6509830173) (lf 6509830173)) (node (lf 1482925) (lf 7822338320538517733428) (lf 1482925) (lf 1482925)) (node (lf 122610245001371) (lf 9371909876321398472788) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195163) (lf 7231817312605183361044) (lf 3195163) (lf 3195163)))) (node (node (node (lf 79791760605864921497911300) (lf 3391845) (lf 7453250302382673575962) (lf 79791760605864921497911300)) (node (lf 26940786663433) (lf 8265096193911231774748) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259987013) (lf 8855473083357955145782) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369781412) (lf 7453115184498247565320) (lf 15369781412) (lf 15369781412))) (node (node (lf 9731940489) (lf 85771236081692) (lf 1071946878650482724) (lf 9731940489)) (node (lf 4228259887) (lf 1026913080728617000) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 1008922871206674496) (lf 7449862223) (lf 7449862223)) (node (lf 69826572574827) (lf 7969786148149640167432) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 729097) (lf 123154631229512) (lf 8781541996272953114686) (lf 729097)) (node (lf 4228309031) (lf 1080958476085690412) (lf 4228309031) (lf 4228309031)) (node (lf 103367511432038939215052822) (lf 123153356161096) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523800631) (lf 7010483400919983849484) (lf 8523800631) (lf 8523800631))) (node (node (lf 2886000675) (lf 810733699129049116) (lf 2886000675) (lf 2886000675)) (node (lf 140200551833775) (lf 9371927873127721943092) (lf 140200551833775) (lf 140200551833775)) (node (lf 12839366270349736509468) (lf 1035944470581657684) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3309863) (lf 7453277320681902964756) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 7231844335302459260950) (lf 1138823)) (node (lf 99517145063587) (lf 8633895967397272535068) (lf 99517145063587) (lf 99517145063587)) (node (lf 14161600707) (lf 918834384642506806) (lf 14161600707) (lf 14161600707)) (node (lf 140202699612367) (lf 9372026971011221946454) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 81000833945388945089052676) (lf 3285391) (lf 792721502327144480) (lf 81000833945388945089052676)) (node (lf 96768366002340) (lf 8634085118581622439964) (lf 96768366002340) (lf 96768366002340)) (node (lf 58829979623499) (lf 1053944574500208698) (lf 58829979623499) (lf 58829979623499)) (node (lf 130857387475110) (lf 675614717875765256) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 12013756563) (lf 98965375156276) (lf 8781442906086034505770) (lf 12013756563)) (node (lf 62125695672361) (lf 918826691014000680) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178595533) (lf 1026943867054456896) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773485287) (lf 8781541966586139164680) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 18143888187405) (lf 1026940570868416602) (lf 972886378143219782) (lf 18143888187405)) (node (lf 8120623145) (lf 819754093060210740) (lf 8120623145) (lf 8120623145)) (node (lf 6510288983) (lf 8855401037858544992332) (lf 6510288983) (lf 6510288983)) (node (lf 3227907) (lf 792710507210866700) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3211591) (lf 7453340372176197894166) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 1008892084880932892) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377247941) (lf 1144014369366540342) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709958062240) (lf 8634103170363527299168) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 385035) (lf 3424633) (lf 7674755349754201849888) (lf 385035)) (node (lf 129205167038635) (lf 8043555127638289121320) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634058124478226456714) (lf 9371981919621785370682) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 66527500738601) (lf 720650714149552136) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 954862087519248530) (lf 100064887242806) (lf 8781623050071129653290) (lf 954862087519248530)) (node (lf 1080961229026328744) (lf 8855473075661373751336) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14295916739) (lf 131949449314368) (lf 14295916739) (lf 14295916739)) (node (lf 62129856716849) (lf 6124985642184786214924) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214846487) (lf 1144040758518464614) (lf 2214846487) (lf 2214846487)) (node (lf 1414164371814629402) (lf 1053941275965259828) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123159866687700) (lf 1026932873280389196) (lf 123159866687700) (lf 123159866687700)) (node (lf 3162383) (lf 1071933684510949388) (lf 3162383) (lf 3162383)))) (node (node (node (lf 73735) (lf 3342673) (lf 6125039693076896153626) (lf 73735)) (node (lf 127005875364007) (lf 7822338307344378200092) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821735768159698950) (lf 8486466144289054965814) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772442787) (lf 1080992561483350122) (lf 15772442787) (lf 15772442787))) (node (node (lf 927837190414745734) (lf 810733703893778460) (lf 8781415881189735350308) (lf 927837190414745734)) (node (lf 97318390292645) (lf 8486322021404397453352) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713499443340) (lf 954875276826345536) (lf 112713499443340) (lf 112713499443340)) (node (lf 1630361895557480490) (lf 6494019600652427411464) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 270359) (lf 126450682822667) (lf 8191264192615101841456) (lf 270359)) (node (lf 12550824083) (lf 9371783753541599313964) (lf 12550824083) (lf 12550824083)) (node (lf 118761551708356) (lf 116556286296136) (lf 118761551708356) (lf 118761551708356)) (node (lf 811059) (lf 7674521151578461880332) (lf 811059) (lf 811059))) (node (node (lf 6509830161) (lf 8633832917002489233436) (lf 6509830161) (lf 6509830161)) (node (lf 1564735) (lf 8265096207105371308084) (lf 1564735) (lf 1564735)) (node (lf 120410617757850) (lf 8855419056655101018196) (lf 120410617757850) (lf 120410617757850)) (node (lf 3326235) (lf 6125039689778361270292) (lf 3326235) (lf 3326235)))) (node (node (node (lf 756683911430455428) (lf 3539301) (lf 8781442897289941483546) (lf 756683911430455428)) (node (lf 57727112241161) (lf 8855392004271011168284) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453641) (lf 9371999931821271629878) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 5682263782215928414216) (lf 1892455) (lf 1892455))) (node (node (lf 10805715081) (lf 92368305389608) (lf 7453277330577507614758) (lf 10805715081)) (node (lf 7449468971) (lf 92367030321192) (lf 7449468971) (lf 7449468971)) (node (lf 16040730831) (lf 1080980466318344256) (lf 16040730831) (lf 16040730831)) (node (lf 61030076833871) (lf 7305766411889671651336) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 85231410240267290920763402) (lf 131950724382792) (lf 8781587032269226901566) (lf 85231410240267290920763402)) (node (lf 105015642841255) (lf 7896161321232462676012) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610110881943) (lf 1144039658134208584) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121032793) (lf 7969714092754625363980) (lf 8121032793) (lf 8121032793))) (node (node (lf 15235063971) (lf 8043591149838238384156) (lf 15235063971) (lf 15235063971)) (node (lf 139650796011694) (lf 1008905280631341108) (lf 139650796011694) (lf 139650796011694)) (node (lf 69825498701911) (lf 1080980466855444564) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244331) (lf 7969849205141493235732) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p39997 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6640cb8f4aa62f3df40cd8feaa5df0bdc0788407064d200e15c880310de1ef4977809ca62b0ddc3fb530b85a60b447c2480d8116071c1dd930b02fd1ff640687fca62701348f65311809247b2987c021005e11aa986c63b0a6511c60368470a6171f6c15d53098c4e18a4962c5430bbd4aae38787968fb74aac3ed5253820e14ba416c86f10591fde1808063038e4b143f992528fbb1f743fb530584ea4c12983c301038e0eec92983f10fe71fcc45c8828a60b09ec7794855905e2152981c7b70fab23143ea5301805e113a97fc09125f12d9e089803280ff013403f4b4d969a2e441d38b66a5fb07e411d529da53a0aea8e5c09323954b9602791d2a437018c97247c58d5a486a065c7c501954bee08484fb01bd4be60848a2789fa037a506ca0d07ce289a03ec06900f94bde39f8516a5eb18dc2c752f3a4ce1eb2978c7d7107d4bbe0ca81e6a5db104c968526fa4de032a975c2fb24a538e608492e69aeb38e422a8d74a5d320fc427c8c7109d4b9e049830701bd12fe04a84bea5cb0ddc12647bf80be032c3df88c50f5a01dc002925886730ce406f520b8f0a183241ed20b10794b8e1c28400a5c316ec22444c3812a130a96fc06b0612037a96ec03701414b66272805f08264b6296dc05f25b311fc22c52cf81da13cc34292ce8f871f0c06552d790ae145a96ac52701bd1f0e3e187b100ed1f263e480caa5a71e141f852d18dae129a967c291090a1e8602f87a0a59b1efc06552cb81961efc46292c990164b1e204832ca4b3496412348b1919222c43b052c587760fb2961c40706594b06318851aa57f1ce41a2526fa4de092a415c89f1055498e00980cb24c61e7295ec86f10054aee1868736a57301a42bf8150907722e441d4847905e211a3eec86f0fb91f063e080caa56f0c343a652b581f60cf2959c1f904710ade1dd82b6a49b01ac92652b186160ff2957c08b056d4ab6467881f9192207a955c89f10014aa6401886f0f790ba607d82e906794a2604780fb05d24a223d2c7a510bd4936184924c917f230445f47c78f8e032a430c8c910c11fee3fd920b064d207612a83868f571eac40e52a78eea17fc3c552a5809203dc8f5524f869a0fac1df523581f2493a465c8cd119648d2951c4ff01bd4a862858626a53f012c04047a781ee1e9a94ec0cb24c61ff294dc8c50ff54a660fb868704994a5e45c87f28f6322e43d8527380c2032c939814aa52b233440e5293820e4a4631d81eea51f1ff4406832a8f73231c3dc528da4a20caa945d1c310e922be3b088af10e94a2602980aea4ff022c03181f724fe0ae43f89271918e1ff2937d2710fe51fbe031927e8f4f023c02480ae8f4b032c3d387c88f371fbc3fb879b0f4a1eb4422926e90831f0c06547a181961efc3e1879b0f421eb4420926fa4de01da943c8b910814a16313858aa5071fdc4378844a503140c315527f83ee091a93ec1b303cd49ee209857108bd49e602591eca4ef027419387b9101b231c4065275812a13e406f47cd91721f32939c7cd24e322e43e148138f4a204a937c00708b1493e04781b3249d49b644f87daa4c349843f7526b88120c9a934c8c50fdd01ee033807a8faf231c3eb5267918a20f2932c0cb0fae498e46387c0831f02440c747cf8f9e227c3fa5261918a1eb2457c8cd115d495e0499256a3fb02548fe525f8f4a1fda92ec3150715496e46788939192224a92cc7f701961e943e3525786220b2292ac3b31589064e0488192a4a707dc12241938232064a928c0cb101623143df524f80a202ba926c1f904c102060338080a49701ac18a81f904c522ae46987450f531ea445552498ed61e248e2d1c50f01491e00e80310471475e02791d6a48b143426c52438122064a920c5070c5548fe3aa84ff0e6d48f638a8792a477080c1028768a473029c27052378eda1ac43c052358ed61e2a40cc8c9103148ce3bc84550ae520c690080328f571eac41852318eee1e2a917c1370ac122ce4598760a45b149c3a9522b820a0cf2431c8cd10c548a691387689037230440d5227805a00bc330522584120c4c163522386220b12910c30f058d487e21f84d8a43b12cc26c521b8f0e1d0c29ac8cb119a2292295c52b01a614d290cc019005e1122170c1fb05c20b1290bc5890b06048a90ac36f022a04ea8f0c41d23c1484e04a8501083a130a864d213217a11f486452138926120485d5211a4223cac23e8f18a423482479684811e2d483e195920d8fde482e462880a83d3034c0f45209892611ec78e52079086481644f87cea407035c06d8032a40307f40ff8768a3ff01b42808468a3fb140c26151fb80ce041c03e51f981fe079a8fbc74d0eaa0c348fac50b01bd47ce08b854ca3e31d8c2c651ef81fe07a28f6c0ff23d7019c03e51e9822204f28f3c63909fa14ca03fc06702020a6c03f51e5820a0d0a8f1c83d118a215a8f0c0950a0212ea8efc22f0cf9474604a841723a1477627d91db80da105423551d989f614ca8ebc067020601fa8eac06709f611aa8e9c067020601f28e8c4d109f212ea8e7c4fb08d1473611b82250065472e18982c8a393080416251c7917a21de4648876a38b22ec8e1c8cd11954706090818ca37f14fc2a08032a37b0c843a451bb869a0f841de51b984020c3c13451b787360ec457051b586420b628d9c5110a2a36e224dc4550935) (ReplayFast.packedGroup 6 0x1054224534d8062112a98ec8730f921eb4423931c8f6f1edc8355341a40208ea98ec077000e115a907c2f50d061cf49078246a60f15c40a552d790e64b5a968c3190e6922861ba83f89007021c13a87b68f7b105423847b7810e0bcc96880ed21864c7496880871006041c07681f705e61edc9a0930705a600dc15c928f0ffe4af43d887bd00ee1444450530780c6022c0bb81631f6a3d74990811106ea4ae49758fb7252e4c1a3dbc1f705e64d5416987b725360ae23dbc7ad0f6e03b4169803711420274947807703361444803533383ee4d32401d31d25a2021c9ab80ed03ee018c179808b100605dc0b18fb51eba4c84088837502a24ae497585811f6e497c9998faea6af021c0fb92d110064c749aa480381da0bcc04582d3006e200a9aac16d1e954c7696880ed010e0bcc98e90c3811605b47f5806302ee058c86090210222053c0a892b906ea160486192eb217207249a9d25f26614d36934929b019f091406782ba8fb71e3c315417f82fe1f6c15d533fa40208fa985c7b100ed4b7628491daa5a3021c0fb82f301164cfc9688f7d05a6039c9a652d1a5a203840738e77259a3e1496e92791e954b460fb82f301164b449858e76a5a303fc96692d0a68307dc179808b1f664c2e169934ca5a307dc17992d126164d4a99fd33f26814d4e15c839925834b043ff535187f64d3e1fc83190f214cfe9889329267d4d3615c87fb0ffe4a5c1cc8244a697103c22c534981c247aa9a3c319268b142406f52d181164b443fd82d31f094d0e1ed91f8a6834a9475b528f85e64a3c15c533f9d0a4b7494c8ecaa67b4a5c42d533b836e02ba99cc78f06320ffa99bc2cf266b06dc3d3533383924cc627987c6a22301248f54087a222021a3b0c8670ec144461479110819f0dd41db83f8810f033c848808702e23b52997c0fd09ae02ca97dc4150899021e067909101e24a947c5819908120b4c179808b010e00143fd52a9807e07d404e92a905714b4604582d103ea1fea067c2f325f63e2c16980e7019e4cbc13580ff25a23fcc0cd803d013a1edc94d82b903ea434c816c04d00f5033e7c5933121a6033c7f9931302da3b52067cf8b24f23b5401b933121a6039c1699333019a033c083910d02c640b40888151266a065404e87bb0f6201dc0bb847f221e160488553358222015c90a81eb23d214ec2dd92010ed2157c20d8032a66700dc0f381ef032a02743dd87b100ee05dc0b1910f205a18ec0888151221a160423f910aa663039c16982f3011600fc0fa82b90ff61ffc3f583a5042d4cbe1468ed4a633106c20c8768a60f07242748840a5f74a9476a828d25f64a6486952fba5ba4ca47f952ed8c2e1e4296ec2f305a2010c96dc1f506ce0ae410b87eb0ffd4b4607f804b00f54b3e0cd880ca5874b0c86c92cd809a47aa961c0e705ea00fc0f982d7048a1fc43dc809d032a47e2960d29725d54a6602981b7263149fe0b68ffc901b0434406527b84964a0c22c527782e24242937c80110560fb23fdc2f30ff5021e0439276a4b3018c92c520b80c649ba904c04b23d5233617a92ce8f3701943cd480d85fa2032464c063260d0ade04582b6918f13a496048c585ee4b0a460c08d25a122e604692ec916f13dc90548b580ca4a62459c4ef24f522b603692fa9147139c96d48a1810e4b7244fc2fb24fd226e24a920880ef017c03b417f811205fa122c0630489028604380a08573022c15c4181811206020c1c0890305116e032845a88b3019422c409d810e0272251c08d0945115e032845688bf019422f445d80ca1172124c06304910936031824c848f018c123424b80c6092a0a5c0610295128604684a0894b0234252409f810e027a051c08701450aee04582ba894f02342534897918222ca442c8c111092126460884890f3230443c48079192201a3f0c8c90fc11e7e45c879e911722e444547eb91721faa3e5c8b90f9521ce46292cc909b231444d4837918a213241ac8371069209e41b8826901320dc404486990e621a2433c87310cd212e439884a912322b444b4887915a221a43dc8ad10f5223e466889091032334440482f905e228a446c82f111d21c6417887090bf20bc42f486f90de2282436c86f11191fb643787ec90d7227c43647e5913e1f923cec8c70f3920e646388388fd3231c3f44761916e1d823d1c8b50ec117de43585f680271e8c009479f8f3e004a3cec79d00254cb61dd81c705fa0fb2975c06325d503de07b804900f548960499224a443024c91052238126488a90ac05724290b8604982e0a39f01b48e751d9820647628f3c10723cd12ee04a84ba816f023c05b40b3811e02ca130c06b04c112f604a84bc89830254260426980d609a2132c06b04c9098e035826284cf01ac13342cd81260b32162c09305890b1e04982c68593024c16451c981264722165c093059511ae036846a82ab01a40aa408380ce020a058c08f016102be04780ae816b023c05a415380d2054a0a8c06902a1470604891c0831b02440c6418b8122062a0c8c091032111b6036846c88df01b4237446980da11a28ffc41d23fd4cae02791eca37301ac8dc532983664c6a993c31925451fee3fd82b880fb03e403e532582e24262991c65d00654c86088814ea63f05c4835531d836e4c6e07c81e6a63303e404782ed015d053e034814e80fb012403e5317a62e)) (q (ReplayFast.packedGroup 6 0x45841744f298cc21da23dbc27b20e10ba608282e90f6e3c8e18590ef03cd0ba608282fb0f6e0c2c0f381ef26ee0ba49aa803707b60cf413593330f5a01dc3f1849702da40323f1c16d200d0ba63f1830b011e4c14271861905d207240b6900a85d30c2c17480ce8fc7058c0b68fc88f6f0bec9d5927e8683027417d81f700c6022c02087b71fe23ab475b81bd210e1f8c0848ecb02ea057c1858f231d2e044495c814f02a23c941ba85811e2a13cc3e087c724e2497c15c92eb116a0b3c1358f290e960d023f1c1bd05f607dc031808b1e4205d40af8f231d2e044495c814f02a23c941ba856709d218c43e087c710e6032c938925f0fc621ac15d92eb0c0e0ebc0bd81e2a11716240a850879d6e05ac7424ff18082040404e92091fe141c617d939a9fe33fc4835816b1fb53fc603f810105f6444498b880d25523fc40b5908a901b3d2c0b58f7c8f6f02740208105101a06d43db4fa586160d0a3dbc1050f6e3a140f7863b02de3c8a3dbc2fb00fe1edc7ed9071210e06549548fa51ed9421e0b790870c7647ba3dbc07f020a457c3db830b21df4ddc0f7863907b647943a587908f6f1edc7d2c04923f520360208105036a2032765c2fb03ee3c049cb83bb038e0ddc1d7926e901b0104082809d05f607dc7f98fa51d5a3a140ad816f1d2e3c8c034915f032a2034185938303de39dc31b92a91e4a3b2c17381c909d20cf413580ce9f4b010404e82fb00fe3e947ed803da0e2010c13792db007a0b3c99a8f6c9f4b010403f8067013a04148af8fa50f6e0c2c9bb83db07b247943a6871b0e1e037c4b183a5125d3e969c680408f6f0bec9ce939921e23e943db90eea1e307dc13792ce9fe7041417d8f21200e01fc878804304de4b6c01e82cf1f664cac02493ae813b027476a8ff324ed4246210841f0ed13fce04e8ed5008205b48b08ff29f17211c22b409d8082040404e910d212203948888f8aa21b010488690731fe5443604e8041020223347c580e9221a07bc31d816f221d027602081012412027294ec3d90279434e04582fd07764a72839c101241102767f9809d02d6424204ec04100fe434c7f9804320e607d408088cd1f160b540cd809d0f761fac0f38367042e0f6c1ec83af169149869308246a75f136405953ad84f64baa9d5c27b27354e5698c84489ffb07dc9ca8ffca75313ec235534980964d229d3c53b0abd4e967be803d21154e8e9d180e501e63eca9d1cf7d01d242fa9c6c1b727194e868fb863ca73f3fac0728f4aa73b4e6c7fe8fa5007a43ba9cdc1f727292036780880d1d094e661378ff0a72f07dc780939587760ddc960d2c105754e4e38d8790a7231424235538f900609229c6c2eb0f4d4e2e9048ff4a1e7141c23842e984e209ac13f82e921e54e2631c81eea70f185c3ca52cf9f0a4b3c7f853858e4a1e420dac1b503cd4e0e18582fb011e4a6406f8ecb09c609bc06781c91e4a47d42838f291e2a1a1c44f87ef059e1fe41a1882f0e721c12793c27d1e4d4e063a58f20a6ff005c03d537d8ca219d29bdc3db06794de638786eca6ef0f541fe5375802e47aa067c2fb03ee022c03188410f8e4a5c95e80cea66f0c3419e533184d601ea994c37725d54c1603480dea4df49bc15d5161836a457e08281e6a2bb171c0c151558c7207b289cc30b25f143fe39a873321cb195c377507b820247aa01ec03d227140e638880de9fef159c0a84f9b80864cdc96d48cd82024442043c2eb2469010604390ff20f6446403182fb01120104779930502e205dc0b1816d2136457481c8ff726524c840888f9b06ea4ae40a880e325d6457c2c0925f03924cc48aa4041a1fe439487f88cd01c2010484d816b24123fda020c0e122320bec9528040919b43fc88c81f701120bec9528f9b119a426c0de816b02ea057c7fb915d2072044495c815122be16048b091550d0a13cc92c48cda1fe0bec46691eca6e704440a95371836e079a9b7c05b08914db60349326a1cb09ac13790e525870134040515b8cfe11aa8a7c151005e11a2020cf9b01d2456c972914f008249e48f58ff7009a439489cc2d525b52336025804d1fee43943dbc19b2551021e04387b720ee02249618ee702ee058c0b6913520663fd408881512572160489b912d0392233489c5311a6321132961c27520ee022417a92c3213203c40de816b02ea057c7fa9135206604440a8814f257216041ba9137225a13cc9a9920aa5874c447c980ff04ea4db481992c301fe0dd40a7801923d54db60ad936ba4f23fd29b4c24700221162968c50b25a14d9e20a8468a6c70dd412553538d0a44e2941c2f50d061cf438251f5863247d27d7c5071f5d3ede32886ee885b10b410d4803a50611723fdc6570d391ede04382f5011607dc3db82d301ce0ae43ff929704ea1fec1cc92ea8f6f021c4018f6d04ea3edc3db8171254a3ab27dbc0f926523f6c0b691111d593ebe2c4846e9007022c04382f500c6200c07881bd26c609d40ba815f02d63ed47ae8f4b0222053c0a892b906ea16047db92eb26a63eba9b1c803010e4a940b89362a6cb141c2345363837a03c404582f500c609d40ba815f02d63c8c74b8e850222053c0a892b906ea160479292eb26a63c52968c78f25a14aa616a92a8a6c30d2c1de535f899e027a043d073010e43ea9aec58908d14d6e27d852ca6b310542be8468a6af) (q (ReplayFast.packedGroup 6 0xf9449c496f87c20fac4b747b789da1eda9e2c0950122150c30e85e0a0cb025404993789eef023c0488f679ece4f147f2819b1eed3d9e7b39064a79b14cc26e53cb812a024496253c9927e25b49e3c39112693f5606b80cd0a653d9e7ea819f1ecd4f160cb81991e894f0e0cd8f7e929317f44a453c1861e080413153bf861207e414a8262a77b1d5c3ae8572840f081c1048768a777022c17987c6a77313c4209868708bd4ede343845ca103428c0cc9080a76b44d426153b3811a13bc43953b18602073c42053af81ce03c473553ab8c5e182a9d2c3cd03154e8e3b98788a73f041406f539d8a1211ba9cdc30705be4e660fd82c4a72f00bc94891bf02794e369c68ef904f6440a9c6c28f04ea0a3476d538b8d7a1adc6c153838d561ac43528d7a9197232c45d53718a8a10843b4533380d24cca804c543201148be2dd853b245d4dae325866ea6ab13242638f46a6a71d149a4c7a911854cd67a781651e6d4cce0368590a64b14243c85323820e03e47a6442d89ce11fc216845ca63f15f421087910d2211aa98bc6d700814bce34b8268a5b71b5c38352cf81260c4406f52c18dd6484a954c05b00654a4632c8768a51f0bcc19387fd255d0ae617981f505a20ae293fc4f50d02116293ec0dd01a6098c93bc01b00f549be39f832ca3df04640a951a58afa4586283846ea21b14048864347879a0c441fc433f868e034419f512985621bdc894502f86f240ba8aac6490cd544de4408874a26b150c2ed41438226062a09fc143003204fa899c6f70f1144ae3b18674a22314f42af510f86260b82886c41d08d543c6334845190f22252223c447003a114286cc807114d135602a84d5218f105c22450c1886619a285fc5230ea942e629e8560a14f12cc03950998a7a158a843c53d20ef10fc2b150738ec619dc33a805b08321122838c53b0ac141ae1a78372a0a712cc2ef503f887e19ea819c5230c8940a632886e8a04312cc2ec500d8ca619d2804c1870bb53ff632a80329feb0c441fe4ff3907221627f8c4290cd13fae09a85629fb719543298032867314f42ec433186620ce27e4cfb90c813c9e38e871b1e4d26ee38e80de92bf257c1d989ba9e4f3ee479386409f73079406f4fb586321cc27d9c6f30f213e6e21484d89f0b16943c04f7d8ca219da45fc8bf11293db627e8f278a52037a791c64b0dbd3b2e28287309d6f0c441e684009d0b018c422928724be21040058246919b02342788872901b023c07c80de9007006411c47a38d16221c3d140b180aa02c23f3c3bb07e11f8e25f84c3082e13823e5c10722a91ede20984850c371164216d2f300ed0d060838a2685d301842b888b3240e052a0efc2f7080e0fb20dac03b01da0a4424880768367195c374417f89fe1cc2097c119029d03de30d80e58a86176204fc1190315027639d86810e09021e08f8351031501ce2a1860f0bb101c608981a703150126249877f0da1010e0c5818f02421762020c2d103ea4a3a01ec041007a43ec0218ee7264a010c773827b02ee058c0b6913520663fd408881512572159c2c09137225a13cc0438f93006e01c4071804880e3041423f92912265012603b87ad24ce4d4c22e40438202010c84c816b2715010e0249133008603a44668f92809349e40808ff502de4a4489a404380fe43640f9806320ee44cc137936b00fe4364044810d00860d9c995912b119a3e4c0cd84cf013e1eec3e587eb0f3e10b4097403d8082027417480e1017a00f4038807301d603bc071804920d642fc7be808f1fe2058c3db9021214e0444185936d260a431c27d814f02a242e41ba85670d0e200c975407d85f607dc1dd837d25810126024807d010e05dc9488fb480fb4dc49aa40499f6649f43f1403d85d2038401e80491d5a41ac07291111ed9012601e82e9017a02e404e804100fa012407b8eb71d9603940ef815f1cee3c9c74b808f00d2044489c814f02a23c941ba856725d61fd443585cb0c0d03de9a482e880930bec843807f01c2020c8f5826b00924e7c40680e5274901f601e82e9008201f48398eb701e63c8203ed3a301c24444843403d82fe027417d804100fa3ab47ed807f007901f617480e1013a010403e8f2305f63b2c03f91fb0092020c135939c80fb0ba4070809d00823fcc074807d03ce03dc0db8e7681ef038418582fb03ee01fc9b88f4b1f0a010c1b3826f26664cac3f38fa90436199c7dc407d85d2010404e8ff301d20bec765807f00fa3e14137939c80fb0274765807d05d203dc079815f20a103de17480e101ee06cc9048eb6836703dc0bfc2e901c206d207bc1b301ee40840ad8fea81ef0ba405c80e1013a0bec0fb80411fe603a41a0830b01ee079c0bf937681ef3a5c7e48f5d00fe03dc814826b1f3505fe0f7863703ce0654087817f076e0fe41c587910ece1d941ac835b02b63a147a580672656023c02480df0066142421343419d9601fc1a0903f205209bc83843418682056c7a5434185f603dc135815b1ff906ce1748341036640840b390c0836703840f381b32012059c8d280e91f69402682880e91eb90d061a0900902b6414a1a0c16f02ce3f22174c34105d2403498f50ef8ace182a806c2e90682403404e50c38cbe4c8a806c2fb04f605c4861500b8d221da27f8c16d02e23faa174c34100820ba40b691611fb50ba6020809d0682) (ReplayFast.packedGroup 6 0x514e7dc861502a14886100922093e30c041bb920a93cb03fc0414437808e1224333843693b71e441fe49cb8cba12c4374420f9396083c4f2821313e1083e10782111405272e4e489db042a272a9bdc10526f6079aa28c09500d20e0c91d8769084a00ca702c01d082e2a241a78e048e5f07e4134472d8e5a0374397421b83e6091410d87e90fe1513e02a80ae9f9b3a240b18fcca89b022408781c524c5512e2ce859f289316946f65447809e47aa709c6871c251eee3dd87eb04313c860f98f20a88b175c0c65443878a0b82a20d2af257a4eeaa1fc54d0ed13dbe0cf81971edd4b4e969848b0922466a969d187092e462a1e3c02103560f1c0c54045808a4b4aa1ec67528771d8c2b14eb98b8a170c75ac53b0ac53ace7598eb908e63ad2a13c47d284d028616b80a0a873193c33a47a590e21f4a28cc7a50a3150de15891baa86b1bec3445433890212347855431a862462424c918aa863123c248919ea85f11e42428483232550b6241847f090a46b2a15c1f724b11fbe17d87eea1673c7423a8f129e4309b49af4e799e42133473c50b1a16211fc8595429a852125424b919ea853466424c919aa84f11dc78754258c9e19daa11c7630b1d5056a0a8edaa843193c33d541f8c9219a2834cf3b1ef706fc79b4f6b9ed641a40cd8f7a9ed7067c0cb8f6aa0ef14ec83b52e98ed61e1a750c4b30dd13a0697484a09cff3a847408e65033239fa750d41f1cd6066c750541f833e065c734541d842a19c2432c87710c9186e00880050c353a3e0b38e8ea837057c73e54199d1e056c7405417827a0f640a04fc382e205b40b18fc28f9f09343e7814aa82b09b477c541380da01ac38a869ea82301ac034834f0715503e036806b281b193c34e540b847a50261eb823a8ec31de43b09232a7db07cc41f88450fd2497c436821b04920e5436753eb853201ec00d826083bf07040ef53e3880609d4196535f85ea49623cdc79b048d4c2e3b1876704154c0e16683d3058d4b8e2c08150a5a703a40e4819b0b9e4d7c981810c9c6b103c23a84569c3307cc709c303048d38162af81409beb4c2c42d4d9f809e020269cd20308d5342e32b86f099db0c549714cb5882e12ea086c10d033606022eac5d52485324691d826098c3100c147832c98af173c0c14bed839e0c149694b8b838a043c0a54ad580c207343e34a898a8a28862128768934f0bec126499780b2112a4b3c1cb029503de25580f6904b0ebc1d28ad49047111402b867a8eb706bc0a145d18eb617441d98c908ba317449c392ed0ee20fd43b686171322208c51090091049208e2e88771270e26441fa85f318ad02b605684dc8eb71744976938707be185c3b6876f0ee21d6c3ab8991104a44d40bc83bf104622441d989669327141437084250979264630b92ed270e16ec9ed93e30c7a4c841c0853b0b16157c80591dc904b0c6441285e70bca17a46cb8993132237d453f87291f72190429280de904b0c6471a89a71bbe26a439485f30be2037c54a88251b5521a62a187588ba31db43b7877118c2265c4cc8e130ba2381430987950f220f7c1fb83f50de61ca438f8cb501be38643ac853d1ba617cc2f888688eb31d6c3ab85db0bb205e424e83bf279e1b6a2e8c76d0ede384c3b88c610eb61d643ab8bed07ee0fd42e88cb490d3367c54488258a4a3f222e8c999132e17443c886f30e521c7c5c580de8ba30f7c4cc89970bf218643c780df19da195c0d986eb093a0aa41de882510d217440bc817b0bce17945448d9f1ba63ee405381bb0a4a19142ae84e099db179c6cf852519da0efc41288690ba217a424e93eb15112fb63b787570eb61db46858e131332265c3ca87930c321bcc395871f01be2e2c65a83d1074e2fb25c5c5e71b3e149470c85c719da0f0c5c580a91a331f8c26e4ced8a4a171c0bd8a89014e1f8c9f64b6d82a20e3a4b3cd0b1a324e1c97683190de6259c6998969185e1ca438f83f501be34e464886db0dba127c24e82b119da2db429280a909b9346697686f31a66346438f80731a72127436d540780d2054401380dea80b01ac131802901bd500e38a8790a8031db43c053ff8a761da29fec43327f7192c33453f98a8617648868592a7ef10c435e8668a7eb1dac3c0510f8ca23edc88786e8a7e712cc26f50c78cee19d402d90c6a7e31bdc878c64b21e21b6a9f7c6f50c9a1b6a9f6c52527d7029c26e530180324c02872c09501264392930c879115143e69308076a06343e41bd9030a7d317a447b53e7a7a6178c4d553e5935e17ac4ca4f5f8a221d0a7add3e51ebe131c7ad53e58992133482553e38a76185c2c653e1a3861e224d8c09501263edc047802b002e4f82481c09501261bbc4d88903125e08bc33b53e1889a137a9efc5f50bd226127abcf731eee0eec7ab53dd84560bba9edc5bb20e13d5e04780911eae3dda870c2d505a23e627c1cf8305a643829ecc095011e148c26e53d78c9619aa7f0c2b11ee53f4e04a80910c2617727b9c0931fa63dcc0cc819b1fc13dce7e9808f01263d040cb8f72a7a702540488fc0a033192c158849f0dbd3f0629e85de9eaf4f4c1be8fc12032067c7ab53d591ee17a44d553d3811e024482f8fd1033e3d8a9e8c027029d0f0e15883c30dba4f3e4488822a0c31ae44c04fd3811e024c0488f6520c2067c7e9496f856241824a0c96f1282)))) (q (q (ReplayFast.packedGroup 6 0x55feabf8dbb0bea2a92abfc5ed0bde29c24fdc9fb17b617d450049fb8bda17bc4fd557d8a7a016c02b8562aaf737742f38d9297071bf4a94925b274529de5c085e3170529d653a85e30bd229da53acdd90bde29d2abcc5e71b3155de1ab83cea94754a435294a2aaeb54a492d956a951b17cc54655738bca17c46d2557187662efaab7c5e315252a362f285eb151952eeab283d32975559627c9564aabf130caaf87e2aadb0ecc5e2556b8dfa1dcc3c35569874e3392ab3c3a71a21368e2f285f10bd6368a56bc3b115ad559629184bea977548c25f86412a46130caaf94baaac70e9c57b5561a56e5422aafc01d267555761cd8b64a7d704049f5555b90da2112aacc8bf0db5555e2f58a1aaaab0e9c5115545910222eaa92c8c3110e1a22a61c33b0ea92f5eaa28bd729860f5451c54c3aa8a2f5ca9283a707aa2a025ebcbd7032a553ca6155538c9a1bf4a5955518bde37b27fec67d0cee110c7fe54c3aa8a530c2f78cf6a9872f7c2f794c297bf17bc5ef554597ae0f54aa79544a56f4adc3aa554587aa17ccaa29546a5774aec3aa5545aa8a0f542f985eb074e2a8aaa2cbd707aa17ccaa2954f8a461904a53954d820a1d52aa5c357071555262a1858aaa8f17ac51f554587aa550e2f58a00aa83148c320553f8a4618f2a9ec5230e9954ee19d833301bd5476a8e8bc4aa731af49fe553798021bf45fd55358bea3642a99c5f114cd544e2f88a3697af0f54a898bd713fa28e41d38a8097af544c2fa8bd707aa36641d394eeaa270f542f885f313f60f542f985f12a2629baa98c50d2a5f1bcc3a9552d80a602da510c423144154aea6f9523097954a632686fd0db5549e92d86daaa2717cc2f89512aa4b0f544fe552389f214143a64a65889219ea52fca652a46297c2f68a76aa4717bc2fa8d8e94cb17c42f585f314c9541e54085f51b3153be66f85f514712e865d08be32a0e34025d0d4ef174154861c88c6eaa3f1a94a00551d8dfa2ef25fece451a420e9c5fe551b8cd2471c9fa55198ede343aa8bc4250cc154561cf8ac8aa270e9c51b54b989f252e2a88c54b0312176aa87c3f50f2935a62cd85ad1ad154361ab9290aa17107428084bcaa13141439b550787223162a82c3190ea5540e26884f90abe14fc29e84c2aa031b243588b38a9ff04c401954fda7de22fca6e54fb898613e4270548f812a00cc09d948ea9f30e9469654f783ae29025b3c0950abe158420b8b66a9eb0e9469d4feb88823faaa5bc89510f24fea038c0710c7d246e48d94b712d60e5449b54f381521382a78c3a707562c02a77c3a7072a3082638cd2b073631c2a76c3a51a8153a601294e88eef1ddc1f3878897432ecc1cd8ba0a9d72e8c5dc54e981b6130aa73c425098553961fa8798a9c70cc43a954e18a1a1d0aa6fc425082e19d2a6ec6ab2801536e1d38d32a9b31b0c3c054d78df61aac92454d5874e33ea5d1c39b1745534e35b8744a86b50d452254d19512130aa67c22b0cf9533644994cb914e1d0aa64c7730df61e1aa63d1f30ed153162a38768a42317142c5489ba422226aa61c3a71bd953062a3814d0b2552fe37e9248a97b016c22652d781ea4b5aa5dc5230fc552e62828752a96f0e9c1c8893ca96b10cc8b654b388aa1a22a58c897112a1b7aa57c3e5197152b69fa87810ede2fc2a55c6f72491224644888d30f1152a637d93a2a94f079c32054a588861382a51c8bf2801528635c93fca93f0e6c4fa549d84020c3c166549b9fc6100c7f2412d825a076c7f645a983b634fa2cbc5a70b52165c6b54ba597822e941cd8c0aa9334ab43c45435874e2ac248dc91d12660e6c48d4b9f973e0e6c5ea50d3838e434a9f1c7732869438617b93e298c30bdc6304f83a1c23e0a937c0f524dd4ec603193b0a75713a49d5442d81de10b2935c0f124d50ba60e682e88fcf0bf43f3409d89ea0272907c279241d51ae0819208a8631434a3540a1807e02829f5c30927d5509e2429426a85f50bca184c578392315a412c3b310494ede27a93b6a7171a949c5549786164e7a15bc2fd056d231e07988c6918b03c4462549589e2230245cc4ed117122de0e788b6916b0bfc45a48b380ca22ca959c29725654ebe07693aea9271a8c8aa52f3862e4bcaa21c311288548963719224a3930c3c8e4549180b6112aa47c4170ac55236225855ea9171a1c3cd54898a16521e18980dea6b3141c9ac5485830e516aa41c357070d4cee07c933aa90307e4132547f90e6003422b461b8c360922a3ec7650d3924ee1bd893aa8f71d9c1c552b3809a4aca926c295249951e6207845aa8ef03f405a52ef85a24bbaa3ac50506261b94398479b8c361e6aa39c1f304de0912a38c50b0f1e189a4d3c1f7134d4f0e2a1861d0b1541b630e913494c717942f985f114c53dbe7b793c320d93a267e18e9b02b63a22a37c7790ede1dd472e416f82de39f2a31c6b928c551b635c86ad0d863932a35c47f25a551a63278698a85350a435586c5161150a658786af1b094846a149210a85b0ecc1d68bae913750a4796889b1e6150a6a169428a8cf16241c55465a8c635f43628b06a8c71b1c3618b3ca8c31a8c35c86b71b094e0e6be93831af149062c192408bab04842ea545f83e60c0412251e9809647a2a2ec1fb0475516e29e85daa8b31da498c94578cb600ca8e2c76b238a1e1aa2ac415239d) (q (ReplayFast.packedGroup 6 0x57d6069862aaaf357d42f29578abeb37842f88dac915f22bca4955f388663542793cf270f211476292851d01bd24761d9891cabe31d049464db58bce36d2af7c7630a7e55a2af6c76928af1964a2b55ebaa6e00caaf4c4390ac5579e29d85632bcb016c225803104752e9e0a2838c87270e4c5d3555faabe2fd2791c21f045a00ca56ecaef07362b7245fc8bf1e452f961d38be4abc7151494855e18d6e573eae791b4abbf1c54a01874f22721d32aeec6210f21576e1cd8cfca96f52dcae8544185e65102aecc0f50e7e0be494655d78f02471c9eb53e187663082452d3e11149496eae8925b0f19575602b92fcaba717ac53b48919122574632586dcab9f4f5c3bdc80910fd090e326877b0dea090c34555cd8c3e12ac2ee55cb8a0a2884261534580da4d12ae4c2150d4e45527e0c1871f81571e98c844aab8b424423855c3862e3242ae0c67500b608e2adfc0d30c5156f62da8d5e90671ea441955bb893a4fbaadcc455233d56de2a291cca48b127492255b58a0612faad9c5450ed156c627c84be9f3712747cd55af90da1b3aad6c3210e8956ae44088a49bb3140c25e4da3aade4d24a6e4d8d9b4636326c7c01b006211226c6cd8f0bda178c6c64d8f9b1e179c6ec55158c9e1da2592cd430bda355a582cb250d621acc5824b9d846219f2563cac707365452563cac707622e72592cd5b0d922c92a52c655044219ea055c0ab294956a62d585af1aed569e990858cab4b226ca25d42d17aa0e9466d54498bd6179468853cd874e0eac1ca8ad89ac713f425584d88b33023c04a80cd01ae4f322cbc5990b2e16dca258dd48b3351246b18598a89351246e54d638b3616b46b155a38a4e13722cccd770b323832ad0c76b0ee21db463d559f82a20e32acec64d0dea1b725d3cba707322f0a5fbc5c30abd2fc636186ad180d2f9e34e869904ae1cca569cad317ee17ec5f84ad38bfe17f45f34acb95a61b0c3628aca95a72b4c3648bd297a31b0c5e84ad795ae2f125ecc5ed0bc62f62acdc5a50b72358a1afc0d30c450d761ae835f00650e4e1d283ad072630c2accc515237953eea7d84deab2f1dbc3b88c5cab27105c25e559184b2193c34d558d893e55d2ac2c6550c9e34e2ac0c60325d155be37d86ab0e8554861d69520aad31a7434d95678a1211a2a91c251070d544622a93e2a91f17bc2f68a6aa90b105c260543580a202ba5ebc5ed0bc636a2012cbd7004a523a0d2c5ef2add00965eb81a50a7a5444a42954f00492ff66da85f5153d281ea6f84bc834b2f5c0d2948517fa281c2f79434a9d30ccc14e4a078bde281aa5dc5ed0bc63692a47d4e907aa548c2618031005e0074211948ea5774aec3a6499786121d3a0d2c1a52976265aaafc3a51a3536e6aaf85e70bc636e2aafce2b0bda36b2aacc75f06d1206e10a881a932f0f544cb55378cb61da24cbc997034a527aa90d5211a4554ae02880fb015d540e30185fd1c19527e7208e2b0bd22a8a720c5e30bde2a5a716ce310bc639025edcbdb0bce2fca711c3b317792b361d88acc932f0f544cb4dbb815611042704997932e0694a5d89ff93fe28042f48bf293ff178c2f789fe9b6336c42f185ed1b5d36c66dd85e71c5933966d88ce50bce34426d8c5e30bda338a5d1cdb10bce388a4cbc1a5132e0f545d14fb38cd62fee8e38780974752ec1d38a3f947a178c51f4b4f86ae4ffa4cbc195034a2d3c1e98996969f06945a74b67892612342409186969f17a42f79566932f5594320958d2abd206e40d887906d2562c33747e18852158a107c53d132d06960d2952b041e06945eb853d290a10fc2b18b4f07a61f84ac44b4f97ae083c0d283d30a7a10fc2b194850fc20e9446fcd230bde2922107c1a517ae083c1d6853d087e157c2ca94390ac6521424e83d30fc2237c2f789f9140a48dc45e88932a5256444fb48df97f6237c32688bd112654a436d8fb31801083e5eb853d2a225214012820f2b25282e32a82210ced237e5fd923717991f862918641246a13820d2cbd70a7a5444a4281a511be1f84a428927874a29223f0cbd7034a14f4a42951111be17bc3f0954f074a348a46fc8df2a9e562246fca090fc30094ac241a587a60eb40d2420f841e0e9cac08a3e841f17d42f79568834b2f5c29e9511290a564c25781a5140627dc4fc86bd11be282c49387e10b66083a493d4850a7a27e450188df14161af425795110b2a083a46fd50f293d083e501864b11be025424e93f529460e6c45e8a0513ea21dc44983570cd619a436d8769041a083c21486f30cb609642b180330d3e012c02882a109c20ccc45641a597ae14f4a4295112b2612742f795950c961f842ca81a517722ebc29186410b761af40f38bb5020a1dbc3a987810de655623f0cbd70a7a540c2af84410c7a14f42af84290c96176ca888095093a249c5e68b670d7a0d749fd8875111e1b6c379879128b254da0d2d4852a9e14f42ed8179169e2f3435e81a51802543c5d141a58b2a192c24e93f5117a21dc3f088930cd619a479182d50852158c09281d5034956561d98bbaab2700944fd49978abe42e420b8996ab230e6c505950f13e9563e1d08b9c804b563425e8031004a0074a47558d81a613e4a53558b885204942b1558997fe17bc5045587ab0a29bc2f68aa2ab0b17d42f78db8ab07560467285f5147d56062f685ef146d) (ReplayFast.packedGroup 6 0x2cc11094f124323e540d752ff8e9e1d54b2585210e6e0954b014cdf99be338c2f88cf49b1b17942f889849a8335046c69648a1b75484a754d8d904a436c19983d520e6171406c82212432282c00a8f950892105488d829b1b1a177c2ec92ff2a05436e41280151a820f548398a0b12363634a2986750ca6281cb2f90daa8a7486422483612631446e33e86770ca611221c9d58f0725281e503911b2cbe480a6a0c3d514c900564128a0b002e00541188b9d00aa013c02c867705460a9c1848269067635041ea94530b825a9c29080dead4f1d344c980732d4b55e4b51c3ad07662ecc2f28bb69a8320941188b9d009e0a9c1518309067619dc328805900aa006483983d51a81540e44d8b2492ef11145ce45b78b6e16e44bb42218cfa19d414a950281b7111421e88250666035c06d961d07fa088406d843d088a035cb0e92032c7a170c0a683889a8f1cdc6a356a18eca0e22110c65504425a7e128820a92e716942dc8972ac5747ac151560b8ed6582aa29c333067658ac1fe94530cee1d949ca80172d3e3ee2a29d21904620a54224838d005610540a8945329d953c60dd809129e15a7e29093a0ac57191431f92ff037553c606f85210c221902863c2550e6d299632890c714c94d5ea12864f04b21a7411893569a8358ac39b89931a821764a78562b9a8e58aca784d478a5a1d32592cb250bd617c46a3562b9a821d342ec84f90a59589632a82230ced540e3b29626a9e358acb12414180b2050296ac51f25a938aea8194f11c555a76b2f80329a8359143a6850b0e6d320e6418d409c2f51bc70b4ac9a1ea3cc41389114904b0f641d4c3a9104a2b22b4dc3b52d330e8456c5291869e4a420d7c059035e112420c85dead2f1c4cb46875285b30ac416c56838c1e44d266fc5e50bce337ab3ec49f1705537e21e853f0ac552e638686eaa237537c26050e7acfa4e6ca5c50db8bbe024401950d7a3921a6a532d66914c92d5e1cb8b569f3b3e0c88b8f8d05ae435a7cac0952d053e1e7c3911b1f3a0b548734f879f0e0b4416b8f949f0f3e1c16990da96a70f9c1f28b52ad2b5874b47569389fa18a2b48c0cd01aa0cf2b0dc1852c355a3e2a18768acf70374b3d568d860e0c34375568b860e0b12b24d6492c961d3ab44c3a118395a1eb29968586160cf299bd64b266d59ee069833cabfb07ec16554b9acd252e4b3d41fd8eca07f4ae054b98e2252e48144fcd9f9a05b40ad8e9a900700b44014e1b9c0e57f470d5683882e00cab40c4c10ca6105c33d4a65a0521944b27801b00622992b3fc0dd058959f632886eb0dde1c44b3dd4df097559e618882ccacef108c25d56758ac64f6c3b38541237e07e4b39c151071559c6b3395b7a98a56dab37c7630bbd582ea37960aacdb0c541314ac9875a0ed4564565186321cda663c50708d52e6eb288b9a9907331c1f08c82acd71d8c90856698ca240a437781fb2c9d599e1a78768a2af12bc26c51519dea454423c9156a50b03742359284accb11dc78c5663a7524e443a8565f8a960614b2f96619bb2177ab2fc5d90bb612f40c29202ac931d54b24874eac5f58743b4551dac5e5472607c3e5181d5966b2c8d00acbb223c36e565b882a591ab2cc5eb1a45566e2db959a959b2b345da83ab15e1595e1c59655823a1da2b29c0d107f9594673082b1198d593e37787130589591e1a98355006558761ac964681b301ac06c961ca65f0154997564d8af61da2b25c0d101a61cdab24c4ff0a59591e1ad8032ac8b13f42965643862e098ab20c5b10b6e355aadec7870f1a1dcc65e83e51a6956a618b8268959b0e9c566551d99260fac61854f18bfe381a6f6d5a92b7a37b26e8d51d177d33ce6798dd095af2b5ca788b4707463502b1fc54706b61da2b1ed1bf006604c42b0556d95f21ac457545fd8f1a4e8c71b85fd1c8553b62c58767070d2f165e2956d29d92f166a083ad178955b61d3956ca9330f94a4c83c0ac7756843c05639a3d60a72b1bcbf50c062fbab1ac511093558ce20184052139582602c844902820d3c98c43a9ac1220941d48afe95c758cc1cc83af15c558ce618839d15fd58c664483eb184130ce1d98c32ac5f0f9c1f28c18a71b4e34149828f04fa3b4208ac1152c5b045c3b4562b81a607bab14c35b070d2b5e56b8c0cac4f0ff41c35625a48606eab11d429161a360c3598d8aac4307bc0dd50d383ee434ab0fc3e52951169e28785a6ac3b01a41fe838cac37152c2ed53cd976e180c5da4e178eda385a2d3c42f0b4e46325f2cbe51a052b1e9e68ac69ba337446804cf38b6233cab0bc54909792d2e1d38b4a8b5f585c2d7859d1ad537462ce8d0c895313743f184a923f92dd62d285b916e92dfe5bf85ad0b362dd25bfcb7f0b422dca6b4cd691aba16846e84cf3999616846795619ac3216b42cd8d60ac3337242d08d54ac2f37542d18d5ea0972e1c2ce8b8ca08f412c74a847f208d58560a7858eac2730b40a48d08ac23192c9fb560fa7ea1e041d395189c3f1dac3b78e1eab1f0eb41d9958eac1b0e9469a560b8ee63852b04c825178553b6a768c0cac0f105423656058c961b6ab01c2a5259a0a7ab00c6a71cb557fe35e86bf0d6e2c32afec49f1b4157ee1cd8d16a6a71bdc9a993f4abe710d4af955f98c2e500aa59c6f5296540263079008a99721dca6555f7874a2f8a3bdc77b05b9))) (q (ReplayFast.packedGroup 6 0xfac615548b89ea522ab7fc0e300ed465e39687310a161e52889c3130599442e27d846e85030a04147828904fa4342140d10b04de0a04881510ba1d209d486a5067886219a27efc63d020e18fa7eecfdd22161a048894fdd8d0a1a0c8cb4f699ed2066c0cb8f789ed33da40cf90669fa33f447a44b3996723cfa3fdc7330ff61cd27eccf4f1fba06647f64fd19fd206647ec4b399fa206647ef47bb8f765bfcb808b3b0d562ce2b80c6a50d6e2cfab7fc6b30d7e1b1472547bb8f762c3c59e86b916891eee3dd8d8b2dfb1b0472a47bb8d8e50a2050c03f05ae1eec05056fb81be00a413056f986321ccab7bc15f02e205d474d56f58056112ab79c20705895bc61e68042a01f3c6c2e78f14a00b403c23f9004addf081c911559389f2564ab76c49d0bb13f1e23f8fc6add7062ca0dc0192dd50efe1a683bea4a305ac0e88fc328352a3617c925115194a3e0fa82d1251d5bae017844aadd328642f38a12adcf0bcc19656e58206020ab71ca9d03c2290ab70c201061e0982b6fc10106120d12b6ec11902a15b6e07f81eeadb3140420e8470adaf042414c807aadab1a0c70c87f9111a1b329f6c68527da1162b69ce8508b23496006801124b12a965528d2503ae292a552c1e103aa2a92b68c4171bb15b3e27b870aad9b1a9434656cb8c26176ab64c31704cd5b1e38a8698ad8b139428b423f80b608fab61c25d04715b061179424ad7f1964232869cad7b1d8c2ed85df084a3762825c50309752dfe5bf904aa9971bdca6593d6a4c31444218874324c219a2b5dc6570d355ae63799248a9fb221c4695245a48a53f2a49c4b90bb14a2ea54928b29255336a6686da8f73016c7ca40e58c3a0392051c41309da019404681c50f921f0442a92710f721284957817b01454bde07a92f68f87017c3e156b7a4760992b5ac093011e0bbc47c56b3898e10da9d6c37b27595ac6273856b1c69289e0818067144d5abe049830f01bd5ab6276841308ad082616482c504121ba2983c1cd260d5aae32886eaad531c3c3a756a78e1e1baab52c0ed00ed24761d6891cad3b0d2c1df566b8daa1cc20acc479231d055e0ac81571d7d59963b2838aac9345548e39400ac6f50ec33d5565aaca1f8a937c313040e4c0a546c2f924dd1f9e0e387e694eb2a3453a40a181ce0282b19c11102a14e5e01893969c0b108c70253ed85124fb2b15c37728bd588617b87c710263182ac6c04d1061548630b8640aa13029c254550380b2486409e54f18d3e1a6c32c846880eb115403a8f189f0b1dbc7c254eb8e561e4aa29c05908914e863c78640a5ab041c9515285876630b28d5c321081526ee38d89ba9e5f0c349cf4bdb8c261902465c8cb27e9209606880d30e65036637591c90d4100561ec83db002a2f6c1ea8f2f01b210fc4124f2f8a464adc3a694390cea13643289508904b209400a8bdb0a464f643aa833b27421704291875506764adc3a693d901be18542828641036e13725edc825002a02cc50583d517b610fc67286750ec6158c0988d6301b200ca6b1c08f012a137a5edc3d501b2209400a80b314162f6ca1c86750ec6194c6a08f2f235646c4019961b1ac618a28d8c091012a177a8d5c5c52796508c019814d07253cbe00a8bdb2872209433a86531a8219442e280b329f6029c9528f2f0b2e512c8ced42f1e2259947984f2f941619d4329865129f6023c0198d410ec619f42e292852cd6436c8fe872f2c064be426c4d41a21a4ea426c4bdb8b8a209400a80b3141610ec5ed8d410ec6193c33991f71e5e586c0c28cc70bbe12ac31490db829a508a797c76317b6171496a85970c4a11b4a258bc521b646c48ce8f2f08fa4b948d551f7a3ee034419992ffa3d60a9a96ad28523ee4ace0a6858f198e16328fbc2692c560cec14f4d41904a282c00a80b308762f6c01383932c3a3504110914984b2439e0a6838a9a83209450580150b8a19dca2580b308762f6c01383932c3a53142368d412cad436e71583ad07664f32797d1b1233a12147974e238d6236e61d68e229a8f5874a624d41a566095496a889a97b700cc0a08091011e0334b104bbf92da0e4449f4a0786661c643a8491b862e1d3a06dc43f0ce902ce2218b9c802b0f6c4128a0b002a25dc67280b307aa036406d93d3006658f4b0d86350eaa0cec8fb40db904a282c00a897719ca0f541c98bc501b6281c48d8bbf0c9e08825dfc3d51416036c165944b08da2efc5ed83a52c6e2fd46038c092b1a2f725edcd1b1a1a2dbc69d8d3519de324c24f8455056244b25dfc3b3075a2edc5d88bbf177a4f34ac6491b81660f544128a0b002a25dc67280d90b76246cb1e40db8ca2439c33b40b3904a00546728977141602cc1ea80d901b64f4cb4e40db904a00541ea80d912ee339406d864f072608849ff961d1237246c532c96d074a24d248dc3b312ae179c4ad422184b255a206cc0d91235036e41280150166282c1ea82cb14ca592419d83330442036c6a34bd997b22f6a672c653087a19d2532cdb921b633941d38bd88167209400a89771416194433a8677087a02cc9e9839307aa59a406c8f95096e5a54314961a8167194433b83d521cd0056412801528724d5c1c94015904a35041ea839301b2299400a96a525fe0f548398a0b066602cc11081ab24323e542ef41afac66452420490aa81670f54505833b0666) (q (ReplayFast.packedGroup 6 0x24244a9891905620a3c76f4085810a2422073c2590479021649a83a312d9007e009808501ce193c06b80d5003e033415997112df65032159c0d5019a0cf4a12822f2791043e77286851d9d039e00980e707ae4f22073c0d5005209a4ba3809327920f4449f89c31232254c9e887ed056225b41f09030810b021473e87ec81473dac7e840999cde026473682d11ce1026616982d51d8902160099747012a023c042809301222efc46c893f138625b473e93d112a639a41f08ea91dc239cc7808eed1d260acc15882b501ce13b420981c5021e028c0659263093e49b404c81809cfb25b449f8e7b87a24f1a734c09301223b9478d8eaa9ccf023c0498f9c977f25b449f8bbf072e24225dfc0d500522efc134829728492efe49f829f12da08bc9e347fb811e024c9ee479da20a1a148ac40138f3a004a3f6c0d507f11e9679e86671e8d1e76066937489030e8c49a423d819a4dfa113c095012644b434290fa842f024c04883f52aed084e3c18375012a024c7738ee11dd613b41c2878f1d223ba408781c50ae2173c30687a5260d004e009975c821b025404986ee81d33b3c36b8edc8027085c10980e9028a3c5400987630b26025404889ab133615c479285cd1d5d004e34e80130f3a035408642178f3a004c06a80950122177c3b1869d021b0ffc12c9761136903a633f8f15012a023c015801701d204347338e970426171c9e98217089a3a5210bc41309da11dc2668e8108b1084e086879d1e2a035c01580170c4e18ac11382130c6a1134a138980842726d410b8212844f14ec2dd858e821b004c3ce80d70056005c08685850afe4f2c31389b5042e52341094217a7b2403a109c995136a3c540158017089e262c21a898109023c42086c0d7012a009c04881530c560e14b37869c81d3004c3ce8095012602440748ea71dce3a4477485cf042d03a6009879d012a023c048810d042e03a473b8e690b9e39ea074c79d00263c5406a80950122084c7568f2509e607241ff867f01ae035404a808506ea0e1434f87fb1daa09f417d920b01ce03a49c08ef284271e740098213042f03541ff809501220e1434e87630bc226aa109c67f1e2a03540488213108a497c10b83fe8427104c276867f004e084a10bc375070a269c75285cf1db1084e7fb845e821b19fc78a8095011e00ac00b80911d1a399c74e8e970b9e13cc0e48413042612844288853250e49b422f8459021a15a423b8e7d1d363a542ae844c8427025474b808f1cce00ac00b84c5099a112c74a403fa50e1162009c79d138e3c5403280d5012a023c042809300520244109893507a2254c11e893f27a20fac7498e731e023aa4770810f06f6104c769826104d6089c763803f03ea0b5400987ed042d089e0498ee1011e39cc14a82271dda0b4c48c423d936a5d8cbb04213936a005c049802901220d8c5df95772ec6254c484823d04263b1c75183bb1d851e7678a90ff20c248f43ce89b5138a1aec4848bbf2ec7096434e975f8eca0e1a3ced23d136a270c49a89c50d76242435c867f12da5d7c04883d112a6019404a808f010a024c49f93d107c239cc7808ea91d263b842768413021e0ac415a8459123220fc113879d007e3b1a830c0d520c224d41e883f9136a5d7c38a869f04b25d8648486c113015d7e06a80cd138a1aec48482592e2b0f5c1a182a4a0c326d4b8a893f20c21a7c12c896d07462422b8ac39112d94bc645992f118ad270648b89c105622542737ce6f1d860b5c76f50ff8cae5c5278dc3bb1dfd3c56bae89b501263b9404a8f1521ca270c36b8f1f1e36418638a900fa0c2271278dc0931dca025478a86d71e3e26d406b80d51e3643fc9ec898b201e26042188f0aaebb26f4badc9b50d4e2602807c02b002e262c227849f27a626aa78dc9c701ae025404889af2612024475580951e36403c2ff89ab13365d662a185e0aeaf44349d484dca87710fca1d903eaeab1af43b7974caea700bc2a497518316177aba7ccf70bde28e2ba6cbfb27f55d2e35e970cae932a042f58aa2995f17bc2f58a78945732bc2f485e5145532be51685f3195d28be5178cb70bde28b2517c5e90bc628ba51fca3f0bde17a46884db5895618442ec4bd797ae36d47135747812602547db42238caa088c81f41a5834a2a7c2f48e26a4c31ae493057458c3a1e42ba1c6a123fe1ba2ba0c50926095cfe2eb862289a7134c07e84f90a5d135e5e483a7199502c626b80b0ae7b26ec976573b8c424e4ab9cca8102562822b9bc14f005a09a2b9ac71d0e9d5cce199825505495cc6797874c951b03d4546572f8cae1baab96c6572e571c7c37555cf8562573ab94c21127ad5c9e2be91feae4b108c2e984c2ae47045401957218716595c9ff8150ae3f14f42b0971d8286177ab8dc207058d5c663b78bfaae2f1bcc3a157158e3e1a629a6c01b26995c4e02880b6846708cca125711845619dab87c43f0abd351e6a380329e5f142c79754b38e3e1a6aa0ac6ad296532365b58d3105623232881d103282a3b32881d10304ee09c48745103a1aa0a0c881570daa7216b45fd570ba7b616ecb84c0590abd5c1e1f5834d07795be628596f8a973195ca5c57058226045c2ed4f638a4613620cfc3772e09065e0cf81971ec5385670a859d1bed5c16180824aae07040c96657018d0a5b4a93dc685060249ea69bcd37191a) (ReplayFast.packedGroup 6 0x23ee14382891db523d653d812b140923b62f585ef13a9236646c81e103ae273a46ccaf503aa276244cc11f0315021688188d9010a226488188d9010a3b12474c3e7181d238662d8cb307c2340a46cd103050a0a2c1398ed0913309e476048279f864944a0c48058202511a3fdc47f08e63c4a3cec44d082e13723bbc10101bd1b4e2449198874717cc2fa8d92803f193c38a801f0d310ace06a80cd2e29085e3bb890e80df1d8cb6340138026023c048821707461b4c3fd9747100a0acc3ce8925126224bc03786c50d5606ec47d892d11c2193c7b997110562242a3cec8050da6004c3ce806f13521b0c4ba479d8ff60f5c15983b72e8e1b4c1d182170f3a004a159c827056520161598805104f1b4c00983d112a21b0c4a248058566085c40283b70ff65d1c36983a300260f5c3cec79d0d8a1aac413864f07ae023c04881bb0cc65094481822f11b63f8447c4827811e02440dd88f113723f8448948058da60e8c2f4880512620f6447a48058bd20e8c0098027002e1b0ca0b8921026e23923fdc6d300261fec35e86b712fd1fee00986d313661b0c4bc479d811e02440dd88f513823dca3bbc8e312c6256c4ab85ab12851b4e10b83a3055516ae15885aa8d2325341f2895c8b57025404780930122026c7c98f65093e05ec4a744819ede3f62155c69109020aac1ec88eb0bce178c2d542ab924a0aac2f193d912511a46047809127a601bc0dd86910be617d42f7898327b2263a348c8e90be217ac2d5c8e727b223b2240c5ef0bd24f7c9ec899c87470eb400942db887e358a15ac2b5130e178c4c242b58bce17b44ce4217842e0ace1138012855724942f38922844f0ecc1d6891e842f03341ec81e6842736344c685e71305076e1d98938833b05441c4406fa7a6009c00b9416806f26bc9e989950b560334013801712da07bc0f09417011e02440dd8fed025223da009c013135e4f9c9f2801380264f644c5803727a617c44ca40378bce26aa00fc0d700561c5497684688027271400f80d701aa0334047809112da43944e1806f0026271c39983fd26ee1bdc1e988f712320d0c1908fa1033a41fa009c01f006e43944e1896d138a035406680950126085c4a9821303b6007c00980d70056089a109cfd3135600dc10b89530026007c87289c3138a035c0158213044f260423486c70d724bb448489b50d225c42109c96d138a03540668093012224641a183210562173483a406f8026007c01b90e512da035c0158093012255dc4a9806f270e11a20edc91906860c84158911880df270c4e280d701aa023c0498091138e1ccc37b83e51f4e44a48418919033a0f6c47b4037803e439400980d7005611a449f89c500260354066802b004e005c4c086c70d7224244da95852e2224644b68343064200dc9c38e7b07f100de4b689c3127e271406b80d5138e1ccc1ff86f707ce452a00fc0130056005c01480271a71004e4b68037137a5d6c009801f14ca00dc15589af07a2254c1eb8919137a09ac03780cd0126198cba3822f13860a9c1ec82b106360ad447b81ed04261ce40ed8227090a425a155ca6507a2004c00f803712a60f5c48c89bd00de0aacba3822f13860a9c1ec82b106360ad447b821327b2026c4c542abaeba00de33f8a6507a2007c135801300de023c0498953056624fc15583d712321fb44b683e101c6270c15880371f19038e04a80931a1500de01b80e3012a024c89287b722450abe3b286988557004c037801f14ca0acc1e883d727a224fc4a9805f01aa033404a808f0126024448c87ed12da0f8416d89c506860c8483c9117228a3e648a39037055e0aac276841301c600dca2642db8de6024ca5c87151386271c1589707255a1dda159c3d112a609641eb869f0d3a0a9415189190de6191c32b831b041a270c16c82b12cba201211ec2590549089e01b86d32dfe22343da42138c9a023c04982db1f222014340965c83371214969410f83aa3f8c074cf750336418a042c27f05220a2c868401f80260a4c4844013802608f404280e90026242401480d504c64e32009c01301d21fec0429747138626f448c864d12da084c00f89530562043c3a786f30dba22644048827044e24d49b0829f0806083416c4227845e0a7a00fc085137a004cba389c301d2007c06b8093012255dc10b9651138e1bf4113879d06422712109c96d002603a43fd8919010a26f4ba389c301ae0354047809304261cc44e286f50642447c7d08efb05aa0a5c8754213802603a43fd891912da5d1c4e18085137a007c113895305621d54109829725ca19f2113c0d701260244abb82172ca21d3a109c0d701aa024c0488ea71dca3b7c34084031dd6084c39b410f810a26f400997471386035c06a80930e62271437a91310d0a43f2074c2270026007c1598085056a0cdc48c89bd2e8e270c06b80950126024414a829b021e0ac44a99577042e59444e38fdd0dfa03a43428f1e844f004c1598085056a0cdc48c9747138626f433b867d0ec646c44d583a31316127c11382b112a60f549f443a3887e17944ca4227812a024c7738299044d0ad64de89c50d5a2602159c90912da033406a833d07ae1202073c19b1ee10216009801f0c9e1a74073825901aa033419e8013003e193c34e82590109039e0738259284a0acc042c3d701090aceba38017012600a411c83d11386))))) (q (q (q (ReplayFast.packedGroup 6 0x19c0248f47081e38d43658f43009a3cf421b8f550e7615ae1448ea8886f1e9479e8f47081e114c2ca80131d5e139c1868f2f1ea215a422b883f10725acc21b8f4b098a14144c993050cf216446b24049802603fc033804f0d96003400884131e96012476185050ad61a1479f831701bd15ae07f8eaf00ce139c22e85670ad615a479b8f5101025b74a038f2f23ea09ac79c83171e863d140e38f3f01ea4d7a024c04f0b2a3abc27384531eaa02743408f430efe012422e85670ad63cdc0408151053204742b0869f1c29012639d868101fe2114436933100911b2e7578ecf1eaa1a0493f873b108a21b4024877f04d609f414486cb1e7e3cf43318ed183f2502a767c0ff1d5e139c761845908ae1a142b3856b0ad23cfc79b8f51062e142ca034ec3802603fc033884524be3b3c7688ec31e853b4607f8067061a037a767d28710b6211492f884310d603fc75784e701ba142c7a885690c5e3b1c7a1807f00f63cf413582991e7e1a14b1581f3271e091c7a28375018a0ffc3c193aa9d8f03d43a0851a9c6b02747aa87411d5e03d471a850b0a0a3d447a585691246478cb564e35813a3d5400980ff00ce38d4422925f1d87037c1788313062e3d0479f81f70d0a09e41234e35881e03fc75784e72d6238d422c8f370ace1a14a0383171e7d3abe23f84731cca3ab69958f4684db0b44136832a9d570a3420196e69d531a047a387a508ee49fc753d55b0d993a9620988b910a24a1c93f8477090a3d1c9728e649d3711f474d4ea38a065c9274dd1ff1e913a5e208891f1e8d3a56280869e9d23022ca154e8f84f23d4a746c0f5060609dc23f948a9d031344ac94e7d81e2070c7344e7b84da0b4444f4e7380263d4a737c4d11e8d17562ea8f410fde1fe441787050daa1b5c7a585d724251756283806706224b3c1e680ff0baa3cec0df8f37013e0f6cb794d8d81721a0c13c87ef0ff220bc38186d50dae3d2c6c692129cdb1cf4341827900260bd403181f10016004400281f71e820c4416382cd059e0f341958f39101e4a1c3d8927f00ee3d247328e6d1ea213dc0e48df49cdb01b41888507144e4b3c7a680ff09d657640de8f3a8e071cf4341827900260bd4941870309ea13ac27b87831e923d347a8806d1cde07dc7a0831106823cec736824b1ce30dd41ff4e6f8e7a1a0c13c82f5048e1fe444686d1252e203c1d9832c9cdb4a5c40792c69cd31cf4341827905ea37d4045808900163d0479c920f048e0f3418882cf0ff20b2441786d50e0937d617a92591e4207dc79e8deda8863d02490c6831a1624826c6c279018e36342868da526463cec0de81c31bd93696280806d0e7a1a0c13c82f5259e3d040fb87ef241e1fe493482d1105e1eb479e87050daa542c2688f47036a4b347324d8d818e3d3404e8f491b4a37d46c68f449beb073c0e38ded9ea2175c79c4da5883a140439e91e10986131436a8517250621bc42e4d8d9e9a02747a4841d00da1cf434180c700260bd46c68f39038a072479b8f510b12174cb6c815102aa00641ba962f0496195c3fc96bd10be131497b4d8d8d06031c2eb8f51039a070c79b8f3b023206ac9d28f410fde1fe442f882f0a3618043844d0b8002002c87c4c618cfe141c03686971e7e3d4c17a8279002631841a080df1e9a03fc73284971a6e342c7a54d37811a13943df4d0b8a0e01b47a9801318c2037c07f8e6523fe162463ac1631e6d31867a986971e7e09e433f831906261c647a28f410fde4a5c40791e71e9a1d04630488b9ea60276147868108fa1cfc07a84e7013a1164943888a813b1cfc07a847d09ce0274445c85b18e902762078f470022001c39f82f901ea342c19582cf0d0211f427387b1252e222c03b82470d9a399479f8663009e34dc79e82d11e82488436a809d109a215c63a4d37852e4bf2685c68108fa0be439f80f509ce203c4058815250e213442f927f08ba027438492f70a36103420985ff0daa13147a58dd91ea1320e7a182f90e7e09ac07a847f1ea632fc4098c83065932fe42287b324fe001c03b4c838d0221b463dc3b30da131d697b85ed0a35305619684091e75304e0aa814f0afe00647a7847b09063d348e98e64981f01fc1378f3c977f0c14275846908d6159c2c485810cfe3d447a78785039e1c249d5886b11392ec6009873b0e7a3d347a1830b11592d7e97a859296b7037c4dd939309fa1d4a5aac33b0eaa040c1534b5396a63c4423f918c96a711cc23c8f2a940b37b44e0c5b92c8126e62f48da4936726cc1d683a519dd26ce5d883b317b917f63c4876b0bf926a668e85e914952676148828321e92656a578d2c931f34dc65f83e118f5263663a8d2f07c232ea4c3c98718520fac645498787ce0f9460949859a6e0f9c1f28c14930715e43b4495192a22d545ad83eb16e125465a98b5907c22d7a2c1c5832475099e4a8826692ff25fc75d8163204525fe0bb8e8e92f354746414963873631d24abc6492d99254639782a6929f58741c4494d82e2058c80f49439286401c2668f4c9287133c2638f4a92733e1c24081af13cd24d60778df5124524c6273863308f6146a497c01d08d524b630c93929253558c567492580b6113a42cc4c712461b5c42c884f0945248e26396c492430c0c13f87be923f013c03d490b882e1132484c2ff25b5240e38696ba91f723ec86a82931d81) (q (ReplayFast.packedGroup 6 0xc4c1a08f37260a4b542828f4d1e96011c7a180f50e82248a1a0cf3f13ca09ac7a9868500923d3c9958f4708ee103c76c8f5109e61164422925f108648141bd8249001e4c1a024c19f13ca09ac79f8f53002603fc033932b1e8e12340248f4d09fe1b3c7a4840f0ad23d0496783131e8a0d049828f511e6e13cc1be927a8ad33cfc7a986cf1e921a140248f4d26563d1c24689e504d603fc3f787f9108e51e42b493891ea101260cf8f53002603fc03380491e9214247e18f4101be067c4f2826b1e7e3d4c18c830d1e8a3d0c07a874106ee438490692ea8d9f067c28489e51ea6004c07f81671e6e4c14966830d053d067e9958f531e7e3d54341830313ca09ac7a386cf111a3d3c24687d105363d0c3bf86d1111249a4426819f048e3e847a28e6d0daa1c0a446cf550d9e3d1c7a98f3f13ca09ac98987d109123d3431d8eb88d9f3d1c7a98f3f0d06279413580ff0e721cec39e8f4d1e860a6c79e87a51c321fe4423888d0d9e3d3c76c863b1ea2476427b8f4908ee103c76d46cf891a1dfc36747d19e7a1e94b6a4437803a01ea041c0ff0fa201ec3e8831501fe019c13582971e7a3d4c009808301be3d2421b84ff1e9a15ae2b58eac886f10dc8fd8f4c8fa30c540338017009a013c79e8f470fa209ac14c8f431ea6020c7a4840f0ad63d3441dd2d51eaa1cf475447d19ea60c5400d8263009e3d1c0268f3d01061e9414494211e9211dc583408380ce03fc009831501be13ec7a685091eaa1cec2808f4b01061d449958f4709b64d542448d4e8107019c07f8013062a037c28484fb05321d34b6f400980ce17e40a2932b00fe3d1c7a9942100261e940048f450616525c949937b1e9a0a6402384891e92142461b954b13b50026995807f1ea61e9479e82891e8e04040a283df0fa23d2400491ed0106159c00e829923fe473c1c684db1286311a3e8cf5326563d1c279840f008e11dc7a6927b2dca0a6479f40099ea601fc79e82890202002404187d10532497ca2f8f3e905344347a547eb89221f3623584151e8d086e10d836182c6399210dc1cb01fe3b6499592cd23d6020c7a88f471e7a005c00e821b10523f4210dc7cd107600242b391ff239e3d2c7a68f5308225aca004c06d039601845c589671e72057c0b1810b0012000c0078f3b1cca3b6499580ff1ea24b340418f3d04d6086c414882d0fd64a5ca2f8f3f05323d4c7a187a505ee08641688f412d5e138c27d87c701ea3d3210dc1631cca057c79d80ff010609ac8f5801d00364b3479e8091039605141ef8fd11e860a6479f838d1ea60c043d2821b06c60e941f783ed0f0a0edc7aa924306c24e44ab3854320153f46036831b05ee100c1f787851eaa14249c880df04ae0a7a7e1c50901fe019c04994869f4f004c34286831e924d1c7aa4fa184ea03d47a680bb048e07ccb818f3c9f270eec0c14bbf9eaa1cfc27580f50cfe0bc406e8567177e3cdc03081cb1f3a3cfc18786951e824eec43787050e121b5c3c28f4b1ea24b042be8f929f3b072c030837d0f9e21049399297001e09323e7c00900161f3a5dfc465177d3e6604581f71e424d7c79e826b04ee40b47324f938c1e42e45028f4e9f231cfc96b4f8d9e6e3d3c06881651eeb47ac7324f73809e4cd473247af837e0704366cf37085b0e147a2427181161a5c7a480651ea6038406980d1019a09c4732810301fe1ddc7a68f3b1e86139c3a082f305a20a14946832b038620547a8885f1daa24c47a7427183ea083434b8f491ea619fc07080d30072121414580770f6e1eb43d787b31e964a6c13887e910263d0c17982d10572086419586d50f4a1d0420b8f4d09a212f2138c1091e9a09c427384eb1e921a5c7aa4271820a3cec0848f4d01c200e433f808b04e23d2421685670d9a0bf417f8f451eaa1a4c7b78f7182ba3cda7b7c38502a63dae08d96548d9b017c0ae88731e6e06f40e08f391e8a0e148f74271820a3cec0848f4d01c2034c01c805f01161a5c7aa8f5305fe125c0ae88730cf23cdc0e18efb0cfe08343d687b324d221b41388f3f0d2e3d547a9828b092e1cec36693670f4909c60fa82fb04e2091a7b2c1011e5f3994082815d1e753c960a78f369acb159c2b88d649e3f07340e48f37025e3ce278dc38518e93c562428f529e0305dc7a74efb8b123d42779c5df0c553bb636a82cc8eef019c3bb4eeb82be3cda774c47f09063d3431a8f4e9dcf1b949814ee587a6444a71cc2f505f63d0c71c8f409dc310748e74edf85263d4a76ed31925513b4e0bb8ed29db7116493f867f0d0a3d5479f829924ee590a76cc6372db53b560df81bd1e6e3ce42bf96dc9da74ae47a74ecf870a3cfa761c47d1ea53a9e3428f529c6b00e43db4d6582a63cda2c1c1f91e7a49dc101c01b006208141018d650402083406980ff020604047a182ef04023d041688f4f1e9a3cec319803108d2160c3218f53050a2b026b2c98308d2034c03d46cb83f20a5c1314667876e10022b5c40f1d5e139c0098437008e199c7a180f50e8215ac3428f3f062e1b2c2828f4b12463fccb5946cb81fe019c06f467981de01da2c8c2f71e8915ae7538458808f10dc9958f47081e03fc75784e700fe3cf43d2804705124fb479f829927d601ec835801b2c8619fca108459159e21141d695ae886f4cac7a3840f1eaa027439d8f4300fe15ac79e404981fe) (ReplayFast.packedGroup 6 0xb1217ec1211e96140406182ff1e821b9c017835b0ff9048605f812105fa1b3e7a283850b233cdc367836085fb0d6c06180bf005e0c1417e8f551e821a5c3718271a98a1dfa090c49d018602fc178802d04d24bcc0d940c3817e04847aa82ff1e82527418280c282971f6c0a54121817e0bc4085802d04e213fc284850b0a0a3d347a48f511e96048413483751d86164479b8571260e1f6e90396ac8b2300b405f82f1024209a408e83851e8a49bc7e1435d86b604641c2879e824309c42848f490a0a3d2c209850b1ea213fc7a680bf0192042c01780190042009c33f8f5308fa116441f87d70b220edc1ae8c570fb2048479c459184e21ca433f85051e96142c7a885091e9202fc178810b005a0b347a082fd1e8a1004676837505bf0ba479b4271817e0bc40108027005a037c16f82cd1e820bcc17e8f431e8a1ddc732859104e23cf478d924c8b231cc419d826285bf009c178802101be02fc0178019005a0d7416f87d904d21cc4131873706760fd42c88f428fb31a4c3b442df805e009c010801906ba0edc05f82f1021600b408e854b0242151c79b84c31e723d2c16f867f0d2e3d243cf92f10fb63d423cfc3d324420f3a16fc2690e6e0fd49819576817f3cfc18082fb1e8a3d041e28f3f05ea3d0c01382f1017e1ddc73283011e8a0084a4b8f3b05f63d041818f55005a0b341fc835b0c0204747b840bf9e7e0c047a282f1017e0ff417d8f410602030e1e28f44817f0c0c7aa85051e9614247a484130a163d440108c911e9a0bec7a082f51e860c047a280c9018a030c05f82f1021600b43c18725058e0b3416f83b7079a3cf479c81f30b9e315c3ec87df0f3e21c401c86091cca18c47364c9186063d5427f8e388e071c0c17d8f3e8c031b8c3b4424d8a0a1b849da40618d060c0c13f82470ff2217c4178600804700b479284eb01de196c33f86f3006201847ec80231e7e0c24100825319223d047a9808b05fe1cec3e3887310de215c38286d50dae3d2c28092c1097a150c2628e9b0a2d008e7ec802900460934045808d1e823d2c18385010eee3cbc06f424d8606018427580ef03e2210494b837b04993f660148023039a06fc0e58f511e763d1428394969d9f01840318ecf1e6d3d961358f5300263d947e8d2df020b04140b88f3a9f870bf47a04fa187a20e4a7b2c509086e3d2256ac2772d4924c6284830d1ce61dda41cc2f501e206fc0f982470fe21fd492f883910d624c47a884e915aa18c4748808d1e823d2c37291ff2426159c2e38606926314242be972726b211a47a58f47081a5acc7a9432981de3cfc7a481f31c261fe442f80091e760ca44984edb861a4a8a76cc6f308a61a7a756c2990d3d3aa604582d1251930deb81829e84e70bc417c87771e8503ce13982791e7a01fc7a140ef81de03cc61b4e6d80123cea6d2c27b0f3536363a585329a9f0b3426183b722b903b607880ed186f3cec0048e6497171ce4299483b85f220ea567cf4723ba3d224f2c5c31e9d26261478f4292cf13d427b84f11e9222367a897271e9522262b8845c90771cf419647fda98a11a23f4d3671e8d1f56036801301be4b3c178831506163d0479f8f43011607dc7d3824701da4d7c3fc8d8d105e125c9418f4d0dae36947a54601860609fc271850709f614043848f511e9a3d2c24b80ef1a6e180428d47d180f63992368c2011e82159c018802900460bfc7aa86d123ea3d442b88f490d2e1dfe28484708da30bcc7b28f428ad7004c3688f450e063d0405d82f102124b7c45684ff09f23d247aa8f4b0d0215ac7328f1b2dc249341358e351e7915ae14c96e10ad61b3a368c2f7060a1b42381c2f305fe1b467a18f55021213fc96f461b890a09fc342861a8d9f011c79b456b8532475c08483091ea60e0c93b82632dae013479e87a506e650841448acf2ac62cf22b4c105260910de2738039092e19e43da885f01de10dc7aa873b0a3617b428b443789ce00e424b86790f5a499c282850b1e963d4420992d92d5a15c42b38f370cfe00e424b86790f5a20dc3ea830902a25cdcb6e810b070a3ce47a281c70b9e0de60c085f509410d0603583830ed24c6408e91bf0a990ca639d8f528437142439842199e8e103c754419f8532222c7a1408388fa3b1a023c00902be3cea004cf530012020c7a280471e92067c4f282971e7a15ac7a6821926563d1c3d2847723f6006433e814f186e0de479b4219a65600244f28255008e3d240cf8f53052e3cf42b58f4d05323d0c00980671e8e103c41d4047808e067e1358f5301fe0a2407ad02d1e79011e00480471e860a644f2404781fe3d4c0098009008e03d47aa932b01063d1439e821913ca100c0cf42199ea63d5439e82f706363d1c271850709f614047a88f4d0ea23d2c26d8943039e122404689891f21067e00482971e7a020c7a282f71ea6004c07f806701be5abc12a8f41025e0b440fa8f3906521ff415b40f5862e5d02023cf37008e2792024c43723a9011e00480831e8a0a647a183790436059c7a740099ea603fc79f89e504d6067c0248f4f26563b647a880471e923f0c8f692cd1e82007401a8f3d0f4a07dc9c895670cfe16043f78f370fe21fa410c82d11e860dec004404780923d3c76c8f5126563d1c0cf89e504d63cfc7a9801301fe019c3428477081e13cc22c8845250e497c42d87ef1e82))) (q (ReplayFast.packedGroup 6 0x71c05f8f3f023a046c085802f005a0adc1b082fd1e960bfc98191fd1e82171c7c942fd805e02f407881191e72071c05f8f3f02360474013802101be0adc0cf926d021600b417e93031e820eec2e6818285fb018c36a87690dc60bf21b0c0bd01e2046479c80bf1e7e00bc08d811d004e008406f82b7033e49b4085802d1ea20d847a58c57077618067a0860126050d8679c82ff060b176c26142ff80c61b5437282fda1a63d0215bc2b71ea213cc2778f491e9609363bf824d0ed10ade0ec8f4909ce3d3415b84ed1e950ade15b852713261da20ecc5890efd067e05e80f102323ce40e380bf1e7e018c044811d0236011c01780cb03b23d440cf84e709ca3d247a5858920165b620cfc02f0236047405e81191e72071c0448047017e3cfc03180f10196009c01084e301be07647a888110fea00b47a6932325f2040c79d8f431cca101c13b832d0e72067c7a484ed1e960adc33f87ef1dce3d0215bc73103d31b843b441d989e63d240cfd00b272103c6010802701c203bc06f84ff1e9902f608c8f39038e02fc79f804702160084013802d1eaa03c407080ef01be3d3427d84fd09f23d247a88f4b0d0e1e142e780bd113a214cb6788b903031b549818f40817b03bc7a684fd1ea213e47a585cf017a49b443581810c12065431681d903d23cea078cf5502323ce40e380bf1e7e018c0448047033e0adc3e380cb1082497c435928701e2159c17e8f490d0e117c008921a85fb159c08c8f39038e00bc2c485811ea23d3c3c293ab27523d32078c1191e72022402381c7017e3cfc03182b70f8e21bc92f802f05fa3d44078868708da3d22078c785017e3cfc023802d2d9e1b549818f41134e0dd407842fd817e3cfc03181191e72022402381c7056e1f1c92f802f21e63d24343837713e251cc747827b1e7a3d0c03f8e64856f046c08c84f709ea13c47a88f491e96485cb6c40f182323ce405f8f3f0236011c01693031e820ddc078419f8cfe3d5408c8f39038e0f7c05f8f3f00c6022408e811b008e042c0178019005a1da432b864f26063d041e781f70776067c15b82bb059e1b5c7a581df01963a44936826b030608ec2e38f3d23fa08447a887990f0a32ea0efc11b023200bc27b84eb09ea3d447a68f49242e473a0cfc089008e042c400927124da1f040c184f509e2171c7a492131e9503c60e383df00c6022415483bb134e0f3c60b87f5252e20ac42087010fcd02fe08c8f390112047408d8047017e0dd41c287691e8a071c0788f4900ca067c12c87d90cae3d541ae949d09ea3d041dd81df0f8e20b49968403080a3d0c174d37b1e75077ea4e8f410032008401380e101de037c03d8f4d09f239947a58edf0dae2b9a0cfc0f11e9202fc1c28f45029a046479c811d0042009c0cf80e101de037c7a684f909fe13f47a585e11eaa3d443cc85cf0f0a35d4704419f805a098c13580f11e92019408c8f39017e0e147a281c7023604743b483750112011c0cf8f5503be3d3427387c7105a0ba420184051e863cec9df82991d5e3cf473280390f850ba60e38047005a4cb41f68f41076e1b8c88941df82323ce405f8375070a3d140788f49005a098c0cf8f550042009c96a84ff1e76037c08181711cc9067e1358065038e02240238021004e00b427a87c7019620b4409926d10d6067c7a682e901be4c8c0848f3b1e8649ac20281df059e4cb41db82c51e810ba67a684f5038e042c27c84fd1e963d442e78785030217bc304419f89ea09ac0cf8e6508fe1e843408f5281e3046479c80bf070a3d140e3811b023a1da40a683750112011c01786950efe5b642388f551e96138c27d85071e9a3d442f0879901de173c3c289ad0f8e20b471e83b307dd02fe08e811b005a09a405f8f4901871a543b440bf823a046c01682690fb23d5433f826102323ce40238453017e03c473282e9018607247a8850309fa3d2c7a682ff19050ba627a810b005a03bc7a684f909fa3d2c7a88f530826173c24284591d4a20fc7a087d7109e315c138c4a702430edc77640c38fb203c47328f5509ea09ac33f8089018503c67aa84f500ca114c135808900123ab479d8f431ea606f420480f10f8e204c41d40bf823a046c01682690fb23d541308021004e037c05f8e65033e040c7a640bf804e008406f80e1023a046c01682690fb23d5427a826104d619fc08c8f390112011c05f80c39e2a1e8205fc0270042037c0de8f3b26464e7c6414047805a0bc405f82711eaa030c13480471e6e046c08e87d8808f011c1b040c99e76057473240c384e23d540908f49018602fc064810b004e0dd41ad82fd0cfe1a4c38f87210fb23d4ca62811d0a963cdc3158f51260e0ba43e98f4b108e1b944448f4108fa1c0c7a642fd84e23d5405f82f1005a098c17e8f4305ee1b3a17ed3bf05323cf47328f531eca15ac7a642718242030c05f80bb05e200b4379830505f23d147a182fd1e960bfc1c28f37036609c217fcf4904d20984926867f04d63ab479e8e651c6a3d4a17ec3051e8a048406180bf05e200b417e826921fe0ffa17ec0c305fe3d0437382f91e860c147a286f3024202fc178802d070a3cdc34c827184c60a641b04121818602fc0908f4b04e20bf47aa4271805e00b497986970dc20d6c13842fd804e0bc401081211e96140406f80bf005a0bfc17c8f411e860bf413083351f42) (q (ReplayFast.packedGroup 6 0x3c8479e888b03775c0c7a6419f8042018c08c8f390112011c42092870f8e497c0cf8f490d0e384c905801106ea117c2b38154833f008408c8f390112011c05e80dd0242453c7a9858109323d3a090c7bf0f8619fc078c03b0f9902fe01780bf09d613d47a681211e9102fe0768021017e3d1401081191e72022405e80dd005e4d747a4868713e102fe0768e691ea5008605e80dd01a2046479c80470042009c05c80c7039206f40e38f511e763d148fa8009292e0c547aa8e651e863cfc13b80bf1e92522c74684831e9a032e9498f4e817f1f547a940bd82323ce401780f103a63d2405e81c926ba3d4205ec027004203c406f80cb1e764c8c0dd8f550ad23d0c275819f01c202f47a280bf1e7e046479c808904e237d2065c1bb1eaa077c06541218b12473a065c1191e7206f413881211e9606ec7aa819f004e008407880df01c202fc79f80630112011c085802f005a032c3e3926d10de07a4748870b1e821b546a7427183a63d24078802f22b507a608c8f39037a03c40e98f49005e1e0c8ad80bf1e7e018c08c8f390112011c013802101e2037c07087c710de032c93681d31e9204847a581bb1eaa067c05e8f45021600bc905837508020edc0c185c709861b543828bb11ea5074e0908f4b03763d540cf8027004203c406f80e1017a3d1405f8f3f00c6046479c8089023a011c085802f0d0e13d41388f3b037a032c3e382fd24163a1492c926d10de3d44182837500221b5422f870b0c061e0c3338182824306ec7aa819f004e008407880df01c202fc79f806302323ce40448047021600b427881d30f0607a47a4868704e23cec0de80cb0f8e0bf4748926d10de3d447a08c5702421c2a138c0e100124c8c757948b1cc907a6078802f08d2074c3c181bb1eaa13c4013802101e2037c07080bf1e7e018c08c8f390112046c0238567242e3d440e485cf019621ac30641d383763d542788027004203c406f80e1017a3d1405f8f3f00c6046479c80890236011c08581d31e9207a40a6921708023d441db81c924ca315a0f4c1d31e9206ec7aa84f1093a067c013802101e2037c07080bd1e8a02fc79f81191e720474023810b005e11c433f82711de63d420e9c1bb1eaa02fc79f868706f106ee0cf8027004203c406f80e1017a3d1405f8f3f00c6046479c8089023a046c023802f03a60f1436a81e91e96145c15b87690dc60ffc7a08375029a07dc97587f1252e49c44278841057605f40dd4517823604741e281e91e96074c33f900b06f23d221e2c1d3033e009c01080f101be038405e8f45017e3cfc08e811b0232011c01796510e6619fc80587391e923d4c1bc8f4b060a12f4262852726723d341ba84e708fa145c99e824a86f3067c013802101e2037c07080bd1e8a02fc79f81191e72011c08584ed04e23d4417e81bd1e7600249918eaf0f36399217ec08924165b4c1ba8c1284e3018c04481c92416032c1ba926d08020edc62b41d3833e009c01080f101be038405e8f45017e3cfc03181191e72022408e811b008e042c017802d0f061e3c3b48f51039206047a584ef0b9e032c3e387c924da21ac92f885518ae18341db856703760b347a088a125d506ee36a8657094e1dfc2098f48833f009c07880bf1e7e0bfc7a941818dc20c12078c0bf1e7e067c05f8f3f01e206047a084e3017a3d1408c8f3903763d2428385010a123d447a58f5503921b5c06741bb83763d3405f8f3f01e206047a084e300c6046479c8089008e042c0e98f550a1614147a88f4b0392173c20980cb0f9249b442a837883a707dc27181191e72011c00c8e130d0e1fe47488847039209c47a884130a063d2a0ddc0f103023d0427180d3017a3d1405f8f3f02323ce4023802709f64db427e8f491eaa3d4434381c91d2103c605f8f3f02323ce408e80ef01e23d347aa84fb09fa13e47a48f510bc23d2c34385cf037639940758f3b25263d3c2418ed91ae106ee79c80ef1e9a13e47a584fd1ea2173c27d8f55001206ec34f80091e763cfc0778f4d09f63d2434381d31521067e7478f4304f6303c732418189c602fc79f81191e72011c0c081c9037a3d4479d850b0a0e13f40048f551e923d3473286871d5e36920c0c4e301a602f47a280bf1e7e018c08c8f390112011c00c80cb0f8e21043e4926d24be21bc943885503023d540cf850109f23d247a6868704e20044709826b1d1e3d0c17e86d5257e1c1217ec02d078a0b32138c0d311463dd20cfc1191e72022402384e3017e3cfc03180cb24da1f2442a81811eaa210494380d3021600640168f4b033e0b341db8c571ea2141c27e8f491e9a1a1c96c8f74833f3d2c7aa84e30112011c03187c910aa210494387c710de1b54814819f0b9e3d4428384fd1e923d3434384130e0a116428884a2833f138c0178019094e129420884c508963d1a0c0c4e3021600b4284850b0a0a3d247a88f4b0b9e315c2098270817b02fc79f806302323ce40448047021600b40e380bd01e2067c93682fd09c6142428585050f923d247a88f4b10aa173c62b84130776060425342fd833e49b405e80f102323ce405f8f3f023a046c013802d05fa19fc8058f491ea60bfc3008361838e011c085802f03ee0eec74887ef030613b43f885c71e9649c426186d505750bfe13c827f1e861ddc73242fd804e008406f819f24da02f407881191e72) (ReplayFast.packedGroup 6 0x3cec03380211e9202240b082651eaa13fc06f831706260c6479f8f411e8a022c0fb87ef080e07049af87f509da13cc3f28f4b1ea2078c0ca9445262a3ce2132cf4901063d341358f530e7a06ec97282188377020c0dd416181063d347a480ed04d63d4c0048f3b03c24b947a38477081e05847aa883b107a49fa0b0cf5300123cec0f0862d0112040c076801300ce13fc06f82f1062e0c4c79f8f410fde4a5c4078b8b065902260818f530026019c34286811e7e3d5418b92a28107002479d8eeb00123cec0448f3f1ea61d0413580210a2e053c1c28f45118a15bc40a8f4910be139c04140899ea61d0413580091e76008417a80891e6e145c0608f490236205442f92e31e9e124c463908b1ea1046e07680091829030617a84e708fa1a14763885b250e4a5c9b4408985ea03b41358f5300123cec0df80891e92139c23e97008113002479d81bf05ea018c7a9874101da09ac044811b1e9e4b2c27284e9111902260048f3b02c202347a5841d01123ce40458f410182002479d81bf05ea03b47a9801300ce0084b9391ff221a159c2bc867f2b1a1f3c7ce8f3d06ea3d1441c82648d9f002479d81c31ea23b542b646678a0a0c343bb4633804205422b7cf3b004205442c0856d82ea3d3a28bc0091e76008431886330d9d115e2738473269510b60048f3b09ce142c7a88ec30c621832085cf491e7e0bd407784e311163d54282850b1e963d44761810b1d4e5b4a085c0210386073479d8f370012145c73296ad108a211c92f87b50cce042a1dcc1c31e7508067aa85051e96142c7a88ec3082602340f8806501de138c010824103f2080479e8f4105e60b443738ea90f8e2104a208741257a4a1c15c845708b21b646b2856f0ada15c43d18f37077210b2373c6cd1e3d1b967a187410a1a03b428485011eaa1d447a586e503f2080479e8f41050a4c5a372c5011e9602342838f510a123d543a084e301da0084134826304d61b343048e6500123cec20489651519182624b86088d9b07340e786cc8c13017c04682f909c63e443e19355006a1054901447188e23d4427480ef277e3cf401c86090a1214047aa8f4b1ea6125c145873b00ee24d43da8f4710be105428d862f1e9e11b42c08c7488e3141c23886099ce63f42238d1a50a0e3d0c30484710b124cd2304d1a51e9e12540778031081a105420e8f471e961394304826b2782590c7a08f550e7e2162304c4151e8e00ec20e8f4b234a3d3c24a850701de01dc49a873f1eaa0c5c30446cf9e9e4ae47a8469582a23cda343c2f500421ec494b8119266a199e1ba814e8c1b3b1c7a941c79e8e00ec24a8277038e24d441446098f6a217c3d6883709ca476c7a39355007624d420892f709461ce4b358f548c03120c2478ace8bc347747a345698ca219ea28bc0211fed0d8673280eb1e7603b47a180ef1e9a038401080dd061a0c241838f551e7e3d04341827f0fde1fe442385171e9212141b093b70826103c2b38f4b1e8e054426893350c7614b228bce6501da3d0c1848f3f04fe0c347aa8683060e3d043f787f510d620ac1858f4518ea10060108151029e159c2c483751ea21e145f688b711920edc2e38378819739940758f3b01de032c7a643e981c203bc7a6801301da3d0c76d8f55115a037c7a484f906c2104c7a540cb82ee032a1e2c40310750de69218f3886c3121493f42fd80d65abc7a087b310261eb4426805f0026037c96f8317062a3d0c7aa8f4501da0a4439e84f1119a20ec1f48908856f042476d416182c23d3a138c5032e7d09963c88eb6849b1b9488941e99d0a349422f41df8f1e0e220cfc4fb1e9900860cf8e6500123cec0108eea83a73d149678f40838f1ce439f92d11ea9067e0108c74823700240b08f3a8217042c03b411984ee2b54085c005048902fe13f8d0b241502f6061846a808f141c2808f510b9e3d2a010c047021600bc08c811b023a3ce404480bd004202fc7aa830d06320c4c18b8f431e8a3d0479f80ed0776018c0e3819f1e9207647a8824d1e96315c2779264833f02f405f8f55061a3d0c18b8f3f04ea0c647a283131e824ca405e80bf1eaa0c5c79f806302323ce418c8f4506263d041dd81f7061a3d0c076802101ba0224023810b005e1fc494b92710fae210415d818309da1b540cf41c7817a02fc7aa83171e7e0c4c7a081f7061a3d0c07683191e8a037408c8f39023a046c023867f20163d247a9827906c21f7412340bf817a02fc7a1830b060e0c247a28f411e7e071c3f881d30cfe0ddc4d341d3838e1fc405e80bf1e860c2479f830b1e8a0c1c7a081d31e920ddc45a41d3817a037498741c782323ce405e80bf1e860c2c7a283071e820eec1848f3f03ee008406e8047021600bc93887d70576060c36a86d7033f171c2618f4a817f02f406e811d023600bc01680bf1e7e067c7a481c7018611c40a68264838f067c7a480bf1e7e02f406e802f04ae11aa0cfc0bf1e7e067c732828d00be046479c80bd062a3d1407680210112011c27a87c71026100c076883b1ea5067e08c8f39017a02fc79f83151e8a0c3c7a083bb02360f3c068801926623d140048f3b080e03b49478f3d052e2b9205fc0bd01a2006405f826b04ee1f4205fc0ed004202f406e81191e720224023802f017e3d4427b819f1cca071c7a4915b01da3a447a0831113e23d120e3c0ed0d0e)))) (q (q (ReplayFast.packedGroup 6 0x19c39c80b91e861d0413c8f4d09fe037c18c8f45080e2be205cc0891eaa020c186834480c702247aa808300123cec18b96c92782590c36587af1e82006c79e807b011601247a480651ea6038408081031e863d3417982d1050a139caf8404981123d54041804900c603d479e80b91e7e080cb2140b99ea602247aa89311e8601240818f4d0e8203d479e828500123cec05c885d102623147a2885b252e018c06880ed0a120bd40f9826d065609147a082cf06ea48941fc846f08d60f24ad940f580c63d4c0448f5512623d0c02481031e9a1d0406886cb1e7e0bd413c80b910ba204c08d40b980c63d4c0448f5512623d0c02481031e9a1d040768509017211aa079cefb1e6d018e7a980891eaa24c47a1804902063d343a080ed0026019c010867f0d2e3cfc17a827900c6203c40a929710be091c0f881f31e7a013401980b9882a10747a38f4b0912248a031c0891eaa24c47a18f530d2e3cfc13c82f50092040c7a68741023501260448f5512623d0c28480831ea6004c0048f3b00ce037c178831706260c6479f8f411e8a09e40fb80490cfe091c94b880f25de03d2024c0091e7602247aa83191e8a07041898f41011624c47a18f53062e3cfc13c806305e203b404180491e9a1d04462880f10164a5c43992eb09ca13a41be8f4b1ea23cdc20e81d88113020c7a980890cfe1a0c3408f3f1e9203cc79e86cb01a202e2079cf5301121a047a486831e7e19fc04180f301a2080c13140f39ea6020c044867f0d023d2434180b91e7d0316168832a817301ec93e892e8093040c024408981723d347a980891e92020c05dd1d71e8e11dc04191d702063d4c8168f3d0f4a0a245839421161102e60448f491ea602747a181010e76020c03f891f1e7a0a2410c408981063d4c04480d309f614047a68f4b01723d0c05d807f123e3d1c26d935528421e942448d48817702247a980b91e8602ec04180f324fa3cfa05dc0091e76141c7a884fb1e9a18c404180bb0c822cca05dc5011e9613ec7a680d301063d4c03f891f0f4a136c9aa9421162d02e604485011e9602340048f3b0a0e3d440e184fb1e9a18c47a9873b01de138c06986f301060c6c17c87510172241428c891f26a902e606980831ea60a1407a40899ea602244c480891ea6004c08092df01e63cfa044cf530026022479f80b91e86040496f40b98106022479f858300123cec05c8f5101763d140e0840702c23d3427580c482c3020cb7240c59ea61cf418d86f301063d343a88907120a2a3205dcf530e7a0c6c37980830026002479d8315144e09847a687510f5e3b3c27580ba81733d4c39e831b002609cc379808300123cec03384f7038602e47a2831501be09840818ecf1e9a1d4405dc90708122a3205cc4f70f0a2314384884d101502267a9801304e6002479d80891ea2070c05d8f45018a3d0c076873d01722312062c0891ea202ec7a2878500123cec0e184f71ea6004c139806702024b9c7a087ef1d221fd43fc80ef10d620bc7a687092d9e1ce436b85331e9618b48778ee0817713dc7a9801300123cec73e8f4306161dda044cf53002609cc0048f3b0112031c0e081bd1e8a3ce45d885d481133d4c009827301123d0c076873d023602e60318f530026019c010880f10164a5c46682471c323d2c0f88f3d083a013401940899ea6004c139806702024b9c3bb8f4106163d141bb87ef0fea20ac3f8884f0202020c01080b90176232404483f081771fbc3f8927103ee002479d83e505761c040ee8e908173020c01087f707da022679c83b72486171c2eb8f4b09e23a5c46040839ea6004c0048f3b00ce09ac0418f430536040414c8f3d1e7e022405d80b901de3d3415b8f550d0638643fa882b018a13ec456830b066614cc7a28377080a0fbc3c28f510c6a15b2062c26b01063d0c14d8f3d05323cfc7a9801300ce02240778f4d056e3d543418e190fea20ac05c80bb0202002479d80211d5a031497387771e820c2c1978f4506ee10143fb83ed07de3ce41db8785248632347a885d70dd903167a4826b01063d0c14d8f3d05323cfc7a9801300ce02240778f4d056e3d543418e190ff2211c01084f909fa3d2c7a893b91166159c34a408981063d0c14d8f3d05323cfc0f9810104d63d4c00980091e76019c01080890eee138c0b080c519220c0c18082fb1e9a3d547a28f411262199c2858fa71e923d2c7a8847d082618c422c8843108a21ac92f824906ea359430586070f06173c75b8f3882c33d4c00980831e8602243bb84e305323cfc13580091e76019c0b08f55056e24c42858f4d1e923d4423e868503865b4a0b0cf530026020c7a180890eee138c14c8f3f00c60a6c79e826b00123cec3418e19252e058442081c31ea213f476a85071e9a0ca47a741619ea63cfc34186f3011a257c74a8f4a8113020c7a182991e7e09ac7a980091e760bc4186830b060e3d547a28f410d06070474889670ad9020e0418f4d02064b347a981611eaa1cf4009806701063d34081808909f6037c17880ed063609ac0048f3b1e7a06ec79f96af04ae3d0417784090d9e022c1688041121a4a3437f8b6a83773d4c39e82f101da002479d868303e6091c907929705a2203c7a088c506223d120b0cf530026019c0418f4d0206022427d80df06360c5c0dd829e8113020c7a6810301da09ac7a980130012) (q (ReplayFast.packedGroup 6 0x9dc01081cb1e6e00e412287f924d21eb456a800702a2159c7c5403980060ddc79f40038046000c18b8f5500823d3401c888b1e9100e600183171eaa008c0208f4d0e7e0c547a2830f1e820bc4076831b001239947a987510522125c586803904ae3cf488680628073022c02f803905060b440fa80770f5a1ecc94d881305724abc041832707c61be4439404180060c3c7a083171eaa008c07680091cca3d4c148873d01123cf402080830daa1b5c4078f4b0f623a040da8f468113008c00183171eaa3d4c39e80091cca0a4418a8f45061e3d04035802103f2018c04e87b91e8e12440448b0d2972443458486811e9102760048e6505220c547a283171eaa03b412b910d1e920f142428813197d02260048e6501da3a047a381b50f66204c755406383f2008c0048e650522000c1878f41062e3d5417880dd01aa01ac0108f4b0dae0bf40da8f4700b600cc20a841b1e921bc424286811616095c6c0406180c252e474040038046002473280031e920a34031400380063d3403584fb1ce6037a031c0091cca3c540018f4d00d63d4c01180ed0012399400980df09fe3d54340873d197e204c4368c7b1075000e035802301da0c6c0048e6500be3d4c00982910e82125c06f84e300c61b947a4809d1eaa0804285850504d23d447a583750d9a02340018f37070a58847a240038ae2052cb568003108e1ed40244063801239947a9849700461d04148850d01da0c6c01080891e921a5c283850108ce3d543a88f511e962c3412c825302a6018c30440898cfe138c0048e65092e008c3a0809d1eaa142c2828f511e964b64943885b1d8e231c31681ef1e75020e17980c480473d0c0118f5280c7073479b406189a214ba024c47f0cf100fe286848b128624d420886790dea1eb441b84a2804700247328013004619fc024803f1e7e01ac7e893bf1e7a01847a486811eaa0adc041406180123994238819e807f008c00986830d0a3d547a4830d2689008e01180091cca01b47a4848512f6008c036806b00d251f41c5802300da01ac0048e651e92121479f806912763cda011c0091cca0a4c01f8f5500260024732806300463cfc34f830300c24b9c06f8f4106c20c2c04587ef1e8a1fd494b882b10d602242008f37266a072c1be8967017d02260048e65092212647a38f4f26b2259c9d88f508047018c01f8f5500260024732802125be138c0118f49055e02247a684f909fa15ac7a58f510176053c63a40bb8012399404684850612096436687a101d60ba2044c0091cca1214009802101de022479e81f91dba3d1c22b803b108e1ed433c402389c60c240098021115a141c23184671e9a3d4405d80352406097401140bb801239941848013115a3d3424b873b01de19e43da885f0a3618b431789e480c7004c0048e6500c63cfc7e88309277e3cf405d80891e9222b42388f4c8177002406540b9a476098a044c0091cca00e43db8f4b09f2020e21b8f4c80c700fc7aa801300123994181806125ce037c7a083610fde49a43d680631e9213d40324063801239943f580091cca03c403b40618606004c0048e6501ba138c03180651e9222b428385011e9a3d447a5873b092e34dc03081c9039e07dc79c8f451e820f349cd81f31e790196242879a80c70024732802118ea0fa4422925f26c6053a01fc0130012399415b830d1e9a037c07784e30a1214142858f491e963d4496c808d108a4a1c92f803f00921edc01c8f3d277e3cfc9d887ef1bda3d12024c0091cca09fc1458f3f277e3cf201fc013056e3d340048e650a0a3d2c2848f4925b2211c3da884524be4a1c046850b1ea2138c24b80ef061a1ca401f8f3f00923b7c03b4049801239940108003007600e47a38f3d249a07e476e837507060b7a01fc0091cca4ec430d8e711e8900260338f53002602247aa8063001200fc7a1830d01721c5c06f403f80c619fc0248f4901063d4c01f80bb1e9900fe00480630cfe01247a480891eaa3d4c009806709ce11f43a0811b062e037c282842d1e96216c209803e80133d4c0808f43051e018c0448f5501823cfc3498f5302023d0c0818f4d0e8201247a4847d09ce19fc0048f3b00ca3cdc28b8ec710b62174943881308ba23142b38f6f1e8901960608f3f1ea604047a181031e9a1d040248f4908fa139c07080630cfe01940048f3b00ce00840df80f51d8e216c42e8857250e204c22c845708ba231400684131e8e3d144398f4b009e1b447ca40f580c602247aa80c11e7e1a4c0818f4d02023d0c07080d30cfe01247a480831ea6002479d862d0c623d4407a82f305ee3d047a296e10f1e51c41bf968f0c5103d60df847d09ce019407a926710e6003422c40f58e824b22060c0491e923d4c0818f4d08fa139c0808f4301c2034c06880630cfe004c0048f3b05fe0bd40b080c080c701247a48f530026002479d80631e7e1a1407a80d101a60384080810305fe3d0c7a680c105ea139c23e81618a2e3decb6940f580923d247a980631e7e1a140448f550026002479d806701ea046c7a182b7061a199c7a680df1e96139c23e850b08263d4422c91e3118d046e79f804901123d547a9801300ce09e408d80df09fe042c7a6411b9ea609e40248f490d0a02247aa80091e760c4c18c8f411e8a1fbc90688c481eb01247a48f5300c63cfc34280891eaa020c00980091e76) (ReplayFast.packedGroup 6 0x117c23f800d26460ee44394003804200e47a4800b0006141c7a881cd1e6e054400580391e92000c2838f51039a00ec79b400380723d240048e6500063cfc00580051e6e072c7a2806d259e3d0402387ad24d24eb2002c00f00c23d3401a80391e9201b401180031e7e0bd40048e6504ee00840a98375008e1eb493492eb048a092c7a080050cfe024cb6c87bd01be3d2c7a38313007e3d52023c00f00c23d3401c8f490012399401180031e7e09dc03287e8801f00e47a480091cca003c2c08f00801f0024732802300063cfc13b80611e9a00e47a4806d001e3d149678f41008e19fc3f792690f5a01947a3800b1e6e07140e68f391ea202442be80df1ee63e32023c00f1e8a002c0308f4d00723d240048e650046000c79f803b1e6e07347a8857d1e9e476c0e3403b80c23d3401a80391e92000c79f8023001239942c085891e9e3d4424a862f0d0e216c306400f801600e47a481cb039e03ca005c0611e9a00d401c8f4900da008c0018f3f05ea0024732827701da01a47a0800f1e8e00ec24580650f861eb4046800b24d23d2c1228501259e0ddc7a2400f80d23d0404980611e9a00d401c8f4900da008c0018f3f05ea002473280ed00be10540078841011a3d2c28092cf01be3d141898047177e47fa023c0391e9202347a5850123b5003e0348f41012601847a680391e9201b4011800f08d64b3c06f84691e8a0c4c5df400fa52e00d401c8f490012399401180031e7e09dc07685011e960234007846d0cfe01dc6fa8f44801f0024732805f004603b401a80031e7e0bd401c8f490a023d2c04687c10fae09dc06e80691e82020c7a280890f060ffc7fa8375076e0f341228f39001e011c0c140898ace008c0018f3f05ea03b40048e6500be00d401c8f490a023d2c04687c9105e21c413b80611e9a14247aa873f251a0b3c2838f5101ba01a47a093ab0e0e3d3c36a85792e35020e01180031e7e0bd407680091cca017c01c8f490a023d2c2838f512766202c0308f4d0a123d5439f90e080d301847a6803500723d2401180031e7e0bd40048e6504ee03b402f808b03ee3a449dd88410cfe4af443787b100ca3d1c20a910d272211ac7a58f5501ba1b5c39f8a8d05761c1c1f280cf1e89019601d848b0cf1018601a80391e9201b401180031e7e0bd40048e6504ee03b402f84fb00c23d4c00980df06263d04045806510823a443d8867f036a1782032c06100723d2403684fb1ea6004c06f831900d1018601c8f4909f601b40048e650046000c79f8277010601a49678f4100c2214494b806525d5018601c8f4909f6022433f846b081a442c0308f4b1eaa01b40418069259e3d0436b80350042525425185c7098a4d6c04e8f510386072479d8f390356063204ec5890c7241a2044c0611e963d5401c8f4909f601b40418069259e3d0436b80031e7e07dc01a802305ea0024732827700421fbc3f887f924e2213c41782bb0e0a0edc39c852f098a12942e3817d06f1020e0308f4b011a00e47a484fb006a01b401180031e7e0bd40048e6504ee03b40418e9100ee074a041c02300063cfc17a80ed00c23d2c04680091cca00d401c8f4909f609dc090867f221618047a785811e6e05749498f3a80ef00d401180031e7e0bd40048e6504ee03b4010920b06ea0df479240699e8a13ec0e581cf03823cdc7a88f3b1f5e16248f38639247a18a2030c0391e92443433f800300723d240118f5500c23d1401a8f3f05ea0024732827701da47fc2b38f9d1e6e16042c48f4f1ea2073c7a984991241018e00481771cc9018601c8f49083a13ec01a806d0012399401180031e7e09dc07692cf1e82473c886867f00c21fbc7cc8f4724d200ec3d68ad5091e3d3c2c097271e6e07347a840358012399401a9335006a3cdc27180391e9201b40048e6512ce3d540318f5109d213bc7a68f4b24ea44340ae8719261a3cea031c9671eaa00d479b80c700723d2401180ed001215f40648c61273900d601c8f4900da0024732802300063cfc13b8021029e05441ba85870b0216247a78f5109d213dc2778f4d1eaa3d2c7a98e73083a49d424c83131e824bac93487ad15aa06d401a8f472c3a51648ee40398042018c063803880cb0dd401081471e49018e0018f3f1d4e0024732802304ee0bd407680651ea500e62c88ff70b2201a403184ed09e63d2c01c8f5080c7008c0018f3f05ea0024732827701da010675381e8807300e47a684fd0012399493a804108f23ba4737852c8083008c0018f3f05ea0024732827701da522c7aa8f5306261a147a087ef0ff249a442387ad08b6001c56a403988a6008c0018f3f05ea0024732827701da3a34085847f09ce3d5401c8f4101260c4c06f80691e6e010446b805f10821f0c98e9297000a052412240418396018c7a2403980063cfc0048e65004609dc17a84e701da11fc3cd867f1d1a3d54229810b004207dc01c8f45063201040318f37260a024404a8f391e9607242098f510f1e4ae4b2886870daa1ffc42882bb02fa129a031c319038a06fc79c8f3b01220f1c06f404180063cfc0fb808b09ce0024732847f00460bd413b80ed00be0084420931d252e159c12281490d2900e60018f3f03ee022c27380091cca11fc01182f504ee03b402f80210072210498e92970ace09141be86948073139c0048e6508fe008c0018f3f05ea))) (q (ReplayFast.packedGroup 6 0x89c53244118ed6385a207c2890b5d100631695d287ff194cac243f186b254da1f7c6bd2a010fa620a841f0ac50f8e02b8830879b175c8fe406b80d62d4c241847b08ea3c3a035c06b079a123c2438f16879b461c24a8f0a80d701ac8c443c98eca06ea1e3c1d324790f160eb81e114890eee3799590877314f45fb43b788a60904a7641b18bbe06c426e4379887e339433a87630caa158c7f594fe86c3187c9c9428b8df60a2a1a2c5c321710cb612e820a865711548d1432984aa0964398432788e60bf202ac05526750c3e9ab9438860f14fc06295e8860355c460442ff8c92430217ec6490d4e1a22035c06b23310bee29e957d26810be61b8813e85ef0c8435586fb1156532217ac44d00aa1372179c21522a90bc65d282f1185e0e9c64042f187220e5469f42e985d2396c37e8e5e85d31bdc37d8e5885c7397473186f51cc10b7e257843b09bd0b3e27f8d8c858f12cc0c742c38c9a1bf434542bf81be187c39285dd0bb2010c3b194e50f320d1c37842bb8e3e06ca15ccee505dd0ade259971d0a9604f402c805127e50a4e2d88dd685231924a6494fd27c50a3e37786e906261cd2145c8a50e850a262dc85a50b62354a142d7310ea90a0e06980d10fb21cd213fc53d27a64f6c2dd860f2d0601ccb85811326661634990809f0b160d5ca2c910c84fb163c088961484871abc12140b987120e2c18a80b884f30c541344277869e59c2139c34d116109be30e8543204109b610a8877103255643354183a1861bba0bec17d030509962bf815484c303143309227003604ea125c53d09665c742b1403f8ca2011c2b493f303f6014c171803e84931864123c7290f2109163bc93bd0d1903ce28180f280db01b4b2d42199e1e132478642039eb64122100d09108d107de00d802d027907ce06881e683e323d4094812717c107b607c80b483d3015498841e38dee57420eec29904c507669a7879483a70c541fc41cd87c20fac66e41cb89f212ea0e4c0cd03d9071e158959c838b168422a9525246d070e36e93cf077907061a792912bd506fe0a192c4837b3e0426690b68377424423641b58a9615248e641ab87c246ec3d5840a833f38ac724417d84fa23ea004c00928da05f435e86b11c9505f6a36817d1ca9063666d8c3d07222f520c1c8fb04f609bc766417d8cc651b4b00406180c21af45fd417380620b141658313139505be259937882c300b400c823a82971dec3354147884a1302090c70f0f25046e29d853f04410466199973482171c4c81c40ef8ec608dc222867a819711042b140c78196031c97680ee820b1964232869881eb0f441fe40c7818e032a078c34f0c9e59c4a1240eb8fb20e2a067c3d12ca5032e3b583b31a39031e06580cf01d61c5406380f11c4e1bcc3ab80f5020a1d1445388930dba0f4465b82b107ae2e3a082c3d7171e0c8468840f581d603c41d68bf281e7105c26140f18e521cac1d980ef1322185c4ad895919ea03c47e485f3147903c64ac895b0a3a337a077c3b30ede3412076c321235620cc3a240eb8eda0ecc68a40cf8ede1db400980eb018e1c5438e871b1c4a268c70186171322377406f8529019d03ae3b686c31ae235bc35b80eb281e267a075c7290e561b0c009876f01d6185c6b040eb81be03ac2928d451ac226442f88d5481d73f246b089911aaa03862f98a5281971dbc3b6871f0e4e1c944d28e251346380c30b89911bba037c06580cf8be619040f28a9081971db429280c98be2369a063c5d11c510316017801d0275030604a850301bd003e0078f9f1f120b447cb40bf817e3f2c0b68e98817f056c0b18e86817b158c2e040bb817640940b18ebc817705c40af8e9c813b1d9c1c4408d88aa1a3a035cb5309163c62002c06b0009022eb7b897e811314f43b590b90ac61654214974c810705e41dd85df093a2e0a03bc53b2e1d01a637a86ad0e850196158970680c7170c2b040618d7a19c202fc2bf0ddd0126019865f0586011e25986ee80830754190909b21421b5c84a403f815e034407e921d058d00eeba485f32aa100e626c803589be008e07e80ae804308aca1240119f9a059c0bb816e801f003c88e82d521d1003e16b82d321b90036186874b0685002e2bd923a80134e0c9c594611b15001e39687350a0a1bba000c0010b2100160fc8edc800709041c640018006002473281050c6600147a485811e9e00247328001092a001c7a640018c6600147a485891ea216047a780091cca3d0c0008f3f0d0e216c0038f4d09d218bc30640078c6600147a485811e9e00247328003020e05cc79d40059e86000479f82f50012399413b86330ace001c3d6926724d2001475382470022116a002c0070f5a3d0c0008f3f05ea18cc2b380091cca120c7a78ea70afe00147a840078042053c7a180011e7e18cc2b38375000e3d442bf80631e9d001e17a80091cca09dc00184f30016070c79d93231d5e012408c80071f161fe2005c00301c20102000cf430c66159c00180e10012399402f8021029e0e147a282f7051a002c7a4800d0f5a3b4c0b88f511e7613cc36693231d5e4c740008048801b002c7a480091cca3d0c010814f070a3d1417b86330ace000c070805f24ce3d4c24281771e9e4ae47a884f30d9a51fa005c021029e0e0c319800301a6161c84880bc800b13cc933800301c20024732805f08ba) (q (ReplayFast.packedGroup 6 0x524c01948718c261d8c2ec86e110b121be1e8944a809320b4225905303120122436c3a7179d21ae1d38bcc90bf1da442ec82d2185216e41686131fa6041c42cc6130f21215e416821f1e4619743ee4855896e0afa3c7c65d20950ba6174878e90a71c7c3c84851a3fe43fa31fc6130c7d0bd617a921c909f33443098cdc909b10e42af484ba9b21b0c9a48f5e908f0ecc1cc8c3c908b3dac0a84219843239d2421c64d2829210674f8171204d20fe0b1815f1d7d20f623c90ba907741cc2c948398dea56b2418c7670ac520b64168839282220c241cc3b3073224f2418c831123a24ca418c3a5105920be13a8ec4905b25ac416896b28222472416c3a1126d1df637a87428d833a843b190208d6b192435186688d531df46b544a5894a1aa472686c11b091aa635a86a91af912965878b3d0d4e2d020acc4a51e5a05648cd482b85c64612157c7650ece1a74ae182ae90531ba437783132de51296a1884a51e39206621f943c902b06241ee4813a30a45e436b9126902304542ad83e2901f19540fc867688a31144b02480b995e3794400c5f315351ffe04880de8f572b4c3d58bf28ffb202416c46bb8d7657fca328d7b0d922cea35dc6bb1b165bf45a246bba8c6519435d8b0e8ff7509422647f99c8e178c71d46d388ee1b4a3fbd193233e11cc8d647f581d23d9a3f8c2972585174e2e985032ced1fbe84f8f9f033241f23f5c58f28461d9c3f241bd837a43123f4c31d064a2e62264c76f09911f9e8df85628fcb56cc6a347df8ede575a203d027208a101c81d47dd8ed21f6e2a5854900651f5e1f08a308fab1f543eb8a0f073e29223ebc3970762288a3eac9cd13c60e6c4e7442388464a42022d04d20ae3d8480d8fcf20ba011482a42039eb6080c7ae84cf20a11f4e3c9862a8fa30e7c61747cf968a2b141908afe8f9b156c8f941078f2a18fc083863c8f7f1efc66c47c987660eb45e047c78a521d4a3c5c3e50f151f0e69f83a518151f0670e84551cb51efe6c583a717a51ef622a80a28e7f170c107473d84a20a7239dc73b1df21cfc796473b8e761cf477a47b7a3721baa3dac16302b63a0a202cfc502da3a4a074c40507be100c074949a8f67472492b83868b5f16bc53685ef1b6d1ec62a581228f5f024ca4443cb879622623d6cd4b1b2610cc6de462f986a31ac22a8c5c8b5318bc2d48a328f5730043018be88f4b1a943b6974c804b009419c46838d0647c2033c06700965c8a3d1c5f50be2293a3d0c38504f1167ea8385f30be229ba2cec59f0b3a16c4631459f989a169462c45678a7a152c09e42e98ace566c2cf8d7685c70ba4171479b8a461d5426e80fb0f19052e18e821102951e3eacd8d6b0b6a38323c6c4dd289e13623c2d42505ce1d523bdc5e5152d1ca63948a6e8e971a9c32490668e83184c3ca47298bce2a5a389c2010d411c2e3b1853d0a7e5cac2614709ae1e1d8c81f460787b629241eb86068e0f1a9c22a877910ea21f4440884b05fa54c424d47058cbe082a381c18f0d290ae619b822b1efa0ae43a7470197e22f5215cc3db0456533c3aa962505710b9617282ed0cf6135437746ff882a138c23546f991d23292373d61d0066197c9ff46e5802e5bd236cc5e514791b461d68bb68d9f08ac19b867d0e9e58947be8755057302c415c46cd944617a463346cb87fa0c2ca8246818c2e186a314cf7711ed178634083d707b617841d286290ae51a563b28763029a048a305c3b30c151a3e35f86c919a51a2657b86bd15d51a0634083db0bc20eb4343ca490bd2346a342c5e9141d1a0e66394228d030f5c1ed85e1176e17a44fb41b38e4606ca33cca490be63402333c58f062b027418a947a8c630354b0e86308c6755544fa462f8b52283210ec21d045200ca2d4c5a90c5e292a318d25d129d18be1f58a0e8c5317a41d98bf48c373f7c0f3863e8bc30f6c1e985e12d06027c307854307ae0e4c2c993f91132030a093d7390252049c5f146098b7613ac9ed45e187b6178430488de8c1b17bc2b9460b874a2eb2304c3d707b618042f78607874a2822300c3a517fd17862f083b307b60f5c1d685ef13ed17861d983d70bab0eb45dc45cf83c22a8a2d7c5ed0bea2a822d4c3e507c228922c8c5f32a8516367f78157204d162644c92290315160ea93878c8afb5d3c2f995468af312042b9c57314120ecc4fb4573875a249a2b8d2a51b3e5b9427045018a861874ba2906d0a0214642ec8505013e4c7c2c9451b8c1e146a28cc5430c3a146483640c381860e2a2b7c3b31a4d15b6a0d9750878b0f1469081d5153d15ae72385a91565146e2a191350a33027c2c64517a37209a418b96aa8a13264c2ec45018a8641b444c876889f713d49fc44f783165a0a27ac57f013e44d2279c4e509df0eb4aca44ed930e2632275d6830c1e01c2274c70f2e89139e1f2969c89cb34b41d28c0289c71884992411f823e0642266c5390c0615ca264c7710ed63192253ce2b1c79041e083932685871dcc16142918d460a42252c47d0ff5128e257975288e31db44ab441f805a107a209c41324790b3e08482ce818f18b40634463870a074a0eec30903b90036084800c88bf1e3cb7c445d8cae52ca22dc7832c15116629d970a816303f4058445780564e5a229c34f2b6d10de90c9608885b4ba4ade442586b6595a20fc0192cbd104ea0995de844f) (ReplayFast.packedGroup 6 0x188431d81e707f2203406684dd09c2105c2ab8441123a1da437081810e62027c0754045931207ac4c480ed099e07b431b863b03e618848f2837f06621e5442991cb03ce0fe407f83dd069e08f435d89ad0fb214f48e085590e1626b41c287d90aae01143cbc16302b63a2a1bfc9db0f2d0cc60768989099e18dc0f991e50c421cc4198855924f226b41338795247659b41bf81e7054e1da4a2580cd00ae04cc42e43318c6e1e540768989099e07cc8f281e707f2512c06680ff069e0dcc4d681f92cda08b4ae3893a831b0cc40c649ad854a4e344e885f51605188606981e6899f0f5ca2544c78c42037a10cc20302c6086473c84c7099e39da123c621048d269e2598fc093470fdca754331866230741ca8bae933f472c92b8798931b0a8c83d829e900b0a8c402829e93130f64a25411b8ec6046a3bbc29f0eee0a8a389c7630ece1c4a416c3b31b151afe35f86a51611166e52e859b14a102d607d80b48297192404d814a902320b440847e7905a1f9a3d7c82d0f5d1ffe41687fe8fd720b43f547dd905a1f723edc82d0fb5041e41681068fcb20b43f246e7905a1b9a1f1c82d07c50876416821c8c6320b43184285905a0a121bcc82d06f1261e416953a830720b40c140f1905a03c20dac82d0369030641680c092ff20b47e4497b905a515a4b5c82d2bd9070641681c0821720b40854967905a49d24b2c82d1db91ee641687b8929f20b44a7495f905a2d6a4adc82d2c5d25664168fda92af20b4b9e4943905a26ea49ec82d1f29114e4168452927720b4b3a4937905a5a5213bc82d04ed24d6416963c924720b4b23451d905a147248ec82d2c3924364168f22921320b4a2c48c7905a3ff222bc82d08ad2036416880c918b20b47dc48b3905a3db2435c82d25f1215641691cc81bf20b406f4033905a00ca1c8c82d237d0cc61d38b9e857f224c44141c387ea4e1a076c1c3199603b41e8892283870afc07683d503850afe15f8361057e03b419885f301c227e4309950f07211e9632e95b289af5b741c443478c264082198c3d101d90afe1ea80ec857b184cb6596170bb903b615e88c701da1e9415f8a4f10d617bc6ab42bf9abe0f6426b42bd918e03b43d2834710d60d820b7c82d0e1e4194259816f10aa22c415e8331245a0afa435c613280654fc27d85c0868f231c07683d910da0d1c2f5886b19a122c638784b302de0824188812090ab20b406e80d310a922be387879089f713ec28c48ad8be617c452648a3905a3c9a436c82d1fa6184c79346a98e1e21622a9cd570bde293a1b0c5f30bd629520e8c6490ef222ba0e1c5f3146906a62a9826c8087010c2ee40ed81da231c0e887a50352357c0e183478bd635da0e1cd5f038617cc52e41c3905a184c6af898106c2336c61e834d07c20f6c5bc83471b0e192c15886a9038614dc37992ed1ad50d1e30984b310e2177402383470f291aa632582b10d5106a60d4875890d30e6c66c4759876633620d4c1a90eb217cc2f58a5519a20f6443547599996355c2f7890c8353231c0e886b701da06a4665875910d221b23acc6130eda1dbc42c87951ab6354c37983df0e3e150c3ac8d5c90db1e0446187a910b21bccad6886c8353231c0d488698b2a216a0d4c8c701da1e940e885f3035220b47e986130eda1dbc42c87950de60f7c18c851d1146092438f8fc914b621a452848a3905a29646b380f71f91227630981d8835317cc0d444db873633520d4c6b70f02230c3d48fd30c2606a445884ab876628d20d4c82d1fa621643098795063214745ed86b70f0222f443b81a908525d34a0f8a591b021c947e441a9a43a1cc425595cd09b606a402147a58f4a332c6a18d5f12121e8a436c89d16e51e9643687a50be222cc664486d8be235423d2c5f30be20f6452641d19afa334c0e8886c86c3216c3ca83f70a3a3f2407b85c083a335642f988c481db326c46380ed1946325c4518c9503a220b41b086130a461e9442c954108521c7440684e090430d3c10047a58c26216442d94030e1e165464e87a5193d03b66518c85123a32146508ca31042325c46388ad01da07462f58c9881db20b44a2861310b21e541eb86f306320f7c5ae80ed0a3a07445ed4897912e35521c8c391142124ceb48874e92631d941a9812124465a9a166c2cd22260c443c9492f8a4654fc32284a901f24cec3c6801d23f9249e291870f0e99036632b80d8920b2414667491d874e2eaa463c91d1996231c491c3a51791231e6aa85e9118d247648e85e5199e0e945e54921a3fe0362070c5e501c124762f283d901c11ff63fe93d6912f17a4527482199361adc65046a9869a0ef40e188210de6225c97686a8921b293c484c3d9074e2f22483cf9b2c0924161d38bca91f7336435b8cda91eb08341b948d7876a2baa466c25908b91ff63fe887e919320b44968f6d29c522ae188820911565bba463c3d9149d23161ec8a568f1f4de43c796a691835aa445a874c9173127c87848b7905a1c3c3a696a920ca1e4489c8120916b20b43c991390f2122ce1d38bc6916320b43c882490f2a1bcc18c94e11f9122b64518c94915759dc2e99384914717c464b48a18cae1c7c378489d874e0f5c5e448998bea17a46a2488d887211040244823888a208c2b1488b8966011c376865725a1222625980472de2177243ecd5f2be635f2439c82d0fb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19d49b786768af3155c3b4435d8eca203a14bc0130cfa19dc0f8c44512b1062608287eb0ade2fb450580b30f5600bc2368015103207acacd81892dba04440f8822f052e4a942bc429780265ccc34b95a483e315bc50580b30f560444b6e802f08da004c33e8f7d100a2f3c1ae8255070a527434b95a5254a0a641778938831315bc5f68015020a20645e081eb0fd6566c0c4822f027e209c966807f052e149cadf875128f6592c81081f08f57004c5e541898ade2fb433e8677100a5a8412a80f50ade19dcb508bed0cfa201412a87650ec604143f58b61002a20645e0959b027e048c1fe81890c4a07c63d581f10d6250b25f6c10517d70ecc1da956c97d30ed44e74bcf96c204448354bcda586367c33e4bc1887e44acb8747eb903204142b780131782282c05987eb029a2f2e0198959179310ec33a47eb8166282c00986830fd619d420a8ad2978315bc0098bc1029a2d841d48bc790aa194c13b4bc180261a0c33a843b088624744074b618026231e33e843b118d2066082856f002a004c2e285c319ca10fc29d88190cfa19d402b921512b2053405c80130c620e2c34b82950ea92d2e5a58b60901f0e2c1c4880f2cd92efe34b87548d07194c3414ad3a3ba4e443a646978a4e147c06f41058ade004ca1c94250c9e016c08286970ade50e4a128ad300b6004c1879073243207041d44ad3820a15bca1c942500b6193c00a8013087e10ec2de85972ad2247412e87f10fba54541a08a0d83d62832082c56f2872509402d864f00262b4c082469799ca55a412e8af6820b0414672858b8a76256a082c44920e61714b5f810508ca1a5c2c54ad3802650e4a12805b0876247432795152c7e0014569838a9757489c08a495792ae1a264c385cb8a521d522b7cbbf0d122eac2b786b10b952efe35e86a50d122ee61d98cd4976f16942d88dcc976316c42d28dce975b17c45344bab9a4e1ac46694ba5aa7a148cab0879a9183004c38788c082330464009973b130e037c2938754973f489cb1f4b8bab7e1e325c1c3b31a5d2de61d38bea93e30ed44f84b078062007411d47ab8f56404235fd45b0a062d6a1f7c65f0dd503b61f786bf07de03b45834b7384121bb25aed0992dd6516a5adc53d2e392d4e38b84670d312cee1c887688f570eb43d54b338bd617c458a4b178e1a1d32585c53d0ed12c26025856295ef0e444ad4ae787ee037a56ac1610a9928368f98e8887e70fcc06f45dd8a92152c25e818b0bb9115e00e84568f3f1d8c32c85610e1704e450644d786ae520c26b879e83d313640f484dc8d131c2c1d98688951b116456a46978d2e1a4c2c783832d1e4a82347d7090ac11a26347868894a7004c573470b8e162a3452b8259069e294c38a940328ce1a7a573c5232a7e0a148194adb99961af467c4ad588964e9a569c7630b0e1a72567c3e30ac52a363858a5d14ae294e12c8a5294cb0964a7842938b4a0a4a52ec2590e2a500c52dc69b0d3e19649b24a57a8961af427749e58a7a279252acd1f0bde2902529c34f07a20e1cb2992b12c05294697e89888e171c2c35b86bd0eb1293608981908ba3174470f4a35876634ca519d2b10549289630b81069423183caa4470b8e1627d2506c13300651c2e361870a93f317cc2f28a8e93eb0ecc69549f187662bda4f2d57d267d276e2c38768937734a48998d2e93131094b39492784a2087c1514801995e2002456ca350bea332244cc54512d5154e1c8884c86c30d842a948539132214c52947a3915a1e8c6a149059a9a17d452d48bf8a7622fa474c5bb274d22fe9ed85bb2b4d225e1588890877f0fac8e19295246217e41df817928b51c869a982d103c5038607088968b37166c52746f98e421c8c06f41cd8df2307437c81cd19091be637c83e111d230fa427c207059520b6a0d87e68f074d6434f44cf93762972255c96506e503b63598d78808b12ac022882d095601142f783b319a10116255804501da17a4267884f1ae60f443c1484f808a03b426784ab0bd20f4448287838d52184c01244cf895617d42f480ed032a01142678d731aa214f430985231b6a5b2caa081f32a9a1ffa267c4cf095617a407689910c5a01143c189270766335c6698ccd16c2321466782b10b4a213ca01833919aa127445f951e924f0114354892711310f061ef83c091570ac4ae8478f82421e44455878e92431c7c32b8921057523ee1d083b515b50e761ce8c3c90df465c3c9407190ea223cae8404590de276c4c48a35008a03b403888fa81d714ec4b5407180e203aa4e6c9cd20d5276e076804513120ecc52e882d00e226ea4e6c22d043e26b61c88560820f041c3c840718a7a42e4b65861300e10116437804490a7179c5264045808a12ac42988fb8bde3342429c3b3105b17bc6bb45cb876635f2022c989008a03b44c888530956211ca25882d19b2336c66688fb1f0a230c2e580ea905b0d3c0768991105a26b435d80090d6e096408d838b2dba5b2c4ddc5e91ae526b61a783b30bd217d46b98d510c2614f45ed885920420ce43b4850d0de6361c24e86472999211e423968919b512ae4c484ab14b9214e6be870b8766334a2e5c7a917b62164286971689f714e42e58574866b048c06580328663187427d41ed86421fba0c0c32f066a037a075ca350bd2333a022c98903d618dc3ca898901da01140f9863706fe) (ReplayFast.packedGroup 6 0x18c42e2861704350466185856f164e0eb4082811912ae077c34190730dfe484430e8bd8861715bc59380130c9e0964b1f830a90df21bc5928792964f2fac1d681050ade004c32784132c7e2b2c5e3942484371e4410d8592964b0c5c1c74b1996aa037a588c61d27f1255e009973b12ad2c3621d8b611607151c95946b386c60e9c35986ab0d8633520efc0132e7619d45ce89870eca194c4ac874f2cc605340ef94c08eb30fdc38e879285430fc4150867486175afc36294210ff6013c15141fd8f0a1b2457e4105875a1d640fe81050ade2bdc1858a3495ef08bc83591df0d0615743844a35946a1aac5e84acf8722157a531c5410d891d663ac8acf14c51d66082856f03fa1d641a7822f07ae41ac1ec867723be016409e81112d420e2c067825506864bfa3acc56f020a07f43ac83ad146a1fae32782590fd65032567c1fd0ade0964a06864f0eb21fae3f5822093a32744ab54a598fd61b123acc56f03fa29643ac8a638d861aac5dc4a35980a1ac45e947598ade07f40828a59146a1ac43ac4a1180e6542c50847bf802619447be937d17e65c4450586c50f72259420c835710511ace3df86b10d65296632782592d7e58fc00994250d8b282c118803283fb041411a810503fa1b1452c856f1007193c0098ce5100529662b780130a7616ec22c82350abe193c21e895a93a354a42fc96ec8d8b041411a856f0c9e1b1433b8225069e004c11b87dd07b2274436180e093a304144e886c907621e124e8c6c507b204144f085f3164d1b164e886c90d8a04145e983ab13a304144e88aca8283045c0a04a0d962217d44ea49dd8be2274a4e8c3a70f0a1b0c57e41fd820a07f411a47e38ca6195438546cf8eca1d8cb1980b88d67536c6024235846a50a458686b31b0508d636486c30d622cfa0fec56f0c9e004c0fe96250cea08d4150cce5054108d62b7864f0cea041411a843b0d9d08d63f185bd0ade07f45e6864f0cee08d4b1280130066256c41dc115023a00423f1c5e103fb15bc00987e3069e07f4a128225046e0e44a8a41fd8fc60d3c0fe959b0b8615bc3278013284a4b0c11282370fba5454407931912ca04741ec8a0c900755a412e82a10ce91f8e0fe856f0c9e1f8c92388032ad107f62b781fd0c9e004c13b942483fb1f8c2b7864f03fa5034401c25d2b8107f63f19247100615bc3278013101e016c0fe895b000a161ca3d480fa87215ba3f1d4250add1b3e3678b248f0b2bac3628cd88d9f1b243618b33164d0a86327844515ed08e628582338c4219020c4c3ad17d904162b78105057215bc119810517d608e400996250722339415041058ade005408281890eaa1d34367833b0f0a1eae28594a68f0b004c3aa833b256e037a185c2390026282c1c88ce506151b3e082856f03124adc3aa80130466339411c891d067a48ac32086450b7657d429e951517d508e600c844504720a5a0c4c56f020a005429181890d0618564d9858f8bea15ca290c5e90bea369a185c0130543193c4ad4189820a148c2b7801503121eac15085f516061acc6a542a193a21acc52c423999ca004c33a8763159d062629085290026193c0c480de846715bc00a82330d9e08cc00982a10eaa1d3419d810b0ade041400a823304720c2c150874d256e1cdc285850520e6163a1aec7a30d620e8a150c56f020a08cc15082310a4214a400991eb2e66037a150c56f020a00541198239061619f47be911b009e0d743aa874f05421484863435d8ade19dc0828015046608e41858f7d20e60d743a692bb1326142c2c7c5d90b1d0d76119833306760414009830f8a42037a185c0132a7a42fc5d282e78676042a11cd4390c9e0964187843b0fc655a2119c105047215bc00a82e70c2a15bc11983a885cf54f485f852306160d7428292bb05ce3df21aec52305d61372185c5230f0908e62b7835d002a041411c830b0c291eae36486b113ba17d458c46158f461b2435883a313b90e0e294852126090d7608282390b82294a185c0132872509402d830b005e10640e09246861750e4a12805b0c9e004cab487ab123a0974a9e90bf0f361f7438687172512559211cc56f002a0414009835d029a1854185803104710c2e2b78105002a0d740a683830c2a0c2c3a687550f56194499b461594a64ae4aa7430b8ade041400a835d0026148c30a8d8f061608e600e8653223609dc11c430b8ade0054082835d0706148c3d586150eca363c4cb85290026148418580de8c2b14a4009852101be15bc1c186750eca19544cb830b86161d3c9b683868b1f1e8c53186b12af50c2e18583868707193c3f196bf0a8a0e0c3b4435d8ade0054082801317ee163c3a6835d25ba18547be880f17e62f1a407cf7d03fa203a30ac58f25762e9430a883a8b1f148c29090730b1e18d42c9846b23ba40325fbd4250c9e06243f185452a1a491c1a78b5387fa0e223f1d42517ee1d549448b172872016c3278b5300261eac49b87e30f352fde327818916a6004c29480de97eb04c42b14bf38ca258fa5f6c3b317652f069e096430dd527ee0a680b8932f098cb21899686bb0d7433a41898e32097c34d41058ade06245f681050d07282c009834f045e477c33b83730ca61c2ca294105820a50b22c7d0730d06163c33a84150f5504160828e22890b121475d493983aa5b8a40cc3a713f51fae20a86748f57)) (q (ReplayFast.packedGroup 6 0x2a9e2f78aa6834f069c3214b0d9bfa32cc681943717112c161d98d3095fb14fc42a4af78686099a395c61304921e44395897e95cb0614b414ae182a64dcc2a0856095bf00bc25e49b9874230ba3e8d1b70fa22bf2341c6830bea26e256ec0651a052abe2d285b11ba52a7655785eb0be62a72557cde70bde29ea1d1caaf07462eb24efc9df14fa17c453549df8be617d46ca48c19182277a50ecc470bea2872550caa114fe17bc6f54aa18bd617cc5504ac3a70e3ed497649df9b2e17d453f498f89fe1cca352c6a5130b26144c7426784ce0a920cbc9df1586026c58d40e79672065c073905e959755cc6c885e71bb520064008aca872b1db41ca4adb8ec62fd44ac4ad3941a0e6c3194acbaa6a29e2557c3a314f51aae355958292372abc2f98df88e5f0a9c152891b0e5d2a3e62585f118b50f8647085f1189633c41f08caa94db31b42f58c5492c7094c98546ab87361aac2f789629437286c54185f114e1286e2f985f51b352836a7785f32a2527f6b028d3c93bb0ecc1d088ed941e17cc61044d58afa0e6c26a8c510bde2852434c5ef0bda274a400c5f32a651c6e1d083b3141d01965b28c8900ca33f2364cc8700ca33aa355ca130bda286a319c633188217d450a46338be617c450944db941a17cc4ee448599ce17d4520435d8c6623b4591411986ba136c08c84850d5621a4536448589b6046424244db8d860d743588119020a31dc1cd8d32890b041426d8c3886bb041442389fd07ae0f641ae43958ede1dc462f435d86ba27f4009839519ca121411789771416248c3858372890b1ac43648119020a2a3a1aec6b1023212141ae8bad14f504a604d8128890b1ac435e86c913fa046438d857d10022b2c8ef843b15a628142e281eb1272432485e92e509092b2e3198b04900320046f7471b8d621b2408c810500262e94a9e90bf0e36261c54748bf8c1e22fa563c5e70bda3892547cadf07362be253bc523087e42fc27092890cf91eb621787ac94db041461c86ab1875046608c8105108d0bc61d082f093ef27dc53685e7152927de2fa85e91b55204630989f685e30ecc6174119820a1b24361811910221af463896c105e1299eafa864093ef0f2c3ca42f18d86046408282f0902304144fb419b887a0d4c385418d8336509c78584891e2d0466364818d020a0e54a128119102208bc52cc3b32d3120460828ac728720414a12881110761c5c38c8a5780261a2252ac5f50bd2310a408d43919ca5094009864f10224f6a08cc395031a50e42228ce5284a041400989fd044a04643858a358722018a4fec1052b1d258e2fa8c4490072da4694806519151a0e54785e714cd0e5635e86828683200c50e85ef18d106361ca818d068204144b1822f11f504a60948000872b06341ca8341020a1b243618963045e27de57e839b15c106360c68395020a1b0c1784963a84a0d02460c5f30be229b21cac341284a0e540828ba1045e23ec3648adc82335094112822f2872016c009864f02321da42a389648c6717cc2f589d8872b0d04a128395045e004c2098015020a17cc3ea439580260d042098015020a17cc3198395073627da319c633141d20ee3a7924d0e9a515434f44d58be6555a233c9631a5d0d061a08a5708ce0f6426a839b0be62902401c39b14a9119e0828c5307b2119a0c6c10503191ace06896448d0704141d0856e8af3034412b96028adf0ecc61444d587362b6a233c5f314390d0608286bd108d0abe4bd869a85431c5c233869e8233004c15784651245044e0fc8262820b15bc08982a115ee041435981130ade046440141058ade044c1508af7020a004c209883a854315bc08c81130542200c11a41fd8ce615e2089c1050ade07f408988cd11823df411786b2822707f408c81050ade004c1a089fd069e08bc1b983d903ee477c02c813d02220e241fb8a59022628d41a7822f06e60f648ef8059027a04441c483f707ae004c34185c10a3a041c322933b0951044e0fe856f13fa08bc1a783d9020a07ac08c85970b7e0dcc8ef8059027a044452c838b02260f5c0fb83d1059619dc3b183410d06135404592a523d651ac0698d1889ab177c26a808b05323e1c53b83b316d529de35886ab16ed29660098b5503bf250c0ef4a358c2621643ed8ecb0bb114263b186130a1221624fec3411077388ca16482181a60d0a359c6b3146910062008a770bca2e3a344c68901bd203e18682a48f7f109452c434183fa15bc12c81190616203a0fec2a1046a046408287bf107604140fe856f023250941a79515002606d4124882128d2572c1248821281a51a41a79515002606d411b82251346193c33a90730682147426e880d27420e2241dc2a1107608d24abd6ab1f6e22d639284ba90a3045409e483b8ade07f41a795150c9e046400986750b7a0c2ca1287f1107600123dfc85105751e1608e838883fb0a840fe8aca8617193ca0684152ad107f61d381fd0d861e12150c013020a104c5f5421b939e2b940bd8af283bf004c3a688b50e9d04660ef8b270ade046410d83ad15ee28d20efc56f164e041408c821b00265cec3ac8977130e339406f891d0eaa4ffc08181df0ce60a9a10dc53b0026193c1504119875a15bc593830b0232086c1178a348b2316445ef89fc84370464185856f164e1efc1d68105146a1a0c33b8bcf0cfa110c21d8b0d0ec6) (q (ReplayFast.packedGroup 6 0x1b2636481d529ee347a193c6f5064e01a2271c4e3263d1e7e3b38b688e573f4c39544a58f3e29da076c0ed09491bfe37f9606899b1dd426641418ab605023e6c52309c1106620c87cc803f007c209441f805e107a408c6531791200e29f95e88fc300bc70241c58d620712229c76308a51f7e5d88e1486070c0ca45479f85b60de23b8c77910851c4e01e958e8d9329040f08a9a8d7f283c0eb8c268ccb0784500460980a253ea2d8c5b10b4a32b22ced1751e0e11e48b645798eca1c4c491456f97ae4feca5d8ba28aa32c9c535446796b612f40a186be807b0f5c01e432f865e0a7a1f5c76710225b2a1dfc059089d09ce55290ac807b5b0401e40658ed24c642ad9452807b019401e834f04b20e1c13983d105670ff4958857884e7096438a94030d3e519c52d40978ece150429f890d06e501961e883eb007a0efc08c856f05660194291953d27b242fc503859d0de61c5c18d8097238a17e44bf89dc812f0464264859d0f0222f44498467012e306c63f88ab16b1025e08c85230b3a119c2648781117a224c40f88070d922c3459984290aa213847b18097093a0b74b02866504e6330a032c3fb099204642e0840f108e111c3c091932302019445e84ed10ee18242198c408adf57e43cf88470232111c2dc8065151e1dac2b793f5117a21dc3048c412e1a3122304c1190be210c49fd8c5480cb04643b88781117a207c3ef839b00ca17c430447df87f6046423383e1296a2c321f5c3d107d5119629d93db08b204cc4b543eb877e00f4232884707b20faa364c1190992119cba683991a790fae15985b907d61b243cfd53d27b242fc38b89868d93287436485f50766307a364ca17143e284c218975487d7046426485b90f0222f4449881f0d9254f43cd86f3093a0e6c3cf924910060facb028c8e8f3f27f423346c9823213242dc8781117a207c1cd84850ba218242fa84312e9a2912304c6c916c5174652585f519e1119629d922f27b618242dd827d08ca24bc54643bf877e2dc21e3c8e1076658c21dfc3bf0232566c1ec83b303d628fc29e85c3219a15840af937320b10efe1b1803d077e03340f782aa877f0f6401e83b32b0628fc07b89870eaa15e434b42b3a8061c541e38a5a807b26ec1a78259071600f408c82b302a22624016802702220474323906b041a0efc3ef8aaf0ba23ecc4fa43bf8f3e16542e185d10f0222f443b87e113e90ace4b487df077e0d3c12c83870716578c0a683f7056525a61a7825907165c8432c814d14320ecc4b449bb807a0bc2484c97b16751f7e1ec8aa08d0b035407a406d823236246bf87df1ad900f6036868500791c4e23286a0807b1c4c1a78259070e0e2c1ef8119077e2114b6e81510ec6191c32c83d10222213c1fe906b1212037410693f52956232c45e85f910ee176c182866b007a172471743bf87a20d3c12c83872562594c1fe83bf01aa13ea389c11907a20d3c12c838707164ac4b2983fd01aa037418c83bf041a13ec42287130c8e0dc44848b8313765c6433549bb8766343a484c5950ac2103a27dc34f04b20e2c0a695e312190efe835920905390c8e6f485ef14f901b6036868507a2211c5bb85b904d6242408c8323250a13245b081190f0222ec43188bd103e0e6c92783bf1a12584c27d8d1692130e846194323a7ea22f4449876b29561bdc9a984ed12a2574419195d706420ac4947406d9212211c342806d07a216e408c8b3927ea22f443b89bb0ade4a14a9c93e09377046459c93f5117a207c4dd8add2bb61794afd968302f2493c5b0c39b191d26ee08c93f51176470c3b5839b13752ce62338c3302321dc43c088bd15ba0e6c69e4add903e21dca9c8adc80db48bc2dd853b27b611642af813304fa01b406693d103ce47ac045406d80da25aa484c3d909aa0f441ec8b390d0a211c2dc853b02322cfc4848b61117a21dc3f086ab27fe128c5b54b61a9b24fd43b88c3292130464276846729562422532d21301e6164a3f0c6470cb2196c334870b0fc11dde2ca85a10b5a216c53985e91b911a16342877716c209241a78259070e0e2c02296732dba0f6401680270032044408e906b2d9608345c785c10c36117c5324b8f8ac21f9c2ca8429171e1dbc06385e9076628ea5c7c06117130ecc5364b618eee1a1412c834f071659cc42285c307b200b4013879f076615f23bbc685069e09641c383f707160534af18b61056709243bb8017019a47ac1594777921a1dda5b0c685069e09641c383f516c217141ec8b8896c30d3caf18259071605341ec8a1916734f4c59f4a19921a2ce2342c3d10d09285650a85f30bca286250acc4f0bd22852553c7672bd22da2484caa71c7d1a165b08909113a0e841ec83b30d0a3092536ca410bd2344a484c045023216e42e18909171e29b43b8878111861ea45ce85eb0a2a33f48de955c973b0ecc6904b8f82320e845c78b9d0bd64f825ced5972e1a31425c7cc530bd631a2484c3d9167e4f4c29e90b922225c7c34781331212105c4914b898a3229d25b0cb6116ef0f644ee4b7187b213525b0c3d116c12dae5b486aa96c30f645b04b6986a61c2c065892296c326442808b3f876628fa59cc53b27fe54dc1b986590e152cce1cc8b7095bb0e6c56e49bb89da26ea2ceccf307361672593c5e90bea36a2592d48f17f92c8e88882b50abe159458dc53f0e15) (ReplayFast.packedGroup 6 0x35c0f5862717a602ec4a0894b12922552107c20f16b530867828171215530760ed9586983717a46d64c1797da305c23990811f45305e852815f20793056820815f2151304e3b3819b0abd303e068826898130fec0f581cd17a72f4c0b8815f1d252f4e80e81631d610d461a8892302e62f4a602c9850d4e13b25b9c46b2722443406e8b72980352e432b870d21ad2ff6b2786e897ef00bc5e64bf58b86022a5f6c71b14460e645244beb9e0a11e48b946f188de59fc3784bdfab62109a5ecc4b916b52f5e39295dc97a71d942fd892297a30b8c3a24bcf858a001a5e6c4b92ea12c966ff85f315652af670085f31569230640088c107464a2c50d428b8ee60a2a546c10d0fc926fea0093f5137d1b5e32e897d24061cd22fdc4b10ddd129e40595d70645067e715819f094e17ec710407da22a44f482c908900fa46022d7cb250b5e561c9a9957e84eb445413a91628af715ec1c5458d8b7623a498c8a8c89fb2e5435c8b988933439458e44978b3221721bec15906fa226a0cbc52b0a1e125c7dd913b234e46bc36b8196892f08d455e449399ca2152247c4fd0a5d0df62ae950281cf039c1be8f66831b063473a4169966217a44f1415d8b1a05a40ae8fce86331d543a785270a3e0c6406f448d891e125c24c848d09263c3a5e4d19d285e50cc5864ba197922e8423c848b22e12f268b48efd08fe459a5dcd2ed09fe2b0a55ecabd16892c7632b8bb0833308943278bb08147028c73f84791ed2000458e81991fad2ec6a62889900652cd6245847f22992c767f384791fd1125632b93fe891f125c24a848f090e3cb224acf13092a463a488c085001e244258ac4d9221a0562287cb150a1e145458e4b15966a144458a45b58b7216d459b4bad8c9e1b3a24bc497175a12242458f30975b3cac24891ac82af055c74f4bab81a61e324bac6550cf50b5e7de916321ea3cc482c82d7133a25d25b5d193233a2dac7984ba38c7605625d0ceff08e63c0a5ced0cd02be41625c7c52f02b12e3651185ef18dd1bc68ff86f0970747fc9ce9028873b23ec58788fb07392b1e06a811285d32b1c1744adb8b722b6a5bdc4390b321c2a563d59b158d1bc69ce86f08b4f46cc6e28dff0b4e391a55dd45d12f9001e00386ea94330c4c162497d8dd61bb404a885c92eb286455b4497a326463424b8f1092e30164428494580b21132488c9c90be62aea472c97d12e2251448888e50b5625d213dcb7b04ea09ec77b4b7b9dae0a34880437796f60dec1bb904296f740bc8844841a73a109a41fc83f10812dde8c98f31233a122c88591ac96e300bc00e813c96d7122c8e791ac96d314ac7ea8a5496c73e3c7d486d71f592d86234806a96b303743e94287851a0a1c13d90d088a311449eb4b499dde11cc778418d9dc60b547644159831a056259cc163208e122c23c904e966702fc597c16d02c63f1a586d42f21652b762d18b8c95b7168c596473b8e763cd256cd1a3232a1b5c8974ac78b6a168c7064abd8d5a2d0215fc771057e071a54fce0d03ae2a2a54dc2b1170d1dee2f9877a8a0f141c23484a30c452a468d28426950b185c4514a838b72038253fcddf0bd229fa4a3c5a5128d162e4ac858a94e3111409a909894d30b6c21f8ada8ba3214c51e85d10a42298454195530bd229c2530cd9d0bd2298251dcf63098647f4310954081fb03f4a1d48ad958e369c2f18db28ba3179c2fa8a99150a554c54845218a4229a2111c5d1115a088c2fa8a3b2aa6290a541cdaf1a8a554c6d3422399e23384664955319d103f616d843f29be53ec02987e7044602bc06980fd0986487a516ca830bd2378a41bd53f25023d8a13fd033263620da0d3d3db11d201ccb41860f04fe3a040d349e993d217d42f389ec93d327a42f48b7a945328a42fa85e7145928a665385e9145128f63b780c70bd2179c5304a37947a338c2f48a3693af29e430988590086141425e82bd005e062a4eac9d70bca275253cc3f50e8128e651c85e919e9241e43b8893120e4fea4fcc9f91bb617a453c49a18bf218448e289872a5d23be9e988ef0bd2268241bc523095254fa2fbcb150bea2762250c5f7106e1282547c9d90bd22cba53ec76d0ede341a53dc0e520da12bc0c28032838b1dbc0e24a7788061d12539d235015e14943224a6b862e1e4a418c83106e50c8e19185eb0be62a7a289c51323791b662f986d8947b17d42f38a3c8b4340cc91a87cc856b4f4c15a459b94e616842cd4a4f94e629ec22a8a4e94b70fac3b441c58c9a071252ac81110aa231a525c53d2cc2516a0edc1db0b72211a50fc43b22ad076e1d983a103b60ed456c4a1d8c9e4ffa50cc1491579285e4e78a138be62bba507c43d124523b609a813112b122fe29193d90e271e6c85f953d256e0cec28280de83b70e84509871303b60ecc50785e911da22fc6124a1387421c4c1d98c270bde283a503cbab027928069768ac309fe1884a9049fd96ca33fc67d81c7191127d628a877c93bb0eb45a449bba78644340724969944a035c56141db8766076a184c30904d1076e0ed958f074230842f983d90e3522ae52a96e88ccb075433241db83b61c4e1ec958e83b71c4c1ca81190f02230c44388470e360e840ed83b3185630b4611864d0ee217d42f781c505e2307c2f48c270de63094291853d1b6a210e4c387528fc740fc16d87e32875)))) (q (q (ReplayFast.packedGroup 6 0x4fac7c182f109f90c4e32b8313009e0a74b4683e1a3ca0f82189c3c70cae439436a867f07f609ac2a291070f4e227c16283132d7501e642383c70cae43941fd84290a8a1e9c03c84e10f2e472437592f30af25854207918108ee45ca2bcc63b0af11e5eb5d8797053d15e67b3871b155210cc540424d87a20f5c32b84f506e61d9c414837b01b2001c1ec826b088e0d4c423865721ca1b541fd89b9078e2ccc12691c90dd64bcc101916d28ee0bc440784fc849b0d541a9867f220e093400e8579058a037427b84ba8af343b4890889f1cf602d48a1424da20e0d4c33f80b70af2093444f44f586f603641e8865707ae0f645b38173128a195c1bb84f504ae152654d82a689eb0ddc2a484f496cf03641ec8ad30b3d227e407889f22412cce2e0840f22d526e635f8801086226e21bdc22f1ef90366872865706f6025c06c836b0ed1189e0f986268367195c0d993990ddd03661bd90e5012e158c00393db07a2195c1eb837306a60d544148153127a47fc02780d9054e1c8c8f2882686f70dc409c83d107ae0db41bd825313191ade63983991a5913d654d837705390dee32b90e50722073437591c9058a5a2c0689638839b1f644c640078d6e076c1ec803b000e1adc1e8821f039a1664116837107b20e442b08aa50b86076c4bc83fb09ea07ac2028b8d0fe22fb40eb837a954b076ca4f46bd99720ac45ca46b7839a001c1b5822d045e087c1eb83d907a21adc35e931106c20f1c23083fb0406008c9f98a748d7b0f44003821f039a1adc116822f06e208341ec8b2f0a2e158421486a507f6002435e90008de312cc810969317151af60f5816b21591a962ca86a48d6f087c1e883d707b2195c50c84b314ea16641b5822d043e2cea0e6c1cd03b60f64ac341cd87ae001c11783d9045a087c1b883d1039a0b8428b8a5e88c32dcc230865d0de1145e597856285c3112ca0d893d0cba1fda0e6c22f045a087c1b883d107b2439432b8a5f0fce506c49e86ef03660b82003c517000e0dcc0e68599154e076c1ec803a8a2f0f641eb81cd0b32001c1b98aa707a21d9c3b2851710511516256805d014a037cb4682a686ef1e9ca3584e0800f001c1ec8a39039a001c1e883d70a8a1adc2b4844307b20f1c1bb4517896629d21bbc65107f607ac2e28a0503ee04f45e7851702225a341bb46b78a8a0f441fd83d900120f1c2e28a052301001e2a281cd07a20fec3f18139026626348dc800703b61cb418bc9791055001e24b897d062e001a2a2d4250a8a0f4442383fb07b207ac2e182e926e61adc0f5897909da1af45ce454587a20db40e683fb07b20a0c1e385451473076c01d45458b32195c3b485450b8a28e254dd52b068604242704a3983d628140fb806718410a0e1b6849505051b5e42e86d7012625f20e6c3d9039a30724a8d4852da22d722a4d68d053907361e883d907ae07341b9876706a60d543b2882914be158c49e81eb009e0f860a78826839b0f640e68c1c8507076c1b683d707a24ffc09c81330cb625ec32c920301aa12e20e6c1cd1efa0f6452f83d107b204e40f585c305d24dcc5fa91eb020215220e6c52b07a20fec1eb81cd05060f8423089510ca215a402c84491b1e105c3fb4951908e111c1014461a21a2dcc2108461051d0f8614181cd07a20f6409c81331efa07ac1fd8009131a42b48dc8aa502ea25f45f696b903ad0a0e1b683d9092a297a0e6c36d07ae0f641e881cd12a225e451c89850d620f8429d81390266263405b91b912fa003c1418796947312541f047b5a122480cae2437ba03a0dec84744058f6a101250ad46b14cd21ce307887293730ecc1d08c1e901f448487682d51f451cce3cb95a9053d1b0ea3586448a930fec0d783fb173a152435bc80f208515264bc84ed0d6e26e225cc7330d85061e0c385490972177a409c013012a024c1fd89c312f2204a361c09307f6270c48c8953138e27144bc912888ff45dc8bf847f1e1112266fd8a9b1961080e361820322ce12248b846c3a2ea1b0c8be4821845e15a22fdc65d02e705cc2fd480f82be42aa3fbc28f01ba2f3a371c0d101a61cd236bc72d10ba1b8c06a86d68da719745fe46a58d4a1b4a3cbc30d06851b4e27689790ce2471cb1d426784ce0c5c40742678e6a2084133469f89da25e459986bd0f2e3a7a243c39b142911f634f800d054911ee35886bd1bdd11d623e8b6708ea463c23d918a88fb1fdc369918d08fa462223ac48708ea466a213c4b9084d2386783917d08fe45d2415c00910551afe35f8bdf1be11dee3bd8de10bd22a0236cc6d914710f9e470963107ca0f9c6084309854e0c241514a198dde28643744ab59b8e026c55a4bdf885e10cc6df46bf886210cc6cc4629839218a20ebc1d703aa348a1bbc377035e1afc85545a999020e6469f43c78b5225e42f983c696733d9c5f6427383d649241394b2f8ec604341c846a589da1a944bc40bb87f64f4c05d46c388e645b2101c47d08ee45a20dec20302be06f2319cc1718290bc636182f0892345ac782849123010f8650683e107ce18ca548c21914df306c537495583b60fec4bc816782ce410c0b18f0482cf059c0bb8e92929745ec782847f22e513261fd84c912f202fe3da80bf165e3a4a264c4c900c21a0a4a4cb39013125064a086412b6a2a424a0d10b17bd18ae1cc88aa8c4f18ac32040bba7a2) (q (ReplayFast.packedGroup 6 0x36418988310056033400988132ace4b342ce40d991d20db41b8813926e62d548f5816701b215640e6874c84a7001c12983cd07d3013c97294c323d50f36129831707b20f441fd83d7000e30040ed89790c52025c2b085c3079a087c116836b17620fa43a7869305490fa614a82a1130d0f36129831707b20f441fd83d7000e30040ed89790c520dcc5538c1c862f0f5c00383d11802076c1b6837100b204cc2ae855b16aa07348f5881301d64dcc4aa425387a20f5c0038c0103b625e41fd83d904a618a41894253800e0f641e8836d06e204cc09c8b55131a47ac12980bb00ba03ac2e142c78f7201e43fb415b82b605ac0af8fc482b73f940ad901c8407079c32240b79062158c10f822d165d01e632f86d680bb04e45674007908e01741e88079045e02dc1e8807907ae087c02e8461045e08b41b5800726220f641fd83c70012080cb81859c800f01e4117805d07a2001c05bc72d03b60fec18b4007800e01e41b893db00ba0f441eb821f045a02dcb03836b045e0f641708b2f0ac20f3436b83e90f4e05549728123058e13721f4c00907f60554091818f204218d434f88e0816f1f9c28b80b6879b20a45e784d1095a12cc313424d96e225120d9d0a302d63fea03cc05d000e0f441fd80790366076c396897910560934133c37304cb1d9433b4257888a283a126c72d05c60f5c1ec8059049a095c3d3826528d61374a814265a4f2016474084170c8a190422484a90c1e170212bc72d05c63c2412b826523ba45dc24191830c7605c4857426588fe10542358bab0891095e8868e8108fd09362ae8351230605dc78441b39efa06cc02e83d707a2111c12683730bf625120d9c05d000e0f5c126837302720d444c6830904ce46e41f7407980ba0f441fd83d900f206cc0ed872d05c625e48b7882b0cf61d94329837304ae45dc6a0859e84af11e42398f0928d645fa0d9c07900ba0f5c1ec83d110420024126837303662dcc0188460849b0f5c1e8876506a62f3c068968d0e661edc14f41b387f60f1c101946b0b3901e602e83d107f60f5c4188139026601e40ed80b70e5a25e441589590cf501e64188133027201741eb898d237225f437191eb04cd0176423807903b60f641e8805d045e08b40d98477049a121c226424d87b20f5c03c805d036611dc116803900ba001c1e8807903b625e41fd82332e060f441fd800700f2076c4bc805d046606cc1eb836b045a08bc1b880b707b209941e6824d23fe149412b43cdad06027c202426589f2484cad884c30a4a00bc44c82568467080ca85921323fe138430792990c8106ce02e822d043e0dc41e883d7000e01e405b80970fce15840d99313259a1fc49728641104a1e0a0d9c3d107b2001c03c83d7016e01741b8821f045a025c2b087e703b625e41fd81b3016218ec06c812f825e2ce20d9c3d100f20f5c05b805d06e2025c2b081db12f20fec0d9814f080906ce1e883d9000e01e41eb80b700ba0dc410f822f045a0dac04b81b30fce4f6c119941b09ba1e3494c8a6684670dc404b85610b2a08b410f87e7085208bc10683d907a224340a983e9100613220d9c7e70ac24f6c0ed897907f63a0420b91ff12a203cc0a78335079a19048fc80be829f04bc132945a81e7105c74080f30466130a05bc1db01aa035c25c405d800e0f4403c81db12f20fec1ec9425016e01740a781b3088e0f641e88945090f128c3bd414f882e251422683730032013c3b380879d02021c8ff85c1081e252a043c4f7029e299202ec0b707a201e40ed83d900ba021c0d9c3730ece0d54ba8877a810f017400380b707a201e40ed897907ae0fec1ec80870f4e121a043c3d9010e06cc028848789be167a0d9c13d02220362043c4d90b3d017602e83d907ae001c03c80b70f4e06cc1b98487020613e43b291eb003a130c04391ff17cd021e0439682890f076c270859e83670f5c1ec805d0f4e02dc003807924f251ac270864116e2376202ec095000e02dc1e8807903b625e41fd83d903660dcc1aa828309a601744918477095e1dea141cba1242613dc8ff41b3816e001c1e8807903b625e41fd83d707b20a0c0d9447783b6167a141c4f903b625e41fd8b7109860a0c9b980d885071d6cb4141b39742542c153952b09c102de03c800707b20f4405b81b30506013c1a893db06e61d9c1aa975123da4b941f0ca6723d50d462ae92790d850a0e1e881db12f20fec1418305a7b60dcc1aa815308090a0e1e8828326e615744aa41b3a84a02547408417060a15740d992790c890c1604a8373154e25420d9c55d0e161914129915f053902de03c800707b20f4447481b3106204e45ad80b723d649e450a40b791d20f440ed897907ae0fec1ec813926e62d6c06c81db09b202dc54841b3800e23a41e8807903b625e41eb83fb07b202548ff81b3060a0c4e04b8562860b23a40aa87a723fe076c4bc83fb24f251ac0a18632836723a45d084f901b204bc570815304ca0474017830481b3059c31d8bd280f30f441bd80d900f20dac10f90e5045a2c741eb83d9049a06cc259877b05e3121c36c42578b82103c59992cd17d509361e38447108e0fec4dc8b3280f30dec06c83d1000e195c87283d707b213d41b9876706a60d54414824d06a212cc08f83c700f20c4c12b82f1009e0f8415342f18cae472442390e507f61514890916d0f4e) (ReplayFast.packedGroup 6 0x17946f946278192592456540c9aaf6179406445cb876629f229ad3c514f5132615d834f0a6a132412c803d070e195c34283d12ca63fd437c86ea87430d3c15b84b306e6087c50c876320a6408404f83a12d4113261e885790a6a13243b6876b123516763079683013e4fe2264c2bb020a1e0445e88930b3a13241d984c30be6290a264c59d057604143c084c911861ea445e889310ee507c21483b3141a130c2f98a470ada29122cec2bb020a1e0426488bd10ee0d3c2ce83a3056e12cc1b9820d043e19ac2d3c647143113261d984c88b3b0aec0828781117a21dc8aa820d20d60adc1d98a0c8a6b0aec1a7853504b20e2c01e871f0cae1a844ed88448a6b0f4429a857987661b6229ac5010a6a1dbc3b68a870be6373a29ac2bb020a1e0445e88c310ee221c3d4853509220c8c54e8a5f10165d342148aa10adb49143be45358a6a202c23d88008a6b0d3c29a885910e211ec3798989074609042a2c6490d1514d654e8a5f22aa0adc47a44fd8b82216a27ac50b051d13b63b695d689a7195cba142f185e21242167ca2d0be60b3a264ca410be633e2261c9fd19f912e63ed86f0895329fc2f985e5152911f623e85f30bd22e02248c7410c2621641fb8ecb00850e86b77888a85e30d3c30988591fa621c402187dd28ea087cb4f42bb87a20f6400381db05760bc438d84870bd20ecc1d08c24890f11ec24342f185760bc400381db08f62b4a15dc3d905750d068e4972c857713541ec8b3f03b60f4400393d30a7a124413784b305760e5409b83d9001642e45539751085216541b9802d0012083450c87810c8e22f443b866d068104de29e81372e3912461ec86aa891714f45fb93d30cae2c2c1a9870b00c5121e309853d0bb6050c5ae44838e1e13a43c7447f8e1e1e3a23ec9eb0bca27b223dc61310e222243ca4479888e51ac5e4447783aa27ba230c1e103aa2a8a224ce511b7e393472b967d1c611016b2587c687f7401474543ef8a762134385907087cf443419c8cc726e245821e6c85d16150c0e75d909d219e424c85e90b5275e11e418141d783ae29221e3ceb32162122c41e43179bee17cc55643138a6a56b2182c5f90de61b02167c5e515310a0e2ae824c846712340ac89830b8103e6079878d09ba03e453341b38a5e080a0aec56120e257ba0abc15d02ae3a2a0c1c5a70d7e46320b3c9510ad9053e29184e112161e32097d39d22161d3205dc9f30bd22e42043c10b108501568868b73009f00c4369400b9ac60c4a003c0bb000e002c13381b302ce0f5c1ec812f0a4601543d3804f0f390156003800b04ce06cc097852327b20f5c04380bb02ce0f640a781f30c42015426e8417089a006c1168269130e0a720a7d0332a8217042bf8826825f0f4404380bb0016099c423814f07f60f640f585c5030502ee0b380070016099c0d984411006021c1eb83d901764f64291809712461da41b981ff0cc21d34370879a81770f44003800b04ce059c214808707f60f640f583e90e5e02ec1198097041a4a242b086a5025d099e117826684670dcc1a983088367059c043800707d206cc2238d8f045e0c220d9c007010e059c1f481b30dca4d34a0d830906d625920d9c22f12ee0732097c12f02b5059e8ef816680ff4b3403f85ca82cf0f441ec83d7000e021c00581670466211c0d9852304a713843d38b148367211c0a783fb04a60a0c16791f903650b3e35f847b0d621eb2141c847029e0fec141916c84a7211c0a783fb04a6148c7b1910d1741094e423814f07f6094c141c9b9108d053e60283e709da10cc0a7423387f607ac2e283c7030728147ff816b2155059e00583d107f60f6405b831303b6024404780cd12f223dc0f38f6680170f640058007010e0dc402c81cd049a060c1a88007010e0dc40058059039a060c1e8855d02ce294c9a6830882cf15742148847029e0fec9908166839b282c8fb418380160f64126800b00b20db404380070266156c0c192e523d6033419d875310be592a0c1c00b0aba0f44423805906e2021c00383d707b22d5418482a7100a02bc018934d23720814bab889b059e13443758b5b1549053e4c2897909da507cad085b917f5002e1ec800b03ee0dc4043800716aa4824184400b86e2001c0438139001623a44238b55131a47ac1848031247611b42ac8bc88017053c0ed800706e22d541ec81eb0272021c1e8898d23d60c241fd80bf108e25e424885c300162f4a0a7c3d902720f5c003837116aa02bc099808707a219f44c691eb237202ec153830912fa060c16780310e22443427081590976083c0a78c08817f16549d382e8810f001c1e883fb07ae0f6460081db12f202fc51c81cd04660a0c5aa9447010d0a0e117822d088e113420b879a810f3004a128373108e111c3b38355010e1e6a119c3d906e201645b887fa839b0f441ec83d7000e300405f8a3903b625e41fd8847039a08cc3d387cd08ed08ce8ef83d707a2300414183050a4608cc26c4283a3be0f5c1e88c0107b20dcc1538355062e02d4291828309b10c5e3e683058d7e094e77e816d1ff507361eb83d906e22d5490482a72a5603663e6859e817f0f441eb80071802076c4bc83fb04a6036418b83e927b60f5c182836b1076211c05f8ae102cd02fe38b93db0aae4d9c3ec847d02aa02fa06cc25307a20f5c0038c0103b625e41fd88e9108e))) (q (ReplayFast.packedGroup 6 0x1d349cc922301a259149554209800e22c435484e912621c3c3a6822d20ca0f64457883b02aa1ec42eb93790d6608220e9c0f5000e076c38783d112620dcc1ec81d3027204cc4be91c9131906968e4870f09060cccb4580310349120e3a9946b0539074e0ed870f0a3e1e4c24181d307f253a412683768a3f076c23c847f0b8209342d08a7488f32dc4832870f0d5222c445785bf0c3e43cc4c3875308f2211a178c70f0a46147c31187908577188c95542898d5216f20d2d04b06fd03d615d834f01ea154415d80f505e216540d282890a7615841b885868d2b00ac2d2c66127fd161e29d8561026604e41a793ff0abe01e420d86c30cc10a261788973051115be2dc8852851303d4144821f045a0e44178859506e21582086c685021a13ae0a896a085130bc415d80f520d604e4361897305760bc42ca80f507b241ac1e8813902660a240d2805d2b3626341a88255054e0d0cafa861a851314f488897510d8624f20d2c2bb01ea0bc42ca834f051226440d2821f045a15bc1f784eb173e2594591456f932216da0d2c0f505760d3c144853b13220f641788595020a41ac1e88139026614042af84290b6e1be433f856f10ea223c51788ad034a27dc0e389e885130aec1a780f505e204141448587043e108611684210ed225cc1c84421a44e198420d84210fee59ca2c3c28905e20aec07a83d9069e0bdc2ca810520d60f4409c81330d5659cc12885af0a36033406b8947042e1cc43c88623040614342d28587114e224c9ef89e911ce23cc47590190d0516962d289988b0f46f43a189150dea244a28dc133027200cc98c805c85130bc415d80f507b21654082834f0512087c11684eb004e0334b3981e702a21fc441f44eb869e19fc1c881330ac112a65ec870a85130bc415d80f5069e41ac09c813312e619fa07ac2bb069e0a2412c838b007a0e1c32b87691312161c350871f0e4603d2189c34f070e41ac1e892b10d490a261e883d9051212a415d810505e20c4c1a784eb041a087c28d85790ccf128c330968e8a3716544e08a11107913ae15d810505e212a418982890b2a0d3c83581f716e219843b4968f14ea186c2c292410cce2d4a189c3d1062512a61e882bb05120bc42ca834f0952006c00c801d07b219843b488130a9a25a453a44a987b20aec14482f10b2a0d3c4158a0706e6083453a89690b6235a45db8cf316fe1e3c55742f787ee2072144c3d107b212a415d810505e20a24189834f05ee087c1168a8d0cba16540c7807910e21a52254c3d90576041417882890626165428d89c085ef0aec08282f105120c4c2ca906b07b22dc42758a7510e204f430d85f911121b6423e84a9059e0bdc1d1488980b2012c3ce8255054521ee2c2861a90e3045c95944eb857641ac1ec810505e20a241898595074213ac52f4313852616c46798b7f155e1f7cb0f86fb062520f651586d9059e0f94460483b843e1f6c5e6890c9057165442d8a0485130bc42ca83d910260a24412c68114e9204e2ca885b0a02165a3fbc5950fe22c3402246a5871619068f4829c899321740198a210dd21bbc39382c485e30aec1a784c905e2154612c803d0cae5c82178c3d105e20aec26483d9020a1544106821f045a1a943fb83b3135229b43b586408ff71da42b1841b0cc11fde1b8820d07b2041428b8429058e1edc2088781117a21dc3388b888f6f1c0cb1f46a58aa2087c15d84c907b20d3c3be84c90a7a4f4c2a8822d043e0bc415d83d9069e2fdc38586a520a6027c378c38b071209541fe46a585c2145a2a8c2bb09920f64178834f20d61a94378855120d604cc09c83d9069e1eb64c682510b5d1e761bb85488f2f10a4a0f45af8d82198401987690ab6358a2a8c1052e2615449ff87b313ee28dc4f483210b5e23a42dd93191f0e198495895228aa310443c088c313ee28dc4f488870f520c848de85af10a6174428885508de31a9415d84c920d604e41ec834f27a61ccc25186f08e672d6c51084668d4b0aec264906b026604e417883d900f2043435286b120d604e40b986f08d4b0bc415d84c920d604cc09c8079021a0f645ec86f088ef078423b42f187a20aec26483d9020a0d3c1788733041a087c116877d0d4a0e443b48647171219ac4c88b3e8f1f0ac4af046a5820a00ac33093ff11de1a94324866a8f07025c3f38769244e12aa3bec53d16161d6ca8b971c8eb74f4c5859099244e2592399c2bb069e0bc43d984c920d61ccc014802b011e033406a866106861da42ac8f870766243a399c2f105760d3c26483d920d604cc35586b10df341ac09c83d9069e1b04378c70b0d8709444c646c18872288401c46b1876628da355c33116162d6cb3982512a2d1a7e1ec853d0a0211ec259971d06891a2e0bd908485e30bc4345820d057613241ec81050d3e23bcb2486a591e217a44d2469f85760414178868b041a08b410f84c907b20d3c33f839102661da43238703171219ae34f866a85e31a2c11682bb09920f641a7850105e20f3409983448d3f21ec46185cb0f011a2e15d84c907b204141a7906b027204cc1e6867f012602544be86ef0de6191c477868b28020ecc4b0468b917a230c43b87a90cd210a46b189e913ee56b451b467f90ba1da4b90825107210f369e983cc89930f6426446418f02575c45e887722aa2c12319c7812bae22f443b91551c66) (q (ReplayFast.packedGroup 6 0x148c18782cf07b2080a187c3d910b624ba107c3d903a6041402a820f08221e0445e88770b8201ac253832310160d8410693fb20d610a41bb8b76841f074c02a834f07b201140e58241020a083c4618887117a21dc191880b153a4ff42388a4f08aa17bc6e5414f8526053c167c33b08090a4e05780fb0809083e3c094010ede382c2f58dce80d7074c1a7806b041e163414942238c8e3fc2107c22300d616541ec8973059e087c1168391041e1582167c22303a601ac2ca83d920d6083e107856e8447074c02a82cf020a0f6420887811186221c45e887704460ecc242422388220c3c1d98222861f241418783b319d50c3e2fa874b15550b3e03582cf07b2264413e42cf83a601541a7806b020a072c12882cf084216540e98251069e41ac4b9851a859f074c1a780550396094403583d9059e1df435842cf83a60d3c02a81cb048201ac1ec810520d604cc3558293008a28f43418781117a230c43b8887059e17d42f3961115250b3e530852108aa11c2149c3d904fb0eccac1406b87b201aa063d68f2a2e01ca035c1d3018e0154035820d020a09f42ca8a5f14220414541827d93be200427683a2818f0f6406342738b2a33cc5bf87df0b6235a41498bb70c7a0f9437e82b10bf2496a063c0c708220154035820d03a6103c08289df2bae2002064c255052a48fc1df40c787b209cc1ec8045018e1ddc2cb40c783a6015403581050192031a0e5d673244e2622063c20d14be072c3b7876d018e17946e741cb8c6627e2064c9d714bd01ae0e581d320d60d3c1ec8055020a01ac189825104aa06fc5b886612cce03242ca8a050c360ff42c28388819328ac36c82cf07ca0b3c4ef94bf019106feb479517037d01ae07a844700aa072c0e9906b07b2041452f859b16e2103c2e0846d0f4609f424e971d0ace0c4c00b804b04aa01ac294830e8b371744b0c87a30b5a17a42cd45d18822277c2e895450f0109f64ef88010746528c50d41cb87b2072c139c5010af1072e0e9834f20d60f6402a81ca84272f2402241cb83ee281c5b885c1003219843b4854d10b6297a02ac3d10426072c116821f041a09f407a81d300aa147c12a829507b215441b890bf069e2a34323810520e23ad43aa874f0b2a10a437985fd0e0605cc34289bf04e622f443b866d0d2226da2fed3d30d2d154628f829504aa08b43aa844d0d2d015610981cb045a087c13e80f503a60154597841d004e04cc2b085c305cf54f417390be883b04340b9405584fa084c0e580f503a6015407a822d069e4c442e082a507b20d8423a8bc90a4e4b32152c523243a20da109c3d10396087c1168213083a03d2109c1d304fa072c10982a50a3f08b410f834f151a0e2c1c3865d029a1a1448642a583960dc407a81cb0426074c082851f054a30dc3aa451f8536103c2e08517a02605b4798421387a2072c10980f5045a087c20ec3710a2e112ca0d841c84270f440e5829503a60954116821f04fa03d41a7851f151a0f643a787550e221b8402a85510a5201cc10980de8aa31d8c2e2921121b6062c984451f81ea072c10f822d0a3e1fc414a83d90e9e15442e08bc90f45175e08586ea8b0f112ca0d893d0da5109e3ed84268aa31dfcb6c86d28a3f4c04227841d8f721b4a1dfc2950e9d072e13e80f503a60d3c83583d903960efc160813902661b043738093011e0254066897d09ba47ac00642c1869e0f641e8906b03ee0c4c1c2851f058207dc20e80950dc21f944b8805109c1147e12a86ed0e9a0f862938966877f072c0e983d120d609f41df8139026604343618172877f072c0e9834f07b20f4483580f5077e0f8437082c1083b137426c805126210f8615b851f0e990efe5b881dd856e531a0e5c1d320d60d3c1ec80f506c607740e5813902664ffc42e80cd03ce0aaa0e5c1d303ba0d3c1ec83d120d609f407a81f716e20e1418983bf03960b043658389029a04f400b855083971bb40e5874c86270f6418943bf84aa0ff41c4809f2d06297a0eec1d307a241ac1df8139026607741f0946b05450f868e4897d058351ac006420ba0d604cc09c885d069e0f641e8853d17ee1c2c128820b0582589a0eec1d320d60efc09c86c303a641ac1df8133027209f4086885d01ea5a5c1ec83d1020a2cbc0198bfd058a2f6420b841d12fa157c379859503ba0a8c2c391ed07c1161e20887811176470c5178db1146e0f942fe41dd83ba0df442943bf83a60f641e8906b04fa03d40fb8b71070a0efc2c3801900960a8c12a85d7001a1bac275c3fd09d5175e3a6877f0b8201ac3d1458783a641ac1a783d9027a04441e8827d0de115465aa810a83bb07743aa451f8a4629d2226c02b089a358a0b9c85d02e600ca006c00d054d140e00789e8870b4724911968b0c820e3213ec0f503a60d3c1e887590e1e41943c8827d043e08b43a684c911661a5c1ec941b06e21f9c52f427d81ea41940e983d1069e41ac1ec827d027204cc33f427d82421c3c3c890650eb207dc16293790a06037c4c387c70ea61a942e281eb28d60e1404541d387a2076c07a80070e1e074c3a6822d043e4194104827d07220dc43c985632dde47449bc427d81ea076c0e98209000e1c3c3a6822d20ca147c1ec89cb0a460bc4293802303d62434226884700aa4b342e2854704fa063c051871a8a3f082423f800684130dc410443338e1e) (ReplayFast.packedGroup 6 0x209c14d92cd01a20fe40ad87f50fae288a03fc19b045a087c097810100fe05242b287e703b24f444134149843e506c37284aa82030f5c073812f006a09c409981392e260dc41b682990292072c3d982512c661ed4019851b14424c64022800904f220fc8f5946b0202003c0de8b7c84f318ec8f6837c82935c4c9b98009131a46e40a44271825e039c01a8257069e41ac10f822d2bfa1e0c04a827884af18ac51b419b86e620c41a98270825f00d4abc822f01ce00d41eb819b04ce19dc33e897714160fa409781332d020a5c03689590aba260444d89c3137a266c006845515b1066e11780e7006a066c1a7906b02661eccb40967304a2095c28d8279819a079c02042578aba477a0cdc0e7006a095c099813927aa256413c87670336304c49181d9128109e601a93d5027204cc4ac822f00ca19ea12bc22f006a0dcca6f88310ece130412b884f0ac2076402040e781ce09e41f58303806a561a144c957082e3eda13cc5b101ce0d3c1a9836b06da20c4138c2691009082641486eb10621c9465a40e784120dc41a180e7080e082413885530b7e165c83281f707ae5c4c01a88af08f2187c1c289871f0e2df42f88b8684e300d413c420981ce0d0c203837308960f5ca96821f006a09ac094844f0aa60a24457870f20ca08241df833326f207ac2cb861f04e21d3417b96d90902261c51385cf0605113e01a8343080e09e2225c22d2602113c015883a880f08bc410950306e50d0e0738343026604e41e6434386f6039c29e8bf706e64264116844a834b2a7c0eb84551271039e2d880e7006a04cc09c81a50cfe0a6647b85f513150696073837101ce04cc09c803527aa21741eb82990e1e5a9c0d286e8853300d407393d507ae02ec1bd9713026604e442e83430612263400482992372003a1a1c03103da46e44c641ed92fa22d437740e7806a55e4073818f07ae11fc17b83732a5a08b4117821f006a101c06688f7123227141a181e7002607b44b64407905a1322073c3d706e616c445b952d043e00d40c7826902aa048c06680d500261fb447b893f12da0d0c0f380e7080d16c601a957882470dcc116821f07ae025c09184c88b5f151c914459ba7a2166a020c0cd01aa0d0c020459b8fda23dc4a98f57127d1616337936b0c92396213cc5c10b0909a6134827914d516160048045088e103c35f919282cb075404d8f591cd63de40b2855d1efd154e35482bd0b8218fa15ec6130c42177415e85d915be062a297cba30ac9076631b81d88a432ab43518aa882532dbc5248cef02523402271c399144512d684c8613096912ee35b86a31a6a0e6463c4149915627a425d81491ec240ac16a9034897736842f38e06896b254419c447da396495c3c943638b8a281474441ab856206aa020c0d501ae23dc4b68919138627143988040838b4e1c30b935080d70b1491180dd0e4e01aa036c2c52446489406e806b8fa61e6200ec01d00361c9c39282c509761bba01ac3d7006900f625a87250dd100d601a806b06f600f2035c03523be00d40e2822f00da41ac02c806b0fc60f641e8813d02220d8c33b83e92d425ccc1fe4363806a08bc036906b038a1f8c02c83d9027a044403583d106c65a84b298fa525fd0d8e01a822f00da41ac0e287e300b20d3c1ec962d027901ae01a806b23bd07d6a7d8051004602bc26c80d329cd01ae036806b006a0f441a787b3038a04140504171801e11f2050c43b045e41ac02c834f05ee1f8c1ec8971027a009c4c680a105565cec58c40a1845e1f8c262866304d6170420790f5227a07d40b88299254a458c0508fbc82e308bc1538f3122be05c486641c5806a477c01a822f00da41ac1ec9503006a08bc036906b00b201ac1e883d906c610f409984670cee19544ac83ff0389123e30d95f5091e080a155c76302224acc2e284e317722d7ca9041d3a63201641b181330ab6119c3b486ff0caa25640e2d203019a23948f581e706fa0aac29740f584ae4ffa071d319287d01b60ed806b86f600d607a8035007a1c340718413000e015612c8902806b0f4402a81d3069e03d4035806d006a07140148694838b0f641a781c5027204cc2a9946b0a4215be49380328aa707140998139014a0f641a784a70a4300c413944edaca60e1a253c34f006609440f4c6cb070d07164018404814b0f641a787592e760cc45cf94d101be261c34b84dd09b21e9c05284390066243439e403581ea074c02a806b00da07141ec93d90a460d3c01a81e905062dc40fb8667147507161ec806d00d601540e985c5038a00d61a784a720d610140f4822d15124c6401a44a796e207dc126866710e253ec028813c83d30d3c2028a8903d110168358b9f1219083e1a787592e761404a6881e90d2e071600b844c81f31a5c26c406d81ea01ac02a83d900da1654acd848520660b3c0f3406d81ea01ac10783d900aa10142918485059e080c036813905060a4c3e6406d83a60f6407a852300aa121416793d9020a41ac005820d0e9a10a407c86f30f561cdc0f995411342104403680611ca6393c0e28e10890b4f644968471930e42fa202c06b03a6083c1ec81eb0b86101400b8027019a47ac210c151011510161a789cd02660c8c1d1c2512ce50c8e09c85530e1509ce09c81330b5d083e07a806b00aa083c2ca85970a460c3c139420f81ea01ac02a85c1041e))))) (q (q (q (ReplayFast.packedGroup 6 0xba42e181eb11be118427190bd0bde0e64317409781fe0b52031c0ff0b8607ac01a80630ac2087c04b815584d2166a07fc037001a03fc0aa85c1041505562e081cc81ff00dc006852327b205543098bdb28b607cc31087ff130e03fc3974155801a05541b88139039a15743e681a500620a5a0e6c523125e080c387833b0f8d069651d87cd0e1e54ac3e380ae82ab4f645538373043e05520b9c00d045e02cc0e6403787ae00da01cc7e5006605cca8b841b00710686071867a817702ec33c8317034217cc5548ab313e61484ae78ab083432e1c6f88dff1bf60c8435187fc817728c42f98cb0806f00340d2803701760684155826f09464f2c05f840485570684127c0350ef5068601a824f006d02ee01b81a5001a08bc3f1837b20d614045b880bb03ea19ea05dcb71088625c4155813c806f06941a7800d006a0c2410f822f045a02ec3bd83a10946124433085bf006e1f7205dc309045e087c0d2834f001a02ec34f877c817700d4184822f041a06941a7800d031e011400481bb066605d405d842906e2002a0bacab3198a38ec3e0868a817719c443b88a710fe202441a887510c61a1c05d83232b5a0b7437987930f220f7c2fc840b03422a5c5568a8b0a7205d4919433399722aa47268e311c1e05ec22a908486130694006803506121dec1d0849100750c2601a81a5001a0c2437c41a58666069401a837e8667069401a824f93220cc4a4f419b833604e44c6923b04d1069601a824f0076093c00681a5043e0b5425193d30e160d120d2c035049e0ccc2d484bb00c60cd409b96d903d601142e182e9059e06948cf4335849e0b5601a949e849f00d412785c105a90a5e3d3952b00a20a7460780ae849f0ccc006824f043e0d4419a84a3090e184c29e870b067236d42b184d1052e2f6a1a8c24f043e003419a837102ab025c5538154866b033406a92cd15ed05564018155031e0cd2191c3210175093e1998035049e0c269e993d4849f066c0228139131a0034184855d2c0e0d4419182a71136093c435861a86130ddc3ce824f06110cce0068035045e1f8c199837f838a00ea1bdc22f0fc6208432897470876110c428837b06e50cce006822f0fc60ccc1a6437b8eca248c221867a869b00d401d4333801a08bc3f185c1006a0b5642d877a859f170c17490cc857b4bb49c3871d07f109fe2e0827e8537188414bc1f30e620dfa105c6130c3500361ec800c83971fc427691ea82c70b8c3968f3302c658cc82d4183888e01142958a050b8a060a006c3d100190636003834f0de10596003853d27a62fdc099890d041502fe1a781f7037d02de003834f2d1e150c835821f045e01fc5cf95172ea101fe00393cb20d608b41a7851f10ae09540a68b52801b00d42cf800d00fe001c1a780b7026604e439993d3000e20ec10540b7801a14f403f800720d602dc2b1822f02cd01760038371062500360b280bf00fe001c00683d7069e00d4080818d00b9068e00384a728d615ba0c6c53b0396599a086c34f20d6087c117822d0f0502fe03f8007001a0d3c01a837b00bb1634ac3400d806a167c00683710345003601a810d00fe0f5c08081a3026604e416a8333052e00340cf86250b8602fc8c8400d806a01fc00383d7021a04040d1813302720a6c16a829706665c4c16791eb069a094412a805d057a56c4006863b03190d360d1813913190a5e14b8853086229ba1a1c6a72aa5063691089e9145228dc1a1880f0f4225340c6434386060f9455a8b62857b0b3c15e874c866701fc0038035021a0f5c08081a3026604e416a934d069e0a0c28d43039cc234ec1f28cc085ab256433b429b80fe068c09c8035021a0f5c14d971305c61cb4004898d21ee3efc910914105aa2df42f38b90853704e4099803507ae04044ac867b0aba0a6a0d1c0350346167a170c6bf10f9068e03f8007021a41ac0d180c9006a0f5c080822f045a087c3f389cd0852170c167820d13d228a4341858510fe2024b01831b05b22c9c55842bd8f561cda14bc2970891068e01a859f006a01fc00383d720d608bc08681012a5a08b410f87e7290a0b8c396800910a6581c8d490171f7e468c70d845503462ab211cc2390e690a6e2479586821b00d4086859e853328ccbaf410d80fe001c1a780b7026604e4086867e852f265472b42718272001c099810d10ba0f5c138821f04f3095c5e780d12d1a580a138c00707ae263412bc25104aa2f3a05bc00707ae0dec835821f045a02dc2c382e084330d3c83581d1843e1fea0e5c22f0ca61954385906a80ff0c0c01a807f1322167a0dec34d03a1059601a859e82b71af472841498a0a1e4208fc4270065039e37786e90e4e4e6203fc0352b0e047c03f80e7057a18fc2e08613025f050ca2d411f806a561c03f80e707d60af41b9863f045e12d42e04101938623dc4a98919131616ac4d5407f80fe0c0a031c3730ece018a03fc0352af204bc073810107ae011403f8257069e072c17b892d037658cc08f87f106fa14a406f81e7002620fa08fc251069e1ecc09c811f16aa47aa08fc4bf2e2600d408f80df03ce085c47b8919131626d42188164823f00d4066833b0a521c2c98c821912922df203fc12f008a039c03f834f20d6072c10f822d0f0606ec3f8802700261b942978151107d01fe01a83d7146e066ca96807f0ece047c2b0815503b2) (q (ReplayFast.packedGroup 6 0x24644a9896d135622840f381d502f625bc4e140b780160d3c12c838b029a5b041eb803509f602dc18982590d4a0bdc123841301be09348f28109153654840c140b7827203aa057c00b014a001c1a783d7006a0f64835821f045a13ec24c80cd11ee24644a989c303ce3f82003c007014a02bc1ec8500815f0f6405b8035015e00ea05bc007014a00d44c880e8815f001c052803513220322052c3d9006a02fc1ec83d7017602bc1a280bb0a7a03cc42793d3014a02bc0998139026e02dc49184a30e7d03ce05d80af0916002a064c3d9293d02fe057803a81770f6401a949f015f03cc05f800b01760d3c12c838707160f7c01a83d7131259ccb6e96330ec6191c32b96bd004e00641ec96cb0bbe176cb2992b1093a17e405781e706322af407d80c91a7503ee2c186f7164903ce05f803501d30f643bd40bf81760d3c005825907160e1c1ec809f017e14f4b6596732ca64ac400c91eb047903265cb8e5f15620c8408740bf81760f64005834f04b20e1c1c596c107ae2624b3996330ec6196c32b8027003241ac2b1882d01e602fc95881cb047902fe12c838b05ee0924982805d01f61e9c11e40bb87b2001c44e80350d0e0e6436640b7801625ec4848769043e258a052d6c10015025e29e834527a654dc385407986821172031c06308120f1a031d151166a2d22005c3d10015017628e84dc80732acc2f78e46806f27cc2f78b9280170f64005400d87ca225a005c00d006e001c1eb834f001601740318079012e029410f822d173e113401c40a5800e0d3c006906b062609440df8a0716e202ea04bc00707ae00341178677016622fc1338653027a17144384079806e001c031805d00160f5c006837b0aa20b02031c06306e2018c02e800b006a025c01d83d700f2003204bc037000e018c02e800d0cee02cc1898255027a01fe08883fd2d41018e031805d001a002c01b800707ae00d48358267045a053c01d406380ba018c0068035012d01e62e0824d0b41018e02e800d001600dc003834f07ae00d48358267043e08b4988844d0b820a9425c81eb0b82103c312819f202205ac865405d801600dc02e8079027204cc006800700c60f5c1a782730d8200a40d1407980ba04e4099800d006e001c005834f006a19fc0b293d91356178c4d7405d80ba14ec01b8007069e00d483580b727b63ad403c821f0a3e1edc0c781eb09560a54047868511ee25b4074862880bb01fc1b88037000e01fc02e800b0192003410f806310061984050c34f131101fe02e8037000e0f5c0aa906a80bb00dc00383d7001a01740998139083a087c361405d806e001c835821f045a2cbc2b0800d07ae002c20e85c3004e0b9a005c037000e0d3c01a800d00ba002c03f80a1043e08bc333877a8143028403f8037000e002c02e800d16e2029450380bf0177016430440a5806e002c050800700fe0c4c12a8035069e00343bd93cb07fa0e2408888c6814301fc0058037006a02dc3bd407f80ba00dc003834f001600d4006853b00c601e403f821f0efa1a54a4f85bb07dd01fe09c800d00c60d3c1eb8123131901e600680630431002e01b8079001600d402e83d700fe0b8c39681f7081e17041658abd227e1224050804b02c5028609e85672e0a5c742fc849d062e17ccaba8ab080ff093c03cc00b06e2002c01b8007001a018c09c813300ba0d3c1eb87ac80c708bc3f1400b80ba00dc00383d7006a41ac106822f0176017401b800707ae41acafe822f041a00d4171872d001a002c214800922822e6c0ad845b0b0a21d443b91c3114e10b43c485f90606114424e85c9067238dc71d8d1b10722e4202ec037000e0d3c031807f00f2017412a80a5045a0282052c037000e0f5c006806300fe01e402e8255069e028402c804b0a91028609e811116a501e61a793ff026604e403c407f800e0d3c835807f043e08b454687030dad018e0068037006a018c1388097856e1dea031c037000e0f5c00680630742093c031c037000e41ac116821f001a2cbc0319053013e0632031c037000e41ac10f800d045a0f5c00582c7004e08bcb038b2f0ac20d3c01a85c304f2072c14c8255052a147411c8009031e133c1fd817502da1cea01bc3d7001a00dc031834f05ee025c086973b02e60294107803700c6025c08680a5069e003417b973b02e60282052c00d069e0bdcb9d817327fe04e41b886c10fc6198401480a482e71c3c83286971085043604b8063069e0bdc0068037021a05540b98a0700b2014427083e109bd05ce01b8063012e00340868155069e02863d9822f001a2d5405991df027a028401381de82ab0d3c006813306e259cc3f1812384a209ca086c34f05ee043207fd6330715025e031834f05ee003401b906b04ce087c11680ff012e04345cf803900561694226410d8e1e419434b874c81ff22c4251875b0cc211343ee409780c641ac116803704ce0d3c006818f012e03fc08685bd262201140dd8475004653ec51084de821b09fc00640ff84ce0d3c01a8045037603fc086808f133623dc4de81c90f79025e387809681ff12140064063806a00dc03182bd0076018c29d80ff06e2066a07fc03700c60cc40c7800d057a07ac0b9853b006a41c407f812303a20dca091c35302aa2a9a07fc70f20ca24c4091857f0f21025e178874c80c703fc1a6803501fe018c1b6809707ce) (ReplayFast.packedGroup 6 0x71605e817500161d8c42281bd844a1d8c1a7800713120c5413141838aae358c0228571162a05be31a851d07ee1e52071d30101c50076375801d03d902f61eb800b017a060c0b7834f2a6e05d4003823b00b606f20b7c183017a001c0ba920107ae2c1c11d804d00b6056a074c16f01d106f61a79537000e08ec02681612ce606f4231819c837f2d8402241bd869e030c10941ab86be188c19e80d712bd069608996728307060c2e0419f800e067a0d1d2551571060e05e800b0ac6060c835419f8fb2590a0c1c0072402016ca0440e1939217a455f40bd81c2002c1a78769017a1584a8a81750ce6060c0dd8bc906c1066e0f580af11b2046486640e1817a002c1a787692a2a15840704193ac860636b36879281c3002c42d834f02ea19cc0c181bb179203820c1c007258505ee01185c0817b002c1a7876902ea19cc05e4175a0d6002a0b5c0d70e61058e1eb83d100160d3c8e4847d02c61d8c4c44163adde5bcc393879282b701145e493a9091a01120a9c9e3163e026c562400b87a2002a0a7c33f0109052e57183b32d3501f63f48d3f0fd201f2038c07127ad04de6778d3b093e346a097d2011e5103f6393872501bd002e1ec800a819301349c64035876a001c52c400b801600d400380fd247900d600380c9006903f61fc8311297200d207ac2070599002e005812e80fb0c7c5b7400b8016001c0ed86570e3e1a6c38f96e12e5d002e1eb800b000e03240e281db00fa2e646408cc5168a34fc2b58e5f063a06aa03ec00b019207140ed800701d601f469a813716dd01f6003800b019207140ed80eb03b605ac0a9839700fa31e2064c0f50192002c07e826f293d03f607a80c92b0d03d6005833101922cfa079c6512e8e03d49be40c9838a002e1eb800a817f1ca42fa8c1a8017001c0058ae2815f0cfc5628b4315d2278c3e78b31056205ec83a400b8016076a03cc9c90bde2b02005c0790015029643485f680170f5c005406d83d62364837400b814a002c1a980af0eca286425985fb012a1e7c0038931067e1d9cb5b836b00d902be0578c1d015e03f4003800b0ece5adc1aa8931017e5d4404a80c914be001c19f82fb050203aa064c39514be001c19f835305f612a485c82810b2a03ca05fc0af000e561c0ad839f115502be07e800b000e0fac05781db0d0628dc0b480c902c60c7407682110ffa052a057c00b07d603f41a987650ece001c498806b067e1eec0a780bf019205d4057957882eb0dbcb89800e829f2b4c07e800b1262001c3dd833f06a60fac03587670eca02bc1b797130a0502be0038563041202bca4840fd80160dac1324023a10e03f2005c00b004600ec005802309a904de69d807d8d5e053a005c00b004601f40038ae3026e076c259827c82c7076c0a9cc7d072e34ea03ec023000e2cfc5714023804601f435480a4825f001c571407d825e058c00387bb00fa002a097c0230c2604bc005406d8502054a011c00b06e2058c005800700462dc412680ed00d901f65b8824d00db4a7c03e40238016001c0ba8023217e54f43cd967b2a561c3cab24023800e0cfc01a800b000e04e40ba929f02c6211c2fd846d00da29cc011828302b101b6005813902ea001c94f816301da211c099806d030605f4b7096c90dd5060e94f937315b60b5c14184e10c7620fa0bac00702ea22dc01a417580165c4c09c813302c6001c19f87bb006a01b401a87bb26e6211c94f81832db20df427c817480db001c3b1865f00da2174b5b800f050223e20c1d29f108e1eec9b986e90e4a4e741be8175a4a620fa0b5cb5716dd059658f85f513c5058e052800b06e23df20adca8f0bc617b4589414b997a28c4654814b192505563fe8a3082a727542f485f31641053e18f86f50e8a229c4548893110a071c1218c1882472ca42f88b1e821f0ec451f40fb8bda3712079c00701e62cdc2f68b1e81e7001c11a878111861ea407d80f311f60e6c2878ab7237a1f42086c7cb050903ee4e989e113b2272428989ce81e717bc57a40eb966e17bc4f140e98e1e5aa43a6967b02125a1415d40e7965217cc4f140c996ae2b1205fcd1b1a5a2bfc5b78c311a6a34346498d3f0a7208440de40bb8d8e588a01ec1611575002e1b98007007a002c05d80bf006a058406484b32ea21d8c07340c9868a297a05fc007017e11ec01a40bf800e02fc5698ae2817f579484c40bb800e00d41b98007007a002c0da86510ed100f600b80cd27a2079c03d88268017002c01e40b7844a08dc51a40afa9be2c1a01ecb3f293d002e00380350016001c1b98b070ca617ec01e910f196a4df2005c00b014b001c01ac1db15c5002e0038373001600d4328865f0476013402d8053014a1f3423f40a5800e1eec03ec5c1081e2dac42340358016001c1b9803502c250fa01ac00706e6002c11b910f26fa5b648e885c10102226c1ce400b800e0dcc00587630ca2197c2b181610955002e0038373001600d411d8161009a016c02981910aca06ec42381d901461f5201ac373046e2cea005c00706e6520400d802d03f608940a9819103da5a9c37587bb067e1c9c4238081271a2b6c3b483f90daa1e5403e85570c6a2c52003c3d100160294003834f04b20e1c0578035016e4f1434240b787b202da01ac3d9000e0d3c00582590716064c05780a5070e0f5c01a80b701260254066868511ee))) (q (ReplayFast.packedGroup 6 0xc491d85590ab625d4071411980160d3c00e81332ce5028609c8133079a0f5c23f401f803a0dc400f403b8af2167a00fc3d7003e001c050803b06ba0ec42be40a1803e13f400e800b02320d3c00f80a102b605645b891f30ed209340fa415b96e2195c0ee411987ae028408b91c92e5a0074b89801f000e0cfc2cf8119001e0ed40d141598c9e04764b8867a822f002c00e834f01fd03be32889710ad10286005801d003e07dc1a78007014259b405ed6330711028600e800700160d3c0508117022202e2050c00b069e59ca00fc3d7003d008e1a78007040e4f04b3c91130f324ae41c7401f803a04e4005834f000e007c05e802301de04740ad876314a2002c1a7801d01de115c05e811d012e02840ac801f02b6156c3b1832d1ac61c2a050c00b003a007c05e80ef023a056c3b1972b239202820adc00b069e157ca9b8b7a823b002c1a7801d01de02f400f811d0ec6156c591825d131105668e582c924ae2d644cf411d81de02f4005801d027204cc1a782b512d503be01180bd03d6007c003833f003a04e43dd80ef00de157c6cf82e9059e458c798899d11b103be003853f0ab6038e94f815a8047002c05e81eb003e0074099834f01c6008c32780ef13121fc421040ef803a04cc005834f003e038c01195150ab65082071d70f0e120b6c57e4023803a04e4099800b069e008c1e6873280470074099800b069e001c01187690a7e038c42a8ac71311038e00e800b069e008c3b484190cf5008e0058023003902f600f800700160074099834f0c36054430c929f017a080435d8045113618e441f40bd803a002c1a780bd003e216ca8a84190c9e0dc433d40bd800e007400f929f0266054442d80e3017a106429f815a81c70074005801f069e04cc0a8885b000e02f43b184190a7e038c437867d24962622071d74710aa15a205ec00b069e001c05c40b1801e0214b5a406f800e4d02011c0070d9d007e005834f003a15643b48007067e04e4099801f0cae54dca8a890908fa08ec35d808f001e5ad448783b11231007e00e80070266002c0a88559069e02e200ec3d107ae007c00e80bd0ec6058c01196a7061e02c4a01850700dd02c600580bd0ec6008c3ac834f000e0682011c01f003a02f43b181630016001c19f80b101c65cac01180ef023a152c0ac818b0b2e07ac0d28105007505660ba8007001602f43b18023069e014c528411d800e058c05e801d003e02c407187632e56008c0e580ef867e1d8c29f853d0a8215940c884411b3e0ba435d95690336458c79892fd1339008e05e801f016205d408e80e30162058c05e8763003e5cac0118a7481c702c40f58007003e007405e876302c6038c2cb80ef0f7643343648a75008e0f143258175041a19ac01d40ef8162007c05e87630cee03bc08ec599036903be05e8763003e02c407180ef023a19d40f580071b3e0d8a077c1b314a9038e00580b103d6001c19f801f003a02f40b1834f0a7a15042b28191087e367c17480ed037601140d2932f113502c600f801d017a1d8c0b1800b10b6186c30c80ef2e56268c7518159017a007400f800b10b6186c30c81630ec603bcb9589a31d4606f44228007067e0d3c29f85650882367c0228201113655a4058863925fa038c74441bd804605660ac81b3804e00ac2a641598a3a0174406864481df007442d80bd000e03bc0ac81ca81df002c00e801f0c3618641a795c5017a1d8c42280070aca056422080ed008a020444d863902ad007e1eb801f01de297c00e80bd000e216c0e540ef801602f400f801d0ec641ac1a7800713124bf402d856481c7011435d800f16ea2b7200fc01f14be02f407785410a7e002c00f81eb003a1d8c003906b10aa033403d884505d23a2200fc01f0b3e007442d8578803f038c00f8249003a02f429f854102ea215406681b281c70f5c0718a5f001602f43b1834f000e06f43ac81a1834205d20dec0bd0a7a15040c881c501c607ac00e8163000e0cfc3dd81752a5a0ba40d2d163227a43347de848105a611dc4f341a182262622071c01d017a1d8c005834f000e216c0e4892d2b8a06940d080e3081e03b402281bd2dca2dda0dec44708ea01120d0c1a5001602f43b18845003a216c1a781bd0342486433d41a5801602f40e4834f0eb2001c2a081a502e9072600e885b017a001c0e281c9039705d45838ad48393002c05e8763108a00740b1834f000e150430d85d30dde21bc0e5817482f70a6c321415980161d8c42281bd0ced00762e183d7003a05d405e817b039217040038b070492002c4d18763069e155c9618201008a55a40ac92fd002e14720e4c175000e05ec0b08b07003a02f40b1800b03921534b9689d6839305d4005800702f602f43b18845003a09241a7855725860804022806f0d7607220bdc01d02c607340bd80bd02ea0074124801f02c6073400589d70b82001c29f85570a82124c23492c3019a2e3c47241cd8e3e5aaa00ec5c307ae07140ba800b069e001c0b0801d0e82072e9259672803b00740ba81c5000e0584583800b017a060c2a6401d803a002c0ba81c5000e058458380bd0ec621141a789d70a9a155c07681bb258601140e4c52f02ad007605e8007038a05d458381610ec6058c005801d0306011c2a6401d817a1d8c005834f003a2c2c27e401d82ea071400380bd0ec6058c0b08b070039) (q (ReplayFast.packedGroup 6 0x85a009c01f006a0104b1b8139026615a43f1800b000e020433d86530caa25641ff8013240603341e8868527a6085c47288fd11d214b41f28ba0803f007c01a864f0fc60d3c032906a803f00d4222800b000e41ac099801f0cee004e1a7800712b2004c3428b6c8083002c00383b3076a2c0200fc445087a162cb48801e80771474395402380fa1f3a00fc093019a035406b94050081002e1ec800a803b136c1d88a0c802708144ac80d504c5002e1e8801f0016001c071400b87ae002c00e801f004600ec02280072baa0074280801314ea007400f800b0046472401d8013000e0cfc02292ed0d26214435d805102e1004e003800b067e008c8e4803b003e097400e834f2bc62644385806303d602440478013001e5ad448788dd122e0c943f74045869e193c50e885112e208dc33d403b87ae0074280803b02ea008c003806d25fa014c0b091c900ba06440f58007067e1aec50285c5034900ee0ba8023000e01b497e805b002e05843f8805d0016007c12f801d069e4bb40c586932d060114119851d007501b602e800b0046007c00e834f000e54542a18547032205d43f8845300da03340f3808f010901b606681e700264e1c231815680bb007c00e817507ae018a011c3d7003e008c00380b88047017400e801f0046018c502805d003a007c01180630a0201e4003845d02c20644afe833f258617149c6819a80bb0074011800700f20584005818b2d060d3c00f95e308ba185c12493b5134657f4031833f00da1d8c961806f271a005c02980af00ba0ecc0504079803a007c011806300160d3c00382370c9e06644288091011e03340f38079010b28142e2848111b60ebc47140798016007c00e864f00db0d3c036868080c7002c1a78007143a14ec0378139012d008e1eb801f000e02e40ba8063003a002c00f834f0716053409e805123d207dc003802308ba0b2c19f86bb1221018e1eb800b003a007c1a793ff0cb614ec24a95e3000e213c0ba81390e160334b48804180f6004c04780b080470074005834f003e2874327811d02e9007e003801f004607e492596430f25008e011801f000e05d40fb81928047001c00f801d00160d3c9ff853b040a067c0c6401f803e0dc400f80630082002c00e80232e761d641a780790a0253441a7838b029a04f400b805901f101e6031801f14be00740a196830075018e1eb806300160104011801d0a7603d4198973b069e4ffca7389910eb2007c0038079067a4ad4ad19587021e029203cc00b0eb20d3c03c827300522efa03cc01d000e5c4c4c8929f01da05f4007807880c7002c00e899103d60104198801f027204cc1a793ff00465cec00387e312b20334b488217253e0ffc472852d03a6018a020c00b003a008cb9d875920ca1c3c06f96a902121d32015c34f27fe197c385402387ae007c1b88023003a00ac051851914ea001c00f8023005600740518519008214ec07a8085067e0a042da8044810b1eec526833f04ea066a020c02b003e010400e80230146001c52681f705960cfc94f8a05010a066a051c617177205ea020c02b0046002c00f801d069e001c9ff83310a76264409981390fc61954329814701ea07ac01992032e26010406680d500261cc403d85b711ca2b240cb4023803e0dc4005801f003a0d3c01580a300462dc40fb866100db59341c5402380560074005834f014616bc00387bb003e0cc429d8991149a008c94f814f015e01b41d9821a814700ac00f801d014628042e240a3803a002c1a7800727fe0cc44c8813302721f8c4ac83ff253e23945b4837c8057001c005801f003a0d3c3d2802b014603842808a7481c307dc3dd833f270e185c5eb814324464a7c2359683029e530409e8051001e0382051c34f0f4a001c9ff8991026604e432f885d2406125c94f804508d60334298837c8057007407980ee803f0f5c00f801d0056140453a8681003900ae0748175003a007c003802b160e1714005834f25da1c3c2bd812e8057007c2e2801d0a0205d4003801d258603a4976870f044a08dc005818f0202009c015808f019a4f6410b88e51a724b840f380a3075e236a038c2b100e103a600f801d01d2140441240e982ea007c005801d069e001c0748b07022e046453a968f04de07fc3334119a5da280439392c3008a52f44d8851d1629045e003817501d22c1c0b0820d003e002c00e834f2a5a249408b968f0c3a5d144c9818b2eb1045e3dd8595067e189c0b281290fd20b848a940e982ea002c074801c82032f1c381827681d30d3c1c3838b07ee15fc0a6964d0f222f1c328816a803f0f5c00e853b00160d3c9ff800702ea07fc00f823b012f032caf3401f803a14ec005834f27fe19cc2b1401d87a200741b8800b003e1d6400e8007012e07dc08b826301c70f5c05cc7151266104a050caef0be22bb204bc00b003e1d6400e834f000e04cc09c80a10fc60f5c3609673033a472423180e30172500c04b81aa81730f5c005834f02721b043ac80070172098c07485590a7a156c01481ab29f61a5c9c987a7037d038e1eb800b069e1b0400393d900660974102923b03062c2cb53892e8143007409c81330016007c3ac834f000e028439980e328061c5422b811904ba52743859203011e033431183d7067a085c080875312e618d47c383b101c1038e00e800b003e1d64003811904c6) (ReplayFast.packedGroup 6 0x26ca065d3db08b216ec07980730fc21b9a018c19700c226445e2876b11d210a49ed813108b216ec08483b313ba04140ea86e7006203a443989b30bce1b42030c3b3032e01840c485e50da213f40c485e50da217c44d98cf3021227740828bc503a606cc45e80cb07aa224c679810913ba04145d4812901c2075432582b108521b7c0f1849d1ec61f22094c86110ee33cc08483a9020a12cc09481458cae00b450c40cb83520742030c14f0a9e04241d989dd032a065c316810500c20f5406589b3075a2ed45d4876f1f0a22f443b881f1126076407081d50c960ac4a16842b0dbe1b7427886f309421e4c2e683c08197179c368885910da1bcc3e4942d24c21d5c425406187aa0ecc08489dd020a06cc45e81e7176a22ec43191c303a62f141d480610da24f3429c9581119615d437983df028a5a841c6825923921bac6e84061876604244ee8105036622f40f38ba900c226cc449887703a62f142a78195032e18b41d485c70a7a3fac06580e103aa192c158942d08561b7c0bf86dc8197041406581870966408482983df022e0684b6e96a1071a148c12b41e790ee0ea4082821503be45543b385411b720964b39406187aa041408483b313ba06cc45e85e70da214f40ef889303a62ea403080e103aa192c15884cb0dbd01861d98105021227740d988bd0da214f40ef8ba911861ea440f887703a6512c1d48109020a10c403093f70e96191c3af8db904b2300442287c9071a14441ef874905a20ef20efc87704da562ca0e41d987aa0424082892101fa36e429287972471065e04a860d012a072c0cb853b02120ecc04a83a90cc617b42f189b30da23fac4f281d90d8614d20ecc109012a17b44d985e30da20614070864b285a16cc29d8feb13ba0ea40828bc507aa4fd445e88bb1126470c0ee8ba90112274415881311b721b7437981d8830b14ec7f59053030e061437341dd90ee09b4a0e812508523ae483841db8bda26ca0cbc0950c1a02540e580950766065c2f186d0832f02542f689b3075200b429e8feb0b86065a0ecc259055d066ea24819a83a31e0445e887710c20742094c12903b2076c5de41d983b210cc0e8c1d10ce105c60c3817082f7148c58b953d02f60c020edc2ff1765076606295c916c907563c088bd10ee5d34a0e830083a71daca8c41d18cd21d741d3821506ce15545b2410987ae04220e6c57704822e9a084c5e10211072612c96bf131a2474873821c836b18c41fe410987520414331810904b250b42dc81b5031217042199193100a08a4a5e92fb0cb21a720dac3a90212096408d81bd07b606d20dec80505462c244c641b5820a50b42dc83a9021209640e687c90c2a06d4113820d03922f140d9876b118622ecaeb87a9238606f407041c98492268c46682ed0a3a060468c823d26262f6a084c1b51b721924a1685b90212089c1d48105066e42fc3aa874f136614a44a184312a362f12084d42d0b7236e432485cb036a089c1d481050f92537433588bd1186083443b88870f52072435a874b0852042419389b3178a038407e851d29e506d61d483db0369073611383a9066e104c481829f178a0384106876b2bad072e2f58188814302841d383b115a1072612a832e804f0d3c013868503390716b2193bf0ea504062948101070506fe2f98188837b1daca2585b9020a195c26997210de61d9c3c491c529a617e42019021075a4f320ddc42921e106d600385730bde02520d9d60f295906ae51f83a713fd069e21c89cb0962210204ec3fd013906963058ba8834715f41d38590812b0ecc2ea402d805a0d641d1408783ca06dc26e8095095a021a0d0c4d90446137437486ef014e1eba0c3c1870bf5067e27a86e8833733d42f18cf6833314f44d384b31fd6414c0c2885d1051065e0748934829312b427f84d8818303040a44193853a511c95284de832317a4579418d842a532a065d249060a232a024c8030a7a4264065804883174f6429184b309ba02a4175810b0ea5060e29e888d243905fe27884a082f71bcc48341758a7a12cc1259751085200b42d3866882e312cc17a416b89661e6a0b3d34d047d0596b488e6682c70d3cb47865707a216720adc5e107b905661d983b515d9055e1fb82550f260c3414e414f8b72512a07ec0fd0f221e4c30c8ae6828f0ecc5f4412999aa2ebc1798b4a805700ac9ed411d8e3e0964269410f8e1e419408741198a7a142452d41178cae256a087c75911921e42084d56f08e64f8a080c3110bad03e6324951081eb470ca6440f38b76069a077c02f1605017e32d805e81d314fc426406f80de4cfa031c65105c9010e29e804302ce018a071c6fb1ebd0216b478543010903861d68300818b53545f040b98be226ca058c43d088a4f4c48e841f12b22c2a057d3d30a7a21643a08613015e17641fb8505118902be42c874117b60fdc0bf40a58c2212dc19c40a38bea26ca050caf907562ef204bc8192b05024622a8fb0810b0e042c9407d8ede1db45bc8a7c80f31d8c476856280db14ec21e92b300cb111421e858a80c7010c84c405f86b20cb202ed3db08b214ec2dd80c5256604ea022c70f2d55010e0628466806b12cc750805f051e142c021401f89663a8414786e309fe1e32009c3d707b20ed400980070766285a009c01f2842004c00f9637027204cc2b487e30cf625641e893d30762)))) (q (q (ReplayFast.packedGroup 6 0x10c02a85e100ba03bc1ea86e70fc2013a021c009007623a4214800713222f142dd800f0f86010c0c681910c921dcc37d86b510ea470c44094a929924f8c2a283df0bf20eda021c00f000e00ec004845927b614ec2dd8041022e032c07481292abd00ee01d835700860fd41e9879307125b744229225079d010e01d800f000e00245e2804300c2021c00381a1031a0614045955f0bd2074a045c6fd0eea001c01285f90f0e234444283432895021e003866307aa15cc2f485f52abe26cc291818280c300ec0038043001e06140b3800f000e1f0c0ef818c8087001c1ab866304b2552c01697212c661d8c2b183d3047e06f201dc00f000e06140048663008600b401d818d010e02943ac892d01be0184aaf85e90bce15cc4d9808b1145018629e886d00c2275a052c1a1031a07643e180a52abe17a42b983db28960afc0e040a5815e1242043c779000e003c07e80d101a6021c3e1810f014a05cc23f408781fa034c0688649000e003c043955f0bd2179c29c85731366072428e8595247225fca2584290bf21ad44329232810f001c29e8859068e1bcc0ae403b800e003c08e81a10c96021c42c803b0e2a1f0a043c2491346037c003955f0bd2179c2b989b30a3a029c68c403b93460964003853d10b21d04b6586f32dba07441c589b300760f2a021c00f000e06140048bc503ba063404381a10dfa059c021955f0c06179cab589b3119e148ca2586a7120d010e00381a10dfa19243ba81d90cc614f40d881c107b6512c02186a72aa6148c0cb41b185621b74448889507ca2f0c1a5881a82cf003c00381a1031a2f140c287c30e5a0784007800703221f0c0c686fd030a002429e8167136636d4a25846f0655059e37e864903a1021e3248007178a1dd400781d903be1f0c052955f0c0617a42f385390ae626cc29180872896191422a8595099a1d84433834b11aa1e2c5e140a5800e14f405281670a4612cc0c581b107b9059e29e8649000e198c4d985f50c0e261ca2586a708aa10c43a588750e0e22042ca82fd0d1a15842af86f30482059c24141df800e2f1400781df03c3557c301829108aa512a0efc007178a1bec32481df02bb05744d941df8a7a2f14810944b0bf2115414841dd84b20acc0ead6292b3d0746003815da4c2512a041c5e52abd002600781d10012003c00381d480130024007800702ba020c0c641d98c16324a0ddc1b90fcd06165f783a51a19020e0078007034a17b42f785e3136615ccaaf81d901ee512c35380830eb213a407297450d2e037c0d0849d0de606ec91c4083800e003c0d285ed13660764a2586a70bde15cc2f1955f0a7a3fac5e28773030a068437e80831786077444188cf05861e24ab5824107be17e4baf85d9095e24da0eec1dd07b62dba041c6fd0ee6182c1f293a31122233c1588083103e0f6c2738b50830b17840c241d9800e003c0d285ef0ae617b44d985c3005a0722004c00f000e0754004418d83b234d2004c00902ba14ec0078007034a17b42f785e3136615ccaaf8feb289606344dd861d01ca2c4429a858129825144900898c83b30e9460341d583aa06920c8c7c303221a8cb064009801e001c3e1815d034a198ca2582e90012170c28a91ad0a5600b430681c981d224d422081350ac90576007800703520574331800f000e07240d2410384b20a84a0187150eb2261c2638751020608f20e4c2590a76001c2f685ef136615cc7f581c900de26320eac5ef03a70f542b941a58c02348a0c6c00f000e1f0c35c8bc5031a2ffc0d28bc32b1214540f083e507b62d448de88332355063635c8007001e0e9469188df0a2a17b42f189b31a360f6c0c28b6f031a06820aec15d001e074600381a8834353d4180415d8b86046c016825902ba06842af80412ce600cc20a947c83832d441d28b6e836757dc68041a9acb20e945ff85eb17c501061ad81110081068600c868f0ece59ca0cfc87510ee470c4538092832f241c441419198161a8c6034147978630340a38c06830f21dc430867106ce15520b8c52302e105fe1f286fb02b32294ad6414781f2221c44288d31152024a084c10913e9024e37d8092821356ac3b8409394ee52a2047c417105102266d084551b81012681084b3033d00c694e906a801f042401880490112198c00b80290476023c04981052d22003a044c3b511f101260188007044d010612c838a806300c4003817f028e0ecc1da8a130062001c0bf83b50766051c0c3804127b604cc0658190808304241d98031000e0ed40bf8147030e01043b5810515e23e1445e88c30bea17a443b888702b22bcc29e804915f60224099813903822bacaa98af8830f00c4003817f028e0ecc2f783b515e905fe1ec803082f70fd426b408b8a525422018c1970062022c0bac573075217d42f989b3031216ec22c93db00ba03a409d891d2291022e1d980310ae6065c1d48109020a198c2fa85f30bd226cc0c486d10a7a01840a781d3178a14f44ee8781117a230c43b8893110e077c5da804901c2575ca1695531b7205ec39087c8809314f433181752042414c02481832dba18d431c946b011501866da83eb14f211ec42c96cb0b12027c38a8329071500c6018818900c20ecc0cb85f10bca26cc36890a701c2061c0bf8bc4830f03dc8538a85144a2b0c0b7872a82ff1dacba5944a8063053c01841298bce) (q (ReplayFast.packedGroup 6 0x6e1a78464800b034c1ec80d307ae003c069800b0036003408b834f0012198c01583d101ce013402f8161160e59cc002825f25fa014c275807109c21f348e780fa80f70134a7d80718be2051202fc00f0012034c33180e7021e08441a7906b01fe00c402880590b3e00f63e680f28063097c069906b07a2002c018807f10a100ae007800900360034069834f0cc60f443d9802b02c22c1c17d9673000a4bf402994fb017d00ae1a7906b00be115c385401b81a60f6406983d70cc6003c00480d3069e003432b898904be097400d876907a247243778423005605842a680470b3d00ae1a7876920d647cc15b859e8037195c3b4839107ae04e41e882c506e652e43f88023067e1aec77c816d1ff1003606983d90012034c08b800d069e198c00d802b07ae00f4583812f009651ec925838880971d8c1a7964d10f500f6331800f0012034c005803d069e2e7c1e8906b00622dc40fb805900a2031ca7d804b024500f63dd80ac8057034c1eb800f0012034c08b800d021e16ec9ed801b069e002c1e88371253e4ffc28d87b3040a0e1c0679687286a02640bb8f868037034c1a78117001a00f4331800900160f5c01583d100e2012c0b0807b0036265c1c396532d0e042c3a7407b9da221741c58387020207a2025c00f0012043c10880d3069e002c83581f7132e01ec1c3804b2d0e022a01ed3db026614ec22c885e8057003c00480d3022e0034331800b00e20d3c0878023067e084407a8b0702c200ac17c803d03fe217425580530ef64fcc2cf40718012003c4f180d3022e00340b180ee801b034c1ec800c809b0ebc680400d822e0024331804d00e203b406983d7001e0024069800b015a043c1e88371001a02f40fb899700f6016402880d8817b002c08783d1001a04a41088371015a04e494f8293174a3b347c48145051a026c0aa400d95fe2d1c5a080cb16862ba437e800c815b008c19f80f880e3002409d80d307ae0024069866300e202b203dc00f0012043c10880d3001600c4088838d2ca65a1c03d808a80e3003c00480d30016045c02683d106e201c405e929f019205f4004800f01a6002c1e8837100e24a7c08780bd0422096c766828d21d248acb19908d02be40aa064c133027221745e0817c817b278c2f4814680e3043c33180fd00460cfc07a821115fe2d1c5a080cb02fe2ba2026c11701a60d3c0058009001e198c1e8837307ae0834087813b009a01c4094972910ee229c05e80c90b3e148c0f481f9038903260ae801b12762e94af240bd81fa008c5e84071968e2d045a18ae90dfa01c2026c00f0012034c1eb834f06e6198c1068117001602f402680ac807b0cfc01e823b17820322026c0d3069e0dcc004866307ae0f44005804d02ba006c0fc8081271a059eb43838682bb05844cb9672809b0cfc026803d803607e401e938d0dc601ea026c23b00b601342b1938d0ec62f0205ecaff168e278c5a080bd0bd22d140a3cb310bea05ac58f4145875e33ba087c10f158904ee33180ec82530ebc69d411781a60f64004800f01d60ebc46f410f875e2dba07ecd3f075e2d1207dc98f0d3103e639682e322c903d63dd90e881e70cfc01186bb21d103be2f48b3081a700241d440cb8ee61dd459540bd833e4552056c34f07b2029c1b981612ce6492c0ce40a783ee02f4b3680fe814b438c1468ec881170a1c4178ec08013001c1138008810f070c0bd40838be6282202ace450bda370a027c35904a2480410387048083390c2f68dc0807703ec7234009800e003c004803b0366010402a804f0342020c97686f3000e003c039849d289610cc87886a70d72063408187c2809f013c0d940558082003c003803b036600245e280550342021c0c686fd010601cc24e944b0d4e10cc8784087801e001c02a8009007606cc020808704b25afc150808300e611c425e4055801e001c01d81b30106003c0038009007606cc0208055010f001c5e2800f0f86021c0d086f7001e001c0d087c30106192c039849d0db6225443c94a12895021e0078007009f020c85380b88083003c003803b03660024030800f000e013c0c68185007606cc5e280410342512c3bc86a727fa44dcaa94041800e003c01d81b30106003c0048007007606cc02080558cc6001c2f885f3136615cc0c58170809f010452e800f000e010401d81b30012020c02a825903aa013c38b871907fa0fcc1ab954b067659ccb6e90bf2d7a1092027d53d0d365994b6e96bc8083003c003803b03660024020804f00c313f4041404f801e001c3e18191178a06340d981850a6e512c207843301f2051c0c388828083003c00387c30076002412c80410342003c00381b3030a512c2e094a110ea17948e1955f10b62f143ba804322650106020865704b20d5c4c4404387be0752020c00f000e00ec0d985f10bca26cc2f9955f096615cc1ed814480770024003800f0cc600ec9ed8043034203ccaaf804f008201840ec8b4f07aa0982030c00713222f14007818d0dfa23a4214944b00ba1a9c45c94b721e226cc158849d0a4602b40e04041a7b614ec12c80412d7e0f8c0de404f801e001c01d8009008603ccaaf81a113222f14474842908b24f6c2dd87c3009e06340c886b527e221d42e480f4809f003c00387c30dee192c29d8041289604ec93089b307e20722021c009007611649ed85bb000e) (ReplayFast.packedGroup 6 0xc5e281850f8606cc0c686fb0bca557ca2585c1081e115405c80250256007a012d6d92216010200fd1a120061cb432884b300920a3c0a08148800701440068003006e12940148185289606344d98455003e00542c7401f8382282c49680250eb2021c23e81a114ae0764158912e800701440018bd516a2302c5e18321003e0964ac894250c9e0c2c06d811b2ad21bcc106937d17ba5434180851103b21d1c86c82d8803f00340018bef180e01445ea8c0b17e22d445e185a3003e303400d8bdd0a2246f44548849110a58d43b8842926fa068200dc02d0072006a00fc7790df60564ad683df07ca22a40ec888506ae0234120838680070034028800304b25094327830b023655a410682312a2a4df449d950d069204940ec83690382068440b82b1252a010c1de4003874a00340288185000600b40e0801f07aa07641a58039008e1944027806b051219d2023c18d0ef202bc69d81372abe19341588539296100e6018843f02de13846dd81ba803f0034028944b003626cc08c85e72abd006e018843f02de094a001c3a5001a0634028944b0f861ab45e286fb030a51bc00f803919de179c28880e32abe006c14588a90bf20f7c442961b011a05440014039832a1ab42a7862d098a10fc03c94a5207e08c449d839102621b1420681a71a76554c01c88830c0a180c44984a127dd007e0c687c30d5a51bc5e285730bd217d4aaf89b3003e34ecaa98039110617e444995bb067101162e08127081e04fc022401f8ca2007a000c09b00021e9c05a952d054d0116171872d20290066161959d00321fcc975402b8f02230c3d4856c8033071cace82ad07d90036a25800d012a0062007ca0b0ca2003c02d400d875200340158759008a5cec4c380df0eaa149c0ed404580b200340158019141600942f585e30312011402f400d8752011c02c802b002a0064037809714160d5c00686510ca600ec0598067029a0e243188069035500ee01d942480df011c02c802b002a006400b809700cf282c0598bca80b7282c7be8bf32cd21ee49be403b846200ea023c0190b660414023805b006e10443c088c31176221c8e1886315ae2b3405092a708aa17fc1ef81cd0489016e0028047003224a41d883ab1775011e015801900b200540d1802b00b2006400a8047012d016600284ef003100ae01587c900310106b0384d8803300640d2403b84b25afc48e91490d8900dea1c80670075006601b8018807750e4a12830b00b65b0a01cc7752ad653f4aa94019875200ec002802b0bd600e42f685ef00b201bc2098a0b004a06a400c804500822f72037c03b000a00ac2f5803900b2300c00c8df080732d1401c87f8807700ac002803b168a2cf400a80ea80770014015806f0bd617bc01c800509ca00542b940399caa00e401d8dff14e210fc0238a69213224dc25782df035a4b12037c7f91c8200547164045941625dc672804700e10096090804507ea488a00cc00500de187408184e901ca1e5401293f90662443404294f9029a0062037c06f12ee011c0278ce5141601c652583b9006602c440a406f800a53e2027c53d0ca204740278b0b10462e0c1ad8357123a023c08f406981ee1a5cb28884280ab28142e2805480cf09641854055836607ac2b98127027e04b40eb8fec80a7015c33e403784d60ea2015c0370056025201bc1a500570ea428a85e30bde17ac2f680370b6600ac0298055031226cc83b843f0ae604d4a52853500bf0ecc3684055820a01545f293f51b46230c06287a92e2e564202ac9b3087e15cc03c8674805717b44d98055006e011c015802f8c9e2044110402b834616cc08285eb0a2a1ce403e80c50f0222f446188930f521d0c3a480690de600ac1ea802f170a56642614055806e014e00284ee80830394257861d000a13949fc857303660534538858a806f00142f7803709ca17b44d98059035241dc2b98131026a06e416f858a806f01443f585eb0bda014401b805f008e010402a80531b41017e6ea8dfb1bee014e3568108808f170c01840378bd6014401b86ad26fa010421f8df6806f17b40288b830a2a1ce401b852b0112466a01bc5e30bde17b402986510bd6145401b91bd114e22a4403884900b2011c15491b5041a15a481f84290b2e375424d8df680b3178caaf4037806e2d340cc8b8680a72924b2c8d1b033233ba028c00509c900f6327942504b21efc34e403181d21c24531970e805f1944750402b83360c8420040298792581c33a401b8df61f1200cc1f100f1005e00c802f029a06d44a7400f86ae003633a867700b61f92004c00500122fe41d28d1e801300142f78a030bde0e9452040058cc6003c00480d3000a00a400b940907a2254c00589c712da1a141eb83e502ca2462002c0d307b2034c1eb8005001a045c069834f0012003c331801b07a2578c0158161006200f4028805300b601ec2a1860f2d06027c061859280a30d3c768806f00960e2a01ec4f702d100c6069834f001e195cb47877a8057003c00480d3069e045c00680050036578c835802b0062014402c803d00f605a201ec3d102865a0a018c00d01a60d3c08b8005003641ac0fb8bb1027a00c40a696648057198c00480d3022e0034002801b20d607dc007834f021e578c1e8800b0cae1264b47966700ce25c40288169009608440268389007a5a1c0a284350149))) (q (ReplayFast.packedGroup 5 0x1d8c329891d13f600ca000c0010bc2000a004c3150139000e001800105720022001c00107b6185400083db00060024000822b0ae6003420785c1027e00541e9885b020e00b40c786190302004416682ef01524a940ab80de80231944031884509024d0c00840158ae6008400a81bf008900560108651006a5a8c3bd400f8f0a1da2006c001045610fc33e4009800a13ca001c00107b6185400485c305d200c400181cb0129000e09f81eb034a049c02a8fed0cca2f0a000c001001a000c00a8991270e070c0c483f7001d00560068001000a13bc0a78003075200943e4944b002a26cc2f88189003201f412c95910c9e047434e88450bce47fc1c6805f08be0ce200cc84b0de6179c42c805e802b0004a25800d000a13bc00183a9005e006c0c485c110b60102001c001000a13bc015801500021f2400083a9000a13bc01e803b1b72000c4d98bc50df61dac006944b109616b401c8188800700045e28105006e4fd445d91c311861ea444388bd1126003400284ef007a007c0c48003075209ac1ba809329ae53240e7801901c2429c020403d8056000400284ef002a000401e89b3178a04140a793f511861ea43e4942d000a13bc1d4810501c63d7c1dd8db8807b00ac000800509de0054000800509de053c1d4803d03121704017803f0083179402f403f8002000c3e4800509de2f1408293f51176470c46187a9110e22f4449800d00560ea413583751b721bec04994d7299255bc3a285f9039e143418d83d52c3600640558a1f0c86256407086c503ca12cc12b8192807b000400284ef06f200ae2b980a300020ea4006802b0f92148c389402b806e000400284ef001a15cc5e2876b075204140ba85e90be6017c0c4843f060e14f401f8db501c211a4a55802b07be5d8c6dc40378002001427783a90b2a00c40c485ad2895000e1d989dc80030ea402880030076000c006800113224e1c0e183f70366003e05c86170a3a056ca90897f03ca06dc06084dc8003014401b8003001e003400a805d174a000201bc00d00a2000c01b89b3007217c40d940398b7601b447440378f8606345e286fb0ee6070400f81b30be615cc2f2955f2012429cb41807315ca150c0ec884f0e5a06840bc84af0c9a0ac4a4c86c507862f0c1b290de803f16ec03b400380a2003400f8025006e000a012c92d0eb21a22001c051003e000c0068029002a06140c68001289617042078a532b71007e028803d000600343e1801f007200946064039978606140c687790382000c0d986fb010600e4380815880730f941ea81d8803f00340018025003d00064d981c10ae604fc0938000804b01840d9401f80a2) (q (ReplayFast.packedGroup 4 0x42001c001001a0044009800f000e015c001401380020034008800f07a2002c33e8017118e019421b4003844a000c13b400f869e001c1b98225046e000c3f2400d80020d3c006800f01fe004412e864f2a2a045458d801307b2014c09e401387b225c2007c001001600440068001069e193c4c4825f0ed20dcc11b822507220f441ec83d70b82007452a83fd001d003600083d9001a00041b8800d0002004400c80130b3e0f5cb898013000e04e45d680810cf61574b03801b003e0ebc00a85a31a19007e1d780151a6a01d4686401b961e2d04596815315b6024200cc001002200343f1834f000e029a006c00d00020d3c0088373046e08941eb8019135a006c00f801d8002001c00e8001000e0d3c1b9840f2a5a043c073804d028a0ebc00a8a49085e026c9ca8faa803f54fc086903280370f5c1a7800706e6103c961801b020a145a00dc40f067e008c07e91630176039a00cc5c100020d3c0088373046e08940fe87e6801b000400880190b2e16fc1a78373044a0f4400583d7000e4b0c00689970036059c13d401591ae336a006d2c3067e00a400d801504f6588c0068112803707ac46c80eb020a433200cc34f016e0dca00ad163051a3cc2008c001000e00144f88b3d075e34b2000c0010751003606880dd0a6611d448f889a8007) (ReplayFast.packedGroup 2 0xc00380010295000e1c98001800a0f6400080cd000600141eb80072d2200340058685069e009c50e864f2a2a0f44004964d001e012c0f78a05035d003e4b683b511fd00361a780070002035c06a80cd280a0e1c0058684800b089c0004003800200144ae83a5075e24ac00389008003000c006800101e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39997 : (runProg 6 (evenMask 217) (s39997,get4 s39997 0) p39997).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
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
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h79 h94 h96 h100 h116 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u124 := (R (R (R (R (R Z3119 u92 92) u116 116) u122 122) u123 123) u128 128)
  have good : Claims4 f s39997 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3522,(R Z7143 u116 116),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),Z4945,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1605 u79 79),Z5402,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2411,(R Z5788 u124 124),Z2411,Z2411⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3784,Z7362,(R (R Z191 u76 76) u100 100)⟩,⟨(R u28 Z981 28),(R Z5019 u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1826,(R Z5506 u124 124),Z1826,Z1826⟩,⟨Z2619,Z6733,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z366 71),Z4168,Z7584,(R u71 Z366 71)⟩,⟨(R u7 Z1146 7),(R Z5126 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),(R (R Z5615 u96 96) u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2839,Z6850,Z2839,Z2839⟩⟩,⟨⟨Z621,(R (R Z4508 u100 100) u124 124),(R Z7792 u116 116),Z621⟩,⟨Z1379,Z5269,Z1379,Z1379⟩,⟨Z2224,(R Z5698 u100 100),Z2224,Z2224⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6944 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3593,Z7196,(R u65 Z25 65)⟩,⟨Z894,Z4963,Z894,Z894⟩,⟨(R u65 Z1701 65),(R Z5433 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2444,(R Z5816 u124 124),Z2444,Z2444⟩⟩,⟨⟨Z270,Z3824,Z7443,Z270⟩,⟨(R Z1019 u116 116),Z5039,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z1893,(R Z5529 u100 100),Z1893,Z1893⟩,⟨(R Z2665 u123 123),Z6764,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4268 u100 100),Z7652,(R u65 Z431 65)⟩,⟨Z1197,Z5149,Z1197,Z1197⟩,⟨Z2064,(R Z5634 u96 96),Z2064,Z2064⟩,⟨Z2863,Z6869,Z2863,Z2863⟩⟩,⟨⟨(R u46 Z667 46),Z4628,Z7829,(R u46 Z667 46)⟩,⟨(R u28 (R u12 Z1404 12) 28),Z5317,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨Z2250,(R Z5723 u124 124),Z2250,Z2250⟩,⟨Z3322,Z6991,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,Z7260,(R u1 Z42 1)⟩,⟨Z917,(R Z4985 u96 96),Z917,Z917⟩,⟨Z1756,Z5454,Z1756,Z1756⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z5841 u124 124),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z310 7),Z3861,Z7475,(R u7 Z310 7)⟩,⟨Z1062,Z5066,Z1062,Z1062⟩,⟨Z1922,(R Z5582 u124 124),Z1922,Z1922⟩,⟨Z2682,Z6793,Z2682,Z2682⟩⟩,⟨⟨(R Z490 u76 76),Z4368,(R Z7687 u116 116),(R Z490 u76 76)⟩,⟨Z1231,(R Z5185 u124 124),Z1231,Z1231⟩,⟨(R u121 Z2119 121),(R (R Z5652 u96 96) u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2897,Z6889,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z713 7),Z4712,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5349 u96 96),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R Z5745 u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3384,Z7037,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3708,Z7295,(R u7 (R u1 Z99 1) 7)⟩,⟨Z964,Z5003,Z964,Z964⟩,⟨Z1802,Z5478,Z1802,Z1802⟩,⟨Z2556,(R Z5871 u124 124),Z2556,Z2556⟩⟩,⟨⟨Z334,Z4060,Z7513,Z334⟩,⟨(R u94 Z1107 94),Z5099,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5599 u96 96),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2757,Z6820,Z2757,Z2757⟩⟩,⟨⟨(R u12 Z553 12),(R Z4452 u96 96),(R Z7721 u116 116),(R u12 Z553 12)⟩,⟨Z1282,(R (R Z5235 u96 96) u100 100),Z1282,Z1282⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5672 u100 100),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6915 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u12 Z777 12),Z4918,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1554,Z5377,Z1554,Z1554⟩,⟨(R Z2347 u125 125),(R Z5766 u124 124),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3452,Z7070,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3534,Z7159,(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R Z4950 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u28 Z1623 28),(R Z5413 u124 124),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2425,Z5795,Z2425,Z2425⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3793,(R Z7393 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z985 28),Z5026,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1830,(R Z5511 u96 96),Z1830,Z1830⟩,⟨Z2634,Z6744,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z370 71),(R Z4184 u124 124),Z7601,(R u71 Z370 71)⟩,⟨(R u71 Z1161 71),(R Z5133 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),(R Z5621 u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2850,Z6855,Z2850,Z2850⟩⟩,⟨⟨Z644,Z4541,Z7799,Z644⟩,⟨(R (R Z1390 u92 92) u123 123),Z5276,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨Z2233,(R Z5704 u100 100),Z2233,Z2233⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6957 u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3609,Z7209,(R u65 Z29 65)⟩,⟨Z902,Z4968,Z902,Z902⟩,⟨Z1712,(R Z5437 u96 96),Z1712,Z1712⟩,⟨(R Z2452 u79 79),Z5820,(R Z2452 u79 79),(R Z2452 u79 79)⟩⟩,⟨⟨Z289,Z3828,Z7456,Z289⟩,⟨Z1023,(R Z5045 u124 124),Z1023,Z1023⟩,⟨Z1898,(R Z5540 u124 124),Z1898,Z1898⟩,⟨Z2670,Z6770,Z2670,Z2670⟩⟩,⟨⟨(R u12 Z453 12),Z4288,Z7659,(R u12 Z453 12)⟩,⟨Z1204,(R Z5155 u124 124),Z1204,Z1204⟩,⟨Z2076,(R Z5639 u96 96),Z2076,Z2076⟩,⟨Z2868,Z6873,Z2868,Z2868⟩⟩,⟨⟨Z680,Z4640,(R Z7842 u116 116),Z680⟩,⟨(R u28 (R u12 Z1408 12) 28),(R Z5327 u96 96),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨Z2254,Z5728,Z2254,Z2254⟩,⟨Z3335,Z7010,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3654,Z7266,(R u65 Z62 65)⟩,⟨Z941,(R (R Z4989 u96 96) u124 124),Z941,Z941⟩,⟨(R Z1760 u100 100),Z5460,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2509 57),(R Z5852 u124 124),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z316 7),Z3875,Z7479,(R u7 Z316 7)⟩,⟨Z1073,(R Z5075 u96 96),Z1073,Z1073⟩,⟨Z1928,(R (R Z5587 u96 96) u100 100),Z1928,Z1928⟩,⟨Z2686,Z6798,Z2686,Z2686⟩⟩,⟨⟨(R u12 Z503 12),Z4392,Z7701,(R u12 Z503 12)⟩,⟨Z1235,(R Z5195 u96 96),Z1235,Z1235⟩,⟨(R u121 Z2126 121),(R Z5657 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6894,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4904,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1484,(R Z5353 u100 100),Z1484,Z1484⟩,⟨(R u46 Z2297 46),Z5753,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3390,Z7047,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3739,Z7300,(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,Z5007,Z969,Z969⟩,⟨(R Z1813 u100 100),Z5488,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6715,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z338 7),Z4084,(R Z7520 u116 116),(R u7 Z338 7)⟩,⟨Z1114,(R Z5113 u124 124),Z1114,Z1114⟩,⟨(R u7 Z1986 7),(R Z5603 u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6826,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4460 u96 96),Z7771,(R u12 Z557 12)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5241 u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2194,(R Z5676 u100 100),Z2194,Z2194⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z6924,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z4926,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1563,Z5383,Z1563,Z1563⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5770,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3489,Z7075,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3548,Z7167,(R u1 Z17 1)⟩,⟨Z877,(R Z4954 u100 100),Z877,Z877⟩,⟨(R u1 Z1666 1),Z5421,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2429,Z5806,Z2429,Z2429⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3801,Z7417,(R u71 (R u65 Z231 65) 71)⟩,⟨Z989,Z5031,Z989,Z989⟩,⟨Z1834,(R Z5518 u96 96),Z1834,Z1834⟩,⟨Z2651,Z6752,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z415 65),(R Z4208 u100 100),(R Z7621 u116 116),(R u65 Z415 65)⟩,⟨(R u71 Z1169 71),Z5138,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2042,(R Z5625 u96 96),Z2042,Z2042⟩,⟨Z2854,Z6859,Z2854,Z2854⟩⟩,⟨⟨Z650,Z4578,Z7812,Z650⟩,⟨(R u28 Z1395 28),(R Z5290 u124 124),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R Z2240 u123 123),Z5711,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),Z6975,(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3614,Z7229,(R u65 Z33 65)⟩,⟨Z906,(R Z4977 u124 124),Z906,Z906⟩,⟨Z1724,(R (R Z5441 u96 96) u124 124),Z1724,Z1724⟩,⟨Z2463,(R Z5826 u124 124),Z2463,Z2463⟩⟩,⟨⟨Z295,Z3835,Z7461,Z295⟩,⟨Z1032,(R Z5052 u124 124),Z1032,Z1032⟩,⟨Z1903,(R Z5549 u124 124),Z1903,Z1903⟩,⟨Z2674,Z6784,Z2674,Z2674⟩⟩,⟨⟨Z473,Z4304,Z7672,Z473⟩,⟨Z1212,(R Z5170 u124 124),Z1212,Z1212⟩,⟨Z2080,(R Z5643 u96 96),Z2080,Z2080⟩,⟨Z2874,(R Z6879 u116 116),Z2874,Z2874⟩⟩,⟨⟨(R u94 Z686 94),Z4680,(R Z7849 u116 116),(R u94 Z686 94)⟩,⟨(R u28 Z1412 28),(R Z5341 u96 96),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u12 Z2258 12),Z5732,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3353,Z7018,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3665,Z7278,(R u65 Z66 65)⟩,⟨Z945,(R Z4993 u100 100),Z945,Z945⟩,⟨(R Z1764 u100 100),Z5466,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2538 121),(R Z5858 u124 124),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3883,Z7490,(R u71 Z321 71)⟩,⟨Z1077,Z5083,Z1077,Z1077⟩,⟨Z1951,(R (R Z5591 u96 96) u100 100),Z1951,Z1951⟩,⟨Z2691,Z6807,Z2691,Z2691⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4412,Z7707,(R (R Z541 u76 76) u79 79)⟩,⟨(R u121 Z1268 121),(R Z5206 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u46 Z2141 46),(R (R Z5661 u100 100) u124 124),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R (R Z2927 u116 116) u118 118),Z6898,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z758,(R Z4909 u100 100),Z758,Z758⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5358 u100 100),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R Z2321 u61 61),Z5757,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3428,Z7055,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3757,Z7314,(R u12 Z158 12)⟩,⟨Z973,Z5011,Z973,Z973⟩,⟨Z1817,Z5496,Z1817,Z1817⟩,⟨(R (R Z2586 u54 54) u58 58),Z6720,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z342 7),Z4104,Z7552,(R u7 Z342 7)⟩,⟨Z1129,(R Z5118 u96 96),Z1129,Z1129⟩,⟨(R u7 Z1993 7),(R Z5607 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2771 u125 125),Z6832,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R Z4472 u100 100),Z7777,(R u28 (R u12 Z563 12) 28)⟩,⟨(R u94 Z1331 94),(R Z5246 u96 96),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2207,(R Z5682 u100 100),Z2207,Z2207⟩,⟨(R u57 Z3022 57),Z6933,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z811,Z4931,Z811,Z811⟩,⟨Z1579,Z5389,Z1579,Z1579⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5777 u124 124),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3500,Z7089,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,Z7173,(R u65 Z21 65)⟩,⟨Z887,Z4958,Z887,Z887⟩,⟨(R u65 Z1694 65),(R Z5429 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2435,Z5811,Z2435,Z2435⟩⟩,⟨⟨Z265,Z3809,Z7428,Z265⟩,⟨Z1002,Z5035,Z1002,Z1002⟩,⟨Z1838,(R Z5525 u100 100),Z1838,Z1838⟩,⟨(R (R Z2660 u116 116) u123 123),Z6759,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4248 u124 124),Z7637,(R u65 Z424 65)⟩,⟨(R u71 Z1175 71),Z5143,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2054,(R Z5629 u96 96),Z2054,Z2054⟩,⟨Z2858,Z6865,Z2858,Z2858⟩⟩,⟨⟨Z654,Z4612,Z7823,Z654⟩,⟨(R u28 (R u12 Z1400 12) 28),(R Z5310 u124 124),(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨Z2244,(R Z5715 u124 124),Z2244,Z2244⟩,⟨(R (R Z3263 u123 123) u125 125),Z6983,(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,Z7242,(R u1 Z38 1)⟩,⟨Z911,(R Z4981 u96 96),Z911,Z911⟩,⟨Z1743,(R Z5449 u100 100),Z1743,Z1743⟩,⟨Z2489,Z5831,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z304 7),Z3854,Z7468,(R u7 Z304 7)⟩,⟨Z1046,(R Z5060 u96 96),Z1046,Z1046⟩,⟨Z1914,(R Z5575 u124 124),Z1914,Z1914⟩,⟨Z2678,Z6788,Z2678,Z2678⟩⟩,⟨⟨Z486,(R Z4320 u96 96),(R Z7676 u116 116),Z486⟩,⟨Z1224,Z5178,Z1224,Z1224⟩,⟨(R u57 Z2095 57),(R Z5647 u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2878,Z6885,Z2878,Z2878⟩⟩,⟨⟨(R u94 Z695 94),Z4696,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1458,(R Z5345 u96 96),Z1458,Z1458⟩,⟨(R u12 Z2262 12),(R Z5736 u124 124),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3373,(R Z7025 u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3690,(R Z7288 u116 116),(R u65 Z70 65)⟩,⟨Z952,(R Z4997 u100 100),Z952,Z952⟩,⟨Z1788,(R Z5471 u124 124),Z1788,Z1788⟩,⟨(R u121 Z2547 121),(R Z5864 u124 124),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z3966 u124 124),Z7506,(R u71 Z328 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5089 u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5595 u96 96) u100 100),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2738,Z6815,Z2738,Z2738⟩⟩,⟨⟨(R u12 Z548 12),(R Z4438 u96 96),Z7717,(R u12 Z548 12)⟩,⟨(R u121 Z1276 121),Z5221,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2166,(R Z5666 u100 100),Z2166,Z2166⟩,⟨(R u57 Z2940 57),Z6902,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z773,Z4914,Z773,Z773⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5365,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5761,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3445,Z7061,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z179,Z3778,Z7344,Z179⟩,⟨Z977,Z5015,Z977,Z977⟩,⟨Z1822,(R Z5501 u124 124),Z1822,Z1822⟩,⟨(R (R Z2610 u116 116) u122 122),Z6726,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z362 71),Z4124,Z7569,(R u71 Z362 71)⟩,⟨(R u7 Z1139 7),(R Z5122 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),(R Z5611 u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2828,(R Z6837 u116 116),Z2828,Z2828⟩⟩,⟨⟨Z599,(R Z4492 u100 100),(R Z7785 u116 116),Z599⟩,⟨(R u28 Z1347 28),(R (R Z5256 u100 100) u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2217,(R Z5693 u100 100),Z2217,Z2217⟩,⟨(R u57 Z3032 57),Z6938,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4940 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5397,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2401,Z5782,Z2401,Z2401⟩,⟨Z3506,(R Z7126 u116 116),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,Z7154,(R u1 Z5 1)⟩,⟨(R u65 Z851 65),Z4946,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u28 Z1611 28),(R Z5406 u124 124),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2413,Z5791,Z2413,Z2413⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3786,Z7369,(R (R Z192 u76 76) u100 100)⟩,⟨Z982,Z5020,Z982,Z982⟩,⟨Z1827,(R Z5508 u124 124),Z1827,Z1827⟩,⟨Z2620,Z6739,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z367 71),Z4176,(R Z7586 u116 116),(R u71 Z367 71)⟩,⟨(R u7 Z1148 7),(R Z5127 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),(R Z5616 u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2847,Z6851,Z2847,Z2847⟩⟩,⟨⟨Z625,Z4516,Z7793,Z625⟩,⟨Z1381,Z5270,Z1381,Z1381⟩,⟨Z2226,(R Z5699 u100 100),Z2226,Z2226⟩,⟨Z3211,Z6950,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3594,Z7198,(R u65 Z26 65)⟩,⟨Z897,(R Z4964 u124 124),Z897,Z897⟩,⟨(R u65 Z1703 65),(R Z5434 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2449 u79 79),Z5817,(R Z2449 u79 79),(R Z2449 u79 79)⟩⟩,⟨⟨Z271,Z3825,Z7453,Z271⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z5040 u124 124),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z1894,(R (R Z5530 u100 100) u124 124),Z1894,Z1894⟩,⟨Z2667,Z6765,Z2667,Z2667⟩⟩,⟨⟨Z436,Z4272,Z7653,Z436⟩,⟨Z1198,Z5150,Z1198,Z1198⟩,⟨Z2070,(R (R Z5636 u96 96) u124 124),Z2070,Z2070⟩,⟨Z2864,Z6870,Z2864,Z2864⟩⟩,⟨⟨(R u46 Z670 46),Z4630,(R Z7832 u116 116),(R u46 Z670 46)⟩,⟨(R u28 Z1405 28),Z5320,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u12 Z2251 12),Z5725,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3325,Z7001,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3647,Z7261,(R u1 Z43 1)⟩,⟨Z926,(R Z4986 u96 96),Z926,Z926⟩,⟨Z1757,Z5456,Z1757,Z1757⟩,⟨(R Z2505 u128 128),(R Z5845 u124 124),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u7 Z312 7),Z3862,Z7476,(R u7 Z312 7)⟩,⟨Z1067,Z5069,Z1067,Z1067⟩,⟨Z1923,Z5583,Z1923,Z1923⟩,⟨Z2683,Z6794,Z2683,Z2683⟩⟩,⟨⟨(R Z492 u76 76),(R Z4372 u96 96),Z7697,(R Z492 u76 76)⟩,⟨(R Z1232 u96 96),(R Z5188 u124 124),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2121 121),(R Z5653 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6890,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4716 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5350 u96 96) u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R Z5748 u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3385,Z7038,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3716,Z7296,(R u7 (R u1 Z100 1) 7)⟩,⟨Z966,Z5004,Z966,Z966⟩,⟨Z1803,(R Z5479 u124 124),Z1803,Z1803⟩,⟨Z2560,(R Z5872 u124 124),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z335 7),(R Z4072 u96 96),Z7514,(R u7 Z335 7)⟩,⟨Z1108,(R Z5100 u124 124),Z1108,Z1108⟩,⟨Z1977,(R Z5600 u96 96),Z1977,Z1977⟩,⟨Z2758,Z6821,Z2758,Z2758⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z4456 u96 96),(R Z7728 u116 116),(R u28 (R u12 Z554 12) 28)⟩,⟨Z1288,(R Z5236 u96 96),Z1288,Z1288⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5673 u100 100),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u121 Z2961 121),Z6919,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z782,(R Z4919 u124 124),Z782,Z782⟩,⟨Z1556,(R Z5380 u124 124),Z1556,Z1556⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5767,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3469,Z7071,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3545,Z7160,(R u1 Z13 1)⟩,⟨Z859,Z4951,Z859,Z859⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5415 u124 124),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2426,Z5797,Z2426,Z2426⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3795,Z7405,(R u7 (R u1 Z206 1) 7)⟩,⟨Z986,(R Z5027 u124 124),Z986,Z986⟩,⟨Z1831,(R Z5515 u96 96),Z1831,Z1831⟩,⟨Z2635,(R Z6746 u116 116),Z2635,Z2635⟩⟩,⟨⟨Z387,Z4192,Z7612,Z387⟩,⟨(R u71 Z1163 71),(R Z5134 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),(R Z5622 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2851,Z6856,Z2851,Z2851⟩⟩,⟨⟨(R Z646 u79 79),(R Z4548 u124 124),(R Z7801 u116 116),(R Z646 u79 79)⟩,⟨(R (R Z1391 u92 92) u123 123),Z5282,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨(R Z2236 u123 123),(R (R Z5705 u100 100) u124 124),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6965,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3610,(R Z7213 u116 116),(R u65 Z30 65)⟩,⟨Z903,Z4969,Z903,Z903⟩,⟨Z1715,(R Z5438 u96 96),Z1715,Z1715⟩,⟨(R Z2453 u79 79),(R Z5821 u124 124),(R Z2453 u79 79),(R Z2453 u79 79)⟩⟩,⟨⟨Z291,Z3829,Z7457,Z291⟩,⟨Z1025,Z5047,Z1025,Z1025⟩,⟨Z1899,Z5541,Z1899,Z1899⟩,⟨Z2671,Z6772,Z2671,Z2671⟩⟩,⟨⟨(R u12 Z456 12),Z4292,Z7661,(R u12 Z456 12)⟩,⟨Z1205,Z5160,Z1205,Z1205⟩,⟨(R Z2077 u100 100),(R Z5640 u96 96),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2869,Z6874,Z2869,Z2869⟩⟩,⟨⟨(R u94 Z681 94),(R Z4644 u124 124),Z7843,(R u94 Z681 94)⟩,⟨(R u28 Z1409 28),(R Z5328 u100 100),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u12 Z2255 12),Z5729,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3341,Z7012,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3658,Z7267,(R u65 Z63 65)⟩,⟨Z942,(R Z4990 u96 96),Z942,Z942⟩,⟨(R Z1761 u100 100),Z5463,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2512 57),Z5854,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z317 7),Z3880,Z7483,(R u7 Z317 7)⟩,⟨Z1074,(R Z5076 u100 100),Z1074,Z1074⟩,⟨(R u46 Z1929 46),(R (R Z5588 u96 96) u100 100),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2687,Z6800,Z2687,Z2687⟩⟩,⟨⟨Z519,Z4396,Z7704,Z519⟩,⟨(R u57 Z1242 57),(R Z5196 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),(R Z5658 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2914,Z6895,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z722 7),Z4905,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1485,(R Z5355 u100 100),Z1485,Z1485⟩,⟨(R u46 Z2299 46),Z5754,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3415,Z7048,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3742,Z7301,(R u71 (R u65 Z126 65) 71)⟩,⟨Z970,Z5008,Z970,Z970⟩,⟨(R Z1814 u100 100),Z5489,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6716,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z339 7),Z4092,Z7521,(R u7 Z339 7)⟩,⟨(R u94 Z1116 94),(R (R Z5115 u96 96) u100 100),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u7 Z1987 7),(R Z5604 u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6828,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),(R (R Z4462 u96 96) u124 124),Z7772,(R u28 (R u12 Z558 12) 28)⟩,⟨(R u94 Z1319 94),(R Z5242 u96 96),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2198,(R (R Z5678 u100 100) u124 124),Z2198,Z2198⟩,⟨(R u57 Z3019 57),Z6925,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u96 96),Z4927,(R (R (R Z807 u76 76) u79 79) u96 96),(R (R (R Z807 u76 76) u79 79) u96 96)⟩,⟨Z1566,Z5385,Z1566,Z1566⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5771,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3491,Z7076,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3550,(R Z7168 u116 116),(R u1 Z18 1)⟩,⟨Z879,Z4955,Z879,Z879⟩,⟨(R u1 Z1672 1),Z5425,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2430,Z5808,Z2430,Z2430⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3803,Z7419,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z990 28),Z5032,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1835,(R (R Z5519 u96 96) u124 124),Z1835,Z1835⟩,⟨Z2652,Z6755,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z418 65),Z4236,Z7622,(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),Z5140,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2044,(R Z5626 u96 96),Z2044,Z2044⟩,⟨Z2855,(R Z6861 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R Z651 u79 79),Z4580,(R Z7813 u116 116),(R Z651 u79 79)⟩,⟨(R u28 (R u12 Z1397 12) 28),(R Z5296 u124 124),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨(R Z2241 u123 123),Z5712,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),Z6976,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3617,Z7232,(R u65 Z34 65)⟩,⟨Z908,Z4978,Z908,Z908⟩,⟨Z1726,(R Z5442 u96 96),Z1726,Z1726⟩,⟨Z2472,Z5828,Z2472,Z2472⟩⟩,⟨⟨Z296,Z3837,Z7463,Z296⟩,⟨Z1038,(R Z5054 u124 124),Z1038,Z1038⟩,⟨Z1905,Z5550,Z1905,Z1905⟩,⟨Z2675,Z6785,Z2675,Z2675⟩⟩,⟨⟨Z476,(R Z4306 u124 124),Z7673,Z476⟩,⟨Z1215,Z5173,Z1215,Z1215⟩,⟨(R Z2081 u100 100),(R Z5644 u96 96),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2875,Z6880,Z2875,Z2875⟩⟩,⟨⟨Z689,Z4684,Z689,Z689⟩,⟨(R u28 (R u12 Z1413 12) 28),(R Z5342 u96 96),(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨Z2259,Z5733,Z2259,Z2259⟩,⟨Z3357,Z7022,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3666,Z7279,(R u65 Z67 65)⟩,⟨Z947,(R Z4994 u100 100),Z947,Z947⟩,⟨Z1765,Z5467,Z1765,Z1765⟩,⟨(R u121 Z2541 121),Z5859,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3884,Z7495,(R u71 Z322 71)⟩,⟨Z1079,Z5085,Z1079,Z1079⟩,⟨Z1954,(R (R Z5592 u96 96) u100 100),Z1954,Z1954⟩,⟨Z2692,Z6809,Z2692,Z2692⟩⟩,⟨⟨(R Z543 u76 76),(R Z4416 u124 124),(R Z7710 u116 116),(R Z543 u76 76)⟩,⟨(R u121 Z1270 121),Z5208,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2154 46),(R Z5663 u100 100),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z6899 u116 116),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u12 Z769 12),Z4910,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5360 u100 100),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2332,Z5758,Z2332,Z2332⟩,⟨Z3430,Z7056,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3763,Z7326,(R u12 Z159 12)⟩,⟨Z974,Z5012,Z974,Z974⟩,⟨Z1819,(R Z5497 u124 124),Z1819,Z1819⟩,⟨Z2596,Z6722,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z343 7),Z4108,(R Z7555 u116 116),(R u7 Z343 7)⟩,⟨(R u7 Z1132 7),(R Z5119 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),(R Z5608 u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2825,Z6833,Z2825,Z2825⟩⟩,⟨⟨(R u12 Z564 12),(R Z4480 u100 100),Z7778,(R u12 Z564 12)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5248 u100 100),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2210,(R (R Z5685 u100 100) u124 124),Z2210,Z2210⟩,⟨(R u57 Z3029 57),Z6934,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4935 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1590,Z5390,Z1590,Z1590⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5779,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3501,Z7101,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R Z7186 u116 116),(R u65 Z22 65)⟩,⟨Z888,Z4959,Z888,Z888⟩,⟨(R u65 Z1695 65),Z5430,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2438,(R Z5812 u124 124),Z2438,Z2438⟩⟩,⟨⟨Z267,Z3818,Z7438,Z267⟩,⟨Z1008,Z5036,Z1008,Z1008⟩,⟨Z1839,(R Z5526 u100 100),Z1839,Z1839⟩,⟨(R (R Z2661 u116 116) u123 123),Z6760,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z427 65),Z4254,Z7639,(R u65 Z427 65)⟩,⟨Z1182,Z5144,Z1182,Z1182⟩,⟨Z2055,(R (R Z5630 u96 96) u124 124),Z2055,Z2055⟩,⟨Z2859,Z6866,Z2859,Z2859⟩⟩,⟨⟨Z657,(R Z4616 u124 124),(R Z7825 u116 116),Z657⟩,⟨(R u28 Z1401 28),(R Z5312 u124 124),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2245,Z5716,Z2245,Z2245⟩,⟨Z3318,Z6986,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,(R Z7246 u116 116),(R u1 Z39 1)⟩,⟨Z913,(R Z4982 u96 96),Z913,Z913⟩,⟨Z1744,(R Z5451 u100 100),Z1744,Z1744⟩,⟨Z2498,(R Z5835 u124 124),Z2498,Z2498⟩⟩,⟨⟨(R u7 Z305 7),Z3858,Z7469,(R u7 Z305 7)⟩,⟨Z1049,Z5063,Z1049,Z1049⟩,⟨Z1919,Z5576,Z1919,Z1919⟩,⟨Z2679,Z6789,Z2679,Z2679⟩⟩,⟨⟨(R Z487 u76 76),(R Z4322 u100 100),(R Z7680 u116 116),(R Z487 u76 76)⟩,⟨Z1227,Z5180,Z1227,Z1227⟩,⟨(R u121 Z2112 121),(R (R Z5648 u96 96) u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2884,Z6886,Z2884,Z2884⟩⟩,⟨⟨(R Z700 u110 110),(R Z4703 u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1461,(R Z5346 u96 96),Z1461,Z1461⟩,⟨Z2269,Z5737,Z2269,Z2269⟩,⟨Z3375,(R Z7029 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3691,Z7289,(R u65 Z71 65)⟩,⟨Z954,(R Z4998 u100 100),Z954,Z954⟩,⟨Z1789,Z5472,Z1789,Z1789⟩,⟨(R u121 Z2548 121),(R Z5866 u124 124),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4052,Z7508,(R u71 Z329 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5090 u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1973 u118 118),(R (R (R Z5596 u96 96) u100 100) u124 124),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6816 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R Z4440 u96 96),Z7718,(R u28 (R u12 Z549 12) 28)⟩,⟨(R u121 Z1277 121),(R Z5222 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,(R Z5667 u100 100),Z2171,Z2171⟩,⟨(R u57 Z2941 57),Z6909,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z774,Z4915,Z774,Z774⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5366,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5762,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3446,Z7062,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3780,Z7347,(R Z188 u76 76)⟩,⟨(R u28 Z978 28),Z5016,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1823,Z5502,Z1823,Z1823⟩,⟨(R (R Z2611 u118 118) u122 122),Z6728,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z363 71),Z4128,Z7572,(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),(R Z5123 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2010 71),(R Z5612 u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2830,Z6838,Z2830,Z2830⟩⟩,⟨⟨Z609,(R Z4494 u100 100),Z7787,Z609⟩,⟨(R u28 Z1349 28),Z5260,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2219,(R Z5695 u100 100),Z2219,Z2219⟩,⟨(R u57 Z3033 57),Z6939,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4941,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5398,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2402,(R Z5784 u124 124),Z2402,Z2402⟩,⟨Z3517,Z7137,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3527,(R Z7156 u116 116),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),Z4947,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u28 Z1612 28),Z5409,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2418,Z5793,Z2418,Z2418⟩⟩,⟨⟨Z194,Z3787,(R Z7381 u116 116),Z194⟩,⟨Z983,Z5021,Z983,Z983⟩,⟨Z1828,(R (R Z5509 u96 96) u100 100),Z1828,Z1828⟩,⟨Z2623,Z6742,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z368 71),Z4177,Z7587,(R u71 Z368 71)⟩,⟨(R u7 Z1149 7),(R Z5128 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),(R Z5617 u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2848,Z6852,Z2848,Z2848⟩⟩,⟨⟨Z632,Z4524,(R Z7796 u116 116),Z632⟩,⟨Z1384,Z5273,Z1384,Z1384⟩,⟨Z2228,(R (R Z5700 u100 100) u124 124),Z2228,Z2228⟩,⟨Z3231,Z6953,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3595,Z7199,(R u65 Z27 65)⟩,⟨Z899,Z4965,Z899,Z899⟩,⟨(R u65 Z1704 65),(R Z5435 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2450 u79 79),Z5818,(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨Z286,Z3826,Z7454,Z286⟩,⟨(R (R Z1021 u92 92) u116 116),Z5041,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1895,(R Z5531 u100 100),Z1895,Z1895⟩,⟨Z2668,Z6766,Z2668,Z2668⟩⟩,⟨⟨Z440,Z4284,Z7654,Z440⟩,⟨Z1200,Z5152,Z1200,Z1200⟩,⟨Z2071,(R Z5637 u96 96),Z2071,Z2071⟩,⟨Z2865,Z6871,Z2865,Z2865⟩⟩,⟨⟨(R Z673 u30 30),Z4632,Z7833,(R Z673 u30 30)⟩,⟨(R u28 (R u12 Z1406 12) 28),Z5324,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨(R u12 Z2252 12),Z5726,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3326,Z7003,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,(R Z7263 u116 116),(R u1 Z44 1)⟩,⟨Z938,(R Z4987 u96 96),Z938,Z938⟩,⟨Z1758,Z5457,Z1758,Z1758⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5848 u124 124),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z314 7),Z3866,(R Z7477 u116 116),(R u7 Z314 7)⟩,⟨Z1070,(R Z5071 u124 124),Z1070,Z1070⟩,⟨Z1924,(R Z5584 u124 124),Z1924,Z1924⟩,⟨Z2684,Z6795,Z2684,Z2684⟩⟩,⟨⟨Z493,(R Z4376 u100 100),Z7698,Z493⟩,⟨(R Z1233 u96 96),(R Z5190 u124 124),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 Z2123 121),(R Z5655 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6892,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4724 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u94 Z1475 94),(R Z5351 u96 96),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z5750 u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨Z3386,Z7044,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3718,Z7298,(R u7 (R u1 Z101 1) 7)⟩,⟨Z967,Z5005,Z967,Z967⟩,⟨Z1805,Z5480,Z1805,Z1805⟩,⟨Z2570,Z6713,Z2570,Z2570⟩⟩,⟨⟨(R u7 Z336 7),(R Z4076 u100 100),Z7516,(R u7 Z336 7)⟩,⟨(R u94 Z1110 94),(R Z5102 u96 96),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u7 Z1981 7),(R Z5601 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2761,Z6822,Z2761,Z2761⟩⟩,⟨⟨(R u12 Z555 12),(R Z4457 u96 96),(R Z7732 u116 116),(R u12 Z555 12)⟩,⟨(R u28 Z1290 28),(R Z5237 u96 96),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5674 u100 100),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u121 Z2962 121),Z6920,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z799,Z4921,Z799,Z799⟩,⟨Z1557,Z5381,Z1557,Z1557⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5768,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3472,Z7073,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3546,(R Z7161 u116 116),(R u1 Z14 1)⟩,⟨Z864,Z4952,Z864,Z864⟩,⟨Z1659,(R Z5417 u124 124),Z1659,Z1659⟩,⟨Z2427,(R Z5800 u124 124),Z2427,Z2427⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3799,(R Z7409 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z987 28),Z5029,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1832,(R Z5516 u96 96),Z1832,Z1832⟩,⟨Z2637,Z6748,Z2637,Z2637⟩⟩,⟨⟨(R u1 Z392 1),(R Z4201 u96 96),Z7618,(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),(R Z5135 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2030,(R (R Z5623 u96 96) u124 124),Z2030,Z2030⟩,⟨Z2852,Z6857,Z2852,Z2852⟩⟩,⟨⟨(R Z647 u79 79),Z4560,Z7808,(R Z647 u79 79)⟩,⟨(R (R Z1392 u92 92) u123 123),(R Z5283 u124 124),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R Z2238 u123 123),Z5709,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6973,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3611,Z7221,(R u65 Z31 65)⟩,⟨Z904,Z4971,Z904,Z904⟩,⟨Z1720,(R Z5439 u96 96),Z1720,Z1720⟩,⟨Z2454,Z5822,Z2454,Z2454⟩⟩,⟨⟨Z293,Z3830,(R Z7459 u116 116),Z293⟩,⟨Z1027,(R Z5049 u124 124),Z1027,Z1027⟩,⟨Z1900,Z5542,Z1900,Z1900⟩,⟨Z2672,Z6773,Z2672,Z2672⟩⟩,⟨⟨Z459,Z4296,Z7667,Z459⟩,⟨Z1207,(R Z5163 u124 124),Z1207,Z1207⟩,⟨(R Z2078 u100 100),(R (R Z5641 u96 96) u124 124),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2872,(R Z6876 u116 116),Z2872,Z2872⟩⟩,⟨⟨Z683,Z4645,(R Z7844 u116 116),Z683⟩,⟨(R u28 (R u12 Z1410 12) 28),(R Z5338 u124 124),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨Z2256,(R Z5730 u124 124),Z2256,Z2256⟩,⟨Z3351,Z7015,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3661,(R Z7270 u116 116),(R u65 Z64 65)⟩,⟨Z943,(R Z4991 u100 100),Z943,Z943⟩,⟨(R Z1762 u100 100),Z5464,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2518 57),(R Z5855 u124 124),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z318 71),Z3881,(R Z7484 u116 116),(R u71 Z318 71)⟩,⟨Z1075,Z5079,Z1075,Z1075⟩,⟨Z1931,(R (R Z5589 u96 96) u100 100),Z1931,Z1931⟩,⟨Z2689,(R Z6804 u116 116),Z2689,Z2689⟩⟩,⟨⟨Z535,Z4400,Z7705,Z535⟩,⟨(R u57 Z1248 57),Z5200,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2131,(R Z5659 u100 100),Z2131,Z2131⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z6896,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),Z4906,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1487,(R Z5356 u100 100),Z1487,Z1487⟩,⟨(R u46 Z2304 46),Z5755,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3425,Z7049,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3754,Z7303,(R u71 (R u65 Z127 65) 71)⟩,⟨Z971,Z5009,Z971,Z971⟩,⟨(R Z1815 u100 100),Z5490,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2584 u58 58),Z6717,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z340 7),Z4096,Z7531,(R u7 Z340 7)⟩,⟨(R u94 Z1119 94),(R Z5116 u96 96),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u7 Z1990 7),(R Z5605 u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6830,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R (R Z4464 u96 96) u124 124),(R Z7774 u116 116),(R u28 (R u12 Z560 12) 28)⟩,⟨(R u94 Z1320 94),(R Z5244 u96 96),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2200,(R Z5679 u100 100),Z2200,Z2200⟩,⟨(R u57 Z3020 57),Z6926,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z4929,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1574,Z5387,Z1574,Z1574⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5772 u124 124),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3495,Z7078,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3551,Z7169,(R u65 Z19 65)⟩,⟨Z882,Z4956,Z882,Z882⟩,⟨(R u65 Z1689 65),Z5426,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2432,(R Z5809 u124 124),Z2432,Z2432⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3805,Z7423,(R u71 (R u65 Z233 65) 71)⟩,⟨Z997,Z5033,Z997,Z997⟩,⟨Z1836,(R Z5521 u100 100),Z1836,Z1836⟩,⟨Z2655,Z6756,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z421 65),Z4240,(R Z7628 u116 116),(R u65 Z421 65)⟩,⟨(R u71 Z1172 71),Z5141,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2047,(R Z5627 u96 96),Z2047,Z2047⟩,⟨Z2856,Z6863,Z2856,Z2856⟩⟩,⟨⟨Z652,(R Z4584 u124 124),(R Z7821 u116 116),Z652⟩,⟨(R u28 Z1398 28),(R Z5301 u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2242,Z5713,Z2242,Z2242⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),Z6978,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3619,(R Z7236 u116 116),Z35⟩,⟨Z909,(R (R Z4979 u96 96) u100 100),Z909,Z909⟩,⟨Z1729,(R Z5447 u100 100),Z1729,Z1729⟩,⟨Z2485,Z5829,Z2485,Z2485⟩⟩,⟨⟨Z297,Z3839,Z7464,Z297⟩,⟨Z1041,(R Z5056 u124 124),Z1041,Z1041⟩,⟨Z1909,Z5556,Z1909,Z1909⟩,⟨Z2676,Z6786,Z2676,Z2676⟩⟩,⟨⟨Z484,(R Z4308 u124 124),Z7674,Z484⟩,⟨Z1220,Z5175,Z1220,Z1220⟩,⟨(R Z2082 u100 100),(R (R Z5645 u96 96) u124 124),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2876,(R Z6883 u116 116),Z2876,Z2876⟩⟩,⟨⟨(R u94 Z690 94),(R Z4688 u124 124),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R u28 (R u12 Z1414 12) 28),(R Z5343 u96 96),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨(R u12 Z2260 12),Z5734,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3359,Z7023,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3670,(R Z7281 u116 116),(R u65 Z68 65)⟩,⟨Z948,(R Z4995 u100 100),Z948,Z948⟩,⟨Z1773,Z5469,Z1773,Z1773⟩,⟨(R u121 Z2542 121),(R Z5860 u124 124),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3885,(R Z7499 u116 116),(R u71 Z325 71)⟩,⟨Z1082,(R Z5086 u124 124),Z1082,Z1082⟩,⟨Z1957,(R (R Z5593 u96 96) u100 100),Z1957,Z1957⟩,⟨Z2719,Z6812,Z2719,Z2719⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4420,Z7712,(R (R Z544 u76 76) u79 79)⟩,⟨(R u121 Z1271 121),(R Z5209 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2160 u58 58),(R Z5664 u100 100),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z6900,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u12 Z770 12),Z4911,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R Z5361 u100 100) u124 124),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2334,(R Z5759 u124 124),Z2334,Z2334⟩,⟨Z3441,Z7059,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3775,Z7332,(R u12 Z161 12)⟩,⟨(R u28 Z975 28),Z5013,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1820,Z5498,Z1820,Z1820⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6723,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z344 7),Z4112,(R Z7562 u116 116),(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),(R Z5120 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),(R Z5609 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2826,Z6834,Z2826,Z2826⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R Z4484 u100 100),(R Z7780 u116 116),(R u28 (R u12 Z565 12) 28)⟩,⟨Z1341,(R Z5249 u100 100),Z1341,Z1341⟩,⟨Z2212,(R Z5686 u100 100),Z2212,Z2212⟩,⟨(R u57 Z3030 57),Z6935,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4937,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1592,(R Z5395 u124 124),Z1592,Z1592⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5780,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3503,Z7112,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,Z7193,(R u65 Z23 65)⟩,⟨Z891,Z4960,Z891,Z891⟩,⟨(R u65 Z1698 65),(R (R Z5431 u96 96) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2439,(R Z5814 u124 124),Z2439,Z2439⟩⟩,⟨⟨Z268,Z3822,Z7440,Z268⟩,⟨(R Z1017 u92 92),Z5037,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1871,(R Z5527 u100 100),Z1871,Z1871⟩,⟨(R (R Z2663 u116 116) u123 123),Z6761,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4262 u96 96),(R Z7641 u116 116),(R u65 Z428 65)⟩,⟨Z1193,Z5145,Z1193,Z1193⟩,⟨Z2058,(R Z5631 u96 96),Z2058,Z2058⟩,⟨Z2860,(R Z6867 u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u46 Z661 46),Z4624,Z7827,(R u46 Z661 46)⟩,⟨(R u28 (R u12 Z1402 12) 28),(R Z5314 u96 96),(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨(R u12 Z2246 12),Z5717,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3319,Z6988,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,Z7258,(R u1 Z40 1)⟩,⟨Z914,(R Z4983 u96 96),Z914,Z914⟩,⟨Z1746,(R (R Z5452 u100 100) u124 124),Z1746,Z1746⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z5837 u124 124),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),Z3859,Z7470,(R u7 Z306 7)⟩,⟨Z1053,Z5064,Z1053,Z1053⟩,⟨Z1920,(R Z5579 u124 124),Z1920,Z1920⟩,⟨Z2680,Z6790,Z2680,Z2680⟩⟩,⟨⟨(R Z488 u76 76),(R Z4362 u124 124),(R Z7683 u116 116),(R Z488 u76 76)⟩,⟨(R Z1229 u96 96),(R Z5181 u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2115 121),(R Z5649 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2885,Z6887,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z707 7),(R Z4704 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5347 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2289 u100 100) u124 124),Z5738,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3378,(R Z7032 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z87,Z3694,(R Z7290 u116 116),Z87⟩,⟨Z958,(R (R Z5000 u100 100) u124 124),Z958,Z958⟩,⟨Z1790,Z5474,Z1790,Z1790⟩,⟨(R u121 Z2550 121),(R Z5868 u124 124),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4056,(R Z7510 u116 116),(R u71 Z332 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5092,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5597 u96 96) u100 100),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6817,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4448 u96 96),Z7719,(R u12 Z551 12)⟩,⟨(R u121 Z1279 121),(R Z5223 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2177,(R Z5668 u100 100),Z2177,Z2177⟩,⟨(R u57 Z2945 57),Z6911,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z775 12),Z4916,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z5371 u124 124),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5763,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3447,Z7064,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3782,(R Z7351 u116 116),(R (R Z189 u76 76) u100 100)⟩,⟨(R u28 Z979 28),Z5017,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1824,(R Z5504 u124 124),Z1824,Z1824⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6731,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z364 71),Z4136,Z7577,(R u71 Z364 71)⟩,⟨(R u7 Z1143 7),(R Z5124 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2012 71),(R Z5613 u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2836,Z6848,Z2836,Z2836⟩⟩,⟨⟨Z615,(R Z4500 u100 100),(R Z7789 u116 116),Z615⟩,⟨Z1358,(R Z5266 u124 124),Z1358,Z1358⟩,⟨Z2220,(R (R Z5696 u100 100) u124 124),Z2220,Z2220⟩,⟨(R u57 Z3034 57),Z6940,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4942,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5399,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2404,Z5785,Z2404,Z2404⟩,⟨Z3519,Z7139,Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3528,Z7158,(R u1 Z7 1)⟩,⟨(R u65 Z854 65),Z4948,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1614,(R Z5410 u124 124),Z1614,Z1614⟩,⟨Z2423,(R Z5794 u124 124),Z2423,Z2423⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3789,Z7384,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z984 28),Z5024,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1829,(R Z5510 u96 96),Z1829,Z1829⟩,⟨Z2632,Z6743,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z369 71),Z4179,Z7597,(R u71 Z369 71)⟩,⟨(R u71 Z1158 71),(R Z5132 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),(R Z5620 u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2849,(R Z6854 u116 116),Z2849,Z2849⟩⟩,⟨⟨Z635,Z4528,Z7798,Z635⟩,⟨(R (R Z1389 u92 92) u123 123),(R Z5275 u124 124),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨Z2230,(R (R Z5703 u100 100) u124 124),Z2230,Z2230⟩,⟨(R (R Z3232 u61 61) u64 64),Z6955,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,(R Z7200 u116 116),(R u65 Z28 65)⟩,⟨Z901,(R Z4966 u96 96),Z901,Z901⟩,⟨Z1706,(R Z5436 u96 96),Z1706,Z1706⟩,⟨(R Z2451 u79 79),Z5819,(R Z2451 u79 79),(R Z2451 u79 79)⟩⟩,⟨⟨Z288,Z3827,Z7455,Z288⟩,⟨(R (R Z1022 u92 92) u116 116),Z5043,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z1897,Z5534,Z1897,Z1897⟩,⟨Z2669,Z6767,Z2669,Z2669⟩⟩,⟨⟨(R u12 Z452 12),Z4286,(R Z7658 u116 116),(R u12 Z452 12)⟩,⟨Z1203,Z5154,Z1203,Z1203⟩,⟨Z2072,(R Z5638 u96 96),Z2072,Z2072⟩,⟨Z2866,(R Z6872 u116 116),Z2866,Z2866⟩⟩,⟨⟨Z679,Z4638,(R Z7835 u116 116),Z679⟩,⟨(R u28 Z1407 28),(R Z5325 u124 124),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2253,Z5727,Z2253,Z2253⟩,⟨Z3328,Z7008,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3651,Z7265,(R u1 Z45 1)⟩,⟨Z940,(R Z4988 u96 96),Z940,Z940⟩,⟨(R Z1759 u100 100),Z5458,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2507,(R Z5850 u124 124),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z315 7),Z3868,Z7478,(R u7 Z315 7)⟩,⟨Z1072,Z5073,Z1072,Z1072⟩,⟨Z1925,(R Z5586 u124 124),Z1925,Z1925⟩,⟨Z2685,Z6797,Z2685,Z2685⟩⟩,⟨⟨(R u12 Z499 12),Z4388,Z7699,(R u12 Z499 12)⟩,⟨(R Z1234 u96 96),(R Z5192 u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 Z2125 121),(R Z5656 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6893,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4732 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u94 Z1476 94),(R Z5352 u100 100),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2295,(R Z5752 u124 124),Z2295,Z2295⟩,⟨Z3388,Z7046,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3722,Z7299,(R u71 (R u65 Z115 65) 71)⟩,⟨Z968,Z5006,Z968,Z968⟩,⟨Z1808,(R Z5486 u124 124),Z1808,Z1808⟩,⟨Z2576,Z6714,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z337 7),Z4080,Z7518,(R u7 Z337 7)⟩,⟨(R u94 Z1113 94),Z5111,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u7 Z1984 7),(R Z5602 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2764,Z6823,Z2764,Z2764⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R Z4458 u96 96),Z7769,(R u28 (R u12 Z556 12) 28)⟩,⟨(R u28 Z1302 28),(R Z5239 u96 96),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2189,(R Z5675 u100 100),Z2189,Z2189⟩,⟨(R u121 Z2963 121),Z6923,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R Z4924 u96 96),(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1560,Z5382,Z1560,Z1560⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5769,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3488,Z7074,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3547,(R Z7165 u116 116),(R u1 Z15 1)⟩,⟨Z875,(R Z4953 u96 96),Z875,Z875⟩,⟨(R u1 Z1663 1),(R Z5419 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2428,(R Z5805 u124 124),Z2428,Z2428⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3800,Z7414,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z988 28),Z5030,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1833,(R Z5517 u96 96),Z1833,Z1833⟩,⟨Z2638,Z6749,Z2638,Z2638⟩⟩,⟨⟨(R u1 Z398 1),(R Z4204 u96 96),Z7619,(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),(R (R Z5136 u100 100) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2041,(R Z5624 u96 96),Z2041,Z2041⟩,⟨Z2853,Z6858,Z2853,Z2853⟩⟩,⟨⟨(R Z649 u79 79),Z4564,(R Z7810 u116 116),(R Z649 u79 79)⟩,⟨(R Z1393 u123 123),Z5285,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z2239 u123 123),Z5710,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3257,Z6974,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,Z7223,(R u65 Z32 65)⟩,⟨Z905,Z4972,Z905,Z905⟩,⟨Z1723,(R Z5440 u96 96),Z1723,Z1723⟩,⟨Z2459,Z5824,Z2459,Z2459⟩⟩,⟨⟨Z294,Z3833,Z7460,Z294⟩,⟨Z1028,Z5050,Z1028,Z1028⟩,⟨Z1902,Z5543,Z1902,Z1902⟩,⟨Z2673,Z6776,Z2673,Z2673⟩⟩,⟨⟨Z465,Z4300,(R Z7671 u116 116),Z465⟩,⟨Z1209,Z5165,Z1209,Z1209⟩,⟨(R Z2079 u100 100),(R Z5642 u96 96),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2873,Z6878,Z2873,Z2873⟩⟩,⟨⟨(R u94 Z684 94),(R Z4668 u124 124),(R Z7848 u116 116),(R u94 Z684 94)⟩,⟨(R u28 (R u12 Z1411 12) 28),(R (R Z5340 u96 96) u100 100),(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨(R u12 Z2257 12),Z5731,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3352,Z7016,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3663,Z7273,(R u65 Z65 65)⟩,⟨Z944,(R Z4992 u100 100),Z944,Z944⟩,⟨Z1763,Z5465,Z1763,Z1763⟩,⟨(R u121 Z2535 121),Z5856,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3882,Z7485,(R u71 Z319 71)⟩,⟨Z1076,Z5082,Z1076,Z1076⟩,⟨Z1937,(R (R Z5590 u96 96) u100 100),Z1937,Z1937⟩,⟨Z2690,Z6806,Z2690,Z2690⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4408,Z7706,(R (R Z540 u76 76) u79 79)⟩,⟨(R u121 Z1265 121),Z5201,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2136,(R Z5660 u100 100),Z2136,Z2136⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6897,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4908 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1499 u125 125),(R Z5357 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2310,Z5756,Z2310,Z2310⟩,⟨Z3427,(R Z7051 u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z141,Z3756,(R Z7305 u116 116),Z141⟩,⟨(R u28 Z972 28),(R Z5010 u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1816 u100 100),(R Z5492 u124 124),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6719,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z341 7),Z4100,Z7533,(R u7 Z341 7)⟩,⟨(R Z1125 u118 118),(R Z5117 u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1992 7),(R (R Z5606 u96 96) u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6831,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),(R Z4468 u96 96),Z7775,(R u28 (R u12 Z562 12) 28)⟩,⟨Z1322,(R (R Z5245 u96 96) u124 124),Z1322,Z1322⟩,⟨Z2206,(R Z5680 u100 100),Z2206,Z2206⟩,⟨(R u57 Z3021 57),Z6928,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u96 96),Z4930,(R (R (R Z809 u76 76) u79 79) u96 96),(R (R (R Z809 u76 76) u79 79) u96 96)⟩,⟨Z1578,(R Z5388 u124 124),Z1578,Z1578⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5774,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3498,(R Z7080 u116 116),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,(R Z7172 u116 116),(R u65 Z20 65)⟩,⟨Z885,Z4957,Z885,Z885⟩,⟨(R u65 Z1692 65),Z5427,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2433,Z5810,Z2433,Z2433⟩⟩,⟨⟨Z247,Z3806,Z7427,Z247⟩,⟨Z999,(R Z5034 u124 124),Z999,Z999⟩,⟨Z1837,(R Z5522 u100 100),Z1837,Z1837⟩,⟨Z2658,Z6758,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z422 65),Z4244,Z7634,(R u65 Z422 65)⟩,⟨(R u71 Z1174 71),Z5142,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2053,(R Z5628 u96 96),Z2053,Z2053⟩,⟨Z2857,Z6864,Z2857,Z2857⟩⟩,⟨⟨Z653,Z4610,Z7822,Z653⟩,⟨(R u28 Z1399 28),(R Z5308 u124 124),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2243,Z5714,Z2243,Z2243⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6980 u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,Z7239,(R u1 Z36 1)⟩,⟨Z910,(R Z4980 u96 96),Z910,Z910⟩,⟨Z1735,(R Z5448 u100 100),Z1735,Z1735⟩,⟨Z2487,(R Z5830 u124 124),Z2487,Z2487⟩⟩,⟨⟨Z298,Z3840,(R Z7466 u116 116),Z298⟩,⟨Z1044,Z5058,Z1044,Z1044⟩,⟨Z1911,Z5559,Z1911,Z1911⟩,⟨Z2677,Z6787,Z2677,Z2677⟩⟩,⟨⟨Z485,(R Z4318 u96 96),Z7675,Z485⟩,⟨Z1221,(R Z5176 u124 124),Z1221,Z1221⟩,⟨(R u57 Z2086 57),(R Z5646 u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2877,Z6884,Z2877,Z2877⟩⟩,⟨⟨(R u94 Z692 94),Z4692,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1447,(R Z5344 u96 96),Z1447,Z1447⟩,⟨(R u12 Z2261 12),Z5735,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3372,Z7024,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3689,(R Z7285 u116 116),(R u65 Z69 65)⟩,⟨Z950,(R Z4996 u100 100),Z950,Z950⟩,⟨Z1787,Z5470,Z1787,Z1787⟩,⟨(R u121 Z2544 121),(R Z5862 u124 124),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z3927 u100 100),Z7503,(R u71 Z326 71)⟩,⟨Z1088,Z5087,Z1088,Z1088⟩,⟨Z1963,(R (R Z5594 u96 96) u100 100),Z1963,Z1963⟩,⟨Z2735,Z6814,Z2735,Z2735⟩⟩,⟨⟨(R u12 Z547 12),(R Z4428 u96 96),Z7713,(R u12 Z547 12)⟩,⟨(R u121 Z1274 121),(R Z5220 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2164,(R Z5665 u100 100),Z2164,Z2164⟩,⟨(R u57 Z2939 57),Z6901,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u12 Z771 12),Z4913,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5363,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2336,Z5760,Z2336,Z2336⟩,⟨Z3443,Z7060,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z164,Z3776,Z7337,Z164⟩,⟨Z976,Z5014,Z976,Z976⟩,⟨Z1821,Z5500,Z1821,Z1821⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6725,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4116 u124 124),(R Z7566 u116 116),(R u71 Z361 71)⟩,⟨(R u7 Z1137 7),(R Z5121 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),(R Z5610 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2827,Z6835,Z2827,Z2827⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R Z4488 u100 100),Z7781,(R u28 (R u12 Z566 12) 28)⟩,⟨(R u28 Z1346 28),(R Z5255 u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2214,(R (R Z5691 u100 100) u124 124),Z2214,Z2214⟩,⟨(R u57 Z3031 57),Z6937,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4939 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1597,Z5396,Z1597,Z1597⟩,⟨(R u46 Z2370 46),(R Z5781 u124 124),(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3505,Z7122,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,Z7194,(R u65 Z24 65)⟩,⟨Z892,Z4962,Z892,Z892⟩,⟨(R u65 Z1700 65),(R Z5432 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2441,Z5815,Z2441,Z2441⟩⟩,⟨⟨Z269,Z3823,(R Z7442 u116 116),Z269⟩,⟨(R (R Z1018 u92 92) u116 116),Z5038,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1879,(R Z5528 u100 100),Z1879,Z1879⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z6762 u116 116),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4264 u96 96),Z7642,(R u65 Z430 65)⟩,⟨Z1195,(R Z5146 u124 124),Z1195,Z1195⟩,⟨Z2059,(R Z5632 u96 96),Z2059,Z2059⟩,⟨Z2862,Z6868,Z2862,Z2862⟩⟩,⟨⟨Z663,Z4626,(R Z7828 u116 116),Z663⟩,⟨(R u28 Z1403 28),(R Z5315 u100 100),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u12 Z2249 12),Z5722,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3321,(R Z6990 u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,Z7259,(R u1 Z41 1)⟩,⟨Z915,(R Z4984 u96 96),Z915,Z915⟩,⟨Z1755,(R Z5453 u100 100),Z1755,Z1755⟩,⟨(R (R Z2503 u110 110) u128 128),Z5839,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z309 7),Z3860,Z7474,(R u7 Z309 7)⟩,⟨Z1058,Z5065,Z1058,Z1058⟩,⟨Z1921,Z5580,Z1921,Z1921⟩,⟨Z2681,(R Z6791 u116 116),Z2681,Z2681⟩⟩,⟨⟨(R Z489 u76 76),(R Z4364 u124 124),Z7684,(R Z489 u76 76)⟩,⟨(R Z1230 u96 96),Z5184,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u121 Z2117 121),(R (R Z5650 u96 96) u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2888,Z6888,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z710 7),Z4708,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5348 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z5741 u124 124),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3382,(R Z7036 u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3696,Z7294,(R u7 (R u1 Z89 1) 7)⟩,⟨Z961,Z5002,Z961,Z961⟩,⟨Z1791,Z5476,Z1791,Z1791⟩,⟨(R u121 Z2551 121),(R Z5869 u124 124),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4058,Z7511,(R (R u71 Z333 71) u79 79)⟩,⟨Z1103,Z5097,Z1103,Z1103⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5598 u96 96),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6818,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R Z4451 u96 96),Z7720,(R u28 (R u12 Z552 12) 28)⟩,⟨(R u121 Z1280 121),Z5234,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z5670 u100 100) u124 124),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u57 Z2946 57),Z6912,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z776 12),Z4917,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1553,Z5375,Z1553,Z1553⟩,⟨(R (R Z2346 u110 110) u125 125),Z5765,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3449,Z7069,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3783,Z7352,(R Z190 u100 100)⟩,⟨Z980,Z5018,Z980,Z980⟩,⟨Z1825,Z5505,Z1825,Z1825⟩,⟨Z2613,Z6732,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z365 71),(R Z4140 u96 96),Z7582,(R u71 Z365 71)⟩,⟨(R u7 Z1145 7),(R (R Z5125 u96 96) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2013 71),(R Z5614 u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2837,Z6849,Z2837,Z2837⟩⟩,⟨⟨Z620,(R Z4504 u100 100),Z7790,Z620⟩,⟨Z1378,Z5268,Z1378,Z1378⟩,⟨Z2222,(R Z5697 u100 100),Z2222,Z2222⟩,⟨(R u28 Z3091 28),Z6942,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u65 Z847 65),Z4944,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5401 u124 124),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2407,(R Z5786 u124 124),Z2407,Z2407⟩,⟨Z3521,Z7141,Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39997 ok39997)
